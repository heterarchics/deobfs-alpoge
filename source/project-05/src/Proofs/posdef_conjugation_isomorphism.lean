import Proofs.matrix_quadratic_forms_duality
import Proofs.paired_set_isogeny
import Proofs.modular_form_existence

namespace matrix_quadratic_forms

open Matrix Finset

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem posdef_scaled_minus_id_possemidef {A : Matrix κ κ ℝ} (hA : A.PosDef) (d : 1 ≤ A.det)
    {c : ℝ} (c₁ : 1 ≤ c)
    (h : (c • (1 : Matrix κ κ ℝ) - A).PosSemidef) {t : ℕ} (ht : Fintype.card κ ≤ t) :
      (c ^ t • A - 1).PosSemidef := by
  have up (i) : hA.1.eigenvalues i ≤ c := by
    have := h.dotProduct_mulVec_nonneg (hA.1.eigenvectorBasis i)
    have n : (hA.1.eigenvectorBasis i : κ → ℝ) ⬝ᵥ hA.1.eigenvectorBasis i = 1 := by
      have := real_inner_self_eq_norm_sq (hA.1.eigenvectorBasis i)
      rwa [hA.1.eigenvectorBasis.norm_eq_one i, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at this
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hA.1.mulVec_eigenvectorBasis, ← sub_smul,
      dotProduct_smul, n,
      smul_eq_mul, mul_one] at this
    linarith
  have low (i) : 1 ≤ c ^ t * hA.1.eigenvalues i := by
    rw [hA.1.det_eq_prod_eigenvalues, ← prod_erase_mul _ _ (mem_univ i)] at d
    refine d.trans (mul_le_mul_of_nonneg_right ((prod_le_prod₀ (fun j _ =>
      (hA.eigenvalues_pos j).le)
      fun j _ => up j).trans ?_) (hA.eigenvalues_pos i).le)
    rw [prod_const]
    exact pow_le_pow_right₀ c₁ ((card_le_univ _).trans ht)
  have e : c ^ t • A - 1 = (hA.1.eigenvectorUnitary : Matrix κ κ ℝ) * diagonal (fun i =>
    c ^ t * hA.1.eigenvalues i - 1) *
      (hA.1.eigenvectorUnitary : Matrix κ κ ℝ)ᴴ := by
    conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [show (diagonal fun i =>
      c ^ t * hA.1.eigenvalues i - 1) = c ^ t • diagonal hA.1.eigenvalues - 1 by
      ext i j
      by_cases o : i = j <;> simp [o], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.2, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [e]
  exact (PosSemidef.diagonal fun i => sub_nonneg.2 (low i)).mul_mul_conjTranspose_same _

open scoped MatrixOrder in
theorem polarization_condition_matrix_quadratic_forms_2.inverse_symm {j : Matrix κ κ ℝ} {E E₁ : Matrix κ κ ℤ} {k H t : ℕ}
    (hE : polarization_condition_matrix_quadratic_forms_2 j E k)
    (k₀ : k ≠ 0) (h₁ : (jᵀ * E₁.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (H • E - E₁).map ((↑) : ℤ →
      ℝ)).PosSemidef)
    (ht : Fintype.card κ ≤ t) :
      (jᵀ * ((k * (k * H + 1) ^ t) • E₁ - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨E', h_k_exists⟩ := hE.exponent
  obtain ⟨U, hU, e⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hE.positive.isStrictlyPositive
  have cast (a : ℕ) (X Y : Matrix κ κ ℤ) : jᵀ * (a • X - Y).map ((↑) : ℤ → ℝ) =
      (a : ℝ) • (jᵀ * X.map (↑)) - jᵀ * Y.map (↑) := by
    rw [← Matrix.mul_smul, ← Matrix.mul_sub]
    congr 1
    ext
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply]
    simp
  rw [cast] at h ⊢
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  have d : (k : ℝ) ^ Fintype.card κ * (jᵀ * E₁.map ((↑) : ℤ → ℝ)).det = (E' * E₁).det *
    (jᵀ * E.map ((↑) : ℤ → ℝ)).det := by
    have := congrArg (fun X => ((X.det : ℤ) : ℝ)) h_k_exists
    simp only [det_mul, det_smul, det_one, Int.cast_mul, mul_one, Int.cast_pow, Int.cast_natCast,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Int.cast_det] at this ⊢
    rw [← this]
    ring
  have d₁ : (1 : ℝ) ≤ (E' * E₁).det := by
    exact_mod_cast Int.cast_pos (R := ℝ).1 ((mul_pos_iff_of_pos_right hE.positive.det_pos).1
      (d ▸ mul_pos (pow_pos k₁ _) h₁.det_pos))
  have hP := hE.positive
  generalize jᵀ * E.map ((↑) : ℤ → ℝ) = P at h d e hP ⊢
  generalize jᵀ * E₁.map ((↑) : ℤ → ℝ) = Q at h d h₁ ⊢
  obtain ⟨U, rfl⟩ := hU
  have one : (U⁻¹).1ᴴ * P * (U⁻¹).1 = 1 := by
    rw [e, star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.mul_inv,
      conjTranspose_one,
      Matrix.one_mul, Units.mul_inv]
  have back (X : Matrix κ κ ℝ) : U.1ᴴ * ((U⁻¹).1ᴴ * X * (U⁻¹).1) * U.1 = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.inv_mul,
      conjTranspose_one, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have A := (h₁.smul k₁).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (U⁻¹).isUnit)
  have key := posdef_scaled_minus_id_possemidef A (c := (k * H + 1 : ℕ)) (t := t) (by
    have := congrArg det one
    rw [det_mul, det_mul, det_one] at this
    rw [det_mul, det_mul, det_smul, d]
    nlinarith) (Nat.one_le_cast.2 (Nat.le_add_left _ _)) (by
    convert (((h.smul k₁.le).add hP.posSemidef).conjTranspose_mul_mul_same (U⁻¹).1) using 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub,
      smul_smul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_smul, one_smul, one]
    abel) ht
  convert key.conjTranspose_mul_mul_same U.1 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, back, e,
    star_eq_conjTranspose,
    smul_smul, Nat.cast_mul, Nat.cast_pow, mul_comm]

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open CategoryTheory in
theorem compatibility_condition_algebraic_height_bounds_5.membership_sub_abelian_group {K : intermediate_field_Q_galois_scheme_definitions} {x : system_data_type} {A B : proper_integral_group_obj K}
    (h : compatibility_condition_algebraic_height_bounds_5 x B) (i : isomorphic_modules_with_compatible_map A B) :
    compatibility_condition_algebraic_height_bounds_5 x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : admissible_prime_spectrum A, (φ P).to_left_component = P.to_left_component ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, chart_data_matrix_quadratic_forms.reindex_T c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.to_monoid_hom ≫ f.inv), (chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c f _ y).2 ?_⟩
    have : P.to_left_component = ((P.to_monoid_hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix

section height_bounds_and_polynomial_evaluation
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ}
    {k k' : ℕ}

omit [DecidableEq κ] in
private theorem int_matrix_map_mul_matrix_quadratic_forms_4 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem polarization_condition_matrix_quadratic_forms_2.preimage_indices (h : polarization_condition_matrix_quadratic_forms_2 j' E k) (unit : IsUnit a)
    (linear : intertwining_matrix j j' a) :
    polarization_condition_matrix_quadratic_forms_2 j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', h_k_exists⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul,
      ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← int_matrix_map_mul_matrix_quadratic_forms_4, ← int_matrix_map_mul_matrix_quadratic_forms_4] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, h_k_exists, mul_smul_comm, smul_mul_assoc, mul_one,
        left]

omit [DecidableEq κ] in
private theorem modular_polarization_relation.preimage_indices {r r' : Matrix κ κ modular_ring_type} {c : modular_ring_type}
    (h : modular_polarization_relation r' c E E)
    (ha : conjugation_compatibility_theta_galois_modular r r' a a) : modular_polarization_relation r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold modular_polarization_relation conjugation_compatibility_theta_galois_modular at *
  rw [int_matrix_map_mul_matrix_quadratic_forms_4, int_matrix_map_mul_matrix_quadratic_forms_4, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by
      simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end height_bounds_and_polynomial_evaluation

open CategoryTheory

private theorem add_monoid_hom_compatible_with_morphism {K : intermediate_field_Q_galois_scheme_definitions} {A B : proper_integral_group_obj K} {f : A.X ⟶ B.X}
    {φ : admissible_prime_spectrum A →+ admissible_prime_spectrum B}
    (h : ∀ P, (φ P).to_monoid_hom = P.to_monoid_hom ≫ f) : is_morphism_compat φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by
    rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem isomorphic_modules_with_compatible_map.equiv_between_generators {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A B : proper_integral_group_obj K}
    (h : isomorphic_modules_with_compatible_map A B) {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g : ℕ}
    (F : abelian_var_structure A e g) (F' : abelian_var_structure B e g) : ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, IsUnit a ∧
      intertwining_matrix F.complex F'.complex a ∧ ∀ s, conjugation_compatibility_theta_galois_modular (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : admissible_prime_spectrum B =>
    (Additive.ofMul (P.to_monoid_hom ≫ f.inv) : admissible_prime_spectrum A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : admissible_prime_spectrum B =>
    (Additive.ofMul (P.to_monoid_hom ≫ f.inv) : admissible_prime_spectrum A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.to_monoid_hom ≫ f.inv) ≫ f.hom = P.to_monoid_hom
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.exists_torsion_compat_matrix F' (add_monoid_hom_compatible_with_morphism hφ)
  obtain ⟨b, -, hb⟩ :=
    F'.exists_torsion_compat_matrix F (add_monoid_hom_compatible_with_morphism (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.torsion_compat_with_matrix F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [int_matrix_map_mul_matrix_quadratic_forms_4, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.torsion_compat_with_matrix F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (abelian_var_structure.law_equivalence_via_torsion_action h₁ h₂ 1).2 fun _ _ => rfl
  rw [conjugation_compatibility_theta_galois_modular, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (modular_ring_type.exp_map_injective one), la, fun s =>
    (abelian_var_structure.law_equivalence_via_torsion_action ha ha s).2 fun N m =>
      Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change over_morphism_from_compatible_hom_galois_scheme_definitions _ (galois_ringhom_compat_algebra_map s) ≫ (φ _).to_monoid_hom =
    (over_morphism_from_compatible_hom_galois_scheme_definitions _ (galois_ringhom_compat_algebra_map s) ≫ points_over_algebra.to_monoid_hom _) ≫ f.hom
  rw [hφ, Category.assoc]

theorem computable_instance_for_constant : Computable factorial_power_expression := by
  have h := bounding_function_computable_matrix_quadratic_forms_2
  have f : Computable fun t : ℕ => t.factorial := computable_function_closure_alt.computable_factorial_computable_function_closure_alt .id
  exact computable_function_closure_alt.computable_add_computable_function_closure_alt h (computable_function_closure_alt.computable_mul_computable_function_closure_alt f
    (computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt f h) (.const 1)) .id))

private theorem possemidef_monotone_in_scalar {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
    {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef)
      (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem isomorphic_modules_with_compatible_map.isomorphism_with_dual_and_invariance {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A B : proper_integral_group_obj K}
    (iso : isomorphic_modules_with_compatible_map A B) {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}
    {g t : ℕ} (F : abelian_var_structure A e g) (F' : abelian_var_structure B e g) {χ : intermediate_field_degree_as_set_function K →* modular_ring_type}
    {E E' : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} (ht : 2 * g ≤ t) (dual : trace_pairing_representative F.complex t.factorial)
    (hE : polarization_condition_matrix_quadratic_forms_2 F.complex E t.factorial) (h_k_exists : polarization_condition_matrix_quadratic_forms_2 F'.complex E' t.factorial)
    (inv : ∀ s, modular_polarization_relation (F.law s) (χ s) E E) (inv' : ∀ s,
      modular_polarization_relation (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, IsUnit a ∧ intertwining_matrix F.complex F'.complex a ∧
      (∀ s, conjugation_compatibility_theta_galois_modular (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (factorial_power_expression t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (factorial_power_expression t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, mv_poly_add_coeff⟩ := iso.equiv_between_generators F F'
  have card : Fintype.card (frobenius_energy_measure g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', lie_subalgebra_from_embedding, curry_pair, small⟩ :=
    unit_congruence_positive_semidefinite _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (h_k_exists.preimage_indices unit la) inv (fun s => (inv' s).preimage_indices (mv_poly_add_coeff s)) fun s a ha =>
      (abelian_variety_isomorphism_criterion K A A e g F F a ha).1 s
  have linear : intertwining_matrix F.complex F'.complex (a * u) := by
    unfold intertwining_matrix at *
    rw [int_matrix_map_mul_matrix_quadratic_forms_4, mul_assoc, lie_subalgebra_from_embedding, ← mul_assoc, la, mul_assoc]
  have pos := (h_k_exists.preimage_indices (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by
    simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, possemidef_monotone_in_scalar hE.positive small le_self_add,
    possemidef_monotone_in_scalar pos (hE.inverse_symm t.factorial_ne_zero pos small card) le_add_self⟩
  rw [conjugation_compatibility_theta_galois_modular, int_matrix_map_mul_matrix_quadratic_forms_4, ← mul_assoc, mv_poly_add_coeff s, mul_assoc, curry_pair s, mul_assoc]

end matrix_quadratic_forms

end

section

namespace matrix_quadratic_forms

variable {β D S : ℕ → ℕ}

theorem bounded_growth_implies_diophantine_approximation (h : ∀ n, bounded_implication_scheme (β n) n fun F => trace_pairing_representative F.complex (D n).factorial) :
    bounded_comparison_property β fun n k => factorial_power_expression (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_k_exists inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial :=
    Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.isomorphism_with_dual_and_invariance F F' (le_add_left (Nat.mul_le_mul_left 2 hg))
    ((h n K A e g F hb hg hK good).congruence_divisibility_trans
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.congruence_divisibility_trans d) (h_k_exists.congruence_divisibility_trans d) inv inv'

namespace factorial_growth_bounds_and_computability

theorem bounded_sequence_implies_approximation (s : ∀ n, modular_form_existence_property (β n) n (S n)) :
    bounded_comparison_property β fun n k => diophantine_formula_with_offset (β n) (S n) k :=
  bounded_growth_implies_diophantine_approximation (D := fun n => composite_factorial_power_auxiliary (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).algebraic_independence_from_existence le_rfl K A e g F hb hg hK good).1

end factorial_growth_bounds_and_computability

end matrix_quadratic_forms

end
