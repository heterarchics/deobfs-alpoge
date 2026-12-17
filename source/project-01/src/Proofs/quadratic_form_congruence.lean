import Proofs.torsion_compatibility_morphisms
import Proofs.fixed_subring_trace
import Proofs.matrix_possemidef_scaling
import Proofs.computable_ideal_isomorphism

namespace matrix_quadratic_forms_2

open Matrix galois_stabilizer_spec

section finite_generation_integral_matrices
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ} {k k' : ℕ}

omit [DecidableEq κ] in
private theorem int_matrix_map_mul_matrix_quadratic_forms_2 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem polarization_condition_matrix_quadratic_forms_2.comap_alg_hom (h : polarization_condition_matrix_quadratic_forms_2 j' E k) (unit : IsUnit a) (linear : intertwining_matrix j j' a) :
    polarization_condition_matrix_quadratic_forms_2 j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', h_k_exists_2⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← int_matrix_map_mul_matrix_quadratic_forms_2, ← int_matrix_map_mul_matrix_quadratic_forms_2] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, h_k_exists_2, mul_smul_comm, smul_mul_assoc, mul_one, left]

omit [DecidableEq κ] in
private theorem modular_polarization_relation.comap_alg_hom {r r' : Matrix κ κ modular_ring_type} {c : modular_ring_type} (h : modular_polarization_relation r' c E E)
    (ha : galois_theta_compatibility r r' a a) : modular_polarization_relation r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold modular_polarization_relation galois_theta_compatibility at *
  rw [int_matrix_map_mul_matrix_quadratic_forms_2, int_matrix_map_mul_matrix_quadratic_forms_2, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end finite_generation_integral_matrices

open CategoryTheory

private theorem additive_morphism_from_compatible_hom {K : field_structure_def} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} {f : A.X ⟶ B.X} {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B}
    (h : ∀ P, (φ P).hom = P.hom ≫ f) : is_isomorphism_of_additive_map φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem isomorphic_divisor_classes.exists_int_matrix_lift {K : field_structure_def} [NumberField K] {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} (h : isomorphic_divisor_classes A B) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g : ℕ}
    (F : abelian_variety_multiplicative_structure A e g) (F' : abelian_variety_multiplicative_structure B e g) : ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, IsUnit a ∧
      intertwining_matrix F.complex F'.complex a ∧ ∀ s, galois_theta_compatibility (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : main_structure_unitary_approximation_setup B => (Additive.ofMul (P.hom ≫ f.inv) : main_structure_unitary_approximation_setup A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : main_structure_unitary_approximation_setup B => (Additive.ofMul (P.hom ≫ f.inv) : main_structure_unitary_approximation_setup A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.hom ≫ f.inv) ≫ f.hom = P.hom
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.compatible_map_gives_torsion_relation F' (additive_morphism_from_compatible_hom hφ)
  obtain ⟨b, -, hb⟩ := F'.compatible_map_gives_torsion_relation F (additive_morphism_from_compatible_hom (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.torsion_compatibility F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [int_matrix_map_mul_matrix_quadratic_forms_2, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.torsion_compatibility F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (abelian_variety_multiplicative_structure.torsion_equiv_iff_torsion_agreement h₁ h₂ 1).2 fun _ _ => rfl
  rw [galois_theta_compatibility, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (modular_ring_type.phi_component_injective one), la, fun s =>
    (abelian_variety_multiplicative_structure.torsion_equiv_iff_torsion_agreement ha ha s).2 fun N m => Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change spec_over_morphism _ (galois_aut_compatible s) ≫ (φ _).hom = (spec_over_morphism _ (galois_aut_compatible s) ≫ valuation_ring_structure.hom _) ≫ f.hom
  rw [hφ, Category.assoc]

def bounding_function_t_matrix_quadratic_forms_3 (t : ℕ) : ℕ := bounding_function_t_matrix_quadratic_forms_2 t + t.factorial * (t.factorial * bounding_function_t_matrix_quadratic_forms_2 t + 1) ^ t

theorem bounding_function_computable_matrix_quadratic_forms_3 : Computable bounding_function_t_matrix_quadratic_forms_3 := by
  have h := bounding_function_computable_matrix_quadratic_forms_2
  have f : Computable fun t : ℕ => t.factorial := number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 .id
  exact number_field_discriminant_height_bounds.prime_ideal_containment_set.add h (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul f (number_field_discriminant_height_bounds.prime_ideal_containment_set.pow (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul f h) (.const 1)) .id))

private theorem pos_semidef_scaling_monotone {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef) (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem isomorphic_divisor_classes.isomorphic_forms_with_pos_semidef_bound {K : field_structure_def} [NumberField K] {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} (iso : isomorphic_divisor_classes A B) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
    {g t : ℕ} (F : abelian_variety_multiplicative_structure A e g) (F' : abelian_variety_multiplicative_structure B e g) {χ : stabilizer_of_intermediate_field K →* modular_ring_type}
    {E E' : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} (ht : 2 * g ≤ t) (dual : trace_pairing_representative F.complex t.factorial)
    (hE : polarization_condition_matrix_quadratic_forms_2 F.complex E t.factorial) (h_k_exists_2 : polarization_condition_matrix_quadratic_forms_2 F'.complex E' t.factorial)
    (inv : ∀ s, modular_polarization_relation (F.law s) (χ s) E E) (inv' : ∀ s, modular_polarization_relation (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, IsUnit a ∧ intertwining_matrix F.complex F'.complex a ∧
      (∀ s, galois_theta_compatibility (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (bounding_function_t_matrix_quadratic_forms_3 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (bounding_function_t_matrix_quadratic_forms_3 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, mv_poly_add_coeff⟩ := iso.exists_int_matrix_lift F F'
  have card : Fintype.card (frobenius_energy_measure g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', lie_subalgebra_from_embedding, curry_pair, small⟩ := main_pos_semidef_result _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (h_k_exists_2.comap_alg_hom unit la) inv (fun s => (inv' s).comap_alg_hom (mv_poly_add_coeff s)) fun s a ha => (motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 K A A e g F F a ha).1 s
  have linear : intertwining_matrix F.complex F'.complex (a * u) := by
    unfold intertwining_matrix at *
    rw [int_matrix_map_mul_matrix_quadratic_forms_2, mul_assoc, lie_subalgebra_from_embedding, ← mul_assoc, la, mul_assoc]
  have pos := (h_k_exists_2.comap_alg_hom (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, pos_semidef_scaling_monotone hE.positive small le_self_add,
    pos_semidef_scaling_monotone pos (hE.inverse_symm t.factorial_ne_zero pos small card) le_add_self⟩
  rw [galois_theta_compatibility, int_matrix_map_mul_matrix_quadratic_forms_2, ← mul_assoc, mv_poly_add_coeff s, mul_assoc, curry_pair s, mul_assoc]

theorem computable_beta_implies_matrix_quadratic_forms {β : ℕ → ℕ} (hβ : Computable β) (b : computable_complex_factorial_bound β) : computable_isomorphism_witness β := by
  obtain ⟨H, hH, b⟩ := b
  refine ⟨fun n k => bounding_function_t_matrix_quadratic_forms_3 (H n + k + 2 * β n), bounding_function_computable_matrix_quadratic_forms_3.comp (by fun_prop),
    fun n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_k_exists_2 inv inv' iso => ?_⟩
  have d : k.factorial ∣ (H n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (iso.isomorphic_forms_with_pos_semidef_bound F F' (by omega) ((b n K A e g F hb hg hK good).1.val_aeval_dvd
    (Nat.factorial_dvd_factorial (by omega))) (hE.val_aeval_dvd d) (h_k_exists_2.val_aeval_dvd d) inv inv').imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end matrix_quadratic_forms_2
