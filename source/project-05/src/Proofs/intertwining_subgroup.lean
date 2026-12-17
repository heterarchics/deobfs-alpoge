import Proofs.galois_field_discriminant
import Proofs.alternating_form_decomposition
import Proofs.symplectic_period_matrix
import Proofs.bounded_embedding_density
import Proofs.modular_polarization

namespace matrix_quadratic_forms

open Matrix lattice_embedding_norm_bounds Module RealInnerProductSpace MatrixOrder

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {a : Matrix κ' κ ℤ} {d k t : ℕ}

def int_matrix_intertwining_subgroup (j : Matrix κ κ ℝ) (j' : Matrix κ' κ' ℝ) : AddSubgroup (Matrix κ' κ ℤ) where
  carrier := {a | a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mul, Matrix.mul_neg, ha]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem intertwining_composition {type_var : Type} [Fintype type_var] {j'' : Matrix type_var type_var ℝ} {b : Matrix type_var κ' ℤ}
    (hb : b ∈ int_matrix_intertwining_subgroup j' j'') (ha : a ∈ int_matrix_intertwining_subgroup j j') : b * a ∈ int_matrix_intertwining_subgroup j j'' :=
  show Matrix.map _ _ * j = j'' * Matrix.map _ _ by
    rw [integer_matrix_map_commutes_with_mul, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

theorem intertwining_equiv_characterization {a : Matrix κ κ ℤ} : a ∈ int_matrix_intertwining_subgroup j j ↔ a ∈ integer_centralizer_subring j :=
  ⟨fun h _ e => e ▸ h.symm, fun h => (h j rfl).symm⟩

omit [DecidableEq κ'] in
theorem valid_polarization_structure.vmap_b_identity (h : valid_polarization_structure j E) (ha : a ∈ int_matrix_intertwining_subgroup j j')
    (E' : Matrix κ' κ' ℤ) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * (E⁻¹ * aᵀ * E').map ((↑) : ℤ → ℝ) =
      (a.map ((↑) : ℤ → ℝ))ᵀ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) := by
  rw [Matrix.mul_assoc, ← integer_matrix_map_commutes_with_mul, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h.det_is_unit,
    integer_matrix_map_commutes_with_mul, transpose_map, ← Matrix.mul_assoc, ← transpose_mul, ha, transpose_mul,
      Matrix.mul_assoc]

theorem valid_polarization_structure.j_times_E_map_j_eq_E_map (h : valid_polarization_structure j E) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * j = E.map (↑) := by
  rw [← h.positive.isHermitian.eq, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_transpose,
    ← transpose_map, h.alternating, Matrix.map_neg _ Int.cast_neg, mul_assoc, h.square, neg_mul_neg,
      mul_one]

theorem valid_polarization_structure.adjoint_membership_transfer (h : valid_polarization_structure j E) (h' : valid_polarization_structure j' E')
    (ha : a ∈ int_matrix_intertwining_subgroup j j') :
    E⁻¹ * aᵀ * E' ∈ int_matrix_intertwining_subgroup j' j := by
  have u := (isUnit_iff_isUnit_det _).1 h.positive.isUnit
  change Matrix.map _ _ * j' = j * Matrix.map _ _
  rw [← nonsing_inv_mul_cancel_left _ (_ * j') u, ← nonsing_inv_mul_cancel_left _ (j * _) u,
    ← Matrix.mul_assoc _ _ j',
    h.vmap_b_identity ha, ← Matrix.mul_assoc _ j, h.j_times_E_map_j_eq_E_map, Matrix.mul_assoc _ _ j',
      h'.j_times_E_map_j_eq_E_map,
    ← integer_matrix_map_commutes_with_mul, Matrix.mul_assoc E⁻¹, mul_nonsing_inv_cancel_left _ _ h.det_is_unit,
      integer_matrix_map_commutes_with_mul,
    transpose_map]

theorem valid_polarization_structure.double_transform_inverse (h : valid_polarization_structure j E) (h' : valid_polarization_structure j' E')
    (a : Matrix κ' κ ℤ) :
    E'⁻¹ * (E⁻¹ * aᵀ * E')ᵀ * E = a := by
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, h.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h.det_is_unit])
  rw [transpose_mul, transpose_mul, transpose_transpose, inv, h'.alternating, Matrix.mul_neg,
    Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, nonsing_inv_mul_cancel_left _ _ h'.det_is_unit,
    nonsing_inv_mul_cancel_right _ _ h.det_is_unit]

theorem valid_polarization_structure.fiber_card_injection_exists (h : valid_polarization_structure j E) (h' : valid_polarization_structure j' E') :
    ∃ ι : int_matrix_intertwining_subgroup j j' →+ EuclideanSpace ℝ (κ × κ'), Function.Injective ι ∧
      ∀ a b, ⟪ι a, ι b⟫ = (E⁻¹ * b.1ᵀ * E' * a.1).trace := by
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive
  obtain ⟨W, h_val_eq_one, hW⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h'.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU hW
  let f (a : int_matrix_intertwining_subgroup j j') := W * a.1.map ((↑) : ℤ → ℝ) * (U⁻¹).val
  refine ⟨.mk' (fun a => WithLp.toLp 2 fun x => f a x.2 x.1) fun a b => ?_, fun a b e => ?_,
    fun a b => ?_⟩
  · ext x
    simp [f, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add]
  · have e' : f a = f b := Matrix.ext fun x y => congrFun (congrArg WithLp.ofLp e) (y, x)
    have := congrArg (W⁻¹ * · * U.val) e'
    simp only [f, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 h_val_eq_one)] at this
    exact Subtype.ext (map_injective Int.cast_injective this)
  · have e := h.vmap_b_identity b.2 E'
    rw [hU, hW] at e
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ℝ) = (X.map (↑)).trace := by simp [trace]
    have : (f b)ᵀ * f a = U.val * (E⁻¹ * b.1ᵀ * E' * a.1).map ((↑) : ℤ → ℝ) * (U⁻¹).val := by
      rw [integer_matrix_map_commutes_with_mul, ← Matrix.one_mul U.val, ← transpose_one, ← U.mul_inv,
        transpose_mul U.val,
        mul_assoc _ _ U.val, Matrix.mul_assoc _ (_ * U.val), ← Matrix.mul_assoc (_ * U.val), e]
      simp only [f, transpose_mul, Matrix.mul_assoc]
    replace this := congrArg trace this
    rw [trace_mul_cycle U.val, Units.inv_mul, one_mul] at this
    rw [t, ← this]
    simp [PiLp.inner_apply, Fintype.sum_prod_type, trace, mul_apply]

theorem valid_polarization_structure.partial_encoding_roundtrip (h : valid_polarization_structure j E) (h' : valid_polarization_structure j' E')
    (dual : trace_pairing_representative j' d) (d₀ : d ≠ 0)
    (k₀ : k ≠ 0) (ht : Fintype.card κ * Fintype.card κ' ≤ t) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (hA : A ∈ int_matrix_intertwining_subgroup j' j) (hB : B ∈ int_matrix_intertwining_subgroup j j') (AB : A * B = k • 1) :
    ∃ r ≤ t, ∃ a : Fin r → Matrix κ' κ ℤ, (∀ i, a i ∈ int_matrix_intertwining_subgroup j j') ∧
      (∀ i, (E⁻¹ * (a i)ᵀ * E' * a i).trace ≤ (d * k * aux_total_bound_b t) ^ 2) ∧
        ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0 := by
  obtain ⟨ι, inj, inner⟩ := h.fiber_card_injection_exists h'
  obtain ⟨n, n₀, hn⟩ := torsion_via_dual_pairing (t := t) (ι := ι) (d := d * k) (by simpa using ht)
    (fun m m₀ => by
      have pos := real_inner_self_pos.2 ((map_ne_zero_iff ι inj).2 m₀)
      rw [← one_le_sq_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq]
      rw [inner] at pos ⊢
      exact_mod_cast pos) (mul_ne_zero d₀ k₀) (fun φ => by
      obtain ⟨b, hb⟩ :=
        dual (φ.comp (.mk' (fun x => ⟨_, intertwining_composition (intertwining_equiv_characterization.2 x.2) hB⟩) fun x y =>
        Subtype.ext (Matrix.add_mul ..)))
      refine ⟨⟨_, h'.adjoint_membership_transfer h (intertwining_composition hA (intertwining_equiv_characterization.2 b.2))⟩, fun m => ?_⟩
      have e := hb ⟨_, intertwining_equiv_characterization.1 (intertwining_composition m.2 hA)⟩
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
        show (⟨_, _⟩ : int_matrix_intertwining_subgroup j j') = k • m from Subtype.ext (by
        simp only [Matrix.mul_assoc, AB, Matrix.mul_smul, Matrix.mul_one,
          AddSubgroupClass.coe_nsmul]),
        map_nsmul, Matrix.mul_assoc, trace_mul_comm] at e
      rw [inner, h'.double_transform_inverse h, e]
      simp [mul_assoc]) ⟨B, hB⟩
  let c : int_matrix_intertwining_subgroup j j' →+ Matrix κ' κ ℝ :=
    (Int.castAddHom ℝ).mapMatrix.comp (int_matrix_intertwining_subgroup j j').subtype
  obtain ⟨f, mem, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (c '' {b | ‖ι b‖ ≤ (d * k * aux_total_bound_b t : ℕ)})
  choose a short ha using mem
  refine ⟨_, (Submodule.finrank_le _).trans (by simpa [finrank_matrix, mul_comm] using ht), fun i =>
    a i,
    fun i => (a i).2, fun i => ?_, fun x hx => ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (short i) 2
    rw [← real_inner_self_eq_norm_sq, inner] at this
    exact_mod_cast this
  · have all : ∀ X ∈ Submodule.span ℝ (Set.range f), X *ᵥ x = 0 := fun X hX =>
      (Submodule.span_le (p := LinearMap.ker ((mulVecBilin ℝ ℝ).flip x))).2
        (Set.range_subset_iff.2 fun i => ha i ▸ hx i) hX
    have zero := all (c (n • ⟨B, hB⟩))
      ((AddSubgroup.closure_le ((Submodule.span ℝ _).toAddSubgroup.comap c)).2
      (fun b hb => span.ge (Submodule.subset_span ⟨b, hb, rfl⟩)) hn)
    rw [map_nsmul, smul_mulVec, smul_eq_zero_iff_right n₀] at zero
    have e := congrArg (A.map ((↑) : ℤ → ℝ) *ᵥ ·) (show B.map ((↑) : ℤ → ℝ) *ᵥ x = 0 from zero)
    have one : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
      (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
    simpa only [mulVec_mulVec, ← integer_matrix_map_commutes_with_mul, AB, one, smul_mulVec, one_mulVec, mulVec_zero,
      smul_eq_zero_iff_right k₀] using e

end matrix_quadratic_forms

namespace matrix_quadratic_forms

open Matrix lattice_embedding_norm_bounds Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem complex_structure_property.exists_intertwining_matrix_matrix_quadratic_forms {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}
    (p : complex_structure_property P j)
    (p' : complex_structure_property P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ int_matrix_intertwining_subgroup j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun
      (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ →
    ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ →
        ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul,
      real_matrix_map_commutes_with_mul,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul,
        ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.relation_descend (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,
      Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← int_to_complex_map_composition, Matrix.mul_assoc, ← real_matrix_map_commutes_with_mul, ha, real_matrix_map_commutes_with_mul,
    ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem valid_polarization_structure.sum_is_posdef (hE : valid_polarization_structure j E) (h_k_exists : valid_polarization_structure j' E') {r : ℕ} {a : Fin r →
    Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ int_matrix_intertwining_subgroup j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.vmap_b_identity (ha i),
      Matrix.mul_assoc _ _ ((a i).map _),
      ← integer_matrix_map_commutes_with_mul]
    rfl
  rw [e]
  have aeval_intertwining (i) := h_k_exists.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ =>
    aeval_intertwining i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (aeval_intertwining i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec,
    vecMul_vecMul] using h_k_exists.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem valid_polarization_structure.polynomial_eval_quadratic_identity (hE : valid_polarization_structure j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r →
    Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hE.det_is_unit]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc,
        mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

theorem complexity_bound_computable_matrix_quadratic_forms : Computable aux_t_squared_expression := by
  have := computable_auxiliary_function
  have : Computable factorial_t_times_t2_pow_t := by
    unfold factorial_t_times_t2_pow_t
    fun_prop
  unfold aux_t_squared_expression
  fun_prop

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.algebraic_height_bounds_2 multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open NumberField Module Height
open scoped IntermediateField

variable {n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {G : Type} [Monoid G] [Fintype G]
    {ρ : intermediate_field_degree_as_set_function K →* G}

theorem exists_number_field_characterizing_rho (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset algebraic_closure_Q_galois_scheme_definitions, ∀ s : intermediate_field_degree_as_set_function K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L), finrank ℚ L ≤ double_factorial_times_n n ∧ ∀ s : intermediate_field_degree_as_set_function K,
      (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : intermediate_field_degree_as_set_function K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by
        simp [mul_assoc]) }
  have one (s : intermediate_field_degree_as_set_function K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, morphism_evaluation_at_points⟩ := h
  obtain ⟨L, _, -, d, k⟩ :=
    discriminant_bound_number_field.galois_fixed_field_existence_discriminant_bound_number_field (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (morphism_evaluation_at_points s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem exists_number_field_and_generator (hK : finrank ℚ K ≤ n ∧
    (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset algebraic_closure_Q_galois_scheme_definitions, ∀ s : intermediate_field_degree_as_set_function K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w) (s : intermediate_field_degree_as_set_function K), n < E.p →
      padic_power_compatibility E.e 1 s.1 → ρ s = 1) :
    ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L) (a : L), finrank ℚ L ≤ tower_height_bound_matrix_quadratic_forms n ∧
      mulHeight₁ a ≤ tower_height_bound_matrix_quadratic_forms n ∧
      ∀ s t : intermediate_field_degree_as_set_function K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := exists_number_field_characterizing_rho hK.1 hG h
  have D := discriminant_bound_number_field.discriminant_divisibility_bound d n.factorial_ne_zero fun p hp m =>
    hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine discriminant_coprime_extension (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ =>
      (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : algebraic_closure_Q_galois_scheme_definitions) = p by
        simp, map_natCast, padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := integral_generator_with_bounded_conjugates d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (algebraic_height_bounds_2.mulHeight_bound_by_embedding_norm i (by exact_mod_cast Nat.succ_pos _) c).trans ?_,
      fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L algebraic_closure_Q_galois_scheme_definitions)).toRatAlgHom =
    (algebraMap L algebraic_closure_Q_galois_scheme_definitions).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩,
    mul_one]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem pigeonhole_symmetric_relation {X T : Type} [Nonempty X] (S : Finset T) {R : X → X →
    Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x,
      hx⟩)⟩⟩

open Module Height in
theorem exists_finite_set_of_period_matrices (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (level : bounding_constant_definition g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ aux_ghm_exponent g M H ∧
      ∀ (L : Type) [Field L] [NumberField L]
      (z : height_data_structure_matrix_quadratic_forms g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * extend_matrix_with_unit_column z.Ω = extend_matrix_with_unit_column Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := finite_zero_set_of_polynomials (iterate_prefix_expansion ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ :=
    pigeonhole_symmetric_relation (Fintype.piFinset fun _ : pair_of_fin_functions (Fin g) M × pair_of_fin_functions (Fin g) M =>
    Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => valid_kahler_potential Ω' ∧ ∃ c : ℂ,
      eval_quadratic_form_on_lattice M Ω = c • eval_quadratic_form_on_lattice M Ω')
    (code := fun Ω t => valid_kahler_potential Ω ∧ t = fun b => eval_quadratic_form_on_lattice M Ω b.1 / eval_quadratic_form_on_lattice M Ω b.2) fun Ω Ω' t
      ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 s (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀ 0)
      replace hb : eval_quadratic_form_on_lattice M Ω b ≠ 0 := fun q => hb (by
        rw [equals_matrix_quadratic_forms s, gauss_kernel_twist, zero_add, show gauss_sum_shifted _ _ = 0 from q,
          mul_zero, Pi.zero_apply])
      refine ⟨s', eval_quadratic_form_on_lattice M Ω b / eval_quadratic_form_on_lattice M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm,
        show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [aux_ghm_exponent] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, infinite_place_coefficient_data, e⟩ := z.polarization_condition_dual_rational_subgroup
    obtain ⟨l, a, o, r⟩ := exists_integer_relation_bounded z.i hd ((ratio_mulHeight_bound z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_coefficient_data,
      Function.comp_apply] using r)
    ⟨z.symmetric_implies, rfl⟩
  exact ⟨Ω, mem, period_matrix_equivalence z M₀ level s q⟩

omit [DecidableEq κ] in
theorem complex_structure_property.intertwining_implies_relation {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : complex_structure_property P j)
    (h' : complex_structure_property P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) :
      intertwining_matrix j j' U := by
  have m (X Y : Matrix κ κ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i =>
    congrFun (congrFun e i) b)) a

theorem left_inverse_implies_right_inverse {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) :
    C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def column_span_mod_k (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) :=
  Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem equal_column_spans_implies_factorization {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : column_span_mod_k k C = column_span_mod_k k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def is_admissible_data_matrix_quadratic_forms (k : ℕ) (x : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ × Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (frobenius_energy_measure g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ), IsUnit N.det ∧
    complex_structure_property (N * (extend_matrix_with_unit_column t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧
      D * C = k • 1 ∧
      column_span_mod_k k C = t.2

theorem is_admissible_data_matrix_quadratic_forms.unique_2 (k₀ : k ≠ 0) {x y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ × Matrix (frobenius_energy_measure g)
    (frobenius_energy_measure g) ℤ} {t}
    (hx : is_admissible_data_matrix_quadratic_forms k x t) (hy : is_admissible_data_matrix_quadratic_forms k y t) :
      ∃ a, IsUnit a ∧ intertwining_matrix x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := equal_column_spans_implies_factorization (left_inverse_implies_right_inverse k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := equal_column_spans_implies_factorization (left_inverse_implies_right_inverse k₀ d) (r'.trans r.symm)
  have index_map_fin2_to_fin7 : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b index_map_fin2_to_fin7, p.intertwining_implies_relation p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc,
      Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem admissible_transform_matrix_quadratic_forms {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (frobenius_energy_measure g)
    (frobenius_energy_measure g) ℤ} {j}
    (d : N.det ≠ 0) (p : complex_structure_property (N * (extend_matrix_with_unit_column Ω * C.map ((↑) : ℤ → ℂ))) j)
      (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * extend_matrix_with_unit_column Ω = extend_matrix_with_unit_column Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) :
      is_admissible_data_matrix_quadratic_forms k (j, E) (Ω', column_span_mod_k k (U * C)) := by
  have m (X Y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := extend_matrix_with_unit_column Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (frobenius_energy_measure g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (extend_matrix_with_unit_column Ω'), ← m,
      mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module in
theorem lattice_omega_condition.exists_finite_dim_extension_for_matrix {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A : proper_integral_group_obj K}
    {σ : K →+* ℂ} {U}
    {t : Fin (topological_krull_dim A) → _} {u : _ →+ points_over_algebra A σ} {b n : ℕ} {Ω}
      (h : lattice_omega_condition u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : topological_krull_dim A ≤ b)
    (good : ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), n < E.p → torsion_fixed_by_automorphism A w)
    (x : coordinate_chart_differentiability_structure (U := U) t u) :
      ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ aux_n_double_function (b + M + k) := by
  obtain ⟨sym_implies, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := existence_bounded_place_set K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    hensel_lift_transcendence.existence_with_torsion_condition (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (g := topological_krull_dim A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    construct_number_field_with_discriminant_bound (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by
      omega) z_sub_x_ne_zero (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.trivial_lift_construction k₀ r)
    (by omega) k₀ le_add_self fun _ => B.trivial_lift_galois_compatibility k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem bounding_constant_computable : Computable bounding_constant_definition := by
  have h : Computable fun g => auxiliary_bound_g_N g 2 := auxiliary_bound_g_N_computable.comp .id (.const 2)
  unfold bounding_constant_definition
  exact computable_function_closure_alt.computable_mul_computable_function_closure_alt (.const 2) (computable_function_closure_alt.computable_factorial_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt (by fun_prop) h))

end matrix_quadratic_forms

end
