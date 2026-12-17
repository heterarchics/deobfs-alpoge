import Proofs.transcendental_adjoin

section

noncomputable section

open valuation_derivation_degree.V IntermediateField Polynomial
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_root_multiplicity {Q : place_type_measure_minkowski_constructions k F} {y : F} {c : k}
    (hy : Q.1 (y - algebraMap k F c) = WithZero.exp (-1)) {p : k[X]} (hp : p ≠ 0) {e : ℕ}
    (he : Q.1 (aeval y p) ≤ WithZero.exp (-(e : ℤ))) : (X - C c) ^ e ∣ p := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  rw [← le_rootMultiplicity_iff hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hy1 : Q.1 y ≤ 1 := by
    rw [← sub_add_cancel y (algebraMap k F c)]
    exact Q.1.map_add_le (hy ▸ hlt.le) (valuation_unit_bound_valuation_derivation_degree Q c)
  have hqc : q.eval c ≠ 0 := fun h => hq (dvd_iff_isRoot.2 h)
  have integral_valued_implies_bounded_denominator : Q.1 (aeval y q) = 1 := by
    obtain ⟨r, hr⟩ : X - C c ∣ q - C (q.eval c) := dvd_iff_isRoot.2 (by simp)
    have e1 : aeval y q = algebraMap k F (q.eval c) + (y - algebraMap k F c) * aeval y r := by
      have := congrArg (aeval y) hr
      simp only [map_sub, map_mul, aeval_X, aeval_C] at this
      linear_combination this
    have hc1 : Q.1 (algebraMap k F (q.eval c)) = 1 := Q.2.2 _ hqc
    have hyr : Q.1 ((y - algebraMap k F c) * aeval y r) < 1 := by
      rw [map_mul, hy]
      exact mul_lt_one_of_lt_of_le hlt (valuation_polynomial_eval_bound_valuation_derivation_degree Q hy1 r)
    rw [e1, Q.1.map_add_eq_of_lt_left (hc1.symm ▸ hyr), hc1]
  have boolean_component_weight : Q.1 (aeval y p) = WithZero.exp (-(rootMultiplicity c p : ℤ)) := by
    conv_lhs => rw [hpq]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hy, integral_valued_implies_bounded_denominator, mul_one,
      ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [boolean_component_weight, WithZero.exp_le_exp] at he
  omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_sum_degree_bound_char_p_frobenius_coefficients (S : Finset (place_type_measure_minkowski_constructions k F)) {y : F} {c : place_type_measure_minkowski_constructions k F → k}
    (hc : Set.InjOn c S) (hy : ∀ Q ∈ S, Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
    (e : place_type_measure_minkowski_constructions k F → ℕ) {p : k[X]} (hp : p ≠ 0)
    (he : ∀ Q ∈ S, Q.1 (aeval y p) ≤ WithZero.exp (-(e Q : ℤ))) :
    ∑ Q ∈ S, e Q ≤ p.natDegree := by
  have hd : ∏ Q ∈ S, (X - C (c Q)) ^ e Q ∣ p :=
    Finset.prod_dvd_of_coprime (fun Q hQ Q' hQ' kernel_nonzero =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id
        fun h => kernel_nonzero (hc hQ hQ' h)).pow)
      fun Q hQ => valuation_root_multiplicity (hy Q hQ) hp (he Q hQ)
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _] at this
  simpa using this

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_lt_one_le_exp_neg_one_char_p_frobenius_coefficients (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : P.1 f < 1) :
    P.1 f ≤ WithZero.exp (-1) := by
  rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
  · simp
  have := (P.int_valuation_of_residue_char_positive pair_zero_eq_encode_decode_state).2 hf
  rw [P.v_as_polynomial_in_V pair_zero_eq_encode_decode_state, WithZero.exp_le_exp]
  omega

theorem valuation_polynomial_approximation (b : place_type_measure_minkowski_constructions k F) {w : F} (hw : b.to_fin_conversion w = 1) (N : ℕ) {a : F}
    (ha : b.1 a ≤ 1) : ∃ (p : k[X]) (a' : F), b.1 a' ≤ 1 ∧ a = aeval w p + w ^ N * a' := by
  induction N with
  | zero => exact ⟨0, a, ha, by simp⟩
  | succ N ih =>
    obtain ⟨p, a', ha', e⟩ := ih
    have kronecker_delta_index : w ≠ 0 := fun h => by simp [h, place_type_measure_minkowski_constructions.to_fin_conversion] at hw
    refine ⟨p + C (b.ev a') * X ^ N, (a' - algebraMap k F (b.ev a')) / w, ?_, ?_⟩
    · have h1 := valuation_lt_one_le_exp_neg_one_char_p_frobenius_coefficients b (b.valuation_sub_algebra_map_lt_one ha')
      rw [map_div₀, b.v_as_polynomial_in_V kronecker_delta_index, hw]
      exact div_le_one_of_le₀ h1 zero_le
    · rw [e, map_add, map_mul, aeval_C, map_pow, aeval_X, pow_succ]
      field_simp
      ring

def apply_valuation_to_poly_coeffs (b : place_type_measure_minkowski_constructions k F) (p : F[X]) : k[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (b.ev (p.coeff i)) * X ^ i

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem coeff_of_apply_valuation (b : place_type_measure_minkowski_constructions k F) (p : F[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (apply_valuation_to_poly_coeffs b p).coeff i = b.ev (p.coeff i) := by
  simp only [apply_valuation_to_poly_coeffs, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, show i < p.natDegree + 1 by omega, ite_true]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem natDegree_of_apply_valuation_le (b : place_type_measure_minkowski_constructions k F) (p : F[X]) :
    (apply_valuation_to_poly_coeffs b p).natDegree ≤ p.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)

section h_section_23

variable {x : F} [transcendental_extension_class_valuation_derivation_degree k k⟮x⟯]

theorem valuation_bound_exp_neg_val (Q : place_type_measure_minkowski_constructions k F) {a : k⟮x⟯}
    (ha : ((adjoin_simple_to_algebraic_closure x).project_x Q).1 a < 1) :
    Q.1 (a : F) ≤ WithZero.exp (-(adjoin_simple_to_algebraic_closure x).e Q) := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have h1 := (((adjoin_simple_to_algebraic_closure x).project_x Q).int_valuation_of_residue_char_positive a0).2 ha
  have h2 := (adjoin_simple_to_algebraic_closure x).valuation_of_map_formula Q a
  have he := (adjoin_simple_to_algebraic_closure x).e_positive Q
  have h_gamma_weighted : (adjoin_simple_to_algebraic_closure x).φ a ≠ 0 := (_root_.map_ne_zero _).2 a0
  change Q.1 ((adjoin_simple_to_algebraic_closure x).φ a) ≤ _
  rw [Q.v_as_polynomial_in_V h_gamma_weighted, WithZero.exp_le_exp, h2]
  nlinarith

theorem valuation_le_one_of_le_one (Q : place_type_measure_minkowski_constructions k F) {a : k⟮x⟯} (ha : ((adjoin_simple_to_algebraic_closure x).project_x Q).1 a ≤ 1) :
    Q.1 (a : F) ≤ 1 :=
  (((adjoin_simple_to_algebraic_closure x).over_iff_pullback_eq Q _).2 rfl a).2 ha

theorem aeval_approx_by_valuation_poly (Q : place_type_measure_minkowski_constructions k F) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((adjoin_simple_to_algebraic_closure x).project_x Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1) :
    Q.1 (aeval y p - aeval y (apply_valuation_to_poly_coeffs ((adjoin_simple_to_algebraic_closure x).project_x Q) p)) ≤
      WithZero.exp (-(adjoin_simple_to_algebraic_closure x).e Q) := by
  set b := (adjoin_simple_to_algebraic_closure x).project_x Q
  have e : aeval y p - aeval y (apply_valuation_to_poly_coeffs b p) = ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i - algebraMap k k⟮x⟯ (b.ev (p.coeff i)) : k⟮x⟯) : F) * y ^ i := by
    rw [aeval_eq_sum_range, apply_valuation_to_poly_coeffs, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, ← sub_mul, AddSubgroupClass.coe_sub]
    rfl
  rw [e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (valuation_bound_exp_neg_val Q (b.valuation_sub_algebra_map_lt_one (hp i))) (pow_le_one' hy _)).trans_eq
    (mul_one _)

variable (b : place_type_measure_minkowski_constructions k k⟮x⟯) {y : F} {c : place_type_measure_minkowski_constructions k F → k}
  (hc : Set.InjOn c ((adjoin_simple_to_algebraic_closure x).mmap_fiber_finite b).toFinset)
  (hy : ∀ Q, (adjoin_simple_to_algebraic_closure x).project_x Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

omit [transcendental_extension_class_valuation_derivation_degree k F] hc in
theorem valuation_le_one_from_eq (Q : place_type_measure_minkowski_constructions k F) (hQ : (adjoin_simple_to_algebraic_closure x).project_x Q = b) : Q.1 y ≤ 1 := by
  rw [← sub_add_cancel y (algebraMap k F (c Q))]
  refine Q.1.map_add_le ?_ (valuation_unit_bound_valuation_derivation_degree Q _)
  rw [hy Q hQ, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem minpoly_degree_lower_bound {p : k⟮x⟯[X]} (hp : ∀ i, b.1 (p.coeff i) ≤ 1)
    (hr : apply_valuation_to_poly_coeffs b p ≠ 0) (boolean_component_weight : ∀ Q, (adjoin_simple_to_algebraic_closure x).project_x Q = b →
      Q.1 (aeval y p) ≤ WithZero.exp (-(adjoin_simple_to_algebraic_closure x).e Q)) :
    ((adjoin_simple_to_algebraic_closure (k := k) x).field_extension_degree : ℤ) ≤ p.natDegree := by
  set m := adjoin_simple_to_algebraic_closure (k := k) x
  set S := (m.mmap_fiber_finite b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.project_x Q = b := (m.mmap_fiber_finite b).mem_toFinset
  have key := valuation_sum_degree_bound_char_p_frobenius_coefficients S hc (fun Q hQ => hy Q (hS.1 hQ))
    (fun Q => (m.e Q).toNat) hr fun Q hQ => by
      have h1 := boolean_component_weight Q (hS.1 hQ)
      have h2 := aeval_approx_by_valuation_poly Q (p := p) (by rw [hS.1 hQ]; exact hp)
        (valuation_le_one_from_eq b hy Q (hS.1 hQ))
      rw [hS.1 hQ] at h2
      rw [Int.toNat_of_nonneg (m.e_positive Q).le]
      have := Valuation.map_sub_le Q.1 h1 h2
      rwa [sub_sub_cancel] at this
  rw [← ramification_index_sum_valuation_derivation_degree m b]
  have h3 := natDegree_of_apply_valuation_le b p
  calc ∑ Q ∈ S, m.e Q = ((∑ Q ∈ S, (m.e Q).toNat : ℕ) : ℤ) := by
        push_cast
        exact Finset.sum_congr rfl fun Q _ => (Int.toNat_of_nonneg (m.e_positive Q).le).symm
    _ ≤ p.natDegree := by exact_mod_cast key.trans h3

theorem coeff_valuation_le_one_low_degree {p : k⟮x⟯[X]}
    (total_coeff_degree : (p.natDegree : ℤ) < (adjoin_simple_to_algebraic_closure (k := k) x).field_extension_degree)
    (boolean_component_weight : ∀ Q, (adjoin_simple_to_algebraic_closure x).project_x Q = b → Q.1 (aeval y p) ≤ 1) (i : ℕ) :
    b.1 (p.coeff i) ≤ 1 := by
  by_contra hi
  push Not at hi
  obtain ⟨j, iterated_ratio_eq_g, hj⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => b.1 (p.coeff i)) ⟨0, by simp⟩
  have hmax : ∀ i, b.1 (p.coeff i) ≤ b.1 (p.coeff j) := fun i => by
    by_cases h : i ≤ p.natDegree
    · exact hj i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_le
  set a := p.coeff j
  have imaginary_part_inequality : 1 < b.1 a := hi.trans_le (hmax i)
  have a0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at imaginary_part_inequality
    exact not_lt_of_ge zero_le imaginary_part_inequality
  set p' := C a⁻¹ * p
  have hp' : ∀ i, b.1 (p'.coeff i) ≤ 1 := fun i => by
    rw [coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax i) zero_le
  have h_deriv_degree_le : p'.natDegree = p.natDegree := natDegree_C_mul (inv_ne_zero a0)
  have hr : apply_valuation_to_poly_coeffs b p' ≠ 0 := by
    intro h
    have := coeff_of_apply_valuation b p' (i := j) (by rw [h_deriv_degree_le]; simp at iterated_ratio_eq_g; omega)
    rw [h, coeff_zero, coeff_C_mul, inv_mul_cancel₀ a0, b.valuation_residue_unique (a := 1) (by simp)] at this
    exact zero_ne_one this
  have hv' : ∀ Q, (adjoin_simple_to_algebraic_closure x).project_x Q = b →
      Q.1 (aeval y p') ≤ WithZero.exp (-(adjoin_simple_to_algebraic_closure x).e Q) := fun Q hQ => by
    have hlt : ((adjoin_simple_to_algebraic_closure x).project_x Q).1 a⁻¹ < 1 := by
      rw [hQ, map_inv₀]
      exact inv_lt_one_of_one_lt₀ imaginary_part_inequality
    rw [map_mul, aeval_C, map_mul]
    exact (mul_le_mul' (valuation_bound_exp_neg_val Q hlt) (boolean_component_weight Q hQ)).trans_eq (mul_one _)
  have := minpoly_degree_lower_bound b hc hy hp' hr hv'
  rw [h_deriv_degree_le] at this
  omega

end h_section_23

section Generator

variable {x : F} [transcendental_extension_class_valuation_derivation_degree k k⟮x⟯] (b : place_type_measure_minkowski_constructions k k⟮x⟯) {y : F} {c : place_type_measure_minkowski_constructions k F → k}
  (hc : Set.InjOn c ((adjoin_simple_to_algebraic_closure x).mmap_fiber_finite b).toFinset)
  (hy : ∀ Q, (adjoin_simple_to_algebraic_closure x).project_x Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

theorem minpoly_coefficients_and_degree :
    (∀ i, b.1 ((minpoly k⟮x⟯ y).coeff i) ≤ 1) ∧
      ((minpoly k⟮x⟯ y).natDegree : ℤ) = (adjoin_simple_to_algebraic_closure (k := k) x).field_extension_degree := by
  set m := adjoin_simple_to_algebraic_closure (k := k) x
  have : FiniteDimensional k⟮x⟯ F := instance_inference_lemma_2 m
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  have measurable_g : G.Monic := minpoly.monic hyi
  have moller_character_formula : 0 < G.natDegree := minpoly.natDegree_pos hyi
  have h_moller_cond : (G.natDegree : ℤ) ≤ m.field_extension_degree := by
    have h1 : G.natDegree ≤ Module.finrank k⟮x⟯ F := minpoly.natDegree_le y
    have h2 : Module.finrank k⟮x⟯ F = m.field_extension_degree := instance_inference_lemma_1 m
    omega
  have hp0 : (X ^ G.natDegree - G).natDegree < G.natDegree := by
    rcases eq_or_ne (X ^ G.natDegree - G) 0 with h | h
    · rw [h, natDegree_zero]
      exact moller_character_formula
    · rw [natDegree_lt_iff_degree_lt h]
      calc (X ^ G.natDegree - G).degree < (X ^ G.natDegree : k⟮x⟯[X]).degree :=
            degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree measurable_g.ne_zero])
              (pow_ne_zero _ X_ne_zero) (by rw [leadingCoeff_X_pow, measurable_g.leadingCoeff])
        _ = G.natDegree := degree_X_pow _
  have hc0 := coeff_valuation_le_one_low_degree b hc hy (p := X ^ G.natDegree - G)
    (lt_of_lt_of_le (by exact_mod_cast hp0) h_moller_cond)
    fun Q hQ => by
      rw [map_sub, minpoly.aeval, sub_zero, map_pow, aeval_X, map_pow]
      exact pow_le_one' (valuation_le_one_from_eq b hy Q hQ) _
  have hG : ∀ i, b.1 (G.coeff i) ≤ 1 := fun i => by
    have e : G.coeff i = (X ^ G.natDegree : k⟮x⟯[X]).coeff i - (X ^ G.natDegree - G).coeff i := by
      rw [coeff_sub]
      ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ (hc0 i)
    rw [coeff_X_pow]
    split_ifs <;> simp
  refine ⟨hG, le_antisymm h_moller_cond (minpoly_degree_lower_bound b hc hy hG ?_ fun Q _ => ?_)⟩
  · intro h
    have := coeff_of_apply_valuation b G (i := G.natDegree) le_rfl
    rw [h, coeff_zero, measurable_g.coeff_natDegree, b.valuation_residue_unique (a := 1) (by simp)] at this
    exact zero_ne_one this
  · rw [minpoly.aeval, map_zero]
    exact zero_le

theorem adjoin_singleton_is_top_char_p_frobenius_coefficients : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
  have : FiniteDimensional k⟮x⟯ F := instance_inference_lemma_2 (adjoin_simple_to_algebraic_closure (k := k) x)
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  have h1 : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank hyi, IntermediateField.finrank_top']
    have := (minpoly_coefficients_and_degree b hc hy).2
    have h2 : Module.finrank k⟮x⟯ F = (adjoin_simple_to_algebraic_closure (k := k) x).field_extension_degree :=
      instance_inference_lemma_1 (adjoin_simple_to_algebraic_closure (k := k) x)
    omega)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyi.isAlgebraic, h1]
  rfl

end Generator

section Derivative

variable {x : F} [transcendental_extension_class_valuation_derivation_degree k k⟮x⟯]

theorem valuation_ratio_bound_char_p_frobenius_coefficients {w : k⟮x⟯} (h_aeval_eq_map : transcendental_separable_char_p_frobenius_coefficients k (w : F)) (Q : place_type_measure_minkowski_constructions k F)
    (hb : ((adjoin_simple_to_algebraic_closure x).project_x Q).to_fin_conversion w = 1) {a : k⟮x⟯}
    (ha : ((adjoin_simple_to_algebraic_closure x).project_x Q).1 a ≤ 1) :
    Q.1 (dual_derivation k Q.u (a : F)) ≤ Q.1 (dual_derivation k Q.u (w : F)) := by
  set δ := dual_derivation k Q.u
  set b := (adjoin_simple_to_algebraic_closure x).project_x Q
  have pair_component : δ (w : F) ≠ 0 := (smooth_point_nonvanishing_derivatives (unit_of_regular_function_is_smooth Q)).1 h_aeval_eq_map
  obtain ⟨p, a', ha', e⟩ := valuation_polynomial_approximation b hb (Q.to_fin_conversion (δ (w : F))).toNat ha
  set N := (Q.to_fin_conversion (δ (w : F))).toNat
  have hcoe : (a : F) = aeval (w : F) p + (w : F) ^ N * (a' : F) := by
    have := congrArg (IntermediateField.val k⟮x⟯) e
    rwa [map_add, map_mul, map_pow, ← aeval_algHom_apply] at this
  have hreg : Q.1 (a' : F) ≤ 1 := valuation_le_one_of_le_one Q ha'
  have kronecker_delta_index : w ≠ 0 := fun h => by simp [h, place_type_measure_minkowski_constructions.to_fin_conversion] at hb
  have hw1 : Q.1 (w : F) ≤ WithZero.exp (-1) :=
    (valuation_bound_exp_neg_val Q ((b.int_valuation_of_residue_char_positive kronecker_delta_index).1 (by omega))).trans
      (WithZero.exp_le_exp.2 (by have := (adjoin_simple_to_algebraic_closure x).e_positive Q; omega))
  have w_j_eq_val : Q.1 (w : F) ≤ 1 :=
    hw1.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have h_eval_eq_one : Q.1 ((w : F) ^ N) ≤ Q.1 (δ (w : F)) := by
    rw [map_pow, Q.v_as_polynomial_in_V pair_component]
    calc Q.1 (w : F) ^ N ≤ WithZero.exp (-1) ^ N := pow_le_pow_left₀ zero_le hw1 N
      _ = WithZero.exp (-(N : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
      _ ≤ WithZero.exp (-Q.to_fin_conversion (δ (w : F))) :=
        WithZero.exp_le_exp.2 (by have := Int.self_le_toNat (Q.to_fin_conversion (δ (w : F))); omega)
  have hN : Q.1 (N : F) ≤ 1 := by
    rw [← map_natCast (algebraMap k F)]
    exact valuation_unit_bound_valuation_derivation_degree Q _
  rw [hcoe, map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine Q.1.map_add_le ?_ (Q.1.map_add_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_mul' (valuation_polynomial_eval_bound_valuation_derivation_degree Q w_j_eq_val _) le_rfl).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' h_eval_eq_one (residue_valuation_le_one Q hreg)).trans_eq (mul_one _)
  · rw [map_mul, map_mul, map_mul, map_pow]
    calc _ ≤ 1 * (1 * (1 * Q.1 (δ (w : F)))) :=
          mul_le_mul' hreg (mul_le_mul' hN (mul_le_mul' (pow_le_one' w_j_eq_val _) le_rfl))
      _ = _ := by simp

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [transcendental_extension_class_valuation_derivation_degree k k⟮x⟯] in
theorem derivation_aeval_identity (δ : Derivation k F F) (p : k⟮x⟯[X]) (y : F) :
    δ (aeval y p) - aeval y (derivative p) * δ y =
      ∑ i ∈ Finset.range (p.natDegree + 1), y ^ i * δ ((p.coeff i : k⟮x⟯) : F) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum, derivative_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, map_mul (aeval y), map_mul (aeval y), aeval_C, aeval_C,
    map_pow (aeval y), aeval_X, Derivation.leibniz,
    Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply,
    map_pow, aeval_X]
  ring

theorem derivation_valuation_bound_char_p_frobenius_coefficients {w : k⟮x⟯} (h_aeval_eq_map : transcendental_separable_char_p_frobenius_coefficients k (w : F)) (Q : place_type_measure_minkowski_constructions k F)
    (hb : ((adjoin_simple_to_algebraic_closure x).project_x Q).to_fin_conversion w = 1) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((adjoin_simple_to_algebraic_closure x).project_x Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1)
    (hpy : aeval y p = 0) :
    Q.1 (aeval y (derivative p) * dual_derivation k Q.u y) ≤ Q.1 (dual_derivation k Q.u (w : F)) := by
  have e := derivation_aeval_identity (dual_derivation k Q.u) p y
  rw [hpy, map_zero, zero_sub] at e
  rw [← Valuation.map_neg, e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (pow_le_one' hy _) (valuation_ratio_bound_char_p_frobenius_coefficients h_aeval_eq_map Q hb (hp i))).trans_eq
    (one_mul _)

end Derivative

end multivariate_polynomial_homogeneous.valuation_trace_derivations
