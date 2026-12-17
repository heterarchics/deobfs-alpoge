module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace valuation_ring_and_hensel

section section_ctx_3
variable {K L : Type} [Field K] [Field L]

theorem compatible_val_lt_one_iff (O : ValuationSubring K) (z : K) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [← ValuationSubring.valuation_le_one_iff, not_le,
      Valuation.one_lt_val_iff _ (inv_ne_zero hz),
      inv_inv]
    simp [hz]

theorem compatible_val_eq_one_iff (O : ValuationSubring K) (z : K) :
    O.valuation z = 1 ↔ z ∈ O ∧ ¬ O.valuation z < 1 := by
  rw [← ValuationSubring.valuation_le_one_iff, not_lt, le_antisymm_iff]

variable {O : ValuationSubring K} {O' : ValuationSubring L} {g : K →+* L}

theorem valuation_lt_one_comap (h : O'.comap g = O) (z : K) : O'.valuation (g z) < 1 ↔ O.valuation z < 1 := by
  rw [compatible_val_lt_one_iff, compatible_val_lt_one_iff, ← h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuation_eq_one_comap (h : O'.comap g = O) (z : K) : O'.valuation (g z) = 1 ↔ O.valuation z = 1 := by
  rw [compatible_val_eq_one_iff, compatible_val_eq_one_iff, valuation_lt_one_comap h, ← h, ValuationSubring.mem_comap]

theorem comap_nontrivial (h : O'.comap g = O) (hO : O ≠ ⊤) : O' ≠ ⊤ := by
  rintro rfl
  apply hO
  rw [← h]
  ext z
  simp

theorem valuation_lt_one_sub {x y : K} (hx : O.valuation x < 1) (hy : O.valuation y < 1) :
    O.valuation (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem valuation_lt_one_mul_ring_elem {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).mpr hx)) hy

theorem integral_root_in_valuation_ring (p : K[X]) (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ O) {z : K}
    (hz : p.eval z = 0) :
    z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have hi : IsIntegral O z := ⟨q, hm, by rw [← eval_map, hq, hz]⟩
  obtain ⟨r, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).mp hi
  exact r.2

end section_ctx_3

section derivation_extension_lattice_reduction
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {O : ValuationSubring K}

theorem valuation_ring_contains_b {z : K} (hz : independent_pair_structure O z) : z ∈ O := by
  have := hz X X_ne_zero
  rw [aeval_X] at this
  rw [← ValuationSubring.valuation_le_one_iff]
  exact this.le

theorem rationals_in_valuation_ring {z : K} (hz : independent_pair_structure O z) (q : ℚ) : (q : K) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have := hz (C q) (C_ne_zero.mpr hq)
    rw [aeval_C, eq_ratCast] at this
    rw [← ValuationSubring.valuation_le_one_iff]
    exact this.le

theorem integral_element_comap {O' : ValuationSubring L} {g : K →+* L} (h : O'.comap g = O) {x : K}
    (hx : independent_pair_structure O' (g x)) : independent_pair_structure O x := fun p hp => by
  have := hx p hp
  rwa [show aeval (g x) p = g (aeval x p) from aeval_algHom_apply g.toRatAlgHom x p,
    valuation_eq_one_comap h] at this

def valuation_subring_to_subalgebra_valuation_ring_and_hensel (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => (eq_ratCast (algebraMap ℚ K) q).symm ▸ hq q }

theorem aeval_commutes_with_alg_hom_valuation_ring_and_hensel {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (G : lie_adjoint_and_bilinear_forms) : aevalAeval (φ x) (φ y) G = φ (aevalAeval x y G) := by
  have : (aevalAeval (φ x) (φ y) : lie_adjoint_and_bilinear_forms →ₐ[ℚ] B) = φ.comp (aevalAeval x y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this G)

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds (hq : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : x ∈ O) (p : ℚ[X]) : aeval x p ∈ O := by
  have h : aeval x p = (valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq).val (aeval (⟨x, hx⟩ : valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq) p) :=
    aeval_algHom_apply (valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq).val (⟨x, hx⟩ : valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq) p
  rw [h]
  exact (aeval (⟨x, hx⟩ : valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq) p).2

theorem eval_mem_valuation_subring (P : integral_data K) (hq : ∀ q : ℚ, (q : K) ∈ O) (hx : P.x ∈ O) (hy : P.y ∈ O) (G : lie_adjoint_and_bilinear_forms) :
    P.over_of_apply G ∈ O := by
  have h : P.over_of_apply G =
      (valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq).val (aevalAeval (⟨P.x, hx⟩ : valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq) ⟨P.y, hy⟩ G) :=
    aeval_commutes_with_alg_hom_valuation_ring_and_hensel (valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq).val ⟨P.x, hx⟩ ⟨P.y, hy⟩ G
  rw [h]
  exact (aevalAeval (⟨P.x, hx⟩ : valuation_subring_to_subalgebra_valuation_ring_and_hensel O hq) ⟨P.y, hy⟩ G).2

theorem eval_commutes_with_ring_hom_valuation_ring_and_hensel {P : integral_data K} {P' : integral_data L} (g : K →+* L) (hx : P'.x = g P.x) (hy : P'.y = g P.y)
    (G : lie_adjoint_and_bilinear_forms) : P'.over_of_apply G = g (P.over_of_apply G) := by
  rw [integral_data.over_of_apply, integral_data.over_of_apply, hx, hy]
  exact aeval_commutes_with_alg_hom_valuation_ring_and_hensel g.toRatAlgHom P.x P.y G

theorem aeval_monomial_eq_mul_pow (x y : K) (n : ℕ) (p : ℚ[X]) :
    aevalAeval x y (monomial n p : lie_adjoint_and_bilinear_forms) = aeval x p * y ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

theorem eval_sub_constant (P : integral_data K) (f : lie_adjoint_and_bilinear_forms) (q : ℚ) : P.over_of_apply (f - C (C q)) = P.over_of_apply f - q := by
  rw [integral_data.over_of_apply, integral_data.over_of_apply, map_sub, aevalAeval_C, aeval_C, eq_ratCast]

theorem eval_eq_map_eval_valuation_ring_and_hensel (P : integral_data K) (f : lie_adjoint_and_bilinear_forms) : P.over_of_apply f = (f.map (aeval P.x).toRingHom).eval P.y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [integral_data.over_of_apply] at *; rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n p =>
    rw [integral_data.over_of_apply, aeval_monomial_eq_mul_pow, Polynomial.map_monomial, eval_monomial]
    rfl

theorem derivation_rational_zero (D : Derivation ℚ K K) (q : ℚ) : D (q : K) = 0 := by
  rw [← eq_ratCast (algebraMap ℚ K) q]
  exact D.map_algebraMap q

theorem D2_eval_eq_eval_derivative (P : integral_data K) (G : lie_adjoint_and_bilinear_forms) : P.D₂ (P.over_of_apply G) = P.over_of_apply (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [integral_data.over_of_apply] at *
    rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n p =>
    rw [integral_data.over_of_apply, integral_data.over_of_apply, derivative_monomial, aeval_monomial_eq_mul_pow, aeval_monomial_eq_mul_pow,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, P.dual.2.2.1, P.dual.2.2.2]
    simp only [map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, mul_one]
    ring

theorem monic_sub_constant_monic {f : lie_adjoint_and_bilinear_forms} (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℚ) : (f - C (C c)).Monic :=
  hf.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))

end derivation_extension_lattice_reduction

section step_function_structure_matrix_step_filtration_foundations
variable {K : Type} [Field K] [CharZero K]

theorem to_multilinear_map (hS : finite_dg_structure) (P : integral_data K) (O : ValuationSubring K) (f : lie_adjoint_and_bilinear_forms) (a b : ℚ) (s : K)
    (hf : f.Monic) (hd : 0 < f.natDegree) (hab : a ≠ b) (aeval_homogeneous_scaling_span_integrality_transcendence : bezout_condition (f - C (C a)))
    (hx : independent_pair_structure O P.x) (hG : O.valuation (P.over_of_apply f - a) < 1) (h0 : P.over_of_apply f - a ≠ 0)
    (hs : s ^ 3 * (P.over_of_apply f - b) = P.over_of_apply f - a) :
    P.y ∈ O ∧ s ∈ O ∧ P.over_of_apply (derivative f) ≠ 0 ∧ (P.over_of_apply (derivative f))⁻¹ ∈ O ∧ s ≠ 0 ∧
      P.wronskian_bracket P.x s = P.over_of_apply (derivative f) * (a - b) / (3 * s ^ 2 * (P.over_of_apply f - b) ^ 2) := by
  have hq := rationals_in_valuation_ring hx
  have h_x_ne_zero := valuation_ring_contains_b hx
  have obtain_witness_3 : P.over_of_apply f - a ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff]
    exact hG.le
  have valuation_lt_one_2 : P.over_of_apply f ∈ O := by simpa using add_mem obtain_witness_3 (hq a)
  have h_key_input : P.y ∈ O := by
    refine integral_root_in_valuation_ring (f.map (aeval P.x).toRingHom - C (P.over_of_apply f)) ?_ (fun n => ?_) ?_
    · exact (hf.map _).sub_of_left (degree_C_le.trans_lt
        (by rw [hf.degree_map]; exact natDegree_pos_iff_degree_pos.mp hd))
    · rw [coeff_sub, coeff_map, coeff_C]
      split_ifs
      · exact sub_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds hq h_x_ne_zero _) valuation_lt_one_2
      · rw [sub_zero]
        exact aeval_in_valuation_subring_mv_poly_coefficient_bounds hq h_x_ne_zero _
    · rw [eval_sub, eval_C, ← eval_eq_map_eval_valuation_ring_and_hensel, sub_self]
  have h_valuation_iff : O.valuation ((a : K) - b) = 1 := by
    have := hx (C (a - b)) (C_ne_zero.mpr (sub_ne_zero.mpr hab))
    rwa [aeval_C, eq_ratCast, Rat.cast_sub] at this
  have approx_comap_prop : P.over_of_apply f - b ≠ 0 ∧ (P.over_of_apply f - b)⁻¹ ∈ O := by
    have : ¬ O.valuation (P.over_of_apply f - b) < 1 := fun h => by
      have h2 := valuation_lt_one_sub h hG
      rw [show P.over_of_apply f - b - (P.over_of_apply f - a) = (a : K) - b by ring, h_valuation_iff] at h2
      exact lt_irrefl _ h2
    rw [compatible_val_lt_one_iff, not_or, not_not] at this
    exact this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hs]
    ring
  have h_remainder_6 : s ∈ O := by
    refine integral_root_in_valuation_ring (X ^ 3 - C (s ^ 3)) (monic_X_pow_sub_C _ (by norm_num)) (fun n => ?_) ?_
    · have h3 : s ^ 3 ∈ O := by
        rw [show s ^ 3 = (P.over_of_apply f - a) * (P.over_of_apply f - b)⁻¹ by rw [← hs]; field_simp [approx_comap_prop.1]]
        exact mul_mem obtain_witness_3 approx_comap_prop.2
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp [h3, O.one_mem]
    · rw [eval_sub, eval_pow, eval_X, eval_C, sub_self]
  obtain ⟨w, p, q, hw, hpq⟩ := hS _ (monic_sub_constant_monic hf hd a) aeval_homogeneous_scaling_span_integrality_transcendence
  rw [derivative_sub, derivative_C, sub_zero] at hpq
  have e := congrArg P.over_of_apply hpq
  rw [show P.over_of_apply (p * (f - C (C a)) + q * derivative f) =
      P.over_of_apply p * P.over_of_apply (f - C (C a)) + P.over_of_apply q * P.over_of_apply (derivative f) by
        simp only [integral_data.over_of_apply, map_add, map_mul],
    eval_sub_constant, show P.over_of_apply (C w) = aeval P.x w from aevalAeval_C _ _ _] at e
  have hfy : P.over_of_apply (derivative f) ≠ 0 ∧ (P.over_of_apply (derivative f))⁻¹ ∈ O := by
    have : ¬ O.valuation (P.over_of_apply (derivative f)) < 1 := fun h => by
      have h2 := Valuation.map_add_lt _ (valuation_lt_one_mul_ring_elem (eval_mem_valuation_subring P hq h_x_ne_zero h_key_input p) hG)
        (valuation_lt_one_mul_ring_elem (eval_mem_valuation_subring P hq h_x_ne_zero h_key_input q) h)
      rw [e, hx w hw] at h2
      exact lt_irrefl _ h2
    rw [compatible_val_lt_one_iff, not_or, not_not] at this
    exact this
  refine ⟨h_key_input, h_remainder_6, hfy.1, hfy.2, hs0, ?_⟩
  have hD := congrArg P.D₂ hs
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, D2_eval_eq_eval_derivative, derivation_rational_zero, sub_zero,
    smul_eq_mul, nsmul_eq_mul] at hD
  rw [integral_data.wronskian_bracket, P.dual.1, P.dual.2.2.1, one_mul, zero_mul, sub_zero,
    eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ hs0)) (pow_ne_zero _ approx_comap_prop.1))]
  norm_num at hD
  linear_combination (P.over_of_apply f - b) * hD - P.over_of_apply (derivative f) * hs

end step_function_structure_matrix_step_filtration_foundations

theorem main_result_assembly_valuation_ring_and_hensel (hS : finite_dg_structure) (hF : Frame) (hV : pair_relation_alg_closed) (hH : pair_relation_nontrivial_valuation) : valuation_divisibility_cubic := by
  intro K _ _ P s f A₁ A₂ B a b hK hf hab hs hsa quadratic_form_bound_by_rank h₁ h₂ hB O hO
  have hd : 0 < f.natDegree := by
    have := h₁.1
    rw [natDegree_sub_C] at this
    omega
  by_cases h0 : P.over_of_apply f - a = 0 ∨ P.over_of_apply f - b = 0
  · refine ⟨0, O.zero_mem, 0, O.zero_mem, 0, O.zero_mem, ?_⟩
    rcases h0 with h0 | h0 <;> simp [h0]
  rw [not_or] at h0
  obtain ⟨ha0, corollary_Q⟩ := h0
  have hq : ∀ q : ℚ, (q : K) ∈ O := rationals_in_valuation_ring hO.2.choose_spec
  have hA : P.over_of_apply (A₁ * A₂ * B) = P.over_of_apply A₁ * P.over_of_apply A₂ * P.over_of_apply B := by simp only [integral_data.over_of_apply, map_mul]
  have hab' : (a : K) - b ≠ 0 := by rwa [sub_ne_zero, Ne, Rat.cast_inj]
  by_cases c1 : independent_pair_structure O P.x ∧ O.valuation (P.over_of_apply f - a) < 1
  · obtain ⟨hy, h_remainder_6, hfy, multilinear_bound, hs0, hj⟩ := to_multilinear_map hS P O f a b s hf hd hab hsa c1.1 c1.2 ha0 hs
    have h_x_ne_zero := valuation_ring_contains_b c1.1
    refine ⟨P.x, h_x_ne_zero, s, h_remainder_6, 27 * P.over_of_apply (A₁ * A₂ * B) * (P.over_of_apply f - b) ^ 3 *
      (P.over_of_apply (derivative f))⁻¹ ^ 3 * (((a - b)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · refine mul_mem (mul_mem (mul_mem (mul_mem (by simp) (eval_mem_valuation_subring P hq h_x_ne_zero hy _))
        (pow_mem (sub_mem (eval_mem_valuation_subring P hq h_x_ne_zero hy _) (hq b)) _)) (pow_mem multilinear_bound _)) (pow_mem (hq _) _)
    · rw [hj, ← hs]
      push_cast
      field_simp
      ring
  by_cases c2 : independent_pair_structure O P.x ∧ O.valuation (P.over_of_apply f - b) < 1
  · have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      rw [← hs]
      ring
    have hs' : s⁻¹ ^ 3 * (P.over_of_apply f - a) = P.over_of_apply f - b := by
      rw [← hs]
      field_simp
    obtain ⟨hy, t_in_o, hfy, multilinear_bound, height_of_finite_family_nonneg, hj⟩ :=
      to_multilinear_map hS P O f b a s⁻¹ hf hd hab.symm quadratic_form_bound_by_rank c2.1 c2.2 corollary_Q hs'
    have h_x_ne_zero := valuation_ring_contains_b c2.1
    refine ⟨P.x, h_x_ne_zero, s⁻¹, t_in_o, 27 * P.over_of_apply (A₁ * A₂ * B) * (P.over_of_apply f - a) ^ 2 * (P.over_of_apply f - b) *
      (P.over_of_apply (derivative f))⁻¹ ^ 3 * (((b - a)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · have bilinear_form_add_left_pointwise_product_bilinear_shift := sub_mem (eval_mem_valuation_subring P hq h_x_ne_zero hy f) (hq a)
      have hfb := sub_mem (eval_mem_valuation_subring P hq h_x_ne_zero hy f) (hq b)
      refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (by simp) (eval_mem_valuation_subring P hq h_x_ne_zero hy _))
        (pow_mem bilinear_form_add_left_pointwise_product_bilinear_shift _)) hfb) (pow_mem multilinear_bound _)) (pow_mem (hq _) _)
    · have hba : (b : K) - a ≠ 0 := fun h => hab' (by linear_combination -h)
      rw [hj, ← hs']
      push_cast
      field_simp
      ring
  obtain ⟨u, hu, v, boolean_component_weight, P', O', hx', hy', hc, h_extra_hypothesis_4⟩ := hF K P O hK hO
  have bilinear_form_neg_left : ∀ g, P'.over_of_apply g = algebraMap K _ (P.over_of_apply g) := eval_commutes_with_ring_hom_valuation_ring_and_hensel (algebraMap K _) hx' hy'
  have hq' : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, ← ValuationSubring.mem_comap, hc]
    exact hq q
  have hpos : ∀ (c : ℚ) (A : lie_adjoint_and_bilinear_forms), bezout_condition (f - C (C c)) → valuation_ratio_condition_bivariate_transcendence_valuation (f - C (C c)) A →
      (independent_pair_structure O P.x → ¬ O.valuation (P.over_of_apply f - c) < 1) →
        ∃ e ∈ O, P.over_of_apply A / (P.over_of_apply f - c) = e * P.wronskian_bracket u v := by
    intro c A aeval_homogeneous_scaling_span_integrality_transcendence normalized_cross_term hnot
    apply h_extra_hypothesis_4
    rw [← eval_sub_constant P f c, map_div₀, ← bilinear_form_neg_left, ← bilinear_form_neg_left]
    by_cases hxF : independent_pair_structure O' P'.x
    · refine hH _ P' O' _ A (monic_sub_constant_monic hf hd c) aeval_homogeneous_scaling_span_integrality_transcendence normalized_cross_term (comap_nontrivial hc hO.1) hxF ?_
      rw [bilinear_form_neg_left, eval_sub_constant, ← not_lt, valuation_lt_one_comap hc]
      rw [hx'] at hxF
      exact hnot (integral_element_comap hc hxF)
    · exact hV _ P' O' _ A (monic_sub_constant_monic hf hd c) aeval_homogeneous_scaling_span_integrality_transcendence normalized_cross_term hq' hxF
  have n1 : independent_pair_structure O P.x → ¬ O.valuation (P.over_of_apply f - a) < 1 := fun hx h => c1 ⟨hx, h⟩
  obtain ⟨e₁, he₁, E₁⟩ := hpos a A₁ hsa h₁ n1
  obtain ⟨e₂, he₂, E₂⟩ := hpos a A₂ hsa h₂ n1
  obtain ⟨e₃, h_e_def, E₃⟩ := hpos b B quadratic_form_bound_by_rank hB fun hx h => c2 ⟨hx, h⟩
  refine ⟨u, hu, v, boolean_component_weight, e₁ * e₂ * e₃, mul_mem (mul_mem he₁ he₂) h_e_def, ?_⟩
  rw [hA, show P.over_of_apply A₁ * P.over_of_apply A₂ * P.over_of_apply B / ((P.over_of_apply f - a) ^ 2 * (P.over_of_apply f - b)) =
    P.over_of_apply A₁ / (P.over_of_apply f - a) * (P.over_of_apply A₂ / (P.over_of_apply f - a)) * (P.over_of_apply B / (P.over_of_apply f - b)) by
      rw [div_mul_div_comm, div_mul_div_comm, sq], E₁, E₂, E₃]
  ring

end valuation_ring_and_hensel

theorem namespace_instance_bivariate_transcendence_valuation : valuation_ring_and_hensel := valuation_ring_and_hensel.main_result_assembly_valuation_ring_and_hensel
end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
