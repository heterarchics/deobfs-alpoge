import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace frame_K_pole_order_evaluation

variable {k : Type} [Field k] [alg_closed_char_zero_with_transcendental_ext k (RatFunc k)]

private theorem ratfunc_X_not_constant (hC : valuation_trivial_on_base_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)}
    (hP : P.to_fin_conversion RatFunc.X = -1) (c : k) : (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
  intro h
  rw [h] at hP
  by_cases hc : c = 0
  · rw [hc, map_zero, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at hP
    exact absurd hP (by norm_num)
  · rw [hC k (RatFunc k) P c hc] at hP
    exact absurd hP (by norm_num)

private theorem frame_K_P_equals_minus_two (hK : frame_K_formula) (hM : valuation_multiplicative_reduced_basis_valuation) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)} (hP : P.to_fin_conversion RatFunc.X = -1) :
    Φ.K P = -2 := by
  have h_log_height_nonneg_4 : (RatFunc.X : RatFunc k) ≠ 0 := by
    intro h
    rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at hP
    exact absurd hP (by norm_num)
  have hz : P.to_fin_conversion (RatFunc.X : RatFunc k)⁻¹ = 1 := by
    rw [P.valuation_inv_negates hM h_log_height_nonneg_4, hP]; rfl
  rw [hK k (RatFunc k) Φ P _ hz, Derivation.leibniz_inv, ← hx, Φ.hD, smul_eq_mul, mul_one, hx,
    P.valuation_neg_symmetry hM, P.valuation_nat_pow_scales hM (inv_ne_zero h_log_height_nonneg_4), hz]
  norm_num

private theorem frame_K_P_equals_zero (hK : frame_K_formula) (hM : valuation_multiplicative_reduced_basis_valuation) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)} {a : k}
    (hP : P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) = 1) : Φ.K P = 0 := by
  rw [hK k (RatFunc k) Φ P _ hP, map_sub, Derivation.map_algebraMap, sub_zero, ← hx, Φ.hD,
    P.height_one_valuation_one hM]
  rfl

end frame_K_pole_order_evaluation

theorem prop_d_reduced_basis_valuation_3 : prop_m_main_implication_chain := by
  intro intro_5 hPl algebraic_input hK hM _hA hC hypothesis_h h_extra_54 h_extra_hypothesis_7 k _ _ _
  have : alg_closed_char_zero_with_transcendental_ext k (RatFunc k) := intro_5 k
  refine ⟨this, ?_⟩
  obtain ⟨cubic_diophantine_bound_for_helper_fn, -, ⟨Pinf, p_inf_exists, huniq⟩⟩ := hPl k
  obtain ⟨D, hD⟩ := h_extra_hypothesis_7 k (RatFunc k) RatFunc.X (frame_K_pole_order_evaluation.ratfunc_X_not_constant hC p_inf_exists)
  let Φ : Frame k (RatFunc k) := ⟨RatFunc.X, D, hD⟩
  have h_intersection_eq : Φ.K = Finsupp.single Pinf (-2) := by
    ext P
    by_cases hP : P = Pinf
    · subst hP
      rw [Finsupp.single_eq_same]
      exact frame_K_pole_order_evaluation.frame_K_P_equals_minus_two hK hM Φ rfl p_inf_exists
    · rw [Finsupp.single_eq_of_ne hP]
      rcases cubic_diophantine_bound_for_helper_fn P with ⟨a, ha⟩ | h
      · exact frame_K_pole_order_evaluation.frame_K_P_equals_zero hK hM Φ rfl ha
      · exact absurd (huniq P h) hP
  have h := algebraic_input k (RatFunc k) Φ
  rw [h_intersection_eq, divisor_data.degree_2, Finsupp.sum_single_index rfl] at h
  omega

end bounded_height_framework.reduced_basis_valuation
