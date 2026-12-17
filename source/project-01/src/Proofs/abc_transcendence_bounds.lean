module
public import Proofs.abc_conjecture_fermat

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds

private lemma condition_monotone_in_K_valuation_height_bounds_5 {ε K K' : ℝ} (h : abc_inequality ε K) (hK : K ≤ K') : abc_inequality ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma exists_K_ge_one_with_property (hInt : abc_inequality_implies_abc_variant) (habc : full_assumptions_bundle_extended) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ abc_inequality_variant ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right _ _, hInt ε _ (condition_monotone_in_K_valuation_height_bounds_5 hK (le_max_left _ _))⟩

theorem main_result_a (hInt : abc_inequality_implies_abc_variant) (h_extra_37 : abc_implies_hall)
    (hall_implies_abc : hall_conjecture_implies_abc_weak) : fermat_over_q_implies_abc_valuation_height_bounds_5_2 := by
  intro habc
  refine hall_implies_abc fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_K_ge_one_with_property hInt habc hε
  exact ⟨K, h_extra_37 ε K hε hε' hK h⟩

theorem main_result_b (hInt : abc_inequality_implies_abc_variant) (h_extra_37 : abc_implies_hall_with_radical)
    (hall_implies_abc : hall_radical_implies_opaque_strong_abc) : fermat_over_q_implies_strong_abc_valuation_height_bounds_5_2 := by
  intro habc
  refine hall_implies_abc fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_K_ge_one_with_property hInt habc hε
  exact ⟨K, h_extra_37 ε K hε hε' hK h⟩

theorem main_result_c (hInt : abc_inequality_implies_abc_variant) (orthogonal_nilpotent_hyp : abc_implies_hall_with_radical)
    (h_left_kernel_3 : bounded_sixth_power_divisor) (h_extra_37 : hall_implies_curve_bound_valuation_height_bounds_5_2) (hall_implies_abc : epsilon_approximation_implies_curve_height_bound_valuation_height_bounds_5_2) : abc_conjecture_implies_curve_height_bound := by
  intro habc
  refine hall_implies_abc fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_K_ge_one_with_property hInt habc hε
  exact ⟨K, h_extra_37 ε K hε hε' hK h_left_kernel_3 (orthogonal_nilpotent_hyp ε K hε hε' hK h)⟩

theorem fermat_over_q_implies_discriminant_bound_valuation_height_bounds_5_2 (symplectic_faithful : abc_conjecture_implies_curve_height_bound) (h_intro_115 : main_implies_conclusion_a) :
    fermat_over_q_implies_discriminant_bound_valuation_height_bounds_5_3 :=
  fun habc => h_intro_115 (symplectic_faithful habc)

theorem abc_conjecture_implies_finitely_many_pairs_bounded (symplectic_faithful : abc_conjecture_implies_curve_height_bound) (evaluate_at_onepoint : main_implies_conclusion_b) :
    full_assumptions_bundle_extended → finitely_many_c4_c6_pairs_bounded :=
  fun habc => evaluate_at_onepoint (symplectic_faithful habc)

end valuation_height_bounds_3
