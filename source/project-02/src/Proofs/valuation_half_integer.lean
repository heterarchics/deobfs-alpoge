import Proofs.valuation_chart_existence
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem main_implication_chain_13 : setup_to_valuation_half_integer_implication := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  obtain ⟨c0, g_leq_g_g, indicator_divisor_bounds, hxy⟩ := (hM.par β).2.2 hβ
  have v2 : M.v (S.H_dominates_image β).1 (M.par β) = b.1 c0 := by
    rw [← hM.ext (S.H_dominates_image β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have nz : ∀ {c : Ω}, c ≠ 0 → b.1 c ≠ 0 := fun h => (map_ne_zero _).mpr h
  have sq : ∀ c, c ≠ 0 → 2 * neg_log (b.1 c) = M.edge_length β → b.1 c ^ 2 = b.1 c0 := fun c hc h => by
    rw [reduction_problem_data.edge_length, v2, ← Nat.cast_two, ← log_pow_nonneg] at h
    exact le_antisymm ((valuation_antitone_reduced_basis_valuation_3 (nz g_leq_g_g) (pow_ne_zero _ (nz hc))).mp h.ge)
      ((valuation_antitone_reduced_basis_valuation_3 (pow_ne_zero _ (nz hc)) (nz g_leq_g_g)).mp h.le)
  have mid : ∀ c, c ≠ 0 → 2 * neg_log (b.1 c) = M.edge_length β → M.approx_condition_D b.1 β c := fun c hc h => by
    have c1 : b.1 c < 1 := by rwa [← sq c hc h, pow_lt_one_iff two_ne_zero] at indicator_divisor_bounds
    refine ⟨c1, fun _ => ?_⟩
    rw [v2, ← sq c hc h, pow_two]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (nz hc)) c1
  refine ⟨?_, mid, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hB.exists_rational_root c0 two_pos
    exact ⟨c, fun h => g_leq_g_g (by simp [h]), by rw [reduction_problem_data.edge_length, v2, map_pow, log_pow_nonneg, Nat.cast_two]⟩
  · rintro m m' ⟨c, hc, h1, h2⟩ ⟨c', hc', h_coeff_eq_15, h2'⟩
    obtain ⟨m₀, -, hu⟩ := K.middle L Ω F t hB X b S M hM β c hc (mid c hc h1)
    exact (hu c m rfl h2).trans (hu c' m' ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp
      ((sq c' hc' h_coeff_eq_15).trans (sq c hc h1).symm)) h2').symm
  · rintro m ⟨c, hc, h1, h2, h3⟩
    refine ⟨c, hc, h1.trans ((K.coord L Ω F t hB X b S M hM β).2.2.2 hβ).2.symm, ?_, M.module_map_invariance β ▸ h3⟩
    have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have x0 : M.par β ≠ 0 := fun h => h2.map_ne_zero_2 (by rw [h, zero_div])
    rw [show M.par (S.H_dominates_image β) / algebraMap Ω F c = (c0 / c ^ 2) • (M.par β / algebraMap Ω F c)⁻¹ by
      rw [Algebra.smul_def, map_div₀, ← hxy, map_pow]
      field_simp]
    exact h2.one_inv_x.val_unit_scaling_preserves_h (by rw [map_div₀, map_pow, sq c hc h1, div_self (nz g_leq_g_g)])

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
