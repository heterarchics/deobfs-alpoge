import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

theorem main_result_119 : monic_property := by
  intro hS hD d ε hε
  obtain ⟨B, hB⟩ := hD d ε hε
  refine ⟨max B 0, fun f hm total_coeff_degree hdisc α hα β hβ => ?_⟩
  have h1 := (hB f total_coeff_degree hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  have h_radical_ge_one : 1 ≤ max_distance f.discr := (hS.1 f.discr).1
  have radical_le_abs_2 : max_distance f.discr ≤ |(f.discr : ℝ)| := (hS.1 f.discr).2.1 hdisc
  have h_one_le_abs_discr : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have exp_nilpotent_intertiner : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  have computable_bound_existence_established : max_distance f.discr ≤ discr_bound f := by
    unfold discr_bound
    apply le_min radical_le_abs_2
    have := Real.one_le_rpow h_one_le_abs_discr exp_nilpotent_intertiner
    nlinarith
  have hdb : 0 < discr_bound f := lt_of_lt_of_le (by linarith) computable_bound_existence_established
  calc ‖α - β‖ ≤ B * discr_bound f * max_distance f.discr ^ ε := h1
    _ ≤ max B 0 * discr_bound f * max_distance f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ max B 0 * discr_bound f * discr_bound f ^ ε := by
        gcongr
    _ = max B 0 * discr_bound f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
