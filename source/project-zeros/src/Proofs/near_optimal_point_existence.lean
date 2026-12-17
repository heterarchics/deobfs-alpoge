module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.diophantine_approximation_main_lemma

theorem existence_of_near_optimal_point {X : Type*} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀ : X} (h_regulator_bound : S₀ ∈ C) {B s : ℝ} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ type_e ∈ C, f type_e ≤ B + 1 ∧ s * dist type_e S₀ ≤ B + 1 ∧ ∀ u ∈ C, f type_e - 1 - s * dist u type_e ≤ f u := by
  have kernel_nonzero_2 : ((fun u => f u + s * dist u S₀) '' C).Nonempty := ⟨_, S₀, h_regulator_bound, rfl⟩
  have hbdd : BddBelow ((fun u => f u + s * dist u S₀) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)
  obtain ⟨_, ⟨type_e, pure_shimura_hypothesis, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt kernel_nonzero_2 (lt_add_one _)
  beta_reduce at hlt
  have hinf : ∀ u ∈ C, sInf ((fun u => f u + s * dist u S₀) '' C) ≤ f u + s * dist u S₀ :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have h0 := hinf S₀ h_regulator_bound
  rw [dist_self, mul_zero, add_zero] at h0
  have hd : 0 ≤ s * dist type_e S₀ := mul_nonneg hs.le dist_nonneg
  have bilinear_form_action_on_f_i := hf type_e pure_shimura_hypothesis
  refine ⟨type_e, pure_shimura_hypothesis, by linarith, by linarith, fun u hu => ?_⟩
  have hu' := hinf u hu
  have partial_unit_update : dist u S₀ ≤ dist u type_e + dist type_e S₀ := dist_triangle u type_e S₀
  have := mul_le_mul_of_nonneg_left partial_unit_update hs.le
  linarith

end additive_combinatorics_sieve.Field.diophantine_approximation_main_lemma
