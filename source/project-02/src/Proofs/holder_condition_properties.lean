import Proofs.normalized_eval_bounded

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace holder_condition_and_growth

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

private def holder_condition_at_exponent (U : structure_with_polynomial_data X n) (a : ℕ) (φ : X → ℝ) : Prop := ∃ c > (0 : ℝ), ∃ M : ℝ,
  ∀ ξ r σ, U.local_section (ball ξ r) σ → r ≤ c * ratio_def U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M

private theorem holder_condition_at_exponent.mono {a b : ℕ} {φ : X → ℝ} (h : holder_condition_at_exponent U a φ) (hab : a ≤ b) : holder_condition_at_exponent U b φ := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨K, hK, hle⟩ := normalized_eval_pow_dominated U.Δ hab
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨c / K, by positivity, M, fun ξ r σ hσ hr => h ξ r σ hσ (hr.trans ?_)⟩
  calc c / K * ratio_def U.Δ ξ ^ b ≤ c / K * (K * ratio_def U.Δ ξ ^ a) := by
        gcongr
        exact hle ξ
    _ = _ := by field_simp

private theorem holder_condition_zero_function (a : ℕ) : holder_condition_at_exponent U a 0 := ⟨1, one_pos, 0, fun _ _ _ _ _ _ _ => by simp⟩

private theorem holder_condition_at_exponent.add {a : ℕ} {φ ψ : X → ℝ} (h : holder_condition_at_exponent U a φ) (h' : holder_condition_at_exponent U a ψ) :
    holder_condition_at_exponent U a (φ + ψ) := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨c', hc', M', h'⟩ := h'
  refine ⟨min c c', lt_min hc hc', M + M', fun ξ r σ hσ hr ζ hζ => ?_⟩
  have h0 : 0 ≤ ratio_def U.Δ ξ ^ a := pow_nonneg (ratio_nonneg _ _) _
  have h1 := h ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h0)) ζ hζ
  have h2 := h' ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)) ζ hζ
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem holder_condition_at_exponent.smul {a : ℕ} {φ : X → ℝ} (h : holder_condition_at_exponent U a φ) (t : ℝ) : holder_condition_at_exponent U a (t • φ) := by
  obtain ⟨c, hc, M, h⟩ := h
  refine ⟨c, hc, |t| * M, fun ξ r σ hσ hr ζ hζ => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h ξ r σ hσ hr ζ hζ) (abs_nonneg t)

theorem holder_condition_on_span (valuation_scalar_bound : chart_bounded_variation) (hU : U.valid_branch_chart) {ι : Type} [Finite ι] {B : ι → X → ℝ}
    (hB : ∀ i, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (B i)) : ∃ a : ℕ, 1 ≤ a ∧ ∀ φ ∈ Submodule.span ℝ (range B), ∃ c > (0 : ℝ), ∃ M : ℝ,
      ∀ ξ r σ, U.local_section (ball ξ r) σ → r ≤ c * ratio_def U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M := by
  have h1 : ∀ i, ∃ a, holder_condition_at_exponent U a (B i) := fun i => by
    refine Submodule.span_induction (p := fun φ _ => ∃ a, holder_condition_at_exponent U a φ) ?_ ⟨0, holder_condition_zero_function 0⟩ ?_ ?_ (hB i)
    · intro φ hφ
      obtain ⟨a, c, hc, h⟩ := valuation_scalar_bound n X U φ hU hφ
      exact ⟨a, c, hc, 1, h⟩
    · rintro φ ψ - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨max a b, (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩
    · rintro t φ - ⟨a, ha⟩
      exact ⟨a, ha.smul t⟩
  choose a ha using h1
  obtain ⟨b, hb⟩ := Finite.bddAbove_range a
  refine ⟨b + 1, Nat.le_add_left _ _, fun φ hφ => ?_⟩
  refine Submodule.span_induction (p := fun φ _ => holder_condition_at_exponent U (b + 1) φ) ?_ (holder_condition_zero_function _)
    (fun _ _ _ _ => holder_condition_at_exponent.add) (fun t _ _ h => h.smul t) hφ
  rintro _ ⟨i, rfl⟩
  exact (ha i).mono ((hb (mem_range_self i)).trans (Nat.le_succ _))

end holder_condition_and_growth

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
