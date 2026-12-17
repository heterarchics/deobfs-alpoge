module

public import Proofs.combinatorial_variance_bound
public import Proofs.zmod_approximation_equidistribution
import Proofs.dense_subset_construction
import Proofs.probabilistic_independence_3
import Proofs.inductive_approximation_transfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

private theorem eventually_rational_approximation_probabilistic_independence_bounds.mono {j a a' c c' : ℕ} (h : eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') : eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a' c' := by
  filter_upwards [h, eventually_positive_antitone_sequences_probabilistic_independence_bounds, lam_eventually_ge_const 1] with s h he hl 𝒮 V hV hs
  obtain ⟨y, hy, hL⟩ := h 𝒮 V hV hs
  refine ⟨y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), ?_⟩
  unfold sc_approximation_monotonicity at hL ⊢
  exact hL.mono (he.2.1 ha) fun p hp E hE => (hp E hE).trans (he.2.1 ha)
private theorem level_4_approximation_property.mono {j a c c' : ℕ} (h : level_4_approximation_property d n C₀ j a c) (hc : c ≤ c') :
    level_4_approximation_property d n C₀ j a c' := by
  filter_upwards [h, lam_eventually_ge_const 1] with s h hl 𝒮
  obtain ⟨l, y, hy, hm⟩ := h 𝒮
  exact ⟨l, y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), hm⟩
private theorem bounded_rational_shadowing.mono {C₁ : ℝ} {j a c c' : ℕ} (h : bounded_rational_shadowing d n C₀ C₁ j a c)
    (hc : c ≤ c') : bounded_rational_shadowing d n C₀ C₁ j a c' := by
  filter_upwards [h, lam_eventually_ge_const 1] with s h hl 𝒮 z hz hzJ L hL
  obtain ⟨y, hy, hl'⟩ := h 𝒮 z hz hzJ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [pow_le_pow_right₀ hl hc]), hl'⟩
private theorem existence_probabilistic_independence_bounds_4 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, ∃ c, eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, base_case_probabilistic_independence_bounds_4 hA h₀ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨a₅, h₅⟩ := implies_shift_probabilistic_independence_bounds hA h₀ hj a
    obtain ⟨a₄, h₄⟩ := existence_of_witness_with_propagation hA h₀ hj a₅
    obtain ⟨a₃, h₃⟩ := implies_probabilistic_independence_bounds_4 hA h₀ hj a₄
    obtain ⟨a₂, h₂⟩ := implies_probabilistic_independence_bounds_3 hA h₀ hj a₃
    obtain ⟨c₂, t₂⟩ := ih (by omega) a₂
    obtain ⟨c₄, t₄⟩ := ih (by omega) a₄
    obtain ⟨C₂, e₂⟩ := h₂ c₂
    obtain ⟨C₃, e₃⟩ := h₃ C₂
    obtain ⟨C₄, e₄⟩ := h₄ (max C₃ c₄)
    exact (h₅ C₄).imp fun _ e =>
      e (e₄ ((e₃ (e₂ t₂)).mono (le_max_left _ _)) (t₄.mono le_rfl (le_max_right _ _)))
private theorem existence_probabilistic_independence_bounds_5 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∀ j ≤ n, ∀ a, ∃ c, bounded_rational_shadowing d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, base_case_approximation_probabilistic_independence_bounds hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨b, h⟩ := inductive_parameter_transfer hA h₀ C₁ hj a
    obtain ⟨c₁, t₁⟩ := existence_probabilistic_independence_bounds_4 hA h₀ (j + 1) hj b
    obtain ⟨c₂, t₂⟩ := ih (by omega) b
    exact (h (max c₁ c₂)).imp fun _ e =>
      e (t₁.mono le_rfl (le_max_left _ _)) (t₂.mono (le_max_right _ _))
private theorem rational_shadowing_eventually_exists (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∃ c : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ j : Fin n,
    ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (z : ℝ), 10 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J →
      rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.sc_inv_t_pow_a 5)
        (s.sc_bound_coefficient * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => existence_probabilistic_independence_bounds_5 hA h₀ C₁ (j + 1) j.2 5
  exact ⟨_, Filter.eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
