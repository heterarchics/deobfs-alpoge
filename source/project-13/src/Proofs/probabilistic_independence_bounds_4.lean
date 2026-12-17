module

public import Proofs.combinatorial_variance_structure
public import Proofs.local_approximation
import Proofs.dense_lattice_construction
import Proofs.probabilistic_independence_2
import Proofs.probabilistic_approx_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

private theorem filter_event_monotone_powers {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in sc_filter,
    s.scaled_lambda a ≤ s.scaled_lambda a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [seqs_positive_antitone, ordering_chain_eventually] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem eventually_rational_approximation_property_probabilistic_independence_bounds_2.mono {j a a' c c' : ℕ} (h : eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a' c' := by
  filter_upwards [h, filter_event_monotone_powers ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem eventually_rat_approximation_pow4.mono {j a c c' : ℕ} (h : eventually_rat_approximation_pow4 d n C₀ j a c) (hc : c ≤ c') : eventually_rat_approximation_pow4 d n C₀ j a c' := by
  filter_upwards [h, filter_event_monotone_powers (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem eventually_approx_in_range.mono {C₁ : ℝ} {j a c c' : ℕ} (h : eventually_approx_in_range d n C₀ C₁ j a c) (hc : c ≤ c') : eventually_approx_in_range d n C₀ C₁ j a c' := by
  filter_upwards [h, filter_event_monotone_powers (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem existence_probabilistic_independence_bounds_2 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, base_case_probabilistic_independence_bounds_4 hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := implies_shift_probabilistic_independence_bounds hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := and_implies_probabilistic_independence_bounds_3 hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := implies_probabilistic_independence_bounds_4 hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := implies_probabilistic_independence_bounds_3 hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨h_witness_16, h5_witness⟩ := h₅ c₄
    exact ⟨h_witness_16, h5_witness (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem existence_probabilistic_independence_bounds_3 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, eventually_approx_in_range d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, base_case_probabilistic_independence_bounds_5 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := inductive_step_probabilistic_independence_bounds hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := existence_probabilistic_independence_bounds_2 hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem eventual_bound (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ j : Fin n,
    ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (z : ℝ), 10 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J →
      rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.scaled_lambda 5) (s.ratio_mod_p * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => existence_probabilistic_independence_bounds_3 hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
