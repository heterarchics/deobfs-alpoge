module

public import Proofs.additive_combinatorics_sieve_11
public import Proofs.p_adic_cone_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_interval_cone_indicators

open additive_combinatorics_sieve

def filter_interval_set (g : Parameters) (lo hi : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp ((lo : ℝ) * g.η)) (g.β * Real.exp ((hi : ℝ) * g.η))

theorem filter_interval_membership {g : Parameters} {lo hi i : ℕ} {μ : ℝ} (hμ : μ ∈ g.pairing_map i) :
    μ ∈ filter_interval_set g lo hi ↔ lo ≤ i ∧ i < hi := by
  unfold Parameters.pairing_map at hμ
  unfold filter_interval_set
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  constructor
  · rintro ⟨h3, h4⟩
    constructor
    · by_contra hc
      have hc' : ((i : ℝ) + 1) ≤ lo := by exact_mod_cast (by omega : i + 1 ≤ lo)
      have : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((lo : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
    · by_contra hc
      have hc' : (hi : ℝ) ≤ i := by exact_mod_cast (by omega : hi ≤ i)
      have : Real.exp ((hi : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hl : (lo : ℝ) ≤ i := by exact_mod_cast hlo
    have hh : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (by omega : i + 1 ≤ hi)
    have e1 : Real.exp ((lo : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hη.le)
    have e2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((hi : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hh hη.le)
    constructor <;> nlinarith

theorem filter_interval_subset_union (g : Parameters) (lo L : ℕ) :
    filter_interval_set g lo (lo + L) ⊆ ⋃ k ∈ Finset.Ico lo (lo + L), g.pairing_map k := by
  induction L with
  | zero =>
    intro μ hμ
    unfold filter_interval_set at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Nat.add_zero] at h2
    linarith
  | succ L ih =>
    intro μ hμ
    unfold filter_interval_set at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico]
    by_cases boolean_component : μ ≤ g.β * Real.exp (((lo + L : ℕ) : ℝ) * g.η)
    · have := ih ⟨h1, boolean_component⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact ⟨k, ⟨hk.1, by omega⟩, hk'⟩
    · refine ⟨lo + L, ⟨by omega, by omega⟩, ?_⟩
      unfold Parameters.pairing_map
      refine ⟨lt_of_not_ge boolean_component, ?_⟩
      have : ((lo + (L + 1) : ℕ) : ℝ) = ((lo + L : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this] at h2
      exact h2

theorem filter_interval_measurable (g : Parameters) (lo hi : ℕ) : MeasurableSet (filter_interval_set g lo hi) := measurableSet_Ioc

theorem cone_unit_satisfies {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    decreasing_truncated_sequence_prop m (Cone.truncate_at_j m (I.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Cone.truncate_at_j
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold Cone.truncate_at_j
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
    · exact zero_le_one
  · unfold Cone.truncate_at_j
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · unfold Cone.truncate_at_j
    rw [if_neg (by omega)]

theorem cone_indicator_bounded_by_one (I : Set ℝ) (m : ℕ) : ∀ j μ, Cone.truncate_at_j m (I.indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
  intro j μ
  unfold Cone.truncate_at_j
  split_ifs
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
  · exact zero_le_one

theorem filter_cone_indicator_property (g : Parameters) (m lo hi : ℕ) (hlh : lo ≤ hi) (hK : hi ≤ g.K) :
    g.consistent_weighting (Cone.truncate_at_j m ((filter_interval_set g lo hi).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold Cone.truncate_at_j
    split_ifs
    · by_cases h : lo ≤ i ∧ i < hi
      · rw [Set.indicator_of_mem ((filter_interval_membership hμ).2 h), Set.indicator_of_mem ((filter_interval_membership hμ').2 h)]
      · rw [Set.indicator_of_notMem (fun h' => h ((filter_interval_membership hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((filter_interval_membership hμ').1 h'))]
    · rfl
  · unfold Cone.truncate_at_j
    split_ifs
    · apply Set.indicator_of_notMem
      intro opaque_X_property_from_group_data
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hlh
      have := filter_interval_subset_union g lo L opaque_X_property_from_group_data
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact hμ k (by omega) hk'
    · rfl

end spectral_character_approximation.Filter.filter_interval_cone_indicators
