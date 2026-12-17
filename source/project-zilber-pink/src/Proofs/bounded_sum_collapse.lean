module
public import Proofs.diophantine_approximation_majorant
public import Proofs.cone_mollifier_construction
public import Proofs.finset_sum_pairing_identities
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem bounded_measurable_integrable_additive_combinatorics_sieve {γ : ℝ → ℝ≥0} (h_card_sum_2 : Measurable γ) (h_gamma_le_b : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    decreasing_truncated_sequence_prop 1 (zero_or_gamma_selector γ) := by
  obtain ⟨B, hB⟩ := h_gamma_le_b
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases h : m = 0
    · simp [zero_or_gamma_selector, h, h_card_sum_2]
    · simp only [zero_or_gamma_selector, h, if_false]
      exact measurable_const
  · by_cases h : m = 0
    · simp [zero_or_gamma_selector, h, hB μ]
    · simp [zero_or_gamma_selector, h]
  · by_cases h : m = 0
    · simp [zero_or_gamma_selector, h]
    · simp [zero_or_gamma_selector, h]
  · have : m ≠ 0 := by omega
    simp [zero_or_gamma_selector, this]

theorem main_construction_data_additive_combinatorics_sieve.type1_sum_equals_type0_with_composed_embedding (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (h_card_sum_2 : Measurable γ) (h_gamma_le_b : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : saturation_set → ZMod ((P : ℕ) ^ 1)} (hE : proper_analytic_action_data E) :
    w.span_membership_set P 1 (zero_or_gamma_selector γ) E = w.convolution_decomposition_under_partition P γ (distribution_concentration_property (P : ℕ) 0 ∘ E) := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set main_construction_data_additive_combinatorics_sieve.convolution_decomposition_under_partition
  rw [dif_pos hP, Cone.cone_zero_at_one_identity (w.sys P hP) (bounded_measurable_integrable_additive_combinatorics_sieve h_card_sum_2 h_gamma_le_b) (by simp [zero_or_gamma_selector]) le_rfl hE]
  simp [zero_or_gamma_selector]

theorem main_construction_data_additive_combinatorics_sieve.type_n_sum_unit_collapse (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → saturation_set → ZMod ((P : ℕ) ^ n)) : w.cone_module_from_family P n a E = w.span_membership_set P n (a ()) (E ()) := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family
  rw [Finset.univ_unique]
  exact finprod_singleton _ _

theorem main_construction_data_additive_combinatorics_sieve.type_n_sum_sumtype_split (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → saturation_set → ZMod ((P : ℕ) ^ n)) :
    w.cone_module_from_family P n a E = w.span_membership_set P n (a (.inl ())) (E (.inl ())) ⊞₂ w.span_membership_set P n (a (.inr ())) (E (.inr ())) := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family
  have hu : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by decide
  rw [hu]
  exact modular_pair_constructions.finsum_pair_eq_add (by simp) _

end additive_combinatorics_sieve
