module
public import Proofs.large_sieve_local
import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.is_rat_trunc {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ht : w.chain_and_tails_property ω S n a V) {B e : ℝ}
    (he : e ≤ 3 / 2) (h : w.approximation_with_fixed_radius ω S n a V B e) {ν : ℝ} (hν : 1 ≤ ν) (h_nu_not_mem : ν ≤ S ^ 2)
    (h_red : ∀ P ∈ ω.S, ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), (proper_analytic_action_data fun o α => E α o) →
      p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ ν) :
    w.approximation_bound_condition_field_sieve_construction ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h
  have ht' := ht
  unfold main_construction_data_additive_combinatorics_sieve.chain_and_tails_property at ht'
  classical
  let E : (P : Nat.Primes) → σ → saturation_set → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then ((ht'.2.2 P hP).2.2.2).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.valid_modular_assignment P n (delta_i S) (E P) V := by
    intro P hP
    have h_conjugation : E P = ((ht'.2.2 P hP).2.2.2).choose := dif_pos hP
    rw [h_conjugation]
    exact ((ht'.2.2 P hP).2.2.2).choose_spec
  have h_measure_bound_3 : 0 ≤ delta_i S := by unfold delta_i; positivity
  have weight_decomp_proximity : ∀ P ∈ ω.S, w.valid_modular_assignment P n (4 * delta_i S) (E P) V := by
    intro P hP
    obtain ⟨hu, hpr⟩ := hE P hP
    exact And.intro hu fun α => (hpr α).trans (by linarith)
  have hR : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine w.main_counting_with_variance hreg ht hy hR hν h_nu_not_mem h_red E weight_decomp_proximity rational_in_zmultiples_implies_zero he hfe ?_
  have hQ : ∀ P ∈ ω.S, dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) (E P)) ≤ f P + S⁻¹ ^ 2 := by
    intro P hP
    have h1 := hf P hP (E P) (hE P hP)
    have h2 : 0 ≤ S⁻¹ ^ 2 := by positivity
    linarith
  exact prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.zero_of_all _ hQ) (pow_nonneg (inv_nonneg.mpr hS0) 9)
    fun _ _ hP => hP

end additive_combinatorics_sieve.Field.field_galois_approximation
