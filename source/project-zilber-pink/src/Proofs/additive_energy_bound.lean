module
public import Proofs.bounded_coefficient_cond
public import Proofs.ne_zero_sum_elim
public import Proofs.cone_box_approximation
public import Proofs.cone_distance_bound
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
public import Proofs.perm_homomorphism_commutes

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.additive_energy_decoupling_bound (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (h_kernel_cond : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {Γ Γ' : Type} {Z : saturation_set → Γ} {X' : saturation_set → Γ'} (z_l_product_formula : Loc Z)
    (h_aeval_zero_2 : Loc X') (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I)) (hZ' : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) Z) (hX : measurable_wrt X' (coordinate_projection_probabilistic_independence_bounds I')) (hX' : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I') X')
    {Θ tiling_type : Type} [Fintype Θ] [Fintype tiling_type] {F F' : saturation_set → σ → ZMod ((P : ℕ) ^ n)} {Q : saturation_set → Θ} {Q' : saturation_set → tiling_type}
    (hU : proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q'))) {η₁ : ℝ}
    (h₁ : dist (gamma_condition (w.core P).W' Z) (gamma_condition (w.core P).W' (pair_height_add F Q)) ≤ η₁)
    (h₁' : dist (gamma_condition (w.core P).W' X') (gamma_condition (w.core P).W' (pair_height_add F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (h_tau0_nonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, probability_x (fun o => F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, probability_x (fun o => F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.cone_module_from_family P n A (fun α o => F o α + F' o α) ⊞₂ θ • gamma_condition (w.A.res P) X') ⊞₂ T • gamma_condition (w.A.res P) Z) ⊞₂
        T • indexed_module_construction (w.A.res P) I) ⊞₂ θ • indexed_module_construction (w.A.res P) I')
      (w.cone_module_from_family P n (fun α i μ => min (A α i μ) θ) (fun α o => F o α) ⊞₂
        w.cone_module_from_family P n (fun α i μ => A α i μ - θ) (fun α o => F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * τ') (n * Real.log P)) := by
  have u_ne_zero_2 : proper_analytic_action_data F := (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).1).1
  have h_analytic_action_2 : proper_analytic_action_data F' := (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).2.1).1
  have h_key_result_3 : ∀ α, decreasing_truncated_sequence_prop n (fun i μ => min (A α i μ) θ) := fun α =>
    ⟨fun m => (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ => min_le_right _ _⟩,
      fun m μ => min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, decreasing_truncated_sequence_prop n (fun i μ => A α i μ - θ) := fun α =>
    ⟨fun m => ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ => tsub_le_self.trans (h_kernel_cond α m μ)⟩,
      fun m μ => tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := cone_localization_bound (w.sys P hP) h_key_result_3 (ϱ := ϱ)
    (fun α i μ => (min_le_left _ _).trans (h_kernel_cond α i μ)) u_ne_zero_2 z_l_product_formula h_tau0_nonneg hτ₁ hf
  have h₂' := cone_localization_bound (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ => tsub_le_self.trans (h_kernel_cond α i μ)) h_analytic_action_2 h_aeval_zero_2 h_tau0_nonneg hτ₁ hf'
  have key := cone_approximation_error_bound_additive_combinatorics_sieve (w.sys P hP) hA (θ := θ) (fun α μ _ => hT α μ) hd one_point_weighted_sum_probabilistic_independence_bounds hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [main_construction_data_additive_combinatorics_sieve.unfold_core w P hP, main_construction_data_additive_combinatorics_sieve.unfold_core w P hP, main_construction_data_additive_combinatorics_sieve.unfold_core w P hP,
    ← (w.core P).localized_construction h_aeval_zero_2, ← (w.core P).localized_construction z_l_product_formula, ← finset_construction (w.core P) I, ← finset_construction (w.core P) I',
    ← (w.core P).nnonneg_smul, ← (w.core P).nnonneg_smul, ← (w.core P).nnonneg_smul, ← (w.core P).nnonneg_smul,
    ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds,
    ← (w.core P).additive_probabilistic_independence_bounds, (w.core P).core_map_is_isometry.dist_eq]
  exact key

end additive_combinatorics_sieve
