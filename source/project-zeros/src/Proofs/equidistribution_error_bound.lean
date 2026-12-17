module
public import Proofs.sieve_weighted_indicator
public import Proofs.uniform_random_var_equiv
public import Proofs.renaming_agreement_properties
public import Proofs.independent_rename_partition
public import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.equidistribution_error_bound
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.normalization_structure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem approximation_error_bound_equidistribution_error_bound {sc : sieve_parameter_context} {τ' e : ℝ} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hE : ∀ P, Eqv (yp P))
    (h : approximation_condition_sieve_approximation sc τ' y yp e) :
    sc.ω.weight_exception_sum_bound e fun P => ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → ∀ E : product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      (∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.field_map P (y.Y X)) ((w.core P).core_morphism_map (yp P E)) ≤ e := by
  classical
  obtain ⟨schwarz_form_and_metric_smoothness, h_log_height_nonneg_4, -⟩ := exists_independent_rename (∀ α, ZMod (q α)) (Z := fun _ : product_finite_type => ()) ⟨∅, fun _ _ _ => rfl⟩
  refine prime_weight_structure.weight_exception_sum_bound.mono _ (h schwarz_form_and_metric_smoothness h_log_height_nonneg_4) le_rfl fun P _ hP => ?_
  intro X hX E trunc_error_bound hτ
  obtain ⟨g, rfl⟩ := uniform_random_variable.conj h_log_height_nonneg_4 hX
  have h_e_eq_zero : uniform_random_variable (loc_action g⁻¹ E) := trunc_error_bound.loc_action g⁻¹
  have g_nonzero_tau : ∀ α, probability_x (fun o => loc_action g⁻¹ E o α ≠ slice_by_fixed_q _ (fun o' => ((schwarz_form_and_metric_smoothness o' α).val : ℤ)) o) ≤ τ' := by
    intro α
    have hA : Loc fun o => E o α ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (fun o' => ((loc_action g schwarz_form_and_metric_smoothness o' α).val : ℤ)) o := by
      refine Loc.pair_relation_base (Loc.shifted_pair trunc_error_bound.1 hX.1) fun o o' ho => ?_
      simp only [Prod.mk.injEq] at ho
      simp only [slice_by_fixed_q, ho.1, ho.2]
    have e : (fun o => loc_action g⁻¹ E o α ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (fun o' => ((schwarz_form_and_metric_smoothness o' α).val : ℤ)) o) =
        loc_action g⁻¹ (fun o => E o α ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (fun o' => ((loc_action g schwarz_form_and_metric_smoothness o' α).val : ℤ)) o) := by
      conv_lhs => rw [← kernel_distance_bounds.group_action_cancel g schwarz_form_and_metric_smoothness]
      rfl
    rw [e, prob_action_invariant _ hA]
    exact hτ α
  have key := hP (loc_action g⁻¹ E) h_e_eq_zero g_nonzero_tau
  have hy : y.Y (loc_action g schwarz_form_and_metric_smoothness) = g • y.Y schwarz_form_and_metric_smoothness := (y.eqv g schwarz_form_and_metric_smoothness h_log_height_nonneg_4).symm
  have hyp : yp P E = g • yp P (loc_action g⁻¹ E) := by
    rw [hE P g _ h_e_eq_zero, ← kernel_distance_bounds.rename_mul, mul_inv_cancel, kernel_distance_bounds.rename_one_is_identity]
  rw [hy, hyp, Core.map_preserves_group_smul, projection_commutes_with_smul_probabilistic_independence_bounds_3, _root_.dist_smul]
  exact key

end spectral_character_approximation.normalization_structure.equidistribution_error_bound
