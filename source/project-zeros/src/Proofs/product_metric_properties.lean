module
public import Proofs.weight_sieve_construction
public import Proofs.equidistribution_height_bound
public import Proofs.valuation_ordering_property
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.product_metric_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_construction_estimates

theorem product_metric_triangle {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem product_family_property_lift {w : main_construction_data_additive_combinatorics_sieve} {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → approximation_data_field_sieve_construction w Γ} {S Λ e : ℝ}
    (h : ∀ l, valuation_ordering_property (F l) S Λ e) : valuation_ordering_property (approximation_data_field_sieve_construction.iInf_mem_x F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  have h_aeval_zero_2 : ∀ l, uniform_random_variable fun o => X o l := fun l =>
    ((indep_pi_iff (E := fun l o => X o l)).mp hX).1 l
  have h_proper_analytic_42 : ∀ l, uniform_random_variable fun o => X' o l := fun l =>
    ((indep_pi_iff (E := fun l o => X' o l)).mp hX').1 l
  have h_prob_bound_10 : ∀ l, probability_x (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * sqrt_three_tau_power_plus_tau_h τ S :=
    fun l => h l _ _ (h_aeval_zero_2 l) (h_proper_analytic_42 l) τ g_nonzero_tau hτ1 (h_prob_bound_10 l)
  show dist (approximation_data_field_sieve_construction.max_of_equivariance_maps F X) (approximation_data_field_sieve_construction.max_of_equivariance_maps F X') ≤ N * e + N * Λ * sqrt_three_tau_power_plus_tau_h τ S
  unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
  refine (product_metric_triangle _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * sqrt_three_tau_power_plus_tau_h τ S := by simp; ring

theorem product_property_with_cardinality_bound {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : ℕ} [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc Q (a α)) {S : ℝ}
    (hS : Fintype.card σ * Real.log Q ≤ S) :
    valuation_ordering_property (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) S (8 * ((r : ℝ) + 1) * r)
      (((r : ℝ) + 1) * r * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card σ))) := by
  set E : ℝ := zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card σ) with hE
  have h_e_eq_zero : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _) (Real.sqrt_nonneg _)
  have hS' : ∑ _α : σ, Real.log Q ≤ S := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hS
  have hy : valuation_ordering_property (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) S 8 E :=
    zmod_equidistribution_main.product_equidistribution_bound (Q := fun _ => Q) hT hσ (fun _ => hQ) J hS'
  have height_bound_bilinear : ∀ l : Fin (r + 1),
      valuation_ordering_property (approximation_data_field_sieve_construction.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) S (8 * r) (r * E) := by
    intro l
    have hc : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]; exact_mod_cast Nat.sub_le r l
    have hc0 : (0 : ℝ) ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    refine monotone_predicate_height_bounds_3 (smul_preserves_property_predicate_height_bounds _ hy) ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_right hc h_e_eq_zero
  have hpi := product_family_property_lift height_bound_bilinear
  have co_intertwining := pullback_predicate_height_bounds (matrix_word_data.equiv_is_valid (swap_product_indices_equiv σ r Q)) hpi
  refine monotone_predicate_height_bounds_3 co_intertwining (le_of_eq ?_) (le_of_eq ?_) <;> push_cast <;> ring

end spectral_character_approximation.sieve_construction_estimates.product_metric_properties
