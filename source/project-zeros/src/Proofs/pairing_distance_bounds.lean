module

public import Proofs.diophantine_approximation_stability
public import Proofs.approximation_transfer_metric
public import Proofs.diophantine_approximation_bound
public import Proofs.pairing_bound_sum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem transfer_inequality_with_matrix : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)) (W' : ∀ i, product_finite_type → vec_mod_q E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q' i)) →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (a i)) → E.closeness_condition m r (E.Z ^ k')⁻¹ s → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, E.good_norm_condition m r (q' i)) → (∀ i, E.good_norm_condition m r (q'' i)) →
      E.family_independence X → E.family_independence W → E.family_independence W' →
      (∀ i, probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, probability_x (fun ω => E.lift_to_power r (W' i) ω ≠ E.matrix_transformed_family G r X i ω) ≤ E.sc.τ / 16) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q'' W')) + (E.Z ^ k)⁻¹ :=
  approximation_transfer.main_approximation_transfer_lemma_approximation_transfer_3

theorem distance_bound_identity_or_swap : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : bounded_measurable_function L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i))
      (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), G = 1 ∨ G = option_matrix μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q' i)) → E.closeness_condition m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, E.good_norm_condition m r (q' i)) → E.family_independence X → E.family_independence W →
      (∀ i, probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := stability_under_perturbation (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := approximation_transfer.main_approximation_bound_approximation_transfer_3 (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX h_orthogonal_6 chi_exists poly_sum_expr h_log_sum_bound_2 h_j_single pow_j_le_w
    hres => ?_⟩
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h_closeness_condition : ∀ k₀ ≤ max k₁ k₂, E.closeness_condition m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    closeness_condition.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ jac_det_field hk)) chi_exists
  rcases hG with rfl | rfl
  · refine h₁ E (hE.mono (le_max_left _ _)) m r (fun _ => s) q' q W X hcard (fun i => h_orthogonal_6 i) (fun i => hfX i)
      (fun _ => h_closeness_condition k₁ (le_max_left _ _)) h_log_sum_bound_2 poly_sum_expr pow_j_le_w h_j_single fun i => ?_
    have h1 : E.matrix_transformed_family 1 r X i = E.lift_to_power r (X i) := by
      funext ω
      simp [matrix_transformed_family, Matrix.one_apply]
    have hτ := E.sc.tau_positive_2
    have hi := hres i
    rw [h1] at hi
    linarith
  · exact h₂ E (hE.mono (le_max_right _ _)) m r s _ q q' X W rfl hcard hr hfX h_orthogonal_6 (h_closeness_condition k₂ (le_max_right _ _))
      poly_sum_expr h_log_sum_bound_2 h_j_single pow_j_le_w hres

theorem pairing_bound_by_sum_of_terms : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q i)) → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.family_independence X →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X)) ≤ ∑ i, automorphism_family_weight m (c i) + (E.Z ^ k)⁻¹ :=
  approximation_transfer.pairing_bound_sum

end spectral_character_approximation.main_structure_spectral_character_approximation

end
