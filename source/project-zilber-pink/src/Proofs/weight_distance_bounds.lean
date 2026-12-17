module

public import Proofs.uniform_independence_norm
public import Proofs.mixed_moment_lower_bound
public import Proofs.cone_value_lower_bounds
public import Proofs.transport_shift_bound
public import Proofs.event_probability_bounds
public import Proofs.lipschitz_projection
public import Proofs.finset_sum_pair_ops
public import Proofs.kernel_pair_expansion
public import Proofs.zmod_lift_equidistribution
public import Proofs.coboundary_entropy

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem finset_sum_lipschitz {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_sum_bound {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact finset_sum_lipschitz _ _ _

private theorem norm_foldr_lower_bound {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (l : List ι) (z : A.M.F) (u : ι → A.M.F) :
    (l.map fun i => fin_sum_inclusion z (u i)).sum ≤ fin_sum_inclusion z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (additive_pairing _ _ _)

private theorem norm_finset_sum_lower_bound {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (s : Finset ι) (u : ι → A.M.F) (z : A.M.F) :
    ∑ i ∈ s, fin_sum_inclusion (u i) z ≤ fin_sum_inclusion (span_of_finset_pairwise s u) z := by
  rw [hermitian_trace_form_symmetric]
  simp_rw [hermitian_trace_form_symmetric (u _) z]
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact norm_foldr_lower_bound _ _ _

private theorem evaluation_agreement_bound {m : ℕ} (X X' : saturation_set → ZMod m) :
    probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 X' ω) ≤ probability_x (fun ω => X ω ≠ X' ω) :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω h heq => h (by unfold inv_apply_2; rw [heq])

private theorem zero_in_cone_image {A : matroid_structure_entropy_decomposition_determinant_3} {Γ : Type} (Z : saturation_set → Γ) : stabilizer_of_coloring Z (0 : A.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g

theorem main_construction_data_additive_combinatorics_sieve.filter_shifted_sum_distance_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (X X' : ∀ α, saturation_set → ZMod (q α))
    {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, saturation_set → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : proper_analytic_action_data fun ω α => (X α ω, W α ω))
    (hX' : ∀ α, proper_analytic_action_data (X' α)) (κ : ∀ α, Δ α → ℤ) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, |(κ α d : ℝ)| ≤ τ₀ * q α)
    (hpr : ∀ α, probability_x (fun ω => X' α ω ≠ coprimality_of_Z_up (X α) (fun ω => κ α (W α ω)) ω) ≤ τ₀) :
    dist (w.multi_sieve_apply J X' ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω))
        (w.multi_sieve_apply J X ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω)) ≤
      Fintype.card σ * (70 * sc.e + 40 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, h_field_cond⟩ := indep_pi_iff.1 hU
  have h_det_unit : ∀ α, proper_analytic_action_data (X α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).1
  have h_unique : ∀ α, proper_analytic_action_data (W α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).2.1
  have h_ratio_le : ∀ α, Indep (X α) (W α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).2.2
  have h_xa_coeff_zero : ∀ α, proper_analytic_action_data (coprimality_of_Z_up (X α) (fun ω => κ α (W α ω))) := fun α =>
    (Indep.apply_equiv_x (h_det_unit α) (h_ratio_le α) fun d => Equiv.addRight ((κ α d : ℤ) : ZMod (q α))).1
  have hΦ : 0 ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by unfold mutual_info_fano_fintype; positivity
  have h_weight_bounded_2 : mutually_independent W := composition_preserves_property_additive_combinatorics_sieve h_field_cond fun α => Prod.snd
  have h_remaining_2 : gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω) = span_of_finset_pairwise Finset.univ fun α => gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (W α) := by
    have h := injective_family_expansion w.A.toadmissible_structure_entropy_decomposition_determinant ⟨(2 : ℚ), by norm_num, by norm_num⟩ h_weight_bounded_2 (fun α => (h_unique α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold convex_combination_probabilistic_independence_bounds_3
    refine finite_sum_congruence_scaled_grid_lattice_3 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (W α)).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => (X α ω, W α ω)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (W α)) := fun α =>
    ⟨localized_coboundary_vanishes _ (h_unique α).1, (W_Z_satisfies_predicate (h_unique α).1).mono fun ω ω' h => congrArg Prod.snd h⟩
  have left_kernel_of_one_minus_eps : ∀ α, ((J α).Y (X α)).step_mean = 0 ∧ stabilizer_of_coloring (fun ω => (X α ω, W α ω)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toapproximation_structure_field_sieve_construction.mean _ (h_det_unit α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_det_unit α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have h_step_mean : ∀ α, ((J α).Y (coprimality_of_Z_up (X α) (fun ω => κ α (W α ω)))).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => (X α ω, W α ω)) ((J α).Y (coprimality_of_Z_up (X α) (fun ω => κ α (W α ω)))) := fun α =>
    ⟨(J α).toapproximation_structure_field_sieve_construction.mean _ (h_xa_coeff_zero α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_xa_coeff_zero α)).mono fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [coprimality_of_Z_up, h1, h2]⟩
  have height_zero_real := butterfly_exchange_law h_field_cond left_kernel_of_one_minus_eps hF
  have r1 := butterfly_exchange_law h_field_cond h_step_mean hF
  calc dist (w.multi_sieve_apply J X' ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω))
        (w.multi_sieve_apply J X ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω))
      ≤ dist (w.multi_sieve_apply J X' ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω))
          (w.multi_sieve_apply J (fun α => coprimality_of_Z_up (X α) (fun ω => κ α (W α ω))) ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω)) +
        dist (w.multi_sieve_apply J (fun α => coprimality_of_Z_up (X α) (fun ω => κ α (W α ω))) ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω))
          (w.multi_sieve_apply J X ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => W α ω)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
        refine (dist_finset_sum_bound _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w (J α) (J α) (hX' α) (h_xa_coeff_zero α) h_tau0_nonneg
          ((evaluation_agreement_bound _ _).trans (hpr α))
      · rw [h_remaining_2]
        unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
        rw [height_zero_real.1, r1.1]
        refine (dist_finset_sum_bound _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((entropy_upper_bound_log_card (h_unique α).1).trans (hΔ α)).trans sc.t_upper_bound
        exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 w (J α) (h_det_unit α) (h_unique α).1 (h_ratio_le α) hH (κ α) h_tau0_nonneg (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem main_construction_data_additive_combinatorics_sieve.dist_bound_similar_configurations {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, saturation_set → ZMod (q α)) (hX : ∀ α, proper_analytic_action_data (X α)) (hX' : ∀ α, proper_analytic_action_data (X' α))
    {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4) (hpr : ∀ α, probability_x (fun ω => X α ω ≠ X' α ω) ≤ τ₀) :
    dist (w.weighted_operator_sum J s X) (w.weighted_operator_sum J s X') ≤ Fintype.card σ * s₀ * (20 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
  unfold main_construction_data_additive_combinatorics_sieve.weighted_operator_sum
  refine (dist_finset_sum_bound _ _ _).trans ?_
  have hE : 0 ≤ 20 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
    have := sc.chain_edge_lengths_positive
    unfold mutual_info_fano_fintype
    positivity
  calc ∑ α, dist (s α • (J α).Y (X α)) (s α • (J α).Y (X' α))
      ≤ ∑ _α : σ, (s₀ : ℝ) * (20 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [normed_smul_metric_space.dist_smul_nnreal]
        have h1 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w (J α) (J α) (hX α) (hX' α) h_tau0_nonneg
          ((evaluation_agreement_bound _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem main_construction_data_additive_combinatorics_sieve.lower_bound_evaluation_at_basis {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X : ∀ α, saturation_set → ZMod (q α)) (hX : ∀ α, proper_analytic_action_data (X α)) (B : partition_block)
    (hB : p_adic_norm_formula (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * single_weight_integral_sum sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      fin_sum_inclusion (w.weighted_operator_sum J s X) (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := by
  unfold main_construction_data_additive_combinatorics_sieve.weighted_operator_sum
  refine le_trans ?_ (norm_finset_sum_lower_bound _ _ _)
  have hK : 0 ≤ 100 * sc.e * sc.T ^ 2 := by
    have := sc.chain_edge_lengths_positive
    positivity
  calc -(∑ α, (s α : ℝ) * single_weight_integral_sum sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2)
      = ∑ α, ((s α : ℝ) * (-single_weight_integral_sum sc.n (a α) - 100 * sc.e * sc.T ^ 2) +
          ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ α, fin_sum_inclusion (s α • (J α).Y (X α)) (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [inner_smul_left_nnreal]
        have h1 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_b w (J α) (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem main_construction_data_additive_combinatorics_sieve.valuation_of_sum_lower_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (X : ∀ α, saturation_set → ZMod (q α))
    (hX : ∀ α, proper_analytic_action_data (X α)) {Δ : Type} (Z : saturation_set → Δ) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ fin_sum_inclusion (w.multi_sieve_apply J X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
  refine le_trans ?_ (norm_finset_sum_lower_bound _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w (J α) (hX α) one_point_weighted_sum_probabilistic_independence_bounds hH

theorem main_construction_data_additive_combinatorics_sieve.lower_bound_sum_of_products {b a c : σ → ℕ → ℝ → ℝ≥0} {exponent_bound dehydrate_polynomial : σ → ℕ} [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (dehydrate_polynomial α)]
    (J : ∀ α, w.field_sieve_data sc (q α) (b α)) (torsion_character_quotient_representation : ∀ α, w.field_sieve_data sc (exponent_bound α) (a α)) (is_special_element_def : ∀ α, w.field_sieve_data sc (dehydrate_polynomial α) (c α))
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X Z : ∀ α, saturation_set → ZMod (q α))
    (U₀ : ∀ α, saturation_set → ZMod (exponent_bound α)) (local_index_type : ∀ α, saturation_set → ZMod (dehydrate_polynomial α))
    (hU : proper_analytic_action_data fun ω α => (Z α ω, U₀ α ω, local_index_type α ω))
    (h_last_mul_zero : ∀ α, measurable_wrt (X α) (fun ω => (Z α ω, U₀ α ω, local_index_type α ω))) (hXY : ∀ α, proper_analytic_action_data (pair_height_add (X α) (local_index_type α)))
    {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4) (hpr : ∀ α, probability_x (fun ω => inv_apply_2 (X α) ω ≠ inv_apply_2 (Z α) ω + inv_apply_2 (U₀ α) ω) ≤ τ₀) :
    ∑ α, (s α : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      fin_sum_inclusion (w.multi_sieve_apply J X) ((w.weighted_operator_sum torsion_character_quotient_representation s U₀ ⊞₂ w.weighted_operator_sum is_special_element_def s local_index_type) ⊞₂ convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant Z s) := by
  obtain ⟨analytic_approx_3, h_mem_t_2⟩ := indep_pi_iff.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.chain_edge_lengths_positive
    unfold mutual_info_fano_fintype
    positivity
  have h_det_unit : ∀ α, proper_analytic_action_data (X α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hXY α)).1
  have h_mem_z_2 : ∀ α, proper_analytic_action_data (Z α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (analytic_approx_3 α)).1
  have h_proper_analytic_19 : ∀ α, proper_analytic_action_data (U₀ α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 (analytic_approx_3 α)).2.1).1
  have proper_analytic_action_14 : ∀ α, proper_analytic_action_data (local_index_type α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 (analytic_approx_3 α)).2.1).2.1
  have hA : ∀ α, (s α • (torsion_character_quotient_representation α).Y (U₀ α)).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => (Z α ω, U₀ α ω, local_index_type α ω)) (s α • (torsion_character_quotient_representation α).Y (U₀ α)) := fun α =>
    ⟨by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.mean _ (h_proper_analytic_19 α), mul_zero],
      (sieve_projection_bounds.measurable_smul_closed ((torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.fix _ (h_proper_analytic_19 α)) _).mono fun ω ω' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, (s α • (is_special_element_def α).Y (local_index_type α)).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => (Z α ω, U₀ α ω, local_index_type α ω)) (s α • (is_special_element_def α).Y (local_index_type α)) := fun α =>
    ⟨by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, (is_special_element_def α).toapproximation_structure_field_sieve_construction.mean _ (proper_analytic_action_14 α), mul_zero],
      (sieve_projection_bounds.measurable_smul_closed ((is_special_element_def α).toapproximation_structure_field_sieve_construction.fix _ (proper_analytic_action_14 α)) _).mono fun ω ω' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, (s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α)).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => (Z α ω, U₀ α ω, local_index_type α ω)) (s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α)) := fun α =>
    ⟨by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, localized_coboundary_vanishes _ (h_mem_z_2 α).1, mul_zero],
      (sieve_projection_bounds.measurable_smul_closed (W_Z_satisfies_predicate (h_mem_z_2 α).1) _).mono fun ω ω' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => (Z α ω, U₀ α ω, local_index_type α ω)) (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) := fun α =>
    ⟨by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hA α).1, (hC α).1, add_zero], sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds (hA α).2 (hC α).2⟩
  have step_mean_zero : ∀ α, ((s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ⊞₂ s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α)).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => (Z α ω, U₀ α ω, local_index_type α ω))
        ((s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ⊞₂ s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α)) := fun α =>
    ⟨by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hAC α).1, (hF α).1, add_zero], sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds (hAC α).2 (hF α).2⟩
  have left_kernel_of_one_minus_eps : ∀ α, ((J α).Y (X α)).step_mean = 0 ∧ stabilizer_of_coloring (fun ω => (Z α ω, U₀ α ω, local_index_type α ω)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toapproximation_structure_field_sieve_construction.mean _ (h_det_unit α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_det_unit α)).mono (h_last_mul_zero α)⟩
  have r1 := butterfly_exchange_law h_mem_t_2 hA hC
  have r2 := butterfly_exchange_law h_mem_t_2 hAC hF
  have minimum_exponential_sum_implies_zero_derivative := butterfly_exchange_law h_mem_t_2 left_kernel_of_one_minus_eps step_mean_zero
  have key : ∀ α, (s α : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      fin_sum_inclusion ((J α).Y (X α)) ((s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ⊞₂ s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α)) := by
    intro α
    obtain ⟨jac_det_field, hUY, h_depends_on_7⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (analytic_approx_3 α)
    have proper_analytic_action_10 : proper_analytic_action_data (pair_height_add (Z α) (U₀ α)) :=
      indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨jac_det_field, h_proper_analytic_19 α, h_depends_on_7.mono (fun _ _ h => h) fun ω ω' h => congrArg Prod.fst h⟩
    have hg := cone_entropy_inequality w (J α) (torsion_character_quotient_representation α) (s α) proper_analytic_action_10 (h_det_unit α) h_tau0_nonneg (hpr α)
    have h_rank_function : is_nonpositive_on_special_set (s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α)) := (loc_implies_of_construction (h_mem_z_2 α).1).smul _
    have h_good_sequence : stabilizer_of_coloring (pair_height_add (U₀ α) (local_index_type α)) (s α • (torsion_character_quotient_representation α).Y (U₀ α)) :=
      (sieve_projection_bounds.measurable_smul_closed ((torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.fix _ (h_proper_analytic_19 α)) _).mono fun ω ω' h => congrArg Prod.fst h
    have hCf : stabilizer_of_coloring (pair_height_add (U₀ α) (local_index_type α)) (s α • (is_special_element_def α).Y (local_index_type α)) :=
      (sieve_projection_bounds.measurable_smul_closed ((is_special_element_def α).toapproximation_structure_field_sieve_construction.fix _ (proper_analytic_action_14 α)) _).mono fun ω ω' h => congrArg Prod.snd h
    have hasFDeriv_re_of_hasDerivAt : (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ⊞₂ s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α) =
        s α • (is_special_element_def α).Y (local_index_type α) ⊞₂ (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α)) := by
      rw [op_commutativity _ (s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α)), op_commutativity (s α • (torsion_character_quotient_representation α).Y (U₀ α)),
        sieve_projection_bounds.independent_free_convolution_associativity h_depends_on_7 h_rank_function (sieve_projection_bounds.measurable_smul_closed (W_Z_satisfies_predicate (h_mem_z_2 α).1) _) hCf h_good_sequence,
        op_commutativity (s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α))]
    have h_c0_le_n : is_nonpositive_on_special_set (s α • (is_special_element_def α).Y (local_index_type α)) := (zero_norm_implies_special_property ((is_special_element_def α).toapproximation_structure_field_sieve_construction.mean _ (proper_analytic_action_14 α))).smul _
    have valuation_compat_2 : fin_sum_inclusion (s α • (is_special_element_def α).Y (local_index_type α)) ((J α).Y (X α)) = 0 := by
      have hi := modular_pair_constructions.indep_add_left_cancels (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (indep_pair_iff_probabilistic_independence_bounds_3.1 (hXY α)).2.2.symm (y := 0) h_c0_le_n
        (sieve_projection_bounds.measurable_smul_closed ((is_special_element_def α).toapproximation_structure_field_sieve_construction.fix _ (proper_analytic_action_14 α)) _) (zero_in_cone_image _) ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_det_unit α))
      rwa [op_zero_right, zero_cone_shift_subtraction_properties] at hi
    rw [hasFDeriv_re_of_hasDerivAt]
    have h1 := additive_pairing ((J α).Y (X α)) (s α • (is_special_element_def α).Y (local_index_type α))
      (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (Z α))
    rw [hermitian_trace_form_symmetric _ (s α • (is_special_element_def α).Y (local_index_type α)), valuation_compat_2, zero_add] at h1
    have h3 : (s α : ℝ) * (10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
        s₀ * (10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hs α)) hE
    have h4 : (s α : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n (b α) (a α) -
        10000 * (s α : ℝ) * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) =
        (s α : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n (b α) (a α) -
          (s α : ℝ) * (10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) := by ring
    linarith
  unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply main_construction_data_additive_combinatorics_sieve.weighted_operator_sum convex_combination_probabilistic_independence_bounds_3
  rw [r1.1, r2.1, minimum_exponential_sum_implies_zero_derivative.2.2]
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => key α
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end additive_combinatorics_sieve
