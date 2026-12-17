module
public import Proofs.independent_family_cones
public import Proofs.spectral_sum_lower_bound
public import Proofs.inner_product_bounds
public import Proofs.distance_entropy_bounds
public import Proofs.weighted_integral_bounds
public import Proofs.event_probability_bounds
public import Proofs.lipschitz_projection
public import Proofs.finset_sum_pair_ops
public import Proofs.kernel_pair_expansion
public import Proofs.norm_relation_vanishing

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L}
  {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem finset_sum_lipschitz {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} (l : List ι) (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_sum_bound {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact finset_sum_lipschitz _ _ _

private theorem norm_foldr_lower_bound {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} (l : List ι) (z : W.M.F)
    (u : ι → W.M.F) : (l.map fun i => fin_sum_inclusion z (u i)).sum ≤ fin_sum_inclusion z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (additive_pairing _ _ _)

private theorem norm_finset_sum_lower_bound {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (z : W.M.F) : ∑ i ∈ s, fin_sum_inclusion (u i) z ≤ fin_sum_inclusion (span_of_finset_pairwise s u) z := by
  rw [hermitian_trace_form_symmetric]
  simp_rw [hermitian_trace_form_symmetric (u _) z]
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact norm_foldr_lower_bound _ _ _

private theorem coordwise_disagreement_bound {m : ℕ} (X X' : saturation_set → uniform_ball w.D m) :
    probability_x (fun o => w.twisted_module_map β X o ≠ w.twisted_module_map β X' o) ≤ probability_x (fun o => X o ≠ X' o) :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o h heq => h (by simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map]; rw [heq])

private theorem zero_in_cone_image {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} (Z : saturation_set → Γ) : stabilizer_of_coloring Z (0 : W.M.F) :=
  fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g

theorem main_construction_data_additive_combinatorics_sieve.filter_shifted_sum_distance_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc β (q α) (a α)) (hc : w.supported_by_K_only ≤ sc.T)
    (X X' : ∀ α, saturation_set → uniform_ball w.D (q α)) {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, saturation_set → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : proper_analytic_action_data fun o α => (X α o, W α o))
    (hX' : ∀ α, proper_analytic_action_data (X' α)) (κ : ∀ α, Δ α → 𝓞 L) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, (Fintype.card w.D : ℝ) * basis_repr_max_nat_abs (w.ext_galois_basis β) (κ α d) ≤ τ₀ * q α)
    (hpr : ∀ α, probability_x (fun o => X' α o ≠ w.elementary_row_map β (X α) (fun o => κ α (W α o)) o) ≤ τ₀) :
    dist (w.multi_sieve_apply J X' ⊞₂ gamma_condition w.W (fun o α => W α o)) (w.multi_sieve_apply J X ⊞₂ gamma_condition w.W (fun o α => W α o)) ≤
      Fintype.card σ * (70 * sc.e + 40 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, h_field_cond⟩ := indep_pi_iff.1 hU
  have h_det_unit : ∀ α, proper_analytic_action_data (X α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).1
  have h_unique : ∀ α, proper_analytic_action_data (W α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).2.1
  have h_ratio_le : ∀ α, Indep (X α) (W α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).2.2
  have h_xa_coeff_zero : ∀ α, proper_analytic_action_data (w.elementary_row_map β (X α) (fun o => κ α (W α o))) := fun α =>
    (Indep.apply_equiv_x (h_det_unit α) (h_ratio_le α) fun d => Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis β) (q α) (κ α d))).1
  have hΦ : 0 ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by unfold mutual_info_fano_fintype; positivity
  have h_weight_bounded_2 : mutually_independent W := composition_preserves_property_additive_combinatorics_sieve h_field_cond fun α => Prod.snd
  have h_remaining_2 : gamma_condition w.W (fun o α => W α o) = span_of_finset_pairwise Finset.univ fun α => gamma_condition w.W (W α) := by
    have h := injective_family_expansion w.W ⟨(2 : L), two_ne_zero, by norm_num⟩ h_weight_bounded_2 (fun α => (h_unique α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold convex_combination_probabilistic_independence_bounds_3
    refine finite_sum_congruence_scaled_grid_lattice_3 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, is_nonpositive_on_special_set (gamma_condition w.W (W α)) ∧ stabilizer_of_coloring (fun o => (X α o, W α o)) (gamma_condition w.W (W α)) := fun α =>
    ⟨loc_implies_of_construction (h_unique α).1, (W_Z_satisfies_predicate (h_unique α).1).mono fun o o' h => congrArg Prod.snd h⟩
  have left_kernel_of_one_minus_eps : ∀ α, is_nonpositive_on_special_set ((J α).Y (X α)) ∧ stabilizer_of_coloring (fun o => (X α o, W α o)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toapproximation_structure_field_sieve_construction.valid_implies_well_formed _ (h_det_unit α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_det_unit α)).mono fun o o' h => congrArg Prod.fst h⟩
  have h_step_mean : ∀ α, is_nonpositive_on_special_set ((J α).Y (w.elementary_row_map β (X α) (fun o => κ α (W α o)))) ∧
      stabilizer_of_coloring (fun o => (X α o, W α o)) ((J α).Y (w.elementary_row_map β (X α) (fun o => κ α (W α o)))) := fun α =>
    ⟨(J α).toapproximation_structure_field_sieve_construction.valid_implies_well_formed _ (h_xa_coeff_zero α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_xa_coeff_zero α)).mono fun o o' h => by
      have h1 : X α o = X α o' := congrArg Prod.fst h
      have h2 : W α o = W α o' := congrArg Prod.snd h
      simp only [main_construction_data_additive_combinatorics_sieve.elementary_row_map, h1, h2]⟩
  have height_zero_real := butterfly_exchange_law (h := w.tomasking_structure) h_field_cond left_kernel_of_one_minus_eps hF
  have r1 := butterfly_exchange_law (h := w.tomasking_structure) h_field_cond h_step_mean hF
  calc dist (w.multi_sieve_apply J X' ⊞₂ gamma_condition w.W (fun o α => W α o)) (w.multi_sieve_apply J X ⊞₂ gamma_condition w.W (fun o α => W α o))
      ≤ dist (w.multi_sieve_apply J X' ⊞₂ gamma_condition w.W (fun o α => W α o))
          (w.multi_sieve_apply J (fun α => w.elementary_row_map β (X α) (fun o => κ α (W α o))) ⊞₂ gamma_condition w.W (fun o α => W α o)) +
        dist (w.multi_sieve_apply J (fun α => w.elementary_row_map β (X α) (fun o => κ α (W α o))) ⊞₂ gamma_condition w.W (fun o α => W α o))
          (w.multi_sieve_apply J X ⊞₂ gamma_condition w.W (fun o α => W α o)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
        refine (dist_finset_sum_bound _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w (J α) hc (J α) (hX' α) (h_xa_coeff_zero α) h_tau0_nonneg
          ((coordwise_disagreement_bound w _ _).trans (hpr α))
      · rw [h_remaining_2]
        unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
        rw [height_zero_real.1, r1.1]
        refine (dist_finset_sum_bound _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((entropy_upper_bound_log_card (h_unique α).1).trans (hΔ α)).trans sc.t_upper_bound
        exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 w (J α) hc (h_det_unit α) (h_unique α).1 (h_ratio_le α) hH (κ α) h_tau0_nonneg (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem main_construction_data_additive_combinatorics_sieve.dist_bound_similar_configurations {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc β (q α) (a α)) (hc : w.supported_by_K_only ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, saturation_set → uniform_ball w.D (q α)) (hX : ∀ α, proper_analytic_action_data (X α))
    (hX' : ∀ α, proper_analytic_action_data (X' α)) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4) (hpr : ∀ α, probability_x (fun o => X α o ≠ X' α o) ≤ τ₀) :
    dist (w.weighted_operator_sum J s X) (w.weighted_operator_sum J s X') ≤
      Fintype.card σ * s₀ * (20 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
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
        have h1 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w (J α) hc (J α) (hX α) (hX' α) h_tau0_nonneg
          ((coordwise_disagreement_bound w _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem main_construction_data_additive_combinatorics_sieve.lower_bound_evaluation_at_basis {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc β (q α) (a α)) (hc : w.supported_by_K_only ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (hX : ∀ α, proper_analytic_action_data (X α))
    (B : partition_block) (hB : p_adic_norm_formula (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * single_weight_integral_sum sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      fin_sum_inclusion (w.weighted_operator_sum J s X) (B.neg_2 w.W) := by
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
    _ ≤ ∑ α, fin_sum_inclusion (s α • (J α).Y (X α)) (B.neg_2 w.W) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [inner_smul_left_nnreal]
        have h1 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_b w (J α) hc (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem main_construction_data_additive_combinatorics_sieve.valuation_of_sum_lower_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc β (q α) (a α)) (hc : w.supported_by_K_only ≤ sc.T)
    (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (hX : ∀ α, proper_analytic_action_data (X α)) {Δ : Type} (Z : saturation_set → Δ) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ fin_sum_inclusion (w.multi_sieve_apply J X) (gamma_condition w.W Z) := by
  unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
  refine le_trans ?_ (norm_finset_sum_lower_bound _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w (J α) hc (hX α) one_point_weighted_sum_probabilistic_independence_bounds hH

theorem main_construction_data_additive_combinatorics_sieve.lower_bound_sum_of_products {b a c : σ → ℕ → ℝ → ℝ≥0} {exponent_bound dehydrate_polynomial : σ → ℕ} [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (dehydrate_polynomial α)]
    (J : ∀ α, w.field_sieve_data sc β (q α) (b α)) (hc : w.supported_by_K_only ≤ sc.T) (torsion_character_quotient_representation : ∀ α, w.field_sieve_data sc β (exponent_bound α) (a α))
    (is_special_element_def : ∀ α, w.field_sieve_data sc β (dehydrate_polynomial α) (c α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    (X Z : ∀ α, saturation_set → uniform_ball w.D (q α)) (U₀ : ∀ α, saturation_set → uniform_ball w.D (exponent_bound α)) (local_index_type : ∀ α, saturation_set → uniform_ball w.D (dehydrate_polynomial α))
    (hU : proper_analytic_action_data fun o α => (Z α o, U₀ α o, local_index_type α o))
    (h_last_mul_zero : ∀ α, measurable_wrt (X α) (fun o => (Z α o, U₀ α o, local_index_type α o))) (hXY : ∀ α, proper_analytic_action_data (pair_height_add (X α) (local_index_type α)))
    {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (hpr : ∀ α, probability_x (fun o => w.twisted_module_map β (X α) o ≠ w.twisted_module_map β (Z α) o + w.twisted_module_map β (U₀ α) o) ≤ τ₀) :
    ∑ α, (s α : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      fin_sum_inclusion (w.multi_sieve_apply J X) ((w.weighted_operator_sum torsion_character_quotient_representation s U₀ ⊞₂ w.weighted_operator_sum is_special_element_def s local_index_type) ⊞₂ convex_combination_probabilistic_independence_bounds_3 w.W Z s) := by
  haveI : w.W.IsDense := w.tomasking_structure.toExt.is_dense_field_ext
  obtain ⟨analytic_approx_3, h_mem_t_2⟩ := indep_pi_iff.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.chain_edge_lengths_positive
    unfold mutual_info_fano_fintype
    positivity
  have height_product_bound_height_invariance_and_dependence : ∀ x y : w.W.M.F, is_nonpositive_on_special_set x → is_nonpositive_on_special_set y → is_nonpositive_on_special_set (x ⊞₂ y) := (additive_combinatorics_sieve.Field.Ext.norm_add_nonneg_smul w.tomasking_structure.toExt).2.1
  have h_det_unit : ∀ α, proper_analytic_action_data (X α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hXY α)).1
  have h_mem_z_2 : ∀ α, proper_analytic_action_data (Z α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (analytic_approx_3 α)).1
  have h_proper_analytic_19 : ∀ α, proper_analytic_action_data (U₀ α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 (analytic_approx_3 α)).2.1).1
  have proper_analytic_action_14 : ∀ α, proper_analytic_action_data (local_index_type α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 (analytic_approx_3 α)).2.1).2.1
  have hA : ∀ α, is_nonpositive_on_special_set (s α • (torsion_character_quotient_representation α).Y (U₀ α)) ∧
      stabilizer_of_coloring (fun o => (Z α o, U₀ α o, local_index_type α o)) (s α • (torsion_character_quotient_representation α).Y (U₀ α)) := fun α =>
    ⟨((torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.valid_implies_well_formed _ (h_proper_analytic_19 α)).smul _,
      (sieve_projection_bounds.measurable_smul_closed ((torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.fix _ (h_proper_analytic_19 α)) _).mono fun o o' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, is_nonpositive_on_special_set (s α • (is_special_element_def α).Y (local_index_type α)) ∧
      stabilizer_of_coloring (fun o => (Z α o, U₀ α o, local_index_type α o)) (s α • (is_special_element_def α).Y (local_index_type α)) := fun α =>
    ⟨((is_special_element_def α).toapproximation_structure_field_sieve_construction.valid_implies_well_formed _ (proper_analytic_action_14 α)).smul _,
      (sieve_projection_bounds.measurable_smul_closed ((is_special_element_def α).toapproximation_structure_field_sieve_construction.fix _ (proper_analytic_action_14 α)) _).mono fun o o' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, is_nonpositive_on_special_set (s α • gamma_condition w.W (Z α)) ∧
      stabilizer_of_coloring (fun o => (Z α o, U₀ α o, local_index_type α o)) (s α • gamma_condition w.W (Z α)) := fun α =>
    ⟨(loc_implies_of_construction (h_mem_z_2 α).1).smul _,
      (sieve_projection_bounds.measurable_smul_closed (W_Z_satisfies_predicate (h_mem_z_2 α).1) _).mono fun o o' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, is_nonpositive_on_special_set (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ∧
      stabilizer_of_coloring (fun o => (Z α o, U₀ α o, local_index_type α o)) (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) := fun α =>
    ⟨height_product_bound_height_invariance_and_dependence _ _ (hA α).1 (hC α).1, sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds (hA α).2 (hC α).2⟩
  have step_mean_zero : ∀ α, is_nonpositive_on_special_set ((s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ⊞₂ s α • gamma_condition w.W (Z α)) ∧
      stabilizer_of_coloring (fun o => (Z α o, U₀ α o, local_index_type α o))
        ((s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ⊞₂ s α • gamma_condition w.W (Z α)) := fun α =>
    ⟨height_product_bound_height_invariance_and_dependence _ _ (hAC α).1 (hF α).1, sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds (hAC α).2 (hF α).2⟩
  have left_kernel_of_one_minus_eps : ∀ α, is_nonpositive_on_special_set ((J α).Y (X α)) ∧ stabilizer_of_coloring (fun o => (Z α o, U₀ α o, local_index_type α o)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toapproximation_structure_field_sieve_construction.valid_implies_well_formed _ (h_det_unit α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_det_unit α)).mono (h_last_mul_zero α)⟩
  have r1 := butterfly_exchange_law (h := w.tomasking_structure) h_mem_t_2 hA hC
  have r2 := butterfly_exchange_law (h := w.tomasking_structure) h_mem_t_2 hAC hF
  have minimum_exponential_sum_implies_zero_derivative := butterfly_exchange_law (h := w.tomasking_structure) h_mem_t_2 left_kernel_of_one_minus_eps step_mean_zero
  have key : ∀ α, (s α : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      fin_sum_inclusion ((J α).Y (X α)) ((s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ⊞₂ s α • gamma_condition w.W (Z α)) := by
    intro α
    obtain ⟨jac_det_field, hUY, h_depends_on_7⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (analytic_approx_3 α)
    have proper_analytic_action_10 : proper_analytic_action_data (pair_height_add (Z α) (U₀ α)) :=
      indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨jac_det_field, h_proper_analytic_19 α, h_depends_on_7.mono (fun _ _ h => h) fun o o' h => congrArg Prod.fst h⟩
    have hg := cone_entropy_inequality w (J α) hc (torsion_character_quotient_representation α) (s α) proper_analytic_action_10 (h_det_unit α) h_tau0_nonneg (hpr α)
    have h_rank_function : is_nonpositive_on_special_set (s α • gamma_condition w.W (Z α)) := (loc_implies_of_construction (h_mem_z_2 α).1).smul _
    have h_good_sequence : stabilizer_of_coloring (pair_height_add (U₀ α) (local_index_type α)) (s α • (torsion_character_quotient_representation α).Y (U₀ α)) :=
      (sieve_projection_bounds.measurable_smul_closed ((torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.fix _ (h_proper_analytic_19 α)) _).mono fun o o' h => congrArg Prod.fst h
    have hCf : stabilizer_of_coloring (pair_height_add (U₀ α) (local_index_type α)) (s α • (is_special_element_def α).Y (local_index_type α)) :=
      (sieve_projection_bounds.measurable_smul_closed ((is_special_element_def α).toapproximation_structure_field_sieve_construction.fix _ (proper_analytic_action_14 α)) _).mono fun o o' h => congrArg Prod.snd h
    have hasFDeriv_re_of_hasDerivAt : (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • (is_special_element_def α).Y (local_index_type α)) ⊞₂ s α • gamma_condition w.W (Z α) =
        s α • (is_special_element_def α).Y (local_index_type α) ⊞₂ (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • gamma_condition w.W (Z α)) := by
      rw [op_commutativity _ (s α • gamma_condition w.W (Z α)), op_commutativity (s α • (torsion_character_quotient_representation α).Y (U₀ α)),
        sieve_projection_bounds.independent_free_convolution_associativity h_depends_on_7 h_rank_function (sieve_projection_bounds.measurable_smul_closed (W_Z_satisfies_predicate (h_mem_z_2 α).1) _) hCf h_good_sequence,
        op_commutativity (s α • gamma_condition w.W (Z α))]
    have h_c0_le_n : is_nonpositive_on_special_set (s α • (is_special_element_def α).Y (local_index_type α)) := ((is_special_element_def α).toapproximation_structure_field_sieve_construction.valid_implies_well_formed _ (proper_analytic_action_14 α)).smul _
    have valuation_compat_2 : fin_sum_inclusion (s α • (is_special_element_def α).Y (local_index_type α)) ((J α).Y (X α)) = 0 := by
      have hi := modular_pair_constructions.indep_add_left_cancels (W := w.W) (indep_pair_iff_probabilistic_independence_bounds_3.1 (hXY α)).2.2.symm (y := 0) h_c0_le_n
        (sieve_projection_bounds.measurable_smul_closed ((is_special_element_def α).toapproximation_structure_field_sieve_construction.fix _ (proper_analytic_action_14 α)) _) (zero_in_cone_image _) ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_det_unit α))
      rwa [op_zero_right, zero_cone_shift_subtraction_properties] at hi
    rw [hasFDeriv_re_of_hasDerivAt]
    have h1 := additive_pairing ((J α).Y (X α)) (s α • (is_special_element_def α).Y (local_index_type α))
      (s α • (torsion_character_quotient_representation α).Y (U₀ α) ⊞₂ s α • gamma_condition w.W (Z α))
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

end additive_combinatorics_sieve.Field.field_galois_approximation
