module
public import Proofs.bilinear_pairing_vojta
public import Proofs.convex_sum_rearrangement
public import Proofs.coordinate_convexity_inequality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

theorem multisite_bilinear_form_lower_bound (hI : isometry_on_units h) (p : transcendental_witness L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ symplectic_preserves_det h_cutoff_contra gamma_family h_integral_valuation_lift h_gamma_equivariant : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (symplectic_preserves_det α)]
    [∀ α, Fintype (h_cutoff_contra α)] [∀ α, Fintype (gamma_family α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, saturation_set → Γ₁ α) (Y₀ : ∀ α, saturation_set → Γ₂ α) (X : ∀ α, saturation_set → symplectic_preserves_det α) (Y' : ∀ α, saturation_set → h_cutoff_contra α)
    (Rx : ∀ α, saturation_set → gamma_family α) (C : ∀ α, saturation_set → h_integral_valuation_lift α) (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound : ∀ α, saturation_set → h_gamma_equivariant α) (G : saturation_set → Θ)
    (hU : proper_analytic_action_data (pair_height_add (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, measurable_wrt (C α) (pair_height_add (X'' α) (Y₀ α))) (h_coeff_bound_12 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, proper_analytic_action_data (pair_height_add (X α) (Y' α))) (h_elliptic_relation : ∀ α, measurable_wrt (pair_height_add (X α) (Y' α)) (pair_height_add (X'' α) (Y₀ α)))
    (h_y2_eq_x2_cubic : ∀ α, measurable_wrt (pair_height_add (X'' α) (Y₀ α)) (pair_height_add (X α) (Y' α))) (h_proper_analytic_20 : ∀ α, measurable_wrt (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (gamma_condition h.W (pair_height_add (X'' α) (C α))) (gamma_condition h.W (pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (Y' α))) ≤ φ)
    {y : h.W.M.F} (hy0 : is_nonpositive_on_special_set y) (hy : stabilizer_of_coloring (fun ω α => X α ω) y) {o : ℝ} (h_o_nonneg : 0 ≤ o)
    (ho : ∀ α, -o ≤ fin_sum_inclusion y (gamma_condition h.W (C α))) {r : h.W.M.F} (hr0 : is_nonpositive_on_special_set r) (hr : stabilizer_of_coloring G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 h.W X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        p_adic_norm_formula y * (Fintype.card σ * s₀ * φ) ≤
      (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 h.W (fun α => pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (Rx α)) s ⊞₂ r)) := by
  haveI : h.W.IsDense := h.toExt.is_dense_field_ext
  set T : ∀ α, saturation_set → (Γ₁ α × Γ₂ α) × gamma_family α := fun α => pair_height_add (pair_height_add (X'' α) (Y₀ α)) (Rx α) with ht_def
  have hU' : proper_analytic_action_data (pair_height_add (fun ω α => T α ω) G) := hU
  obtain ⟨h_mem_filter, -, h_ideal_gen_prop⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU'
  obtain ⟨h_alpha_eq_2, h_mem_t⟩ := indep_pi_iff.1 h_mem_filter
  have h_ae_linear := eval_indep_distinct_vars hU'
  have indep_shifted_pair_6 : ∀ α, Indep (pair_height_add (X'' α) (Y₀ α)) (Rx α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (h_alpha_eq_2 α)).2.2
  have eval_mv_poly_times_discriminant_power : ∀ α, measurable_wrt (pair_height_add (X'' α) (Y₀ α)) (T α) := fun α => independent_family_measure.array_satisfies_property_with_shift _ _
  have measurable_relation : ∀ α, measurable_wrt (Rx α) (T α) := fun α => independent_family_measure.Z_satisfies_property_with_shift _ _
  have h_measurable_wrt_7 : ∀ α, measurable_wrt (X'' α) (T α) := fun α => measurable_transitivity (independent_family_measure.array_satisfies_property_with_shift _ _) (eval_mv_poly_times_discriminant_power α)
  have const_in_poly_filtration : ∀ α, measurable_wrt (C α) (T α) := fun α => measurable_transitivity (hC α) (eval_mv_poly_times_discriminant_power α)
  have measurable_shifted_4 : ∀ α, measurable_wrt (X α) (pair_height_add (X'' α) (Y₀ α)) :=
    fun α => measurable_transitivity (independent_family_measure.array_satisfies_property_with_shift _ _) (h_elliptic_relation α)
  have measurable_shifted_pair_2 : ∀ α, measurable_wrt (Y' α) (pair_height_add (X'' α) (Y₀ α)) :=
    fun α => measurable_transitivity (independent_family_measure.Z_satisfies_property_with_shift _ _) (h_elliptic_relation α)
  have var_in_poly_filtration : ∀ α, measurable_wrt (X α) (T α) := fun α => measurable_transitivity (measurable_shifted_4 α) (eval_mv_poly_times_discriminant_power α)
  have h_stabilizer_fixed_pt_4 : ∀ α, measurable_wrt (Y' α) (T α) := fun α => measurable_transitivity (measurable_shifted_pair_2 α) (eval_mv_poly_times_discriminant_power α)
  have measurable_wrt_t : ∀ α, measurable_wrt (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (T α) := fun α => measurable_transitivity (h_proper_analytic_20 α) (var_in_poly_filtration α)
  have h_meas_wrt_4 : ∀ α, measurable_wrt (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (pair_height_add (X'' α) (Y₀ α)) := fun α => measurable_transitivity (h_proper_analytic_20 α) (measurable_shifted_4 α)
  have hL : ∀ α, Loc (T α) := fun α => (h_alpha_eq_2 α).1
  have i₁ : ∀ α, Indep (C α) (pair_height_add (X'' α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_of_indep_prod (h_coeff_bound_12 α) ((h_ae_linear α).mono (indep_pair_transitivity (const_in_poly_filtration α) (h_measurable_wrt_7 α)) (independent_family_measure.Z_independent_of_itself _))
  have indep_pair : ∀ α, Indep (X α) (Y' α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hXY α)).2.2
  have i₃ : ∀ α, Indep (Y' α) (pair_height_add (X α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_of_indep_prod (indep_pair α).symm ((h_ae_linear α).mono (indep_pair_transitivity (h_stabilizer_fixed_pt_4 α) (var_in_poly_filtration α)) (independent_family_measure.Z_independent_of_itself _))
  have i₄ : ∀ α, Indep (Rx α)
      (pair_height_add (pair_height_add (X'' α) (Y₀ α)) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_of_indep_prod (indep_shifted_pair_6 α).symm ((h_ae_linear α).mono (indep_pair_transitivity (measurable_relation α) (eval_mv_poly_times_discriminant_power α)) (independent_family_measure.Z_independent_of_itself _))

  set a : σ → h.W.M.F := fun α => s α • gamma_condition h.W (X'' α)
  set v : σ → h.W.M.F := fun α => s α • gamma_condition h.W (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α)
  have ha : ∀ α, a α ∈ {z : h.W.M.F | is_nonpositive_on_special_set z ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} :=
    fun α => additive_combinatorics_sieve.Field.field_galois_approximation.scaled_tower_in_set (hL α) (h_measurable_wrt_7 α) (s α)
  have boolean_component_weight : ∀ α, v α ∈ {z : h.W.M.F | is_nonpositive_on_special_set z ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} :=
    fun α => additive_combinatorics_sieve.Field.field_galois_approximation.scaled_tower_in_set (hL α) (measurable_wrt_t α) (s α)
  have vars_subset_v : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X'' α) (a α) :=
    fun α => (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate ((hL α).pair_relation_base (h_measurable_wrt_7 α)))
  have hv_le_x : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X α) (v α) :=
    fun α => ((fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate ((hL α).pair_relation_base (measurable_wrt_t α)))).mono (h_proper_analytic_20 α)
  have h_zmod2 : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add (X'' α) (Y₀ α)) (v α) :=
    fun α => ((fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate ((hL α).pair_relation_base (measurable_wrt_t α)))).mono (h_meas_wrt_4 α)
  set ψ : (σ → h.W.M.F) → ℝ := fun x => (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ x ⊞₂ r)) with hψ
  have s₁ := additive_combinatorics_sieve.Field.field_galois_approximation.convexity_inequality_multi_coord hI p h_mem_t h_ideal_gen_prop hr hr0 hy0 ha vars_subset_v i₁ const_in_poly_filtration s
  have h_sum_one : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * fin_sum_inclusion y (gamma_condition h.W (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * fin_sum_inclusion y (gamma_condition h.W (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → h.W.M.F := fun α => a α ⊞₂ s α • gamma_condition h.W (C α)
  set e : σ → h.W.M.F := fun α => v α ⊞₂ s α • gamma_condition h.W (Y' α)
  have hac : ∀ α, ac α = s α • gamma_condition h.W (pair_height_add (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(indep_pair_map_add_and_orthogonal (h_coeff_bound_12 α).symm).1, box_equivariant]
  have he : ∀ α, e α = s α • gamma_condition h.W (pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(indep_pair_map_add_and_orthogonal ((indep_pair α).mono (h_proper_analytic_20 α) (independent_family_measure.Z_independent_of_itself _))).1, box_equivariant]
  have hK : ∀ α, convex_cone_with_addition {z : h.W.M.F | is_nonpositive_on_special_set z ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} := fun α => additive_combinatorics_sieve.Field.field_galois_approximation.zero_in_measurable_set _
  have h_a_over_c_in_z : ∀ α, ac α ∈ {z : h.W.M.F | is_nonpositive_on_special_set z ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (additive_combinatorics_sieve.Field.field_galois_approximation.scaled_tower_in_set (hL α) (const_in_poly_filtration α) (s α))
  have hem : ∀ α, e α ∈ {z : h.W.M.F | is_nonpositive_on_special_set z ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} :=
    fun α => (hK α).box _ (boolean_component_weight α) _ (additive_combinatorics_sieve.Field.field_galois_approximation.scaled_tower_in_set (hL α) (h_stabilizer_fixed_pt_4 α) (s α))
  have h_fixed_point_prop : ∀ x : σ → h.W.M.F, (∀ α, x α ∈ {z : h.W.M.F | is_nonpositive_on_special_set z ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z}) →
      (span_of_finset_pairwise Finset.univ x ⊞₂ r).step_mean = 0 := fun x hx => by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ((additive_combinatorics_sieve.Field.field_galois_approximation.zero_in_measurable_set (h := h) (fun ω α => T α ω)).span_of_finset_pairwise (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' hω => congrFun hω β⟩)).1.step_mean, hr0.step_mean, add_zero]
  have hdist : dist (span_of_finset_pairwise Finset.univ ac ⊞₂ r) (span_of_finset_pairwise Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    have h : ∀ α ∈ Finset.univ, dist (ac α) (e α) ≤ (s₀ : ℝ) * φ := by
      intro α _
      rw [hac, he, normed_smul_metric_space.dist_smul_nnreal]
      have h₀ := dist_nonneg.trans (hφ α)
      exact mul_le_mul (hs α) (hφ α) dist_nonneg s₀.2
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have s₂ := b_joint_lipschitz (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hy0.step_mean hy0.step_mean (h_fixed_point_prop ac h_a_over_c_in_z) (h_fixed_point_prop e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ p_adic_norm_formula y := dist_nonneg
  have s₂' : ψ ac - p_adic_norm_formula y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := additive_combinatorics_sieve.Field.field_galois_approximation.multilinear_convexity_bound hI p h_mem_t h_ideal_gen_prop hr hr0 hy0 boolean_component_weight hv_le_x (fun α => independent_family_measure.pairwise_indep_proj_right (hXY α)) i₃ h_stabilizer_fixed_pt_4
    (fun α => additive_combinatorics_sieve.Field.field_galois_approximation.tower_step_measurable hy var_in_poly_filtration α (independent_family_measure.Z_independent_of_itself _)) s
  have s₄ := additive_combinatorics_sieve.Field.field_galois_approximation.convexity_inequality_multi_coord hI p h_mem_t h_ideal_gen_prop hr hr0 hy0 boolean_component_weight h_zmod2 i₄ measurable_relation s
  have inner_product_sum_zero : ∑ α, (s α : ℝ) * fin_sum_inclusion y (gamma_condition h.W (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hfr := additive_combinatorics_sieve.Field.field_galois_approximation.tower_step_measurable (h := h) (G := G) hy var_in_poly_filtration α (measurable_shifted_4 α)
    have hip := indep_conditional_expectation_orthogonality (W := h.W) (i₄ α).symm hfr
    rw [hip.2, mul_zero]
  have multi_index_state_construction : (fun α => v α ⊞₂ s α • gamma_condition h.W (Rx α)) =
      fun α => s α • gamma_condition h.W (pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(indep_pair_map_add_and_orthogonal ((indep_shifted_pair_6 α).mono (h_meas_wrt_4 α) (independent_family_measure.Z_independent_of_itself _))).1, box_equivariant]
  rw [multi_index_state_construction, inner_product_sum_zero, add_zero] at s₄
  have matrix_patch_eq_sum : convex_combination_probabilistic_independence_bounds_3 h.W X'' s = span_of_finset_pairwise Finset.univ a := rfl
  have patch_eq : convex_combination_probabilistic_independence_bounds_3 h.W (fun α => pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (Rx α)) s =
      span_of_finset_pairwise Finset.univ fun α => s α • gamma_condition h.W (pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (Rx α)) := rfl
  rw [matrix_patch_eq_sum, patch_eq]
  change ψ a - _ - _ ≤ ψ (fun α => s α • gamma_condition h.W (pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * fin_sum_inclusion y (gamma_condition h.W (C α)) ≤ ψ ac := s₁
  have h_psi_le : ψ e ≤ ψ v := s₃
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
