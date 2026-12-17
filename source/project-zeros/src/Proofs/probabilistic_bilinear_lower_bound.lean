module

public import Proofs.independent_bilinear_bounds
public import Proofs.convex_sum_pairing_bounds
public import Proofs.weak_dependence_telescoping

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem probabilistic_lower_bound (hI : isometry_on_units A) (ℓ : Nat.Primes) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ symplectic_preserves_det h_cutoff_contra gamma_family h_integral_valuation_lift h_gamma_equivariant : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (symplectic_preserves_det α)]
    [∀ α, Fintype (h_cutoff_contra α)] [∀ α, Fintype (gamma_family α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, product_finite_type → Γ₁ α) (Y₀ : ∀ α, product_finite_type → Γ₂ α) (X : ∀ α, product_finite_type → symplectic_preserves_det α) (Y' : ∀ α, product_finite_type → h_cutoff_contra α)
    (Rx : ∀ α, product_finite_type → gamma_family α) (C : ∀ α, product_finite_type → h_integral_valuation_lift α) (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo : ∀ α, product_finite_type → h_gamma_equivariant α) (G : product_finite_type → Θ)
    (hU : uniform_random_variable (shifted_pair (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, measurable_wrt (C α) (shifted_pair (X'' α) (Y₀ α))) (h_coeff_bound_8 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, uniform_random_variable (shifted_pair (X α) (Y' α))) (h_elliptic_relation : ∀ α, measurable_wrt (shifted_pair (X α) (Y' α)) (shifted_pair (X'' α) (Y₀ α)))
    (h_y2_eq_x2_cubic : ∀ α, measurable_wrt (shifted_pair (X'' α) (Y₀ α)) (shifted_pair (X α) (Y' α))) (h_proper_analytic_38 : ∀ α, measurable_wrt (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X'' α) (C α)))
      (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Y' α))) ≤ φ)
    {y : A.M.F} (hy0 : y.step_mean = 0) (hy : stabilizer_of_coloring (fun ω α => X α ω) y) {o : ℝ} (h_o_nonneg : 0 ≤ o)
    (ho : ∀ α, -o ≤ inner_product_form y (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (C α))) {r : A.M.F} (hr0 : r.step_mean = 0) (hr : stabilizer_of_coloring G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (A.pl ℓ).b y ((A.pl ℓ).base_point (matrix_patch A.toadmissible_structure_entropy_decomposition_determinant X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        norm_from_origin y * (Fintype.card σ * s₀ * φ) ≤
      (A.pl ℓ).b y ((A.pl ℓ).base_point (matrix_patch A.toadmissible_structure_entropy_decomposition_determinant (fun α => shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Rx α)) s ⊞₂ r)) := by
  set T : ∀ α, product_finite_type → (Γ₁ α × Γ₂ α) × gamma_family α := fun α => shifted_pair (shifted_pair (X'' α) (Y₀ α)) (Rx α) with ht_def
  have hU' : uniform_random_variable (shifted_pair (fun ω α => T α ω) G) := hU
  obtain ⟨h_mem_filter, -, h_ideal_gen_prop⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU'
  obtain ⟨h_alpha_eq, h_mem_t_2⟩ := indep_pi_iff.1 h_mem_filter
  have h_ae_linear := eval_indep_distinct_vars hU'
  have indep_shifted_pair_7 : ∀ α, Indep (shifted_pair (X'' α) (Y₀ α)) (Rx α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (h_alpha_eq α)).2.2
  have eval_mv_poly_times_discriminant_power : ∀ α, measurable_wrt (shifted_pair (X'' α) (Y₀ α)) (T α) := fun α => independent_family_measure.indep_left _ _
  have measurable_relation : ∀ α, measurable_wrt (Rx α) (T α) := fun α => independent_family_measure.indep_right _ _
  have h_measurable_wrt_11 : ∀ α, measurable_wrt (X'' α) (T α) := fun α => relation_transitivity_componentwise_independence_bounds (independent_family_measure.indep_left _ _) (eval_mv_poly_times_discriminant_power α)
  have const_in_poly_filtration : ∀ α, measurable_wrt (C α) (T α) := fun α => relation_transitivity_componentwise_independence_bounds (hC α) (eval_mv_poly_times_discriminant_power α)
  have measurable_shifted_7 : ∀ α, measurable_wrt (X α) (shifted_pair (X'' α) (Y₀ α)) :=
    fun α => relation_transitivity_componentwise_independence_bounds (independent_family_measure.indep_left _ _) (h_elliptic_relation α)
  have measurable_shifted_pair_3 : ∀ α, measurable_wrt (Y' α) (shifted_pair (X'' α) (Y₀ α)) :=
    fun α => relation_transitivity_componentwise_independence_bounds (independent_family_measure.indep_right _ _) (h_elliptic_relation α)
  have var_in_poly_filtration : ∀ α, measurable_wrt (X α) (T α) := fun α => relation_transitivity_componentwise_independence_bounds (measurable_shifted_7 α) (eval_mv_poly_times_discriminant_power α)
  have h_stabilizer_fixed_pt_6 : ∀ α, measurable_wrt (Y' α) (T α) := fun α => relation_transitivity_componentwise_independence_bounds (measurable_shifted_pair_3 α) (eval_mv_poly_times_discriminant_power α)
  have measurable_wrt_t : ∀ α, measurable_wrt (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (T α) := fun α => relation_transitivity_componentwise_independence_bounds (h_proper_analytic_38 α) (var_in_poly_filtration α)
  have h_meas_wrt_2 : ∀ α, measurable_wrt (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (shifted_pair (X'' α) (Y₀ α)) := fun α => relation_transitivity_componentwise_independence_bounds (h_proper_analytic_38 α) (measurable_shifted_7 α)
  have hL : ∀ α, Loc (T α) := fun α => (h_alpha_eq α).1
  have i₁ : ∀ α, Indep (C α) (shifted_pair (X'' α) (shifted_pair (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_of_indep_prod (h_coeff_bound_8 α) ((h_ae_linear α).mono (weak_dependence_of_pair (const_in_poly_filtration α) (h_measurable_wrt_11 α)) (independent_family_measure.indep_self _))
  have indep_pair_2 : ∀ α, Indep (X α) (Y' α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hXY α)).2.2
  have i₃ : ∀ α, Indep (Y' α) (shifted_pair (X α) (shifted_pair (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_of_indep_prod (indep_pair_2 α).symm ((h_ae_linear α).mono (weak_dependence_of_pair (h_stabilizer_fixed_pt_6 α) (var_in_poly_filtration α)) (independent_family_measure.indep_self _))
  have i₄ : ∀ α, Indep (Rx α)
      (shifted_pair (shifted_pair (X'' α) (Y₀ α)) (shifted_pair (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_of_indep_prod (indep_shifted_pair_7 α).symm ((h_ae_linear α).mono (weak_dependence_of_pair (measurable_relation α) (eval_mv_poly_times_discriminant_power α)) (independent_family_measure.indep_self _))

  set a : σ → A.M.F := fun α => s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (X'' α)
  set v : σ → A.M.F := fun α => s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α)
  have ha : ∀ α, a α ∈ {z : A.M.F | z.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} :=
    fun α => scaled_tower_in_set (hL α) (h_measurable_wrt_11 α) (s α)
  have boolean_component_weight : ∀ α, v α ∈ {z : A.M.F | z.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} :=
    fun α => scaled_tower_in_set (hL α) (measurable_wrt_t α) (s α)
  have vars_subset_v : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X'' α) (a α) :=
    fun α => (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate ((hL α).pair_relation_base (h_measurable_wrt_11 α)))
  have hv_le_x : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X α) (v α) :=
    fun α => ((fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate ((hL α).pair_relation_base (measurable_wrt_t α)))).mono (h_proper_analytic_38 α)
  have h_zmod2 : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair (X'' α) (Y₀ α)) (v α) :=
    fun α => ((fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate ((hL α).pair_relation_base (measurable_wrt_t α)))).mono (h_meas_wrt_2 α)
  set ψ : (σ → A.M.F) → ℝ := fun x => (A.pl ℓ).b y ((A.pl ℓ).base_point (span_of_finset_pairwise Finset.univ x ⊞₂ r)) with hψ
  have s₁ := convexity_inequality_multi_coord hI ℓ h_mem_t_2 h_ideal_gen_prop hr hr0 hy0 ha vars_subset_v i₁ const_in_poly_filtration s
  have h_sum_one : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * inner_product_form y (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * inner_product_form y (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → A.M.F := fun α => a α ⊞₂ s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (C α)
  set e : σ → A.M.F := fun α => v α ⊞₂ s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (Y' α)
  have hac : ∀ α, ac α = s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(indep_pair_map_add_and_orthogonal (h_coeff_bound_8 α).symm).1, smul_dist_add]
  have he : ∀ α, e α = s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(indep_pair_map_add_and_orthogonal ((indep_pair_2 α).mono (h_proper_analytic_38 α) (independent_family_measure.indep_self _))).1, smul_dist_add]
  have hK : ∀ α, convex_cone_with_addition {z : A.M.F | z.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} := fun α => zero_in_measurable_set _
  have h_a_over_c_in_z : ∀ α, ac α ∈ {z : A.M.F | z.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (scaled_tower_in_set (hL α) (const_in_poly_filtration α) (s α))
  have hem : ∀ α, e α ∈ {z : A.M.F | z.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z} :=
    fun α => (hK α).box _ (boolean_component_weight α) _ (scaled_tower_in_set (hL α) (h_stabilizer_fixed_pt_6 α) (s α))
  have h_fixed_point_prop : ∀ x : σ → A.M.F, (∀ α, x α ∈ {z : A.M.F | z.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) z}) →
      (span_of_finset_pairwise Finset.univ x ⊞₂ r).step_mean = 0 := fun x hx => by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (zero_in_measurable_set (A := A) (fun ω α => T α ω)).span_of_finset_pairwise (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' h => congrFun h β⟩) |>.1, hr0, add_zero]
  have hdist : dist (span_of_finset_pairwise Finset.univ ac ⊞₂ r) (span_of_finset_pairwise Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (op_lipschitz _ _ _ _).trans ?_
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
  have s₂ := b_joint_lipschitz (A.pl ℓ) hy0 hy0 (h_fixed_point_prop ac h_a_over_c_in_z) (h_fixed_point_prop e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ norm_from_origin y := dist_nonneg
  have s₂' : ψ ac - norm_from_origin y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := multilinear_convexity_bound hI ℓ h_mem_t_2 h_ideal_gen_prop hr hr0 hy0 boolean_component_weight hv_le_x (fun α => independent_family_measure.pair_independent_snd (hXY α)) i₃ h_stabilizer_fixed_pt_6
    (fun α => tower_step_measurable hy var_in_poly_filtration α (independent_family_measure.indep_self _)) s
  have s₄ := convexity_inequality_multi_coord hI ℓ h_mem_t_2 h_ideal_gen_prop hr hr0 hy0 boolean_component_weight h_zmod2 i₄ measurable_relation s
  have inner_product_sum_zero : ∑ α, (s α : ℝ) * inner_product_form y (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [(indep_conditional_expectation_orthogonality (i₄ α).symm (tower_step_measurable hy var_in_poly_filtration α (measurable_shifted_7 α))).2, mul_zero]
  have multi_index_state_construction : (fun α => v α ⊞₂ s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (Rx α)) =
      fun α => s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(indep_pair_map_add_and_orthogonal ((indep_shifted_pair_7 α).mono (h_meas_wrt_2 α) (independent_family_measure.indep_self _))).1, smul_dist_add]
  rw [multi_index_state_construction, inner_product_sum_zero, add_zero] at s₄
  have matrix_patch_eq_sum : matrix_patch A.toadmissible_structure_entropy_decomposition_determinant X'' s = span_of_finset_pairwise Finset.univ a := rfl
  have patch_eq : matrix_patch A.toadmissible_structure_entropy_decomposition_determinant (fun α => shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Rx α)) s =
      span_of_finset_pairwise Finset.univ fun α => s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Rx α)) := rfl
  rw [matrix_patch_eq_sum, patch_eq]
  change ψ a - _ - _ ≤ ψ (fun α => s α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * inner_product_form y (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (C α)) ≤ ψ ac := s₁
  have h_psi_le : ψ e ≤ ψ v := s₃
  linarith

end additive_combinatorics_sieve
