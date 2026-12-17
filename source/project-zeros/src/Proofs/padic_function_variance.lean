module

public import Proofs.modular_form_convolution

import Proofs.admissible_convolution_distribution

import Proofs.symmetric_difference_orthogonality

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem invertible_matrix_invariance {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : multilinear_form_from_evaluations W n (fun α => integral_step_def (g α) E) = multilinear_form_from_evaluations W n E ∧
      multilinear_form_from_evaluations W n E = span_of_finset_pairwise (Finset.range n) fun i => kernel_quotient_path_construction W fun ω α => residual_map p i (E α ω) :=
  ⟨equivalence_of_kernels.full_family_in_kernel (unit_matrix_gives_equiv_extension E hg) hE, full_family_decomposition hE⟩

private theorem additivity_on_independent_split {Γ Δ Θ : Type} {A : product_finite_type → Γ} {C : product_finite_type → Δ} {J : product_finite_type → Θ}
    (hind : Indep A C) (hsplit : kernel_quotient_path_construction W A ⊞₂ kernel_quotient_path_construction W C = kernel_quotient_path_construction W J) {y : W.M.F} (hy : stabilizer_of_coloring A y ∨ stabilizer_of_coloring C y) :
    inner_product_form y (kernel_quotient_path_construction W J) = inner_product_form y (kernel_quotient_path_construction W A) + inner_product_form y (kernel_quotient_path_construction W C) := by
  rw [← hsplit, ← (indep_pair_map_add_and_orthogonal hind).1]
  rcases hy with hy | hy
  · rw [(indep_conditional_expectation_orthogonality hind hy).1, (indep_conditional_expectation_orthogonality hind hy).2, add_zero]
  · rw [(indep_pair_map_add_and_orthogonal hind).1, op_commutativity, ← (indep_pair_map_add_and_orthogonal hind.symm).1, (indep_conditional_expectation_orthogonality hind.symm hy).1,
      (indep_conditional_expectation_orthogonality hind.symm hy).2, zero_add]

theorem p_adic_function_decomposition {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) {B : partition_block}
    (hB : B.Is fun ω α => E α ω) : ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (multilinear_form_from_evaluations W n E) h_dense_subspace ∧
        (is_nonpositive_on_special_set (multilinear_form_from_evaluations W n E) ∧ B.is_pull_family (multilinear_form_from_evaluations W n E)) ∧
      (is_nonpositive_on_special_set h_dense_subspace ∧ B.is_pull_family h_dense_subspace) ∧ (∀ y, B.twisted_all_steps_in_complement W y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W n E) h_dense_subspace y) ∧
      ∀ i < n, ∀ y, stabilizer_of_coloring (fun ω α => tensor_decomposition_constrained p i (E α ω)) y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W n E) h_dense_subspace y := by
  obtain ⟨D⟩ := exp_double_exp_bound (W := W)
  obtain ⟨𝒦, hK'⟩ := existence_of_kernel_family D hE
  have hK := hK'.flat
  have hKN : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (fun ω α => E α ω) x := fun x hx => ⟨hK'.apply_satisfies x hx, hK'.fix x hx⟩
  have h_v_exists_2 := full_family_decomposition (W := W) hE
  have hind : ∀ k ≤ n, Indep (reduce_mod_n k E) (truncation_mod_p_restricted k E) := fun k hk => truncation_independent_of_high hE hk
  have hsplit : ∀ k ≤ n, kernel_quotient_path_construction W (reduce_mod_n k E) ⊞₂ kernel_quotient_path_construction W (truncation_mod_p_restricted k E) = kernel_quotient_path_construction W fun ω α => E α ω :=
      fun k hk => by
    rw [← evaluation_map_identity hk, (indep_pair_map_add_and_orthogonal (hind k hk)).1]
  have left_kernel_of_one_minus_eps : (kernel_quotient_path_construction W fun ω α => E α ω) ∈ 𝒦 := by
    rw [← hsplit 0 (Nat.zero_le _)]; exact hK.box _ (hK'.low (Nat.zero_le _)) _ (hK'.high 0)
  have hlo : ∀ k ∈ Finset.range n, kernel_quotient_path_construction W (reduce_mod_n k E) ∈ 𝒦 := fun k hk => hK'.low
      (Finset.mem_range.1 hk).le
  have hhi : ∀ k ∈ Finset.range n, kernel_quotient_path_construction W (truncation_mod_p_restricted k E) ∈ 𝒦 := fun k _ => hK'.high k
  have hx : multilinear_form_from_evaluations W n E ∈ 𝒦 := h_v_exists_2 ▸ hK.finsum_mem_cone hlo
  have hxc : (span_of_finset_pairwise (Finset.range n) fun k => kernel_quotient_path_construction W (truncation_mod_p_restricted k E)) ∈ 𝒦 := hK.finsum_mem_cone hhi
  have hon : ∀ z ∈ 𝒦, B.is_pull_family z := fun z hz => stabilizer_of_coloring.on (hKN z hz).2 (le_of_eq hB.symm)
  have htop : partition_block.top W B = kernel_quotient_path_construction W fun ω α => E α ω := partition_block.Is.top hB
  have hsum : multilinear_form_from_evaluations W n E ⊞₂ (span_of_finset_pairwise (Finset.range n) fun k => kernel_quotient_path_construction W (truncation_mod_p_restricted k E)) = (n : NNReal) •
      partition_block.top W B := by
    rw [htop]
    refine hK.ext (hK.box _ hx _ hxc) (hK.smul _ _ left_kernel_of_one_minus_eps) fun z hz => ?_
    rw [hK.add _ hx _ hxc _ hz, h_v_exists_2, hK.pairing_finset_sum hz hlo, hK.pairing_finset_sum hz hhi,
      ← Finset.sum_add_distrib, inner_smul_right_normed_cone_structure,
      Finset.sum_congr rfl fun k hk => (hK.add _ (hlo k hk) _ (hhi k hk) _ hz).symm]
    rw [Finset.sum_congr rfl fun k hk => by rw [hsplit k (Finset.mem_range.1 hk).le]]
    simp
  obtain ⟨h_le_two_s_minus_t, hN', h_finite_mem, h_weyl_norm⟩ := decomposition_with_cone_membership ⟨(hKN _ hxc).1, hon _ hxc⟩ (hon _ hx) hsum
  refine ⟨_, h_le_two_s_minus_t, ⟨(hKN _ hx).1, hon _ hx⟩, ⟨hN', h_finite_mem⟩,
    fun y hy => (orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨(hKN _ hx).1, hon _ hx⟩ ⟨hN', h_finite_mem⟩ hy).1, fun i hi y hy => ?_⟩
  have h_deriv_sum_bound : measurable_wrt (fun ω α => tensor_decomposition_constrained p i (E α ω)) fun ω α => E α ω := fun ω ω' e => by
    funext α; exact congrArg (tensor_decomposition_constrained p i) (congrFun e α)
  have h_is_pull_family : B.is_pull_family y := stabilizer_of_coloring.on hy (by unfold partition_block.kernel_refines_block_move; rw [← hB]; exact ker_le_of_equiv h_deriv_sum_bound)
  refine h_weyl_norm y h_is_pull_family ?_
  have heq : ∀ k ∈ Finset.range n, inner_product_form y (partition_block.top W B) = inner_product_form y (kernel_quotient_path_construction W (reduce_mod_n k E)) + inner_product_form y
      (kernel_quotient_path_construction W (truncation_mod_p_restricted k E)) :=
    fun k hk => by
      have main_result_q_submodule_and_formal_series := (Finset.mem_range.1 hk).le
      rw [htop]
      refine additivity_on_independent_split (hind k main_result_q_submodule_and_formal_series) (hsplit k main_result_q_submodule_and_formal_series) ?_
      by_cases hik : k ≤ i
      · exact .inr (stabilizer_of_coloring.mono hy fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      · refine .inl (stabilizer_of_coloring.mono hy fun ω ω' e => funext fun α => ?_)
        rw [← digit_of_reduction (not_le.1 hik) main_result_q_submodule_and_formal_series, show residual_map p k (E α ω) = _ from congrFun e α,
          digit_of_reduction (not_le.1 hik) main_result_q_submodule_and_formal_series]
  have h1 := pairing_finset_sum y (Finset.range n) fun k => kernel_quotient_path_construction W (reduce_mod_n k E)
  have h2 := pairing_finset_sum y (Finset.range n) fun k => kernel_quotient_path_construction W (truncation_mod_p_restricted k E)
  rw [h_v_exists_2]
  calc ((n : NNReal) : ℝ) * inner_product_form y (partition_block.top W B)
      = ∑ k ∈ Finset.range n, (inner_product_form y (kernel_quotient_path_construction W (reduce_mod_n k E)) + inner_product_form y (kernel_quotient_path_construction W (truncation_mod_p_restricted k E))) := by
        rw [← Finset.sum_congr rfl heq]; simp
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

theorem p_adic_lift_bound {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ (n + 1))} (hE : uniform_random_variable fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0)
        (hγ : ∀ α i, measurable_bdd_above_on_Ico p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, stabilizer_of_coloring (integral_step_def (g α) E) (x α))
    (h : ∀ α, corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (n + 1) (integral_step_def (g α) E)) (x α) (digit_weighted_sum D (n + 1) (γ α) (integral_step_def (g α) E)))
        (hp : 3 ≤ p) :
    corner_distance_structure (multilinear_form_from_evaluations W (n + 1) E) (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ fun α =>
      span_of_finset_pairwise (Finset.range (n + 1)) fun i => D.filter_set_def (γ α i) (mod_p_linear_combination i (g α) E)) := by
  have key := inner_product_matrix_transform_extended (D := D) hE hg hγ hx h hp
  convert key using 2
  funext α
  rw [digit_weighted_sum]
  exact finset_sum_congr_modular_pair_constructions fun i hi => by rw [teichmuller_lift_compose_eq _ _ (Finset.mem_range.1 hi)]

theorem embedding_invariance_w_function {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
    {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : stabilizer_of_coloring (fun ω β => E (i β) ω) x) (hy : stabilizer_of_coloring (fun ω β => E (i β) ω) y) :
    corner_distance_structure (multilinear_form_from_evaluations W n E) x y ↔ corner_distance_structure (multilinear_form_from_evaluations W n (E ∘ i)) x y := by
  show shifted_distance_infimum _ x y = 0 ↔ shifted_distance_infimum _ x y = 0
  rw [inner_product_embedding_invariance hE i hx hy]

theorem main_variance_bound_probabilistic_independence_bounds_3 (h : valid_params_probabilistic_independence_bounds p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : measurable_bdd_above_on_Ico p γ)
    {q y : modular_function_space W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (evaluation_norm_bound : ∀ L, uniform_random_variable L → corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (q L) (sup_value D η l j ϱ γ L))
    (ny : ∀ L, uniform_random_variable L → corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (y L) (sup_value D η l j ϱ 0 L))
        {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    norm_from_origin (fibonacci_map_zmod_p p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * log_ratio_expr η) + ∫ μ, (existence_of_quadratic_form_Q C).choose μ (γ μ) ∂inverse_measure_on_Ico p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * log_ratio_expr η) + ∫ μ, (existence_of_quadratic_form_Q C).choose μ (γ μ) ∂inverse_measure_on_Ico p ≤
        norm_from_origin (fibonacci_map_zmod_p p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      corner_distance_structure (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) (fibonacci_map_zmod_p p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • lifted_quadratic_form_pairing D η l j E₁ E₂ ⊞₂ weighted_convolution_mf D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, is_nonpositive_on_special_set (fibonacci_map_zmod_p p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s ⊞₂ t • multilinear_form_from_evaluations W (j + 1) ![E₁, E₂])) :=
  main_variance_bound_probabilistic_independence_bounds_2 hE h hγ hq hy evaluation_norm_bound ny C s

private theorem norm_equality_from_inner_product {x y : W.M.F} (h : norm_from_origin x ≤ norm_from_origin y)
    (h' : norm_from_origin y ^ 2 ≤ inner_product_form x y) : x = y := by
  have hx : 0 ≤ norm_from_origin x := dist_nonneg
  have hd : dist x y ^ 2 ≤ 0 := by simp only [inner_product_form] at h'; nlinarith
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

private theorem scalar_mul_preserves_equivalence {j : ℕ} {G : modular_function_space W j} (hG : Eqv G) (t : ℝ≥0) : Eqv fun L => t • G L :=
  fun g L hL => by rw [smul_comm, hG g L hL]

theorem good_function_structure_probabilistic_independence_bounds.truncation_of_scaled_function (h : valid_params_probabilistic_independence_bounds p η l) {j : ℕ} {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
    {c ϱ : ℝ≥0} (h_kernel_cond : c ≤ ϱ)
    {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : meet_ladder W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h_k_exists_2, hI⟩ := exists_independent_rename (ZMod (p ^ j)) hE.1
  have hP : uniform_random_variable (shifted_pair E E') := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hE, h_k_exists_2, hI.symm⟩
  rw [equiv_map_expansion (scalar_mul_preserves_equivalence hG.output_satisfies.eqv ϱ) c hP]
  obtain ⟨-, -, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hP
  have hK := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) E
  have hpr := projection_properties_probabilistic_independence_bounds_3 hK.1 hK.2 (ϱ • G E' ⊞₂ c • kernel_quotient_path_construction W fun ω => E ω + E' ω)
  cases j with
  | zero =>
    have hz : ∀ {L : product_finite_type → ZMod (p ^ 0)}, uniform_random_variable L → G L = 0 := fun hL => by
      have h := good_function_structure_probabilistic_independence_bounds.sq_norm_eq_integral_sq h hG hL
      rw [Nat.cast_zero, zero_mul] at h
      exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have hA : (fun ω => E ω + E' ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ =>
        Subsingleton.elim _ _
    rw [hA, W_const_eq_zero, hz hE, hz h_k_exists_2, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, op_zero_right]
    have h2 := (projection_properties_probabilistic_independence_bounds_3 hK.1 hK.2 0).2.1
    rw [zero_cone_shift_subtraction_properties] at h2
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2.symm)
  | succ n =>
  set A : product_finite_type → ZMod (p ^ (n + 1)) := fun ω => E ω + E' ω with hA
  have h_le_sup_left : Indep A E := (Indep.rel_update h_k_exists_2 hI.symm fun a => Equiv.addLeft a).2
  have a_lt_bound : Indep A E' := (Indep.rel_update hE hI fun a => Equiv.addRight a).2
  have h_val_bound_6 : uniform_random_variable A := (Indep.rel_update hE hI fun a => Equiv.addRight a).1
  have hfix : ∀ {Γ : Type} (Z : product_finite_type → Γ), _ := fun {Γ} Z => (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1
  have stabilizer_fixed_point_8 : ∀ {L : product_finite_type → ZMod (p ^ (n + 1))}, uniform_random_variable L → stabilizer_of_coloring L (G L) := fun hL =>
      Eqv.span_implies hG.output_satisfies.eqv hL
  have g_le_n : ∀ {L : product_finite_type → ZMod (p ^ (n + 1))}, uniform_random_variable L → is_nonpositive_on_special_set (G L) := fun hL => hG.output_satisfies.apply_satisfies _ hL
  have h_analytic_4 : stabilizer_of_coloring A (c • kernel_quotient_path_construction W A) := (hfix A).smul c _ (W_Z_satisfies_predicate h_val_bound_6.1)
  have hu : stabilizer_of_coloring E (c • G E) := (hfix E).smul c _ (stabilizer_fixed_point_8 hE)
  set z := ϱ • G E' ⊞₂ c • kernel_quotient_path_construction W A with hz
  show proj {y | stabilizer_of_coloring E y} z = c • G E
  set m := proj {y : W.M.F | stabilizer_of_coloring E y} z
  have hnm : norm_from_origin m ^ 2 ≤ norm_from_origin (c • G E) * norm_from_origin m := by
    rw [← hpr.2.1, hz, op_commutativity]; exact good_function_structure_probabilistic_independence_bounds.norm_bound_on_support_probabilistic_independence_bounds hP h hG h_kernel_cond hpr.1
  have h1 : norm_from_origin m ≤ norm_from_origin (c • G E) := by
    by_contra hlt
    have h0 : 0 ≤ norm_from_origin (c • G E) := dist_nonneg
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) (h0.trans_lt (not_le.1 hlt))]
  have hX : ϱ • G E' = (ϱ - c) • G E' ⊞₂ c • G E' := by rw [op_smul_add, tsub_add_cancel_of_le h_kernel_cond]
  have h_exp_decay_bound : is_nonpositive_on_special_set ((ϱ - c) • G E' ⊞₂ c • G E') := by rw [← hX]; exact is_nonpositive_on_special_set.smul (g_le_n h_k_exists_2) ϱ
  have h_final_property_2 := (pythagorean_indep_families a_lt_bound.symm (is_nonpositive_on_special_set.smul (g_le_n h_k_exists_2) (ϱ - c)) (is_nonpositive_on_special_set.smul (g_le_n h_k_exists_2) c) h_exp_decay_bound
    ((hfix E').smul _ _ (stabilizer_fixed_point_8 h_k_exists_2)) ((hfix E').smul _ _ (stabilizer_fixed_point_8 h_k_exists_2)) (hfix A).zero h_analytic_4).2.2
  rw [op_zero_right, op_commutativity 0, op_zero_right] at h_final_property_2
  have hneg : (fun ω => E ω + -A ω) = fun ω =>
      (((-1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E' ω) := by
    funext ω; simp only [hA, Units.val_neg, Units.val_one]; ring
  have hshift := le_implies_shift_invariance (scalar_mul_preserves_equivalence hG.output_satisfies.eqv c) (Le.smul (good_function_structure_probabilistic_independence_bounds.eval_le_constant_bound h hG) c) hE
      h_le_sup_left.symm fun a => -a
  beta_reduce at hshift
  rw [hneg, hG.unit _ E' h_k_exists_2] at hshift
  have hzeq : z = (ϱ - c) • G E' ⊞₂ (c • G E ⊞₂ c • kernel_quotient_path_construction W A) := by rw [hz, hX, ← h_final_property_2, hshift]
  have h_valuation_sub : inner_product_form (c • G E) ((ϱ - c) • G E') = 0 := inner_indep_families_zero hI (is_nonpositive_on_special_set.smul (g_le_n hE) c) hu
      ((hfix E').smul _ _ (stabilizer_fixed_point_8 h_k_exists_2))
  have comap_pullback_fst : inner_product_form (c • G E) (c • kernel_quotient_path_construction W A) = 0 := inner_indep_families_zero h_le_sup_left.symm (is_nonpositive_on_special_set.smul (g_le_n hE) c) hu h_analytic_4
  have ideal_restriction_norm_bound : norm_from_origin (c • G E) ^ 2 ≤ inner_product_form (c • G E) z := by
    rw [hzeq]
    have e1 := additive_pairing (c • G E) ((ϱ - c) • G E') (c • G E ⊞₂ c • kernel_quotient_path_construction W A)
    have e2 := additive_pairing (c • G E) (c • G E) (c • kernel_quotient_path_construction W A)
    have eval_rename_sum_inr_eq_aeval_map := norm_sq_eq_sq_norm (c • G E)
    linarith
  exact norm_equality_from_inner_product h1 ((ideal_restriction_norm_bound.trans_eq (inner_symm_normed_cone_structure _ _)).trans (hpr.2.2.1 _ hu))

theorem good_function_structure_probabilistic_independence_bounds.lift_truncation_identity (h : valid_params_probabilistic_independence_bounds p η l) {j : ℕ} {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
    {c ϱ : ℝ≥0} (h_kernel_cond : c ≤ ϱ)
    {E : product_finite_type → ZMod (p ^ (j + 1))} {E' : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable (shifted_pair E E')) :
    preserves_truncation E (c • kernel_quotient_path_construction W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • lift_one_plus G E := by
  obtain ⟨h_approx_condition, h_prob_indep_bound_5, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have hS : uniform_random_variable (shifted_pair (tensor_decomposition_constrained p 0 ∘ E) (divide_to_zmod_p_pow_j p j ∘ E)) :=
    h_approx_condition.comp (equiv_is_valid (Equiv.ofBijective _ (digit_trunc_bijective j)))
  obtain ⟨v₀, v₁, y_sum_var_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hS
  have make_tuple : measurable_wrt E (shifted_pair (tensor_decomposition_constrained p 0 ∘ E) (divide_to_zmod_p_pow_j p j ∘ E)) := fun _ _ e => (digit_trunc_bijective j).1 e
  have mono_product_construction : measurable_wrt (shifted_pair (tensor_decomposition_constrained p 0 ∘ E) (divide_to_zmod_p_pow_j p j ∘ E)) E := fun _ _ e => by simp [e]
  have iA : Indep (tensor_decomposition_constrained p 0 ∘ E) (shifted_pair E' (divide_to_zmod_p_pow_j p j ∘ E)) :=
    ((hI.symm.mono (fun _ _ e => e) mono_product_construction).associativity_x y_sum_var_2).2
  have identity_in_set : Indep (divide_to_zmod_p_pow_j p j ∘ E) E' := hI.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hU := (identity_in_set.rel_update v₁ fun a => Equiv.addRight a).1
  change uniform_random_variable fun ω => (divide_to_zmod_p_pow_j p j ∘ E) ω + E' ω at hU
  have lo : measurable_wrt (fun ω => (divide_to_zmod_p_pow_j p j ∘ E) ω + E' ω) (shifted_pair E' (divide_to_zmod_p_pow_j p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have hF : kernel_quotient_path_construction W (fun ω => E ω + up p j (E' ω)) = kernel_quotient_path_construction W (tensor_decomposition_constrained p 0 ∘ E) ⊞₂ kernel_quotient_path_construction W fun ω => (divide_to_zmod_p_pow_j p j ∘ E)
      ω + E' ω := by
    rw [← (indep_pair_map_add_and_orthogonal (iA.mono (fun _ _ e => e) lo)).1]
    refine W_eq_of_mutual_equiv (fun ω ω' e => (digit_trunc_bijective j).1 ?_) fun ω ω' e => ?_
    · simp only [trunc_up_complement]; exact e
    · have := congrArg (fun a => (tensor_decomposition_constrained p 0 a, divide_to_zmod_p_pow_j p j a)) e
      simp only [trunc_up_complement] at this; exact this
  have valuation_bound_submodule := (loc_implies_of_construction (W := W) v₀.1).smul c
  have schwarz_form_and_metric_smoothness := (fixed_set_of_cocycle_nonempty_closed _).1.smul c _ (W_Z_satisfies_predicate (W := W) v₀.1)
  have is_admissible_parametrization := (fixed_set_of_cocycle_nonempty_closed _).1.smul c _ ((W_Z_satisfies_predicate (W := W) hU.1).mono lo)
  have generic_matrix_valuation_transfer_conjugation := (fixed_set_of_cocycle_nonempty_closed (shifted_pair E' (divide_to_zmod_p_pow_j p j ∘ E))).1.smul ϱ _
      ((hG.output_satisfies.eqv.span_implies h_prob_indep_bound_5).mono fun _ _ => congrArg Prod.fst)
  rw [hF, smul_dist_add, ← (dist_add_indep_eq iA valuation_bound_submodule schwarz_form_and_metric_smoothness is_admissible_parametrization generic_matrix_valuation_transfer_conjugation).2, barycenter_eq_of_equivalent make_tuple mono_product_construction,
    projection_commutes_with_addition iA (fun _ _ => congrArg Prod.snd) valuation_bound_submodule schwarz_form_and_metric_smoothness ((fixed_set_of_cocycle_nonempty_closed _).1.box _ is_admissible_parametrization _ generic_matrix_valuation_transfer_conjugation),
        op_commutativity _ (ϱ • _),
    ← equiv_map_expansion (scalar_mul_preserves_equivalence hG.output_satisfies.eqv ϱ) c (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨v₁, h_prob_indep_bound_5, identity_in_set⟩), hG.truncation_of_scaled_function h h_kernel_cond v₁,
    lift_one_plus, smul_dist_add]

end entropy_decomposition_determinant.probabilistic_independence_bounds
