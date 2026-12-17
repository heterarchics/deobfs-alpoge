module

public import Proofs.smoothing_operator_variance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type}

theorem finsum_empty_is_zero (u : σ → X) : box_finset_sum ∅ u = 0 := by simp [box_finset_sum]
theorem finsum_congr_probabilistic_independence_bounds {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : box_finset_sum s u = box_finset_sum s v := by
  rw [box_finset_sum, box_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem convex_set_implies_closed_under_op {𝒦 : Set X} (h : convex_hull_like_set 𝒦) : cone_structure_probabilistic_independence_bounds 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem add_add_comm_cone {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.shift_assoc ha hb (h.box _ hc _ hd), h.shift_assoc ha hc (h.box _ hb _ hd), ← h.shift_assoc hb hc hd, ← h.shift_assoc hc hb hd,
    add2_comm b c]
theorem finsum_distrib {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) : box_finset_sum s u ⊞₂ box_finset_sum s v = box_finset_sum s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsum_empty_is_zero]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => boolean_component_weight i (Finset.mem_insert_of_mem hi)
    rw [finset_barycenter_insert h ha hu, finset_barycenter_insert h ha boolean_component_weight, finset_barycenter_insert h ha fun i hi => h.box _ (hu i hi) _ (boolean_component_weight i hi),
      ← ih hu' hv']
    exact add_add_comm_cone h (hu a (Finset.mem_insert_self a s)) ((convex_set_implies_closed_under_op h).box_finset_sum hu')
      (boolean_component_weight a (Finset.mem_insert_self a s)) ((convex_set_implies_closed_under_op h).box_finset_sum hv')
theorem partial_sum_congr_modular_pair_constructions {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : map_stab u N = map_stab v N := by
  refine dist_le_zero.1 (((barycenter_inequalities u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem norm_eq_of_inequality {x y : X} (h : norm_from_origin x ≤ norm_from_origin y) (h' : norm_from_origin y ^ 2 ≤ inner_product_form x y) : x = y := by
  simpa using midpoint_eq_of_diam_bound (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section step_function_structure_entropy_decomposition_determinant
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
theorem finsum_pair {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    box_finset_sum {a, b} u = u a ⊞₂ u b := by
  have flat := cone_span_is_submonoid (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [finset_barycenter_insert flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [box_finset_sum]
theorem finsum_fin_two (u : Fin 2 → M.F) : box_finset_sum Finset.univ u = u 0 ⊞₂ u 1 :=
  finsum_pair (a := 0) (b := 1) (by decide) u
theorem dist_scaled_addition (x y : M.F) (c : ℝ≥0) : inner_product_form x (c • x ⊞₂ y) = c * norm_from_origin x ^ 2 + inner_product_form x y := by
  rw [(cone_span_is_submonoid x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, bregman_smul_right, dist_self_eq_norm_sq]

theorem martingale_limit_inequality {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (map_stab x) atTop (𝓝 x₀))
    (hy : Tendsto (map_stab y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ orthogonal_pair_2 h_function, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair orthogonal_pair_2 h_function ∧ (∀ i ≤ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels orthogonal_pair_2 h_function (y i) ∧ witt_congruence_pair orthogonal_pair_2 (x i) (y i)) ∧
      transport_cost_probabilistic_independence_bounds Ξ x₀ y₀ ≤ transport_cost_probabilistic_independence_bounds orthogonal_pair_2 x₀ y₀) : norm_from_origin x₀ ^ 2 + transport_cost_probabilistic_independence_bounds Ξ x₀ y₀ ^ 2 ≤ norm_from_origin y₀ ^ 2 := by
  have c_norm_eq_y_norm : Continuous (norm_from_origin : M.F → ℝ) := by unfold norm_from_origin; fun_prop
  have step : ∀ N, norm_from_origin (map_stab x N) ^ 2 + (max (transport_cost_probabilistic_independence_bounds Ξ x₀ y₀ - dist x₀ (map_stab x N) - dist (map_stab y N) y₀) 0) ^ 2 ≤
      norm_from_origin (map_stab y N) ^ 2 := fun N => by
    obtain ⟨orthogonal_pair_2, h_function, H_dominates_image, of_target, le⟩ := h N
    have d3 := partial_sum_metric_bound H_dominates_image (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (of_target _ (min_le_right i N)).1) (fun i => (of_target _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, map_stab (fun i => z (min i N)) N = map_stab z N := fun z =>
      partial_sum_congr_modular_pair_constructions fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := seminorm_triangle_inequality_probabilistic_independence_bounds orthogonal_pair_2 x₀ (map_stab x N) y₀
    have t₂ := seminorm_triangle_inequality_probabilistic_independence_bounds orthogonal_pair_2 (map_stab x N) (map_stab y N) y₀
    have l₁ := seminorm_le_dist orthogonal_pair_2 x₀ (map_stab x N)
    have l₂ := seminorm_le_dist orthogonal_pair_2 (map_stab y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact seminorm_nonneg_probabilistic_independence_bounds _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((c_norm_eq_y_norm.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((c_norm_eq_y_norm.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (seminorm_nonneg_probabilistic_independence_bounds _ _ _)] at lim
end step_function_structure_entropy_decomposition_determinant

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem exists_equiv_of_measurable {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem measurable_comp_equiv {E : product_finite_type → Γ} (h : uniform_random_variable E) (e : Γ ≃ Δ) : uniform_random_variable (e ∘ E) := h.comp (equiv_preserves_independence_probabilistic_independence_bounds e)
theorem pair_indep_of_joint_measurable {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) : Indep E E' := (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.2
theorem indep_of_pair_fst {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) : uniform_random_variable E := (indep_pair_iff_probabilistic_independence_bounds_2.1 h).1
theorem indep_of_pair_snd {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) : uniform_random_variable E' := (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.1
theorem measurable_swap_pair {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) : uniform_random_variable (computable_pair_computable_function_closure_5_2 E' E) :=
  measurable_comp_equiv h (Equiv.prodComm _ _)
theorem pointwise_sum_is_sum_free [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 E fun ω => E ω + E' ω) := measurable_comp_equiv h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem measurable_add_snd_of_pair [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using pointwise_sum_is_sum_free (measurable_swap_pair h)
theorem indep_swap_pair {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → Γ} (h : uniform_random_variable fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  pair_indep_of_joint_measurable (measurable_comp_equiv h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem invariant_under_group_action_multilinear_form_constructions (g : equiv_relabeling_as_monodromy_matrix) (Ξ x y : W.M.F) : transport_cost_probabilistic_independence_bounds (g • Ξ) (g • x) (g • y) = transport_cost_probabilistic_independence_bounds Ξ x y := by
  simp only [transport_cost_probabilistic_independence_bounds, ← smul_comm g, ← smul_add_2, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem indep_meet_join_right_absorb {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x)
    (hy : stabilizer_of_fixed_point Z' y) (hu : stabilizer_of_fixed_point Z' u) : inner_product_form (x ⊞₂ y) u = inner_product_form y u := by
  simpa using (pythagorean_independent_families h hN (x' := 0) (fun p _ => (inner_zero_right_normed_cone_structure_2 p).le) (by simpa using hN) hx
    (config_range_nonempty_closed Z).1.zero hy hu).2.1
theorem indep_meet_join_left_absorb {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z' Z) {Ξ h_dense_subspace x y : W.M.F} (hN : is_nonpositive_on_special_set h_dense_subspace) (dominates_image_bound : stabilizer_of_fixed_point Z' h_dense_subspace)
    (h_stabilizer_3 : stabilizer_of_fixed_point Z Ξ) (hx : stabilizer_of_fixed_point Z x) (hy : stabilizer_of_fixed_point Z y) : transport_cost_probabilistic_independence_bounds (Ξ ⊞₂ h_dense_subspace) x y = transport_cost_probabilistic_independence_bounds Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (config_range_nonempty_closed (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (config_range_nonempty_closed (X := W.M.F) Z').1.smul t _ dominates_image_bound
  have assoc : ∀ z, stabilizer_of_fixed_point Z z → z ⊞₂ t • (Ξ ⊞₂ h_dense_subspace) = t • h_dense_subspace ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_sup_x, add2_comm z (t • Ξ), (isometry_and_assoc_independent h hN' fix' (cone.smul t _ h_stabilizer_3) hz).2, add2_comm z,
      add2_comm (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (isometry_and_assoc_independent h hN' fix' (cone.box _ hx _ (cone.smul t _ h_stabilizer_3)) (cone.box _ hy _ (cone.smul t _ h_stabilizer_3))).1
end Model

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
