module

public import Proofs.padic_function_variance

import Proofs.inner_product_identities
import Proofs.finset_sum_cone_lemmas
import Proofs.convex_finsum_properties

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution

open normed_smul_metric_space katet_metric_space

section Cone

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type}

theorem finsum_empty_is_zero (u : σ → X) : span_of_finset_pairwise ∅ u = 0 := entropy_decomposition_determinant.probabilistic_independence_bounds.finsum_empty_is_zero u

theorem finset_sum_congr_modular_pair_constructions {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : span_of_finset_pairwise s u = span_of_finset_pairwise s v :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions h

theorem convex_set_implies_midpoint_closed {𝒦 : Set X} (h : convex_hull_like_set 𝒦) : convex_cone_with_addition 𝒦 := h.cone_mem_cone

theorem swap_additivity {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.swap_additivity ha hb hc hd

theorem finset_sum_distributes {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) : span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise s v = span_of_finset_pairwise s fun i => u i ⊞₂ v i :=
  (h.finset_sum_distributes hu boolean_component_weight).symm

theorem partial_sum_congruence_modular_pair_constructions {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : stab_preserved_under u N = stab_preserved_under v N := by
  have e : ∀ z, ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (u i) ^ 2 =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (v i) ^ 2 := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi)]
  have s : ∀ (x : ℕ → X) z, dist z (stab_preserved_under x N) ^ 2 + ∑ i ∈ Finset.range (N + 1),
      1 / (N + 1 : ℝ) * dist (stab_preserved_under x N) (x i) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (x i) ^ 2 := fun x =>
    katet_metric_space.weighted_barycenter_optimality _ _ x (fun _ _ => by positivity) (by simp; field_simp)
  have := s u (stab_preserved_under v N); have := s v (stab_preserved_under u N); rw [e, e] at *
  have := dist_comm (stab_preserved_under u N) (stab_preserved_under v N); have := @dist_nonneg _ _ (stab_preserved_under u N) (stab_preserved_under v N)
  exact dist_le_zero.1 (by nlinarith)

theorem eq_of_norm_sum_le_inner {x y : X} (h : norm_from_origin x ≤ norm_from_origin y) (h' : norm_from_origin y ^ 2 ≤ inner_product_form x y) : x = y :=
  inner_product_identities.eq_of_norm_sum_le_inner (by nlinarith [pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 x) h 2])

end Cone

section step_function_structure_entropy_decomposition_determinant

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem finset_sum_pair {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    span_of_finset_pairwise {a, b} u = u a ⊞₂ u b := by
  obtain ⟨p, q, hl⟩ := List.length_eq_two.1
    (by rw [Finset.length_toList, Finset.card_pair h] : ({a, b} : Finset σ).toList.length = 2)
  have ha : a ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  have hb : b ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  unfold span_of_finset_pairwise; rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, op_zero_right]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl h | rfl | exact op_commutativity _ _

theorem finset_sum_split_two (u : Fin 2 → M.F) : span_of_finset_pairwise Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; exact finset_sum_pair (by decide) u

theorem inner_product_expansion_geodesic (x y : M.F) (c : ℝ≥0) : inner_product_form x (c • x ⊞₂ y) = c * norm_from_origin x ^ 2 + inner_product_form x y := by
  rw [(convex_hull_of_two_points x y).add (c • x) ⟨c, 0, by simp [op_zero_right]⟩ y ⟨0, 1, by simp [op_commutativity, op_zero_right]⟩
    x ⟨1, 0, by simp [op_zero_right]⟩, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm]

theorem limit_inequality_with_pairing {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (stab_preserved_under x) atTop (𝓝 x₀))
    (hy : Tendsto (stab_preserved_under y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ orthogonal_pair_5 h_function, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair orthogonal_pair_5 h_function ∧ (∀ i ≤ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate orthogonal_pair_5 h_function (y i) ∧ corner_distance_structure orthogonal_pair_5 (x i) (y i)) ∧
      shifted_distance_infimum Ξ x₀ y₀ ≤ shifted_distance_infimum orthogonal_pair_5 x₀ y₀) : norm_from_origin x₀ ^ 2 + shifted_distance_infimum Ξ x₀ y₀ ^ 2 ≤ norm_from_origin y₀ ^ 2 := by
  have key : ∀ N, norm_from_origin (stab_preserved_under x N) ^ 2 +
      max (shifted_distance_infimum Ξ x₀ y₀ - dist x₀ (stab_preserved_under x N) - dist (stab_preserved_under y N) y₀) 0 ^ 2 ≤ norm_from_origin (stab_preserved_under y N) ^ 2 :=
      fun N => by
    obtain ⟨orthogonal_pair_5, h_function, ho, hk, hle⟩ := h N
    have b := busemann_pythagorean_ineq ho (fun i => (hk _ (min_le_right i N)).1)
      (fun i => (hk _ (min_le_right i N)).2) N
    have e : ∀ z : ℕ → M.F, stab_preserved_under (fun i => z (min i N)) N = stab_preserved_under z N := fun z =>
      partial_sum_congruence_modular_pair_constructions fun i hi => by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (shifted_distance_infimum Ξ x₀ y₀ - dist x₀ (stab_preserved_under x N) - dist (stab_preserved_under y N) y₀) 0 ≤
        shifted_distance_infimum orthogonal_pair_5 (stab_preserved_under x N) (stab_preserved_under y N) := max_le (by
          linarith [busemann_triangle_ineq orthogonal_pair_5 x₀ (stab_preserved_under x N) y₀, busemann_triangle_ineq orthogonal_pair_5 (stab_preserved_under x N) (stab_preserved_under y N) y₀,
            busemann_le_dist orthogonal_pair_5 x₀ (stab_preserved_under x N), busemann_le_dist orthogonal_pair_5 (stab_preserved_under y N) y₀]) (busemann_nonneg _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (busemann_nonneg Ξ x₀ y₀)] at this

end step_function_structure_entropy_decomposition_determinant

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem equiv_basis_exists {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' :=
  conj' h.1 h'.1 (independent_family_measure.independent_implies_2 h h')

theorem indep_equiv_map {E : product_finite_type → Γ} (h : uniform_random_variable E) (e : Γ ≃ Δ) : uniform_random_variable (e ∘ E) :=
  independent_family_measure.indep_equiv_map h e

theorem joint_valid_implies_independent {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair E E')) : Indep E E' :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.2

theorem indep_fst {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair E E')) : uniform_random_variable E := (indep_pair_iff_probabilistic_independence_bounds_3.1 h).1

theorem pair_independent_snd {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair E E')) : uniform_random_variable E' :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.1

theorem pairwise_indep_symm {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair E E')) : uniform_random_variable (shifted_pair E' E) :=
  independent_family_measure.indep_equiv_map h (Equiv.prodComm Γ Δ)

theorem pairwise_indep_sum [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable (shifted_pair E fun ω => E ω + E' ω) :=
  independent_family_measure.indep_equiv_map h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem pairwise_indep_sum_left [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable (shifted_pair E' fun ω => E ω + E' ω) :=
  independent_family_measure.indep_equiv_map h
    ((Equiv.prodComm Γ Γ).trans ((Equiv.refl Γ).prodShear Equiv.addRight))

theorem indep_of_finite_family {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → Γ}
    (h : uniform_random_variable fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (independent_family_measure.indep_equiv_map h (Equiv.piSplitAt a fun _ => Γ))).2.2

end Vars

section Model

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}

theorem triple_product_group_action_invariant (g : equiv_relabeling_as_monodromy_matrix) (Ξ x y : W.M.F) : shifted_distance_infimum (g • Ξ) (g • x) (g • y) = shifted_distance_infimum Ξ x y := by
  simp only [shifted_distance_infimum, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  congr 1; funext t
  rw [← W.action_commutes_with_smul, ← W.action_preserves_addition_admissible_group_action, ← W.action_preserves_addition_admissible_group_action, (W.action_isometry_admissible_group_action g).dist_eq]

variable [W.IsDense] {Γ Δ : Type}

theorem indep_boxplus_cancels {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : is_nonpositive_on_special_set x)
    (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) (hu : stabilizer_of_coloring Z' u) : inner_product_form (x ⊞₂ y) u = inner_product_form y u :=
  convex_finset_sum_and_digit_independence.inner_bary_indep h hN hx hy hu

theorem inner_product_indep_collapse {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z' Z) {Ξ h_dense_subspace x y : W.M.F} (hN : is_nonpositive_on_special_set h_dense_subspace)
    (dominates_image_bound : stabilizer_of_coloring Z' h_dense_subspace) (h_stabilizer_36 : stabilizer_of_coloring Z Ξ) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) :
    shifted_distance_infimum (Ξ ⊞₂ h_dense_subspace) x y = shifted_distance_infimum Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have c := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1
  have ht : stabilizer_of_coloring Z (t • Ξ) := c.smul t Ξ h_stabilizer_36
  have ht' : stabilizer_of_coloring Z' (t • h_dense_subspace) := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z').1.smul t h_dense_subspace dominates_image_bound
  have hN' := hN.smul t
  have k : ∀ z : W.M.F, stabilizer_of_coloring Z z → z ⊞₂ t • (Ξ ⊞₂ h_dense_subspace) = t • h_dense_subspace ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_dist_add, op_commutativity z, op_commutativity (t • Ξ) (t • h_dense_subspace), ← (dist_add_indep_eq h hN' ht' ht hz).2,
      op_commutativity (t • Ξ) z]
  rw [k x hx, k y hy]
  exact (dist_add_indep_eq h hN' ht' (c.box _ hx _ ht) (c.box _ hy _ ht)).1

end Model

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
