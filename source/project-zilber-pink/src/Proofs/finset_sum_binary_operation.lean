module

public import Proofs.p_adic_variance_bound

import Proofs.inner_product_identities
import Proofs.finset_sum_cone_lemmas
import Proofs.convex_finsum_properties

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (independent_implies)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence (inner_bary_indep)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (conjugate_tau finite_sum_congruence_scaled_grid_lattice_3 finsum_empty_is_zero shifted_distance_infimum busemann_le_dist busemann_nonneg)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (busemann_triangle_ineq convex_hull_of_two_points busemann_pythagorean_ineq)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

section Cone

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type}

theorem finsum_empty_is_zero (u : σ → X) : span_of_finset_pairwise ∅ u = 0 := entropy_decomposition_determinant.probabilistic_independence_bounds.finsum_empty_is_zero u

theorem finite_sum_congruence_scaled_grid_lattice_3 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : span_of_finset_pairwise s u = span_of_finset_pairwise s v :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.finite_sum_congruence_scaled_grid_lattice_3 h

theorem convex_set_implies_midpoint_closed {𝒦 : Set X} (h : convex_hull_like_set 𝒦) : convex_cone_with_addition 𝒦 := h.cone_mem_cone

theorem parallelogram_law_multilinear_form_constructions {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.parallelogram_law_multilinear_form_constructions ha hb hc hd

theorem finset_sum_distributes_over_binary_op {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) : span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise s v = span_of_finset_pairwise s fun i => u i ⊞₂ v i :=
  (h.finset_sum_distributes_over_binary_op hu boolean_component_weight).symm

theorem partial_sum_congr_multilinear_form_constructions_3 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : conjugate_tau u N = conjugate_tau v N := by
  have e : ∀ z, ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (u i) ^ 2 =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (v i) ^ 2 := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi)]
  have s : ∀ (x : ℕ → X) z, dist z (conjugate_tau x N) ^ 2 + ∑ i ∈ Finset.range (N + 1),
      1 / (N + 1 : ℝ) * dist (conjugate_tau x N) (x i) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (x i) ^ 2 := fun x =>
    katet_metric_space.weighted_barycenter_optimality _ _ x (fun _ _ => by positivity) (by simp; field_simp)
  have := s u (conjugate_tau v N); have := s v (conjugate_tau u N); rw [e, e] at *
  have := dist_comm (conjugate_tau u N) (conjugate_tau v N); have := @dist_nonneg _ _ (conjugate_tau u N) (conjugate_tau v N)
  exact dist_le_zero.1 (by nlinarith)

theorem norm_equality_from_bound {x y : X} (h : p_adic_norm_formula x ≤ p_adic_norm_formula y) (h' : p_adic_norm_formula y ^ 2 ≤ fin_sum_inclusion x y) : x = y :=
  inner_product_identities.norm_equality_from_bound (by nlinarith [pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 x) h 2])

end Cone

section step_function_structure_entropy_decomposition_determinant

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem finsum_pair_eq_add {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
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

theorem fin2_sum_eq_binary_op (u : Fin 2 → M.F) : span_of_finset_pairwise Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; exact finsum_pair_eq_add (by decide) u

theorem quadratic_form_scaling_identity_multilinear_form_constructions (x y : M.F) (c : ℝ≥0) : fin_sum_inclusion x (c • x ⊞₂ y) = c * p_adic_norm_formula x ^ 2 + fin_sum_inclusion x y := by
  rw [(convex_hull_of_two_points x y).add (c • x) ⟨c, 0, by simp [op_zero_right]⟩ y ⟨0, 1, by simp [op_commutativity, op_zero_right]⟩
    x ⟨1, 0, by simp [op_zero_right]⟩, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm]

theorem limit_inequality_with_pairing {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (conjugate_tau x) atTop (𝓝 x₀))
    (hy : Tendsto (conjugate_tau y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ orthogonal_pair_4 h_function, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair orthogonal_pair_4 h_function ∧ (∀ i ≤ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate orthogonal_pair_4 h_function (y i) ∧ witt_congruence_pair orthogonal_pair_4 (x i) (y i)) ∧
      shifted_distance_infimum Ξ x₀ y₀ ≤ shifted_distance_infimum orthogonal_pair_4 x₀ y₀) : p_adic_norm_formula x₀ ^ 2 + shifted_distance_infimum Ξ x₀ y₀ ^ 2 ≤ p_adic_norm_formula y₀ ^ 2 := by
  have key : ∀ N, p_adic_norm_formula (conjugate_tau x N) ^ 2 +
      max (shifted_distance_infimum Ξ x₀ y₀ - dist x₀ (conjugate_tau x N) - dist (conjugate_tau y N) y₀) 0 ^ 2 ≤ p_adic_norm_formula (conjugate_tau y N) ^ 2 :=
      fun N => by
    obtain ⟨orthogonal_pair_4, h_function, ho, hk, hle⟩ := h N
    have b := busemann_pythagorean_ineq ho (fun i => (hk _ (min_le_right i N)).1)
      (fun i => (hk _ (min_le_right i N)).2) N
    have e : ∀ z : ℕ → M.F, conjugate_tau (fun i => z (min i N)) N = conjugate_tau z N := fun z =>
      partial_sum_congr_multilinear_form_constructions_3 fun i hi => by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (shifted_distance_infimum Ξ x₀ y₀ - dist x₀ (conjugate_tau x N) - dist (conjugate_tau y N) y₀) 0 ≤
        shifted_distance_infimum orthogonal_pair_4 (conjugate_tau x N) (conjugate_tau y N) := max_le (by
          linarith [busemann_triangle_ineq orthogonal_pair_4 x₀ (conjugate_tau x N) y₀, busemann_triangle_ineq orthogonal_pair_4 (conjugate_tau x N) (conjugate_tau y N) y₀,
            busemann_le_dist orthogonal_pair_4 x₀ (conjugate_tau x N), busemann_le_dist orthogonal_pair_4 (conjugate_tau y N) y₀]) (busemann_nonneg _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (busemann_nonneg Ξ x₀ y₀)] at this

end step_function_structure_entropy_decomposition_determinant

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem equiv_basis_exists {E E' : saturation_set → Γ} (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E') : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' :=
  conj' h.1 h'.1 (independent_family_measure.independent_implies h h')

theorem equiv_preserves_valid_config {E : saturation_set → Γ} (h : proper_analytic_action_data E) (e : Γ ≃ Δ) : proper_analytic_action_data (e ∘ E) :=
  independent_family_measure.equiv_preserves_valid_config h e

theorem joint_valid_implies_independent {E : saturation_set → Γ} {E' : saturation_set → Δ} (h : proper_analytic_action_data (pair_height_add E E')) : Indep E E' :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.2

theorem joint_valid_implies_component_valid {E : saturation_set → Γ} {E' : saturation_set → Δ} (h : proper_analytic_action_data (pair_height_add E E')) : proper_analytic_action_data E := (indep_pair_iff_probabilistic_independence_bounds_3.1 h).1

theorem pairwise_indep_proj_right {E : saturation_set → Γ} {E' : saturation_set → Δ} (h : proper_analytic_action_data (pair_height_add E E')) : proper_analytic_action_data E' :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.1

theorem pairwise_indep_symm {E : saturation_set → Γ} {E' : saturation_set → Δ} (h : proper_analytic_action_data (pair_height_add E E')) : proper_analytic_action_data (pair_height_add E' E) :=
  independent_family_measure.equiv_preserves_valid_config h (Equiv.prodComm Γ Δ)

theorem pairwise_indep_sum [AddCommGroup Γ] {E E' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add E E')) :
    proper_analytic_action_data (pair_height_add E fun ω => E ω + E' ω) :=
  independent_family_measure.equiv_preserves_valid_config h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem pairwise_indep_sum_left [AddCommGroup Γ] {E E' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add E E')) :
    proper_analytic_action_data (pair_height_add E' fun ω => E ω + E' ω) :=
  independent_family_measure.equiv_preserves_valid_config h
    ((Equiv.prodComm Γ Γ).trans ((Equiv.refl Γ).prodShear Equiv.addRight))

theorem indep_of_finite_family {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → Γ}
    (h : proper_analytic_action_data fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (independent_family_measure.equiv_preserves_valid_config h (Equiv.piSplitAt a fun _ => Γ))).2.2

end Vars

section Model

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}

theorem triple_product_group_action_invariant (g : equiv_relabeling_as_monodromy_matrix) (Ξ x y : W.M.F) : shifted_distance_infimum (g • Ξ) (g • x) (g • y) = shifted_distance_infimum Ξ x y := by
  simp only [shifted_distance_infimum, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  congr 1; funext t
  rw [← W.action_commutes_with_smul, ← W.action_preserves_addition_admissible_group_action, ← W.action_preserves_addition_admissible_group_action, (W.action_isometry_admissible_group_action g).dist_eq]

variable [W.IsDense] {Γ Δ : Type}

theorem indep_boxplus_cancels {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : is_nonpositive_on_special_set x)
    (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) (hu : stabilizer_of_coloring Z' u) : fin_sum_inclusion (x ⊞₂ y) u = fin_sum_inclusion y u :=
  convex_finset_sum_and_digit_independence.inner_bary_indep h hN hx hy hu

theorem inner_product_indep_collapse {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z' Z) {Ξ h_dense_subspace x y : W.M.F} (hN : is_nonpositive_on_special_set h_dense_subspace)
    (dominates_image_bound : stabilizer_of_coloring Z' h_dense_subspace) (h_stabilizer_15 : stabilizer_of_coloring Z Ξ) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) :
    shifted_distance_infimum (Ξ ⊞₂ h_dense_subspace) x y = shifted_distance_infimum Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have c := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1
  have ht : stabilizer_of_coloring Z (t • Ξ) := c.smul t Ξ h_stabilizer_15
  have ht' : stabilizer_of_coloring Z' (t • h_dense_subspace) := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z').1.smul t h_dense_subspace dominates_image_bound
  have hN' := hN.smul t
  have k : ∀ z : W.M.F, stabilizer_of_coloring Z z → z ⊞₂ t • (Ξ ⊞₂ h_dense_subspace) = t • h_dense_subspace ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [box_equivariant, op_commutativity z, op_commutativity (t • Ξ) (t • h_dense_subspace), ← (dist_add_indep_eq h hN' ht' ht hz).2,
      op_commutativity (t • Ξ) z]
  rw [k x hx, k y hy]
  exact (dist_add_indep_eq h hN' ht' (c.box _ hx _ ht) (c.box _ hy _ ht)).1

end Model

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
