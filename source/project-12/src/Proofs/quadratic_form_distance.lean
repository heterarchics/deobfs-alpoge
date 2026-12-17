module

public import Proofs.good_pair_structure
public import Proofs.poly_submodule_finite_dim

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
open normed_smul_metric_space

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]
theorem equal_if_squares_bounded_by_distance {x y : X} (hx : norm_from_origin x ^ 2 ≤ inner_product_form x y) (hy : norm_from_origin y ^ 2 ≤ inner_product_form x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_formula_geodesic_square_embedding]
  linarith
variable [katet_metric_space X]
theorem distance_to_join_identity (x y : X) : inner_product_form x (x ⊞₂ y) = norm_from_origin x ^ 2 + inner_product_form x y := by
  rw [inner_product_form, norm_add_sq_x, dist_self_add_eq_norm]; ring
theorem join_associativity_condition {x y z : X} (hx : inner_product_form x (y ⊞₂ z) ≤ inner_product_form x y + inner_product_form x z) (hy : inner_product_form y (x ⊞₂ z) ≤ inner_product_form y x + inner_product_form y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, inner_product_form w x + inner_product_form w y + inner_product_form w z ≤ inner_product_form (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [inner_add_le_right w x (y ⊞₂ z), inner_add_le_right w y z, dist_symm_normed_cone_structure w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [dist_self_eq_norm_sq] at h₁ h₂ h₃
  have h₄ := inner_add_le_right (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := inner_add_le_right (x ⊞₂ (y ⊞₂ z)) x z
  refine equal_if_squares_bounded_by_distance ?_ ?_ <;> rw [norm_add_sq_x, norm_add_sq_x] <;> linarith [dist_symm_normed_cone_structure y x, dist_symm_normed_cone_structure z x, dist_symm_normed_cone_structure z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (Q : single_map_equivalence_data a)

def product_matroid : ℝ := norm_from_origin (Q.F (e p 0)) ^ 2
theorem square_of_F_d {d : finsupp_zmod_p p} (hd : d ≠ 0) : norm_from_origin (Q.F d) ^ 2 = product_matroid Q := by
  obtain ⟨g, hg, -⟩ := exists_periodic_extremal_path (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.module_map_equiv g _ (basis_ne_zero_x 0), group_action_on_matroid.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_2, product_matroid]
theorem nonneg_inner_F_u_F_v {u v : finsupp_zmod_p p} (hu : u ≠ 0) (boolean_component_weight : v ≠ 0) : 0 ≤ inner_product_form (Q.F u) (Q.F v) := by
  by_cases h : u ∈ span_single v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.F_nnreal_smul r v (left_ne_zero_of_smul hu), dist_self_eq_norm_sq]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := geodesic_point_bound boolean_component_weight h
    rw [← Q.module_map_equiv g _ (basis_ne_zero_x 0), ← Q.module_map_equiv g _ (basis_ne_zero_x 1), group_action_on_matroid.to_module_map, group_action_on_matroid.to_module_map, preserves_distance_matroid_filtration_valuation, Q.inner_product_zero]
theorem flat {u v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) (hu : u ∉ span_single v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := geodesic_point_bound boolean_component_weight hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 0) h
  rw [← map_add, ← Q.module_map_equiv g _ ne, ← Q.module_map_equiv g _ (basis_ne_zero_x 0), ← Q.module_map_equiv g _ (basis_ne_zero_x 1), group_action_on_matroid.to_module_map, group_action_on_matroid.to_module_map, group_action_on_matroid.to_module_map,
    ← isometry_preserves_addition_matroid_filtration_valuation, ← isometry_preserves_addition_matroid_filtration_valuation, Q.f_add_d_shifts_under_independent_pair]

inductive greedy_basis_inductive : multiplicative_submultiplicative p → M.F → Prop
  | bot : greedy_basis_inductive ⊥ 0
  | step {B x d} : greedy_basis_inductive B x → d ∉ B → greedy_basis_inductive (span_single d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : multiplicative_submultiplicative p} {x y ξ : M.F} {d : finsupp_zmod_p p}
theorem not_in_span_implies_nonzero (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem greedy_exists (Q : single_map_equivalence_data a) (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] : ∃ x, greedy_basis_inductive Q B x :=
  weight_induction_step (P := fun B => ∃ x, greedy_basis_inductive Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace greedy_basis_inductive
theorem fin (h : greedy_basis_inductive Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : greedy_basis_inductive Q B x) (g : eventually_basis_fixing_subgroup p) : greedy_basis_inductive Q (B.map g.1.toLinearMap) (a.to_module_map g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, group_action_on_matroid.to_module_map, isometry_maps_zero_to_zero_matroid_filtration_valuation]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, group_action_on_matroid.to_module_map, isometry_preserves_addition_matroid_filtration_valuation]
    change greedy_basis_inductive Q _ (a.to_module_map g _ ⊞₂ a.to_module_map g _)
    rw [Q.module_map_equiv g _ (not_in_span_implies_nonzero hd)]
    exact ih.step (by simpa using hd)
theorem greedy_fix (h : greedy_basis_inductive Q B x) {g : eventually_basis_fixing_subgroup p} (hg : ∀ v ∈ B, g.1 v = v) : a.to_module_map g x = x := by
  induction h with
  | bot => exact isometry_maps_zero_to_zero_matroid_filtration_valuation _ _
  | step _ hd ih =>
    rw [group_action_on_matroid.to_module_map, isometry_preserves_addition_matroid_filtration_valuation]
    change a.to_module_map g _ ⊞₂ a.to_module_map g _ = _
    rw [Q.module_map_equiv g _ (not_in_span_implies_nonzero hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v boolean_component_weight => hg v (mem_sup_right boolean_component_weight)]
theorem greedy_norm_lower_bound (h : greedy_basis_inductive Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ inner_product_form ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ inner_product_form ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [span_outside_dim_increases_by_one hd]
    linarith [inner_add_le_right ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (not_in_span_implies_nonzero hd)]
theorem greedy_nonneg_pairing (h : greedy_basis_inductive Q B x) (hd : d ≠ 0) : 0 ≤ inner_product_form (Q.F d) x := by
  simpa using h.greedy_norm_lower_bound fun u _ hu => nonneg_inner_F_u_F_v Q hd hu

variable (hQ : Q.support_function_maximizer_membership)
include hQ
theorem greedy_orthogonal_outside (h : greedy_basis_inductive Q B x) (hd : d ∉ B) : inner_product_form (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.greedy_nonneg_pairing (not_in_span_implies_nonzero hd))
  obtain ⟨g, rfl, tail_span⟩ := exists_periodic_extremal_path hd
  have := hQ _ (tail_span.mono fun n hn => (h.map g⁻¹).greedy_fix hn)
  rwa [← preserves_distance_matroid_filtration_valuation (a.hom g) (a.log_cubed_bound g Unit), ← group_action_on_matroid.to_module_map, ← group_action_on_matroid.to_module_map, ← group_action_on_matroid.action_map_mul, mul_inv_cancel, group_action_on_matroid.action_map_one,
    Q.module_map_equiv g _ (basis_ne_zero_x 0)] at this
theorem rep_norm_squared (h : greedy_basis_inductive Q B x) : norm_from_origin x ^ 2 = product_matroid Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [norm_add_sq_x, span_outside_dim_increases_by_one hd, ih, h.greedy_orthogonal_outside hQ hd, square_of_F_d Q (not_in_span_implies_nonzero hd)]
    ring
theorem swap {u v : finsupp_zmod_p p} (h : greedy_basis_inductive Q C x) (hu : u ∉ C) (boolean_component_weight : v ∉ span_single u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => boolean_component_weight (mem_sup_right h)
  have u0 := not_in_span_implies_nonzero hu
  have v0 := not_in_span_implies_nonzero boolean_component_weight
  refine join_associativity_condition ?_ ?_
  · rw [(h.step hu).greedy_orthogonal_outside hQ boolean_component_weight]
    exact add_nonneg (nonneg_inner_F_u_F_v Q v0 u0) (h.greedy_nonneg_pairing v0)
  · rw [(h.step hv').greedy_orthogonal_outside hQ (span_membership_symmetry hu boolean_component_weight)]
    exact add_nonneg (nonneg_inner_F_u_F_v Q u0 v0) (h.greedy_nonneg_pairing u0)
private theorem greedy_unique (h : greedy_basis_inductive Q B x) (lines : ∀ u ∈ B, u ≠ 0 → product_matroid Q ≤ inner_product_form x (Q.F u)) (h' : greedy_basis_inductive Q B y) :
    x = y := equal_if_squares_bounded_by_distance (h.rep_norm_squared hQ ▸ h'.greedy_norm_lower_bound lines) (h'.rep_norm_squared hQ ▸ h'.greedy_norm_lower_bound lines)
theorem greedy_minimality (h : greedy_basis_inductive Q B x) : ∀ d ∈ B, d ≠ 0 → product_matroid Q ≤ inner_product_form x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, boolean_component_weight⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (span_outside_dim_increases_by_one boolean_component_weight).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := not_in_span_implies_nonzero boolean_component_weight
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [dist_symm_normed_cone_structure]
  obtain rfl | sum_three_permuted_u_equals_one := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [inner_add_le_right (Q.F u) (Q.F v) x, nonneg_inner_F_u_F_v Q d0 v0, lines u hu d0, dist_symm_normed_cone_structure x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.F_nnreal_smul r v sum_three_permuted_u_equals_one, distance_to_join_identity, square_of_F_d Q v0, h.greedy_orthogonal_outside hQ boolean_component_weight, add_zero]
  by_cases hB : B ≤ span_single u
  · obtain rfl : B = span_single u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.greedy_unique hQ lines (greedy_basis_inductive.bot.step (by simpa using u0)), infop_zero_right, ← Q.F_nnreal_smul r v sum_three_permuted_u_equals_one,
      ← flat Q u0 (by simpa [smul_mem_iff _ sum_three_permuted_u_equals_one] using boolean_component_weight), distance_to_join_identity, square_of_F_d Q d0]
    exact le_add_of_nonneg_right (nonneg_inner_F_u_F_v Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, h_extension_prop, module_ext_result⟩ := zmodq_module_extension hwu
    have split := span_inside_meet_kernel_eq_subspace hw (h_extension_prop ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := greedy_exists Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [h_extension_prop] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => boolean_component_weight h.1
    have dim' : finrank (ZMod p) ↥(span_single v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(span_single v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [span_outside_dim_increases_by_one hv', kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_2 hw (h_extension_prop ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, module_ext_result u (mem_span_singleton_self u)⟩)) d0
    rw [h.greedy_unique hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ boolean_component_weight)]
    linarith [inner_add_le_right (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), nonneg_inner_F_u_F_v Q d0 (not_in_span_implies_nonzero hw'),
      dist_symm_normed_cone_structure (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem unique_2 (h : greedy_basis_inductive Q B x) (h' : greedy_basis_inductive Q B y) : x = y := h.greedy_unique hQ (h.greedy_minimality hQ) h'
end greedy_basis_inductive

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
