module

public import Proofs.entropy_decomposition
import Proofs.step_function_integral
import Proofs.size_index_type_instances

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

namespace path_x
open step_function_integral
variable {I I' : Finset N} {x x' y : path_x N}
theorem comparable_admissible_path_inner_product.symm (h : comparable_admissible_path_inner_product I x x') : comparable_admissible_path_inner_product I x' x := coupling_symmetric h
theorem is_valid_path.scaling_preserves_relation_admissible_path_inner_product (h : x.is_valid_path I) {ξ index_map_x : ℝ} (hξ : 0 < ξ) (neg_varpi_le_xi : 0 < index_map_x) :
    comparable_admissible_path_inner_product I (x.loc_scale ξ) (x.loc_scale index_map_x) :=
  ⟨h.loc_scale hξ, h.loc_scale neg_varpi_le_xi, fun _ _ => (coupling_reflexive h).2.2 _ _⟩
theorem is_valid_path.relation_to_default_element (h : x.is_valid_path I) : comparable_admissible_path_inner_product I x zero_2 :=
  ⟨h, is_mono, fun s t => constant_restriction_formula (I := I) t ▸ conditional_bound_or_complement (adapted_x x I s) _⟩
theorem comparable_admissible_path_inner_product.lift' (h : comparable_admissible_path_inner_product I x x') {ϱ bound_2 : ℝ} (h_kernel_cond : 0 ≤ ϱ) (le_2 : 0 ≤ bound_2) :
    comparable_admissible_path_inner_product I (x.lift ϱ I) (x'.lift bound_2 I) :=
  ⟨h.1.lift h_kernel_cond, h.2.1.lift le_2, fun s t => by rw [lift_restriction_shift, lift_restriction_shift]; exact h.2.2 _ _⟩
theorem is_valid_path.lift_self_relation_and_properties (h : x.is_valid_path I) {ϱ bound_2 : ℝ} (h_kernel_cond : 0 ≤ ϱ) (le_2 : 0 ≤ bound_2) :
    comparable_admissible_path_inner_product I (x.lift ϱ I) (x.lift bound_2 I) ∧ comparable_admissible_path_inner_product I (x.lift ϱ I) (F (setoid_ker_on_subset I)) ∧
      comparable_admissible_path_inner_product I x (transcendence_degree ⊤ I) :=
  ⟨(coupling_reflexive h).lift' h_kernel_cond le_2,
    ⟨h.lift h_kernel_cond, F_preserves_support le_rfl, fun s t => F_bottom_restriction_formula (I := I) t ▸ conditional_bound_or_complement (adapted_x _ I s) _⟩,
    ⟨h, renaming_preserves_support_admissible_path_inner_product le_top, fun s t => F_top_restriction_formula (I := I) t ▸ conditional_bound_or_complement (adapted_x x I s) _⟩⟩
theorem comparable_admissible_path_inner_product.lift (h : comparable_admissible_path_inner_product I x x') {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) :
    comparable_admissible_path_inner_product I (x.lift ϱ I) (x'.lift ϱ I) ∧ distance_x I (x.lift ϱ I) (x'.lift ϱ I) = distance_x I x x' := by
  refine ⟨h.lift' h_kernel_cond h_kernel_cond, congrArg Real.sqrt (step_function_integral.integral_congr_on_Ioc fun r hr => ?_)⟩
  rw [lift_adds_constant h.1 ϱ hr, lift_adds_constant h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem scaled_measure_product_formula (x x' : path_x N) {ξ index_map_x : ℝ} (hξ : 0 < ξ) (neg_varpi_le_xi : 0 < index_map_x) :
    step_repr_inner_product_formula I (x.loc_scale ξ) (x'.loc_scale index_map_x) = ξ * index_map_x * step_repr_inner_product_formula I x x' := by
  simp only [step_repr_inner_product_formula, scales_linearly _ hξ, scales_linearly _ neg_varpi_le_xi, mul_mul_mul_comm ξ _ index_map_x,
    intervalIntegral.integral_const_mul]
theorem comparable_admissible_path_inner_product.loc_scale (h : comparable_admissible_path_inner_product I x x') {ξ index_map_x : ℝ} (hξ : 0 < ξ) (neg_varpi_le_xi : 0 < index_map_x) :
    comparable_admissible_path_inner_product I (x.loc_scale ξ) (x'.loc_scale index_map_x) ∧ step_repr_inner_product_formula I (x.loc_scale ξ) (x'.loc_scale index_map_x) = ξ * index_map_x * step_repr_inner_product_formula I x x' :=
  ⟨⟨h.1.loc_scale hξ, h.2.1.loc_scale neg_varpi_le_xi, fun _ _ => h.2.2 _ _⟩, scaled_measure_product_formula x x' hξ neg_varpi_le_xi⟩
theorem inner_monotone_and_decomposition {Y Y' : tree_node_tree_pullback_submodule N} (h : Y.is_pull_family I) (le : Y ≤ Y') :
    comparable_admissible_path_inner_product I (F Y) (F Y') ∧ step_repr_inner_product_formula I (F Y) (F Y') = entropy_entropy_decomposition_determinant I Y' := by
  have h' : Y'.is_pull_family I := h.trans le
  refine ⟨⟨F_preserves_support h, F_preserves_support h', fun s t => ?_⟩, integral_monotone_map h le⟩
  rw [F_restriction_formula h, F_restriction_formula h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem inner_independent_of_index_set (h : comparable_admissible_path_inner_product I x x') (h' : comparable_admissible_path_inner_product I' x x') : step_repr_inner_product_formula I x x' = step_repr_inner_product_formula I' x x' :=
  (integral_invariant_under_domain_extension (h.1.stab_inter h'.1) (h.2.1.stab_inter h'.2.1) Finset.inter_subset_left h).trans
    (integral_invariant_under_domain_extension (h.1.stab_inter h'.1) (h.2.1.stab_inter h'.2.1) Finset.inter_subset_right h').symm
theorem inner_symmetric (I : Finset N) (x x' : path_x N) : step_repr_inner_product_formula I x x' = step_repr_inner_product_formula I x' x := by
  simp only [step_repr_inner_product_formula, mul_comm]
theorem inner_polarization_admissible_path_inner_product (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    distance_x I x x' ^ 2 = step_repr_inner_product_formula I x x + step_repr_inner_product_formula I x' x' - 2 * step_repr_inner_product_formula I x x' := by
  have := (thresholded_supremum_function h).integral_difference_squared (thresholded_supremum_function h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [distance_x, Real.sq_sqrt (intervalIntegral.integral_nonneg (nonneg_ultrafilter_limit_functionals_2 _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem inner_cauchy_schwarz_admissible_path_inner_product (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    step_repr_inner_product_formula I x x' ^ 2 ≤ step_repr_inner_product_formula I x x * step_repr_inner_product_formula I x' x' := (thresholded_supremum_function h).inner_product_cauchy_schwarz (thresholded_supremum_function h')
set_option linter.unusedVariables false in
theorem inner_lift_linearity (h : x.is_valid_path I) (h' : x'.is_valid_path I) {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) :
    step_repr_inner_product_formula I (x.lift ϱ I) x' = ϱ * step_repr_inner_product_formula I (F (setoid_ker_on_subset I)) x' + step_repr_inner_product_formula I x x' := by
  have top := ((thresholded_supremum_function (F_preserves_support (I := I) le_rfl)).product_interval_integrable (thresholded_supremum_function h')).const_mul ϱ
  have pair := (thresholded_supremum_function h).product_interval_integrable (thresholded_supremum_function h')
  simp only [← eq_step_function] at top pair
  rw [step_repr_inner_product_formula, step_repr_inner_product_formula, step_repr_inner_product_formula, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine step_function_integral.integral_congr_on_Ioc fun r hr => ?_
  rw [lift_adds_constant h ϱ hr, step_function_constant_below_threshold F_bottom_restriction_formula hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem inner_top_lift_negation (h : x.is_valid_path I) : step_repr_inner_product_formula I (transcendence_degree ⊤ I) x = -step_repr_inner_product_formula I (F (setoid_ker_on_subset I)) x := by
  rw [step_repr_inner_product_formula, step_repr_inner_product_formula, ← intervalIntegral.integral_neg]
  refine step_function_integral.integral_congr_on_Ioc fun r hr => ?_
  rw [step_function_constant_below_threshold F_top_restriction_formula hr, step_function_constant_below_threshold F_bottom_restriction_formula hr, neg_mul]

open Classical in
def norm (x : path_x N) : ℝ := if h : x.is_admissible_path_admissible_path_inner_product then √(step_repr_inner_product_formula h.choose x x) else 0
theorem norm_nonneg_admissible_path_inner_product_2 (x : path_x N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem is_valid_path.norm_sq_eq_inner_admissible_path_inner_product (h : x.is_valid_path I) : x.norm ^ 2 = step_repr_inner_product_formula I x x := by
  have plus : x.is_admissible_path_admissible_path_inner_product := ⟨I, h⟩
  rw [norm, dite_eq_left plus, inner_independent_of_index_set (coupling_reflexive plus.choose_spec) (coupling_reflexive h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (nonneg_ultrafilter_limit_functionals_2 _ _) fun _ _ => mul_self_nonneg _
theorem norm_zero_admissible_path_inner_product_2 : (zero_2 : path_x N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((is_mono (I := ∅)).norm_sq_eq_inner_admissible_path_inner_product.trans (integral_zero_of_zero_function _))
theorem is_admissible_path_admissible_path_inner_product.norm_eq_zero_iff_admissible_path_inner_product (h : x.is_admissible_path_admissible_path_inner_product) : x.norm = 0 ↔ x = zero_2 := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => integral_zero_implies_zero_element h (by rw [← h.norm_sq_eq_inner_admissible_path_inner_product, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ norm_zero_admissible_path_inner_product_2⟩
theorem is_admissible_path_admissible_path_inner_product.norm_smul_admissible_path_inner_product_2 (h : x.is_admissible_path_admissible_path_inner_product) {ξ : ℝ} (hξ : 0 < ξ) : (x.loc_scale ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (norm_nonneg_admissible_path_inner_product_2 _) (mul_nonneg hξ.le (norm_nonneg_admissible_path_inner_product_2 _)) two_ne_zero, (h.loc_scale hξ).norm_sq_eq_inner_admissible_path_inner_product,
    scaled_measure_product_formula x x hξ hξ, mul_pow, h.norm_sq_eq_inner_admissible_path_inner_product, sq]
theorem is_admissible_path_admissible_path_inner_product.norm_perm_invariant_admissible_path_inner_product_2 (h : x.is_admissible_path_admissible_path_inner_product) {g : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.is_valid_path (I ∪ J) := h.support_monotone_admissible_path_inner_product Finset.subset_union_left
  have multi_poly_index_map : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (norm_nonneg_admissible_path_inner_product_2 _) (norm_nonneg_admissible_path_inner_product_2 _) two_ne_zero, on.norm_sq_eq_inner_admissible_path_inner_product,
    (on.move multi_poly_index_map.perm_moves_index_set.1 multi_poly_index_map.perm_moves_index_set.2).norm_sq_eq_inner_admissible_path_inner_product, step_repr_inner_product_formula, step_repr_inner_product_formula, move_preserves_step_function_integral multi_poly_index_map]
theorem norm_add_disjoint_pythagorean (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_inner_admissible_path_inner_product, h.norm_sq_eq_inner_admissible_path_inner_product, h'.norm_sq_eq_inner_admissible_path_inner_product, integral_additive_on_disjoint_union h h' hd]
theorem is_valid_path.inner_smul_same_element (h : x.is_valid_path I) {ξ index_map_x : ℝ} (hξ : 0 < ξ) (neg_varpi_le_xi : 0 < index_map_x) :
    distance_x I (x.loc_scale ξ) (x.loc_scale index_map_x) = |ξ - index_map_x| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ distance_x I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg_admissible_path_inner_product_2 _))
    two_ne_zero, inner_polarization_admissible_path_inner_product (h.loc_scale hξ) (h.loc_scale neg_varpi_le_xi), scaled_measure_product_formula x x hξ hξ, scaled_measure_product_formula x x neg_varpi_le_xi neg_varpi_le_xi,
    scaled_measure_product_formula x x hξ neg_varpi_le_xi, mul_pow, sq_abs, h.norm_sq_eq_inner_admissible_path_inner_product]
  ring
theorem is_valid_path.norm_eq_of_orthogonal_basis (h : x.is_valid_path I) : distance_x I x zero_2 = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ distance_x I _ _ from Real.sqrt_nonneg _) (norm_nonneg_admissible_path_inner_product_2 _) two_ne_zero,
    inner_polarization_admissible_path_inner_product h is_mono, integral_zero_of_zero_function, integral_zero_of_zero_function, h.norm_sq_eq_inner_admissible_path_inner_product]
  ring

theorem finsum_norm_sq_disjoint {J : Type} (s : Finset J) (x : J → path_x N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).is_valid_path (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (finsum_x s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sup_inf_empty_eq_zero, norm_zero_admissible_path_inner_product_2, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).is_valid_path (A k) := fun k hk => h k (sub hk)
    have disjoint_spans_preserved : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [sup_inf_insert_eq_add, norm_add_disjoint_pythagorean (h j (Finset.mem_insert_self j s)) (sup_inf_support_union s x A on (hd.subset sub)) disjoint_spans_preserved,
      ih on (hd.subset sub), Finset.sum_insert hj]
end path_x

open path_x in
theorem decomposition_data_entropy_decomposition_determinant.pow_norm_eq_list_norm {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant}
    (h : ∀ j, (x j).is_valid_path (c.I j)) :
    (c.pow x).norm = (path_x.list_sum_admissible_path_inner_product (List.ofFn x)).norm := by
  have reduced_matrix_construction : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.places_coprime ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => reduced_matrix_construction k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).is_valid_path (c.I' j k) := fun j k => (h j).move (c.sieve_swap_invariance j k) (c.h_move_eq j k)
  have block : ∀ j, (finsum_x Finset.univ fun k => (x j).move (c.g j k).1).is_valid_path (Finset.univ.biUnion (c.I' j)) :=
    fun j => sup_inf_support_union _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have weight_positive : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have iterated_ultrafilter_prod : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => reduced_matrix_construction k k' fun e => ne (congrArg Sigma.fst e)
  simp only [decomposition_data_entropy_decomposition_determinant.pow, list_sum_eq_finset_sum_admissible_path_inner_product]
  rw [← pow_left_inj₀ (path_x.norm_nonneg_admissible_path_inner_product_2 _) (path_x.norm_nonneg_admissible_path_inner_product_2 _) two_ne_zero,
    finsum_norm_sq_disjoint _ _ _ (fun j _ => (block j).loc_scale (weight_positive j)) iterated_ultrafilter_prod,
    finsum_norm_sq_disjoint _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.disjoint_spans_preserved ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [is_admissible_path_admissible_path_inner_product.norm_smul_admissible_path_inner_product_2 ⟨_, block j⟩ (weight_positive j), mul_pow, finsum_norm_sq_disjoint _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => is_admissible_path_admissible_path_inner_product.norm_perm_invariant_admissible_path_inner_product_2 ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open path_x in
theorem weighted_finset_structure.isometry_preserves_norm_entropy_decomposition_determinant (W : weighted_finset_structure) {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : (W.frame_sum x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.indicator_embed c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := exists_move_preserving_setoids c I
    rw [hg x h, is_admissible_path_admissible_path_inner_product.norm_perm_invariant_admissible_path_inner_product_2 ⟨I, h⟩ g.2]
  have reduced_matrix_construction : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (pair_index_type_entropy_decomposition_determinant.pair_shift_injective e).1.symm
  rw [← pow_left_inj₀ (path_x.norm_nonneg_admissible_path_inner_product_2 _) (path_x.norm_nonneg_admissible_path_inner_product_2 _) two_ne_zero, weighted_finset_structure.frame_sum,
    finsum_norm_sq_disjoint _ _ _ (fun c hc => (h.indicator_embed c).loc_scale (W.pos c hc)) reduced_matrix_construction,
    Finset.sum_congr rfl fun c hc => by rw [is_admissible_path_admissible_path_inner_product.norm_smul_admissible_path_inner_product_2 ⟨_, h.indicator_embed c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end entropy_decomposition_determinant
