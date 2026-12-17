module

public import Proofs.convex_hull_admissible_bound
public import Proofs.augmented_fiber_lifting

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : mesh_data B} {ε γ₀ G : ℝ} {R : Set euclidean_plane}

def germ_weighted_count (D : mesh_data B) (t : D.J → ℝ) : extended_node_type D → euclidean_plane := Sum.elim (fun a => D.pos a) fun j => D.edge_point j (t j)

theorem convex_combination_eval_eq (t : D.J → ℝ) (b : B) : node_preimage_positions (extended_node_to_base D) (germ_weighted_count D t) b = D.modified_node_set t b := by
  ext p
  simp [node_preimage_positions, mesh_data.modified_node_set, extended_node_to_base, germ_weighted_count, and_assoc]

theorem convex_combination_flat_map (t : D.J → ℝ) (b : B) : mean_width (D.modified_node_set t b) = Flat.eval_subst_valuation fun h : {h // extended_node_to_base D h = b} => germ_weighted_count D t h := by
  rw [schmidt_bound_equals_mean_width_of_range, ← convex_combination_eval_eq, node_preimage_positions, Set.image_eq_range]
  rfl

theorem map_surjective_under_conditions (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (extended_node_to_base D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.surjective_cover b
  rcases hc : D.mesh_data_map a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.h_cell_weight i)).ne'
    refine ⟨.inr j, (hD.node_eq_index _ _ (hD.mesh_consistency j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.node_eq_index a i hc]

section mem
variable (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.node_image b ⊆ R)

include hR in
theorem pos_values_in_set (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem indexed_values_in_set (j : D.J) : D.single_element_monomial j ∈ R := convexHull_min (hR _) hc (hD.indexed_values_in_set j)

include hD hc hR in
theorem convex_combination_in_set_augmented_fiber_approximation (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, germ_weighted_count D (fun j => t j) h ∈ R
  | .inl a => pos_values_in_set hR a
  | .inr j => hc.lineMap_mem (pos_values_in_set hR _) (indexed_values_in_set hD hc hR j) (t j).2

def lift_time_to_R_def (t : D.J → Set.Icc (0 : ℝ) 1) (h : extended_node_type D) : R := ⟨germ_weighted_count D (fun j => t j) h, convex_combination_in_set_augmented_fiber_approximation hD hc hR t h⟩

def defect_at_b (ψ : entropy_function_axioms R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // extended_node_to_base D h = b} => lift_time_to_R_def hD hc hR t h) - mean_width (D.modified_node_set (fun j => t j) b)

end mem

def cost_difference_function (D : mesh_data B) (t : D.J → ℝ) : ℝ := ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b))

def shift (D : mesh_data B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (germ_weighted_count D t h) (germ_weighted_count D t' h)

theorem shift_nonneg (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem convolution_continuous (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem shift_self_zero (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem evaluation_lipschitz_by_shift (t t' : D.J → ℝ) (b : B) :
    |mean_width (D.modified_node_set t b) - mean_width (D.modified_node_set t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (germ_weighted_count D t h) (germ_weighted_count D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (germ_weighted_count D t h) (germ_weighted_count D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [convex_combination_flat_map, convex_combination_flat_map, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨length_perturbation_bound _ _ (shift_nonneg t t') fun v => h v,
    length_perturbation_bound _ _ (shift_nonneg t t') fun v => dist_comm (germ_weighted_count D t v) _ ▸ h v⟩

theorem evaluation_continuous_augmented_fiber_approximation (b : B) : Continuous fun t : D.J → ℝ => mean_width (D.modified_node_set t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => evaluation_lipschitz_by_shift t t' b) ?_
  simpa [shift_self_zero] using ((convolution_continuous t').tendsto t').const_mul Real.pi

theorem total_cost_continuous : Continuous (cost_difference_function D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (evaluation_continuous_augmented_fiber_approximation b)

theorem total_cost_upper_bound_augmented_fiber_approximation (t : D.J → ℝ) : cost_difference_function D t ≤ ∑ b, mean_width (D.node_image b) :=
  sum_le_sum fun b _ => sub_le_self _ (convex_combination_flat_map t b ▸ nonneg_indexed_norm_entropy_fiber_2 _)

variable (F : Flat) (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.node_image b ⊆ R)

theorem psi_composition_with_opaque_map {ψ : entropy_function_axioms R B G} (hψ : ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id) :
    ψ.derivation_extension_property_derivation_valuation_extension (F.tovaluation_class_entropy_decomposition_determinant_2.reindex_T Subtype.val) id id := fun T y => hψ T y

theorem defect_nonneg_augmented_fiber_approximation (hγ : 0 < γ₀) {ψ : entropy_function_axioms R B G} (hψ : ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ defect_at_b hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := map_surjective_under_conditions hD hγ b
  have : Nonempty {h // extended_node_to_base D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.functional_bounded_by_info_measure (psi_composition_with_opaque_map F hψ) b fun h : {h // extended_node_to_base D h = b} => lift_time_to_R_def hD hc hR t h
  rw [valuation_class_entropy_decomposition_determinant_2.map_g_valuation, F.f_g_eq] at h1
  rw [defect_at_b, convex_combination_flat_map, sub_nonneg]
  exact h1

theorem integral_lipschitz_bound_augmented_fiber_approximation (hG : 0 < G) {ψ : entropy_function_axioms R B G} (hψ : ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // extended_node_to_base D h = b} => lift_time_to_R_def hD hc hR t' h) ≤
      (ψ.I b fun h : {h // extended_node_to_base D h = b} => lift_time_to_R_def hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.info_change_bound hG (psi_composition_with_opaque_map F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (extended_node_to_base D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (germ_weighted_count D (fun j => t j) h) (germ_weighted_count D (fun j => t' j) h)).symm

theorem finsupp_agree_on_finset (hγ : 0 < γ₀) (hG : 0 < G) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : entropy_function_axioms R B G),
      good_sequence_properties F (fun b => convexHull ℝ (D.modified_node_set (fun j => t j) b)) ψ → e₀ + κ * cost_difference_function D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : entropy_function_axioms R B G), ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id →
      e₀ - η + κ * cost_difference_function D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, defect_at_b hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := entropy_function_axioms.full_limit_construction hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have group_morphism_eq_of_hom_eq : ψ'.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => defect_nonneg_augmented_fiber_approximation F hD hc hR hγ (hψ n) (t n)
  have h_j_bound_5 : ∀ b, Tendsto (fun n => defect_at_b hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, mean_width (D.node_image b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (total_cost_upper_bound_augmented_fiber_approximation (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).nonneg_s T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // extended_node_to_base D h = b} => lift_time_to_R_def hD hc hR t' h) ≤
      mean_width (D.modified_node_set (fun j => t' j) b) := fun b => by
    have h1 := ((h_j_bound_5 b).add (((evaluation_continuous_augmented_fiber_approximation b).tendsto _).comp ht)).add
      (((convolution_continuous fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [shift_self_zero, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := integral_lipschitz_bound_augmented_fiber_approximation F hD hc hR hG (hψ n) (t n) t' b
    simp only [defect_at_b, Function.comp, sub_add_cancel]
    exact h2
  have hadm := convex_hull_satisfies_bound F hG group_morphism_eq_of_hom_eq (map_surjective_under_conditions hD hγ) (lift_time_to_R_def hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg mean_width (convex_combination_eval_eq _ b).symm)
  have h_node_preimage : ∀ b, node_preimage_positions (extended_node_to_base D) (Subtype.val ∘ lift_time_to_R_def hD hc hR t') b = D.modified_node_set (fun j => t' j) b :=
    convex_combination_eval_eq _
  simp only [h_node_preimage] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * cost_difference_function D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((total_cost_continuous.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
