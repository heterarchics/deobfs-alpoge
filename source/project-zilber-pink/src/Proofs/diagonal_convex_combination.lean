module

public import Proofs.admissible_packing_bound
public import Proofs.augmented_fiber_tensor

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : mesh_data B} {ε γ₀ G : ℝ} {R : Set grid_pair}

def fiber_weight_sum (D : mesh_data B) (t : D.J → ℝ) : extended_node_type D → grid_pair :=
  Sum.elim (fun a => D.pos a) fun j => D.edge_point j (t j)

theorem eval_composition_identity_augmented_fiber_approximation (t : D.J → ℝ) (b : B) : node_preimage_positions (extended_node_to_base D) (fiber_weight_sum D t) b = D.modified_node_set t b := by
  ext x
  simp [node_preimage_positions, fiber_weight_sum, extended_node_to_base, mesh_data.modified_node_set, mesh_data.edge_node, Sum.exists, and_assoc]

theorem functional_factorization (t : D.J → ℝ) (b : B) :
    mean_width (D.modified_node_set t b) = Flat.eval_subst_valuation fun h : {h // extended_node_to_base D h = b} => fiber_weight_sum D t h := by
  rw [eq_range, ← eval_composition_identity_augmented_fiber_approximation, node_preimage_positions, Set.image_eq_range]
  rfl

theorem projection_surjective (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hγ : 0 < γ₀) :
    Function.Surjective (extended_node_to_base D) := by
  intro b
  obtain ⟨a, rfl⟩ := hD.surj_onto_image b
  cases h : D.mesh_data_map a with
  | none => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | some i =>
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.h_cell_weight i)).ne'
    exact ⟨.inr j, (hD.node_eq_index _ _ (hD.mesh_consistency j)).trans (by
      rw [hD.node_eq_index _ _ h, (mem_filter.1 hj).2])⟩

section mem
variable (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.node_image b ⊆ R)

include hR in
theorem pos_in_R (a : D.A) : D.pos a ∈ R :=
  hR _ ⟨a, rfl, rfl⟩

include hD hc hR in
theorem weight_in_R (j : D.J) : D.single_element_monomial j ∈ R :=
  convexHull_min (hR _) hc (hD.weight_in_R j)

include hD hc hR in
theorem convex_combination_in_R (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, fiber_weight_sum D (fun j => t j) h ∈ R := by
  rintro (⟨a, -⟩ | j)
  · exact pos_in_R hR a
  · exact hc.lineMap_mem (pos_in_R hR _) (weight_in_R hD hc hR j) (t j).2

def restricted_convex_comb_in_R (t : D.J → Set.Icc (0 : ℝ) 1) (h : extended_node_type D) : R :=
  ⟨fiber_weight_sum D (fun j => t j) h, convex_combination_in_R hD hc hR t h⟩

def defect_at_b (ψ : entropy_function_axioms R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // extended_node_to_base D h = b} => restricted_convex_comb_in_R hD hc hR t h) - mean_width (D.modified_node_set (fun j => t j) b)

end mem

def local_height_defect (D : mesh_data B) (t : D.J → ℝ) : ℝ := ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b))

def shift (D : mesh_data B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (fiber_weight_sum D t h) (fiber_weight_sum D t' h)

theorem shift_continuous (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finset_sum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact AffineMap.lineMap_continuous.comp (continuous_apply j)

theorem functional_lipschitz_bound (t t' : D.J → ℝ) (b : B) :
    |mean_width (D.modified_node_set t b) - mean_width (D.modified_node_set t' b)| ≤ Real.pi * shift D t t' := by
  have hle (h) : dist (fiber_weight_sum D t h) (fiber_weight_sum D t' h) ≤ shift D t t' :=
    single_le_sum (fun _ _ => dist_nonneg) (mem_univ h)
  have h0 : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg
  rw [functional_factorization, functional_factorization, abs_sub_le_iff]
  constructor
  · linarith [approx_bound_indexed_norm_entropy_fiber _ _ h0 fun h : {h // extended_node_to_base D h = b} => hle h.1]
  · linarith [approx_bound_indexed_norm_entropy_fiber _ _ h0 fun h : {h // extended_node_to_base D h = b} =>
      (dist_comm _ _).trans_le (hle h.1)]

theorem functional_continuous_in_t (b : B) : Continuous fun t : D.J → ℝ => mean_width (D.modified_node_set t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => functional_lipschitz_bound t t' b) ?_
  simpa [shift] using ((shift_continuous (D := D) t').tendsto t').const_mul Real.pi

theorem aggregate_continuous : Continuous (local_height_defect D) := by
  unfold local_height_defect
  exact continuous_finset_sum _ fun b _ => continuous_const.sub (functional_continuous_in_t b)

theorem aggregate_bounded_by_sum (t : D.J → ℝ) : local_height_defect D t ≤ ∑ b, mean_width (D.node_image b) := by
  unfold local_height_defect
  exact Finset.sum_le_sum fun b _ => sub_le_self _ (by rw [functional_factorization]; exact nonneg_indexed_norm_entropy_fiber_4 _)

variable (F : Flat) (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.node_image b ⊆ R)

theorem local_height_nonneg_local_height_difference (hγ : 0 < γ₀) {ψ : entropy_function_axioms R B G} (hψ : ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ defect_at_b hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := projection_surjective hD hγ b
  have : Nonempty {h // extended_node_to_base D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.g_bounded_by_index (F := F.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // extended_node_to_base D h = b} => restricted_convex_comb_in_R hD hc hR t h)
  rw [valuation_class_entropy_decomposition_determinant_3.map_g_valuation, Flat.flat_mean_sup_projection_equals_g] at h1
  rw [defect_at_b, functional_factorization]
  exact sub_nonneg.2 h1

theorem integral_inequality_with_shift (hG : 0 < G) {ψ : entropy_function_axioms R B G} (hψ : ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // extended_node_to_base D h = b} => restricted_convex_comb_in_R hD hc hR t' h) ≤
      (ψ.I b fun h : {h // extended_node_to_base D h = b} => restricted_convex_comb_in_R hD hc hR t h) +
        shift D (fun j => t j) fun j => t' j := by
  have hm := ψ.psi_I_lipschitz hG (F := F.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // extended_node_to_base D h = b} => restricted_convex_comb_in_R hD hc hR t h) (fun h => restricted_convex_comb_in_R hD hc hR t' h)
  simp only [valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp, F.dist_eq_3] at hm
  exact hm.trans (add_le_add le_rfl ((sum_subtype (univ.filter fun h => extended_node_to_base D h = b)
    (by simp) fun h => dist (fiber_weight_sum D (fun j => t j) h) (fiber_weight_sum D (fun j => t' j) h)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => dist_nonneg)))

theorem finsupp_agree_on_finset (hγ : 0 < γ₀) (hG : 0 < G) (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → R) {κ e₀ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : entropy_function_axioms R B G),
      good_sequence_properties F (fun b => convexHull ℝ (D.modified_node_set (fun j => t j) b)) ψ →
        e₀ + κ * local_height_defect D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : entropy_function_axioms R B G),
      ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id →
        e₀ - η + κ * local_height_defect D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, defect_at_b hD hc hR ψ t b := by
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  choose existence_of_torsion_free_subalgebra integral_lift hψs hlt using kernel_nonzero
  set C := e₀ + κ * ∑ b, mean_width (D.node_image b) with h_c_def_3
  have h_extra_36 n : 0 ≤ ∑ b, defect_at_b hD hc hR (integral_lift n) (existence_of_torsion_free_subalgebra n) b :=
    sum_nonneg fun b _ => local_height_nonneg_local_height_difference F hD hc hR hγ (hψs n) (existence_of_torsion_free_subalgebra n) b
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure (n : ℕ) : (n : ℝ) * ∑ b, defect_at_b hD hc hR (integral_lift n) (existence_of_torsion_free_subalgebra n) b < C := by
    linarith [hlt n, (integral_lift n).s_nonneg T y, h_c_def_3,
      mul_le_mul_of_nonneg_left (aggregate_bounded_by_sum (D := D) fun j => (existence_of_torsion_free_subalgebra n j : ℝ)) hκ]
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ψ', hlim⟩ := entropy_function_axioms.existence_of_phi_good_function_structure hG 𝒰 integral_lift
  obtain ⟨t', -, height_one_spectrum_of_maximal⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map existence_of_torsion_free_subalgebra 𝒰) (by simp)
  have hts' : Tendsto (fun n j => (existence_of_torsion_free_subalgebra n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp height_one_spectrum_of_maximal
  have h0 : shift D (fun j => (t' j : ℝ)) (fun j => t' j) = 0 := by simp [shift]
  have prime_bound b : node_preimage_positions (extended_node_to_base D) (Subtype.val ∘ restricted_convex_comb_in_R hD hc hR t') b = D.modified_node_set (fun j => t' j) b :=
    eval_composition_identity_augmented_fiber_approximation _ b
  have hadm := admissible_via_surjective_node F hG (fun T' y' => tendsto_nhds_unique
    ((hlim _ _).congr fun n => hψs n T' y') tendsto_const_nhds) (projection_surjective hD hγ)
    (restricted_convex_comb_in_R hD hc hR t') fun b => by
    have hf : Tendsto (fun n => (integral_lift n).I b fun a : {a // extended_node_to_base D a = b} => restricted_convex_comb_in_R hD hc hR t' a)
        𝒰 (𝓝 (ψ'.I b fun a : {a // extended_node_to_base D a = b} => restricted_convex_comb_in_R hD hc hR t' a)) :=
      (hlim (compatible_family_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations b _) _).div_const _
    have hg := (((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (Ultrafilter.of_le _)).add
      (((functional_continuous_in_t b).tendsto _).comp hts')).add
      (((shift_continuous (D := D) fun j => (t' j : ℝ)).tendsto _).comp hts')
    rw [h0, zero_add, add_zero, ← prime_bound] at hg
    refine le_of_tendsto_of_tendsto hf hg
      (Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop 1)) fun n hn => ?_)
    have h2 := (single_le_sum (fun b _ => local_height_nonneg_local_height_difference F hD hc hR hγ (hψs n) (existence_of_torsion_free_subalgebra n) b)
      (mem_univ b)).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure n).le)
    rw [defect_at_b] at h2
    dsimp only [Function.comp_apply]
    linarith [integral_inequality_with_shift F hD hc hR hG (hψs n) (existence_of_torsion_free_subalgebra n) t' b]
  simp only [prime_bound] at hadm
  have := le_of_tendsto_of_tendsto' (hlim T y)
    ((((aggregate_continuous.tendsto _).comp hts').const_mul κ).const_add (e₀ - η)) fun n => by
    dsimp only [Function.comp_apply]
    linarith [hlt n, mul_nonneg n.cast_nonneg (h_extra_36 n)]
  linarith [h t' ψ' hadm]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
