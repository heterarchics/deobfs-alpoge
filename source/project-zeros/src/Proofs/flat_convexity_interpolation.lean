module

public import Proofs.flat_metric_approximation
public import Proofs.entropy_valuation_convexity
public import Proofs.convexity_distance
public import Proofs.entropy_submodular
import Proofs.scaled_metric_valuation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem valuation_class_entropy_decomposition_determinant_3.flat_extension_from_isometric_embedding {P : Type} (G : valuation_class_entropy_decomposition_determinant_3 P) (ι : euclidean_plane → P) (H : Set euclidean_plane) (hH : Convex ℝ H) (c : euclidean_plane)
    (hc : H ∈ 𝓝 c)     (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.diophantine_approximation_main_4 ∧ (∀ O, G.valuation_ordering_property O → F.valuation_ordering_property O) ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, (∀ v, c + x.y v ∈ H) →
        F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } := by
  exact scaled_map_valuation.exists_flat_dominating_scaled_map_valuation_3 G hH hc hι

private theorem bounded_convex_on_univ_is_constant {f : euclidean_plane → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ}
    (hB : ∀ p, f p ≤ B)     (a b : euclidean_plane) : f a ≤ f b := by
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → f a ≤ (1 - r) * f b + r * B := by
    intro r hr hr1
    have existence_special_eigenvector : (1 - r) • b + r • (b + r⁻¹ • (a - b)) = a := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]; abel
    have := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b)))
      (show (0 : ℝ) ≤ 1 - r by linarith) hr.le       (sub_add_cancel 1 r)
    rw [existence_special_eigenvector, smul_eq_mul, smul_eq_mul] at this
    exact this.trans (by gcongr; exact hB _)
  have ht : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) := by
    have : Continuous fun r : ℝ => (1 - r) * f b + r * B := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht <| by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using key r hr.1 hr.2

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  rcases F with ⟨⟨⟩⟩; rcases G with ⟨⟨⟩⟩; cases h; rfl

theorem flat_convex_on_val (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → euclidean_plane => F.val (mk_problem_instance T y) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h := F.tovaluation_class_entropy_decomposition_determinant_3.rescale_2 T y y' ((1 - b) • y + b • y') ⟨hb, by linarith⟩ fun v => by
    simp only [F.dist_eq_3, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
    constructor
    · rw [show y v - ((1 - b) • y v + b • y' v) = b • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg hb]
    · rw [show (1 - b) • y v + b • y' v - y' v = (1 - b) • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
  simpa only [smul_eq_mul] using h

theorem flat_val_translation_invariant (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (c : euclidean_plane) :
    F.val { x with y := fun v => x.y v + c } = F.val x := by
  let φ : euclidean_plane → ℝ := fun c => F.val { x with y := fun v => x.y v + c }
  have hφ : ConvexOn ℝ Set.univ φ :=
    ((F.flat_convex_on_val x.T).translate_right x.y).comp_linearMap (LinearMap.pi fun _ => LinearMap.id)
  have hB : ∀ c, φ c ≤ (∑ v, ‖x.y v‖) * x.log_cardinality := fun c =>
    F.all_close_to_point_valuation_bound (x := { x with y := fun v => x.y v + c }) x.has_bound c (by positivity) fun v => by
      rw [F.dist_eq_3, dist_comm, dist_eq_norm, add_sub_cancel_right]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  have h0 : φ 0 = F.val x := by simp only [φ, add_zero]
  exact ((bounded_convex_on_univ_is_constant hφ hB c 0).antisymm (bounded_convex_on_univ_is_constant hφ hB 0 c)).trans h0

theorem flat_val_continuous_flat_convexity_interpolation_3 (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) : Continuous fun G : Flat => G.val x := by
  exact (continuous_apply x).comp continuous_induced_dom

theorem flat_compact_space_flat_convexity_interpolation_3 : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hlim, -⟩ := valuation_class_entropy_decomposition_determinant_3.ultrafilter_limit_of_bounded_family 𝒰 (fun G : Flat => G.tovaluation_class_entropy_decomposition_determinant_3) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.dist_eq_3 p q).le⟩
  have f_eq_dist : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (valuation_class_entropy_decomposition_determinant_3.distance_continuity_under_limit hlim p q)
      (tendsto_const_nhds.congr fun G => (G.dist_eq_3 p q).symm)
  refine ⟨⟨F, f_eq_dist⟩, Set.mem_univ _, ?_⟩
  have hi : Topology.IsInducing fun F : Flat => F.val := ⟨rfl⟩
  exact Filter.tendsto_id'.1 (hi.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hlim))

instance : CompactSpace Flat := flat_compact_space_flat_convexity_interpolation_3

theorem scaled_map_decomposition (f : euclidean_plane → euclidean_plane) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, c * G.val x = (F.preimage_2 f).val x) ∧ ∀ O, F.valuation_ordering_property O → G.valuation_ordering_property O := by
  refine ⟨⟨(F.preimage_2 f).scaling c⁻¹ (inv_nonneg.2 hc.le), fun p q => ?_⟩, fun x => ?_,
    fun O h => valuation_class_entropy_decomposition_determinant_3.valuation_ordering_property.scaling (h.preimage_2 f) c⁻¹ (inv_nonneg.2 hc.le)⟩
  · rw [valuation_class_entropy_decomposition_determinant_3.smul_d_apply, valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp, F.dist_eq_3, hf, inv_mul_cancel_left₀ hc.ne']
  · exact mul_inv_cancel_left₀ hc.ne' _

theorem flat_refinement_exists : ∃ G : Flat, G.diophantine_approximation_main_4 ∧ G.morphism_structure F.tovaluation_class_entropy_decomposition_determinant_3 ∧ ∀ O, F.valuation_ordering_property O → G.valuation_ordering_property O := by
  obtain ⟨G, hG, infimum_related_value, hle⟩ := valuation_class_entropy_decomposition_determinant_3.flat_extension_from_isometric_embedding F.tovaluation_class_entropy_decomposition_determinant_3 id Set.univ convex_univ 0 Filter.univ_mem
    fun p _ q _ => F.dist_eq_3 p q
  exact ⟨G, hG, fun x => by simpa using hle x fun _ => Set.mem_univ _, infimum_related_value⟩

end Flat

theorem flat_origin_set_is_closed_entropy_decomposition_determinant_3 (O : growth_class_entropy_decomposition_determinant_3) : IsClosed {F : Flat | F.valuation_ordering_property O} := by
  refine closure_subset_iff_isClosed.1 fun F hF => ?_
  simp only [Set.mem_setOf_eq]
  intro V X Y _ _ _ _ S T y hS hT hS0 valuation_subring_integral h
  exact closure_minimal (t := {G : Flat | G.val (mk_problem_instance S y) ≤ G.val (mk_problem_instance T y)})
    (fun G (hG : G.valuation_ordering_property O) => hG S T y hS hT hS0 valuation_subring_integral h)
    (isClosed_le (Flat.flat_val_continuous_flat_convexity_interpolation_3 _) (Flat.flat_val_continuous_flat_convexity_interpolation_3 _)) hF

theorem flat_set_is_closed_entropy_decomposition_determinant_3 : IsClosed {F : Flat | F.diophantine_approximation_main_4} := by
  simp only [Flat.diophantine_approximation_main_4, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (Flat.flat_val_continuous_flat_convexity_interpolation_3 _) (continuous_const.mul (Flat.flat_val_continuous_flat_convexity_interpolation_3 x))

private theorem flat_set_is_closed_entropy_decomposition_determinant_4 (F : Flat) : IsClosed {G : Flat | G.morphism_structure F.tovaluation_class_entropy_decomposition_determinant_3} := by
  simp only [valuation_class_entropy_decomposition_determinant_3.morphism_structure, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.flat_val_continuous_flat_convexity_interpolation_3 x) continuous_const

theorem closed_set_has_unique_minimal_element {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.morphism_structure F.tovaluation_class_entropy_decomposition_determinant_3 → G = F := by
  letI : Preorder Flat := Preorder.lift fun F : Flat => OrderDual.toDual F.val
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c h_alg_map_in_e hc y hy => by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      ((directedOn_iff_directed.1 hc.directedOn).mono_comp _
        (g := fun z : Flat => K ∩ {G : Flat | G.morphism_structure z.tovaluation_class_entropy_decomposition_determinant_3})
        fun a b hab G hG => ⟨hG.1, fun x => (hG.2 x).trans (hab x)⟩)
      (fun z => ⟨z.1, h_alg_map_in_e z.2, fun _ => le_rfl⟩) (fun z => (hK.inter (flat_set_is_closed_entropy_decomposition_determinant_4 _)).isCompact)
      fun z => hK.inter (flat_set_is_closed_entropy_decomposition_determinant_4 _)
    rw [Set.mem_iInter] at hF
    exact ⟨F, (hF ⟨y, hy⟩).1, fun z hz => (hF ⟨z, hz⟩).2⟩) h.some h.some_mem
  exact ⟨F, hF.prop, fun G hG h_option_equiv_eq => Flat.ext (funext fun x => (h_option_equiv_eq x).antisymm (hF.2 hG h_option_equiv_eq x))⟩

private theorem flat_dominates_implies_leq {F G : Flat} (hF : F.diophantine_approximation_main_4) (hG : G.diophantine_approximation_main_4)
    (h : ∀ l : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.morphism_structure F.tovaluation_class_entropy_decomposition_determinant_3 := by
  intro x
  have hs : 0 < 1 + ∑ u, ‖x.y u‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v } fun v => by
    show ‖(1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs, mul_one]
    linarith [single_le_sum (f := fun u => ‖x.y u‖) (fun _ _ => norm_nonneg _) (mem_univ v)]
  rw [hF _ _ (inv_nonneg.2 hs.le), hG _ _ (inv_nonneg.2 hs.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hs)

theorem minimal_flat_with_liouville_property.approximation_by_finite_functionals (C : minimal_flat_with_liouville_property) (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  have one_point_weighted_sum_probabilistic_independence_bounds : IsClosed (C.K ∩ {G : Flat | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.flat_val_continuous_flat_convexity_interpolation_3 x) continuous_const)
  let I := {p : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane) × ℝ // (∀ l ∈ p.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < p.2}
  let t : I → Set Flat := fun i => {G : Flat | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  obtain ⟨i, hi⟩ := one_point_weighted_sum_probabilistic_independence_bounds.isCompact.elim_directed_family_closed t (fun i => by
      simp only [t, Set.setOf_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun _ =>
        isClosed_le (Flat.flat_val_continuous_flat_convexity_interpolation_3 l) continuous_const)
    (Set.disjoint_left.2 fun G ⟨hG, scaled_denominator_result⟩ cubic_diophantine_bound_for_helper_fn => by
      have h_witness_prop : G.val x ≤ C.F.val x - ε := scaled_denominator_result
      rw [Set.mem_iInter] at cubic_diophantine_bound_for_helper_fn
      rw [C.minimal G hG (flat_dominates_implies_leq (C.of_constant_weight _ C.mem) (C.of_constant_weight _ hG) fun l hl =>
        le_of_forall_pos_le_add fun δ hδ =>
          cubic_diophantine_bound_for_helper_fn ⟨([l], δ), by simpa using hl, hδ⟩ l (List.mem_singleton_self l))] at h_witness_prop
      linarith)
    fun i j => ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2),
      fun l hl => (List.mem_append.1 hl).elim (i.2.1 l) (j.2.1 l), lt_min i.2.2 j.2.2⟩,
      fun G hG l hl => (hG l (List.mem_append_left _ hl)).trans (by simp),
      fun G hG l hl => (hG l (List.mem_append_right _ hl)).trans (by simp)⟩
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => not_lt.1 fun hlt =>
    Set.disjoint_left.1 hi ⟨hG, hlt.le⟩ h⟩

end entropy_decomposition_determinant
