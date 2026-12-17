module

public import Proofs.flat_metric_approximation
public import Proofs.convex_approximation_bounds
public import Proofs.squared_distance_convexity
public import Proofs.submodular_height_triangle
import Proofs.scaled_map_valuation_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem valuation_class_entropy_decomposition_determinant_2.flat_approximation_existence_entropy_decomposition_determinant_2 {P : Type} (G : valuation_class_entropy_decomposition_determinant_2 P) (ι : euclidean_plane → P) (H : Set euclidean_plane) (hH : Convex ℝ H) (c : euclidean_plane) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.diophantine_approximation_main_3 ∧ (∀ O, G.valuation_data_structure_bounded_ackermann_dependence_framework O → F.valuation_data_structure_bounded_ackermann_dependence_framework O) ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } :=
  scaled_map_valuation.exists_flat_dominating_scaled_map_valuation_2 G hH hc hι

private theorem convex_on_bounded_is_constant {f : euclidean_plane → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ} (hB : ∀ p, f p ≤ B)
    (a b : euclidean_plane) : f a ≤ f b := by
  have hlim : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1 - r) • b + (r • b + (a - b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr; exact valuation_class_entropy_decomposition_determinant_2.ext h

theorem flat_convex_on_from_linear_map (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → euclidean_plane => F.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr ball_image_subset => ?_⟩
  obtain rfl : a = 1 - r := eq_sub_of_add_eq ball_image_subset
  refine F.log_level_div T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.dist_eq_2, F.dist_eq_2, F.dist_eq_2, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v - ((1 - r) • y v + r • y' v) = r • (y v - y' v) by module,
    show (1 - r) • y v + r • y' v - y' v = (1 - r) • (y v - y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩

theorem flat_val_invariant_under_constant_shift (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (c : euclidean_plane) : F.val { x with y := fun v => x.y v + c } = F.val x := by
  have hconv : ConvexOn ℝ Set.univ fun c : euclidean_plane => F.val (mk_valuation_data_entropy_decomposition_determinant x.T fun v => x.y v + c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr ball_image_subset => by
      have h := (F.flat_convex_on_from_linear_map x.T).2 (Set.mem_univ fun v => x.y v + p) (Set.mem_univ fun v => x.y v + q) ha hr ball_image_subset
      have hy : (a • fun v => x.y v + p) + (r • fun v => x.y v + q) = fun v => x.y v + (a • p + r • q) := by
        obtain rfl : a = 1 - r := eq_sub_of_add_eq ball_image_subset
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd : ∀ c : euclidean_plane, F.val (mk_valuation_data_entropy_decomposition_determinant x.T fun v => x.y v + c) ≤ (∑ v, ‖x.y v‖) * x.log_card_sum := fun c =>
    F.val_bound_by_distance_to_point (x := mk_valuation_data_entropy_decomposition_determinant x.T fun v => x.y v + c) x.has_bound c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.dist_eq_2, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using le_antisymm (convex_on_bounded_is_constant hconv hbdd c 0) (convex_on_bounded_is_constant hconv hbdd 0 c)

theorem evaluation_map_continuous_on_complex_points (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) : Continuous fun G : Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom

theorem flat_compact_space_flat_convexity_interpolation_2 : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := valuation_class_entropy_decomposition_determinant_2.ultrafilter_limit_exists_rmk_norm_duality 𝒰 (fun G : Flat => G.tovaluation_class_entropy_decomposition_determinant_2) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.dist_eq_2 p q).le⟩
  have f_eq_dist : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (valuation_class_entropy_decomposition_determinant_2.val_convergence_implies_d_convergence hF p q) (tendsto_const_nhds.congr fun G => (G.dist_eq_2 p q).symm)
  refine ⟨⟨F, f_eq_dist⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF

instance : CompactSpace Flat := flat_compact_space_flat_convexity_interpolation_2

theorem flat_exists_scaled_isometry (f : euclidean_plane → euclidean_plane) {c : ℝ} (hc : 0 < c) (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, c * G.val x = (F.reindex_T f).val x) ∧ ∀ O, F.valuation_data_structure_bounded_ackermann_dependence_framework O → G.valuation_data_structure_bounded_ackermann_dependence_framework O :=
  ⟨⟨(F.reindex_T f).loc_scale c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [valuation_class_entropy_decomposition_determinant_2.scaling_d, valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.loc_scale (valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.reindex_T hO f) _ (inv_nonneg.2 hc.le)⟩

theorem local_agreement_of_sections : ∃ G : Flat, G.diophantine_approximation_main_3 ∧ G.equiv_structure F.tovaluation_class_entropy_decomposition_determinant_2 ∧ ∀ O, F.valuation_data_structure_bounded_ackermann_dependence_framework O → G.valuation_data_structure_bounded_ackermann_dependence_framework O := by
  obtain ⟨G, h1, h2, h3⟩ := F.tovaluation_class_entropy_decomposition_determinant_2.flat_approximation_existence_entropy_decomposition_determinant_2 id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.dist_eq_2 p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩

end Flat

theorem flat_origin_set_is_closed_entropy_decomposition_determinant_2 (O : growth_class_entropy_decomposition_determinant_2) : IsClosed {F : Flat | F.valuation_data_structure_bounded_ackermann_dependence_framework O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 valuation_subring_integral_2 H => ?_
  have hsub : {G : Flat | G.valuation_data_structure_bounded_ackermann_dependence_framework O} ⊆ {G | G.val (mk_valuation_data_entropy_decomposition_determinant S y) ≤ G.val (mk_valuation_data_entropy_decomposition_determinant T y)} := fun G hG => hG S T y hS hT hS0 valuation_subring_integral_2 H
  exact closure_minimal hsub (isClosed_le (Flat.evaluation_map_continuous_on_complex_points _) (Flat.evaluation_map_continuous_on_complex_points _)) hF

theorem flat_set_is_closed_entropy_decomposition_determinant_2 : IsClosed {F : Flat | F.diophantine_approximation_main_3} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub : {G : Flat | G.diophantine_approximation_main_3} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t * G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.evaluation_map_continuous_on_complex_points _) ((Flat.evaluation_map_continuous_on_complex_points x).const_mul t)) hF

private theorem flat_dominance_set_is_closed (F : Flat) : IsClosed {G : Flat | G.equiv_structure F.tovaluation_class_entropy_decomposition_determinant_2} := by
  simp only [valuation_class_entropy_decomposition_determinant_2.equiv_structure, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.evaluation_map_continuous_on_complex_points x) continuous_const

theorem flat_unique_minimal_element {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.equiv_structure F.tovaluation_class_entropy_decomposition_determinant_2 → G = F := by
  let _ : Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ G : c, IsClosed (K ∩ {G' : Flat | G'.equiv_structure G.1.tovaluation_class_entropy_decomposition_determinant_2}) := fun G => hK.inter (flat_dominance_set_is_closed _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G : c => K ∩ {G' : Flat | G'.equiv_structure G.1.tovaluation_class_entropy_decomposition_determinant_2})
      (fun G G' : c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat G).isCompact) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG h_option_equiv_eq => Flat.ext (funext fun x => le_antisymm (h_option_equiv_eq x) (hF.2 hG h_option_equiv_eq x))⟩

private theorem flat_dominance_from_unit_ball_inequality {F G : Flat} (hF : F.diophantine_approximation_main_3) (hG : G.diophantine_approximation_main_3)
    (h : ∀ l : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.equiv_structure F.tovaluation_class_entropy_decomposition_determinant_2 := fun x => by
  have hR : 0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)

theorem minimal_flat_with_liouville_property.flat_approximation_lemma (C : minimal_flat_with_liouville_property) (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  let I := {i : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t : I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.evaluation_map_continuous_on_complex_points l) continuous_const
  have hdir : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have ht_result : IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.evaluation_map_continuous_on_complex_points x) continuous_const)
  obtain ⟨i, hi⟩ := ht_result.isCompact.elim_directed_family_closed t nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (Set.disjoint_left.2 fun G hG h_aeval_ne_zero => by
    obtain rfl := C.minimal G hG.1 (flat_dominance_from_unit_ball_inequality (C.of_level_set_bound _ C.mem) (C.of_level_set_bound G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 h_aeval_ne_zero ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩

end entropy_decomposition_determinant
