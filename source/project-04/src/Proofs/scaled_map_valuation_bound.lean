module

public import Proofs.flat_metric_approximation
public import Proofs.convex_approximation_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.scaled_map_valuation

variable {P : Type} (G : valuation_class_entropy_decomposition_determinant_2 P) (ι : euclidean_plane → P) (c : euclidean_plane)

noncomputable def shifted_inclusion_map : valuation_class_entropy_decomposition_determinant_2 euclidean_plane := G.reindex_T fun p => ι (c + p)

noncomputable def scaled_map (s : ℝ) : valuation_class_entropy_decomposition_determinant_2 euclidean_plane :=
  ((shifted_inclusion_map G ι c).reindex_T fun p => s • p).loc_scale |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem scaled_map_val_formula {s : ℝ} (hs : 0 < s) (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) :
    (scaled_map G ι c s).val x = s⁻¹ * (shifted_inclusion_map G ι c).val (mk_valuation_data_entropy_decomposition_determinant x.T fun v => s • x.y v) := by
  rw [scaled_map, valuation_class_entropy_decomposition_determinant_2.scaling_val, abs_of_pos hs]
  rfl

theorem scaled_map_preserves_open {O : growth_class_entropy_decomposition_determinant_2} (h : G.valuation_data_structure_bounded_ackermann_dependence_framework O) (s : ℝ) : (scaled_map G ι c s).valuation_data_structure_bounded_ackermann_dependence_framework O :=
  valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.loc_scale (valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.reindex_T (valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.reindex_T h _) _) _ _

theorem scaling_val_identity {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) :
    (scaled_map G ι c s).val (mk_valuation_data_entropy_decomposition_determinant x.T fun v => t • x.y v) = t * (scaled_map G ι c (s * t)).val x := by
  rw [scaled_map_val_formula G ι c hs, scaled_map_val_formula G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set euclidean_plane}

theorem neighborhood_ray_membership_scaled_map_valuation_2 (hc : H ∈ 𝓝 c) (p : euclidean_plane) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem scaled_tangent_val_bound (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (shifted_inclusion_map G ι c).val (mk_valuation_data_entropy_decomposition_determinant x.T fun v => r • x.y v) ≤ r * (shifted_inclusion_map G ι c).val x := by
  have h := G.log_level_div x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.main_conclusion_from_eleven_hypotheses_integral_section_main x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem val_monotone_in_parameter (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (scaled_map G ι c r).val x ≤ (shifted_inclusion_map G ι c).val x := by
  rw [scaled_map_val_formula G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact scaled_tangent_val_bound G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem val_tendsto_exists (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) : ∃ a, Tendsto (fun s => (scaled_map G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => neighborhood_ray_membership_scaled_map_valuation_2 hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact valuation_class_entropy_decomposition_determinant_2.nonneg_s ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := val_monotone_in_parameter G hH (mem_of_mem_nhds hc) hι (mk_valuation_data_entropy_decomposition_determinant x.T fun v => t • x.y v) (hmem ht) hr
  rw [scaling_val_identity G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (scaled_map G ι c s).val x ≤ (scaled_map G ι c t).val x
  rwa [scaled_map_val_formula G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem eventually_metric_preserved (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : euclidean_plane) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (scaled_map G ι c s).d p q = dist p q := by
  filter_upwards [neighborhood_ray_membership_scaled_map_valuation_2 hc p, neighborhood_ray_membership_scaled_map_valuation_2 hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [scaled_map, shifted_inclusion_map, valuation_class_entropy_decomposition_determinant_2.scaling_d, valuation_class_entropy_decomposition_determinant_2.map_d_valuation, valuation_class_entropy_decomposition_determinant_2.map_d_valuation, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem flat_from_limit (F : Flat) (h : ∀ x, Tendsto (fun s => (scaled_map G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.diophantine_approximation_main_3 := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.main_conclusion_from_eleven_hypotheses_integral_section_main x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (scaling_val_identity G ι c hs ht x).symm

theorem exists_flat_dominating_scaled_map_valuation_2 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.diophantine_approximation_main_3 ∧ (∀ O, G.valuation_data_structure_bounded_ackermann_dependence_framework O → F.valuation_data_structure_bounded_ackermann_dependence_framework O) ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, (∀ v, c + x.y v ∈ H) → F.val x ≤ (shifted_inclusion_map G ι c).val x := by
  choose f hf using val_tendsto_exists G hH hc hι
  obtain ⟨F, rfl, infimum_related_value⟩ := valuation_class_entropy_decomposition_determinant_2.limit_exists_with_property (scaled_map G ι c) f hf
  have f_eq_dist : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (valuation_class_entropy_decomposition_determinant_2.val_convergence_implies_d_convergence hf p q)
      (tendsto_const_nhds.congr' ((eventually_metric_preserved G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, f_eq_dist⟩, flat_from_limit G _ hf, fun O hO => infimum_related_value O (.of_forall (scaled_map_preserves_open G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact val_monotone_in_parameter G hH (mem_of_mem_nhds hc) hι x hx hs

end entropy_decomposition_determinant.scaled_map_valuation
