module

public import Proofs.flat_metric_approximation
public import Proofs.entropy_valuation_convexity

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.scaled_map_valuation

variable {P : Type} (G : valuation_class_entropy_decomposition_determinant_3 P) (ι : euclidean_plane → P) (c : euclidean_plane)

noncomputable def shifted_inclusion_map : valuation_class_entropy_decomposition_determinant_3 euclidean_plane := G.preimage_2 fun p => ι (c + p)

noncomputable def scaled_map (s : ℝ) : valuation_class_entropy_decomposition_determinant_3 euclidean_plane :=
  ((shifted_inclusion_map G ι c).preimage_2 fun p => s • p).scaling |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem scaled_val_decomposition {s : ℝ} (hs : 0 < s) (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) :
    (scaled_map G ι c s).val x = s⁻¹ * (shifted_inclusion_map G ι c).val (mk_problem_instance x.T fun v => s • x.y v) := by
  rw [scaled_map, valuation_class_entropy_decomposition_determinant_3.smul_val_apply, abs_of_pos hs]; rfl

theorem double_scaling_composition {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) :
    (scaled_map G ι c s).val (mk_problem_instance x.T fun v => t • x.y v) = t * (scaled_map G ι c (s * t)).val x := by
  simp only [scaled_val_decomposition G ι c hs, scaled_val_decomposition G ι c (mul_pos hs ht), mul_smul]
  field_simp

variable {ι c} {H : Set euclidean_plane}

theorem neighborhood_ray_membership_scaled_map_valuation_3 (hc : H ∈ 𝓝 c) (p : euclidean_plane) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ => c + s • p).tendsto' 0 c (by simp) hc

theorem scaled_metric_val_bound (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (scaled_map G ι c r).val x ≤ (shifted_inclusion_map G ι c).val x := by
  have hd : ∀ v, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      G.d (ι (c + a • x.y v)) (ι (c + b • x.y v)) = |a - b| * ‖x.y v‖ := fun v a ha b hb => by
    rw [hι _ (hH.add_smul_mem hc (hx v) ha) _ (hH.add_smul_mem hc (hx v) hb), dist_add_left,
      dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hr' := Set.Ioc_subset_Icc_self hr
  have h := G.rescale_2 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) (fun v => ι (c + (1 : ℝ) • x.y v))
    (fun v => ι (c + r • x.y v)) hr' fun v => by
      rw [hd v 0 (by norm_num) r hr', hd v r hr' 1 (by norm_num),
        hd v 0 (by norm_num) 1 (by norm_num), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨by simp [abs_of_pos hr.1], by simp⟩
  rw [G.main_conclusion_from_eleven_hypotheses_integral_section_main x.T (fun v => ι (c + (0 : ℝ) • x.y v)) fun _ _ => by simp, mul_zero,
    zero_add] at h
  simp only [one_smul] at h
  rw [scaled_val_decomposition G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact h

theorem scaled_metric_val_tendsto_exists (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) : ∃ a, Tendsto (fun s => (scaled_map G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun v => neighborhood_ray_membership_scaled_map_valuation_3 hc (x.y v))
  have mono : MonotoneOn (fun s => (scaled_map G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst => by
    have := scaled_metric_val_bound G hH (mem_of_mem_nhds hc) hι (mk_problem_instance x.T fun v => t • x.y v) (hsub ht)
      (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
    rw [double_scaling_composition G ι c (div_pos hs.1 ht.1) ht.1, div_mul_cancel₀ _ ht.1.ne'] at this
    simp only [scaled_val_decomposition G ι c ht.1, le_inv_mul_iff₀ ht.1]
    exact this
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact (scaled_map G ι c s).s_nonneg x⟩⟩

theorem scaled_metric_isometry_eventually (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (p q : euclidean_plane) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (scaled_map G ι c s).d p q = dist p q := by
  filter_upwards [neighborhood_ray_membership_scaled_map_valuation_3 hc p, neighborhood_ray_membership_scaled_map_valuation_3 hc q, self_mem_nhdsWithin]
    with s hp hq (hs : 0 < s)
  simp only [scaled_map, valuation_class_entropy_decomposition_determinant_3.smul_d_apply, shifted_inclusion_map, valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem flat_from_limit_is_flat (F : Flat)
    (h : ∀ x, Tendsto (fun s => (scaled_map G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.diophantine_approximation_main_4 := by
  intro x t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.main_conclusion_from_eleven_hypotheses_integral_section_main x.T _ fun _ _ => by simp
  have hst : Tendsto (· * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun s : ℝ => s * t).tendsto' 0 0 (zero_mul t)).mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (mk_problem_instance x.T fun v => t • x.y v))
    ((((h x).comp hst).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (double_scaling_composition G ι c hs ht x).symm

theorem exists_flat_dominating_scaled_map_valuation_3 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.diophantine_approximation_main_4 ∧ (∀ O, G.valuation_ordering_property O → F.valuation_ordering_property O) ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, (∀ v, c + x.y v ∈ H) → F.val x ≤ (shifted_inclusion_map G ι c).val x := by
  choose f hf using scaled_metric_val_tendsto_exists G hH hc hι
  obtain ⟨F, rfl, hF⟩ := valuation_class_entropy_decomposition_determinant_3.limit_preserves_openness (scaled_map G ι c) f hf
  have dist_eq_3 : ∀ p q, F.d p q = dist p q := fun p q => tendsto_nhds_unique (valuation_class_entropy_decomposition_determinant_3.distance_continuity_under_limit hf p q)
    (tendsto_const_nhds.congr' ((scaled_metric_isometry_eventually G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, dist_eq_3⟩, flat_from_limit_is_flat G ⟨F, dist_eq_3⟩ hf,
    fun O hO => hF O (.of_forall fun s =>
      valuation_class_entropy_decomposition_determinant_3.valuation_ordering_property.scaling (valuation_class_entropy_decomposition_determinant_3.valuation_ordering_property.preimage_2 (valuation_class_entropy_decomposition_determinant_3.valuation_ordering_property.preimage_2 hO _) _) _ _),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  exact scaled_metric_val_bound G hH (mem_of_mem_nhds hc) hι x hx hr

end entropy_decomposition_determinant.scaled_map_valuation
