module
public import Proofs.sextic_lift_chain

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open ComplexConjugate valuation_height_bounds_4.valuation_log_height_conjectures bounded_height_framework.V.algebraic_independence_bounding

private def inversion_about_point (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma inversion_about_point_involutive (O z : ℂ) : inversion_about_point O (inversion_about_point O z) = z := by
  simp [inversion_about_point]

private lemma inversion_about_point_injective (O : ℂ) : Function.Injective (inversion_about_point O) :=
  Function.LeftInverse.injective (inversion_about_point_involutive O)

private lemma inv_dist_formula {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    dist (inversion_about_point O z) (inversion_about_point O w) = dist z w / (dist z O * dist w O) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  simp only [Complex.dist_eq]
  rw [inversion_about_point, inversion_about_point, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma inv_origin_distance (O z : ℂ) :
    dist (inversion_about_point O z) O = (dist z O)⁻¹ := by
  rw [Complex.dist_eq, Complex.dist_eq, inversion_about_point, add_sub_cancel_left, norm_inv,
    Complex.norm_conj]

private lemma sphere_to_halfplane_equiv {O c z : ℂ} (hz : z ≠ O) :
    z ∈ Metric.sphere c ‖O - c‖ ↔ inversion_about_point O z ∈ real_line_in_complex (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im)) := by
  have hn : (z.re - O.re) ^ 2 + (z.im - O.im) ^ 2 ≠ 0 := by
    have := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    nlinarith
  rw [Metric.mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [real_line_in_complex, Set.mem_ofPred_eq, inversion_about_point, Complex.add_re, Complex.add_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_conj, Complex.conj_re, Complex.conj_im]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    field_simp at h
    linear_combination -h

private lemma inv_preserves_order_forward {a b c : ℕ} {O z w : ℂ} (hzw : dist_is_bounded_rational a z w)
    (hz : dist_is_bounded_rational b z O) (hw : dist_is_bounded_rational c w O) (h_xj_in_o : z ≠ O) (h_w_bound : w ≠ O) :
    dist_is_bounded_rational (a * (b * c)) (inversion_about_point O z) (inversion_about_point O w) := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t / (s * s'), ht.div_mem_set (hs.mul hs'), ?_⟩
  rw [inv_dist_formula h_xj_in_o h_w_bound, hzw, hz, hw]
  push_cast
  rfl

private lemma inv_preserves_order_backward {a b c : ℕ} {O z w : ℂ}
    (hzw : dist_is_bounded_rational a (inversion_about_point O z) (inversion_about_point O w)) (hz : dist_is_bounded_rational b z O)
    (hw : dist_is_bounded_rational c w O) (h_xj_in_o : z ≠ O) (h_w_bound : w ≠ O) : dist_is_bounded_rational (a * b * c) z w := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t * s * s', (ht.mul hs).mul hs', ?_⟩
  have hz₀ : dist z O ≠ 0 := dist_ne_zero.mpr h_xj_in_o
  have hw₀ : dist w O ≠ 0 := dist_ne_zero.mpr h_w_bound
  rw [inv_dist_formula h_xj_in_o h_w_bound] at hzw
  push_cast
  rw [← hzw, ← hz, ← hw]
  field_simp

private lemma inv_order_to_origin {a : ℕ} {O z : ℂ} (h : dist_is_bounded_rational a z O) :
    dist_is_bounded_rational a (inversion_about_point O z) O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t⁻¹, ht.mem_inv_x, by rw [inv_origin_distance, h, Rat.cast_inv]⟩

theorem sphere_lift_chain_main_theorem : sphere_lift_chain := by
  intro G G' hGG' hT hL g S hS c r hr u w hu hw w_in_s hwu z ⟨h_witness_3, coeff_complex_height_bound⟩ i
  have hG := hGG'.1
  set O := u 2
  have h_formally_smooth_7 : O ∈ S := (hu.2.1 2).1
  have valuation_char : O ∈ Metric.sphere c r := (hu.2.1 2).2
  obtain rfl : r = ‖O - c‖ := by rw [Metric.mem_sphere, Complex.dist_eq] at valuation_char; exact valuation_char.symm
  have h_g_dominates : g ≤ G' g := hGG'.le (hG.le_iterate_self 0 g) (by norm_num)
  by_cases h_xj_in_o : z = O
  · rw [h_xj_in_o]
    exact (hu.2.2 2 i).mono h_g_dominates
  have boolean_component_weight : c - O ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hr
    exact lt_irrefl 0 hr
  have hab : 2 * (c - O).re ≠ 0 ∨ 2 * (c - O).im ≠ 0 := by
    by_contra h
    push Not at h
    exact boolean_component_weight (Complex.ext (by simpa using h.1) (by simpa using h.2))
  have hS' : pairwise_rational_distance (inversion_about_point O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨h_witness_3, h_xj_in_o⟩, rfl⟩ _ ⟨w, ⟨w_in_s, h_w_bound⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z h_witness_3 w w_in_s
    obtain ⟨q₁, hq₁⟩ := hS z h_witness_3 O h_formally_smooth_7
    obtain ⟨q₂, hq₂⟩ := hS w w_in_s O h_formally_smooth_7
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [← Complex.dist_eq, inv_dist_formula h_xj_in_o h_w_bound, Complex.dist_eq, Complex.dist_eq,
      Complex.dist_eq, hq, hq₁, hq₂]
    push_cast
    rfl
  have kernel_nonzero (j : Fin 2) : u j.castSucc ≠ O := fun h => Fin.castSucc_ne_last j (hu.1 h)
  have h_w_bound (j : Fin 5) : w j ≠ O := fun h => (w_in_s j).2 (h ▸ valuation_char)
  set k := g * (g * g)
  set u' : Fin 2 → ℂ := fun j => inversion_about_point O (u j.castSucc)
  have hbase : injective_points_in_set_with_pairwise_property k (inversion_about_point O '' (S \ {O}) ∩ real_line_in_complex (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im))) u' := by
    refine ⟨(inversion_about_point_injective O).comp (hu.1.comp (Fin.castSucc_injective 2)), fun j =>
      ⟨⟨_, ⟨(hu.2.1 _).1, kernel_nonzero j⟩, rfl⟩,
        (sphere_to_halfplane_equiv (kernel_nonzero j)).1 (hu.2.1 _).2⟩, fun j j' => ?_⟩
    exact inv_preserves_order_forward (hu.2.2 _ _) (hu.2.2 _ 2) (hu.2.2 _ 2) (kernel_nonzero j) (kernel_nonzero j')
  have hb := hL k _ hS' _ _ _ hab u' (inversion_about_point O ∘ w) hbase
    ((inversion_about_point_injective O).comp hw)
    (fun j => ⟨⟨w j, ⟨(w_in_s j).1, h_w_bound j⟩, rfl⟩,
      fun h => (w_in_s j).2 ((sphere_to_halfplane_equiv (h_w_bound j)).2 h)⟩)
    (by
      rintro _ ⟨j, rfl⟩ j'
      exact inv_preserves_order_forward (hwu _ ⟨j, rfl⟩ _) (hwu _ ⟨j, rfl⟩ 2) (hu.2.2 _ 2) (h_w_bound j)
        (kernel_nonzero j'))
  have hzb := hb (inversion_about_point O z)
    ⟨⟨z, ⟨h_witness_3, h_xj_in_o⟩, rfl⟩, (sphere_to_halfplane_equiv h_xj_in_o).1 coeff_complex_height_bound⟩
  set m := G k + k + g
  have cover_by_balls (j : Fin 2) : dist_is_bounded_rational m O (u' j) :=
    (inv_order_to_origin (hu.2.2 _ 2)).symm.mono (by omega)
  obtain ⟨q, hq⟩ := hS z h_witness_3 O h_formally_smooth_7
  have h_z_in_o : dist_is_bounded_rational (G m) z O := by
    have := hT m (u' 0) (u' 1) (inversion_about_point O z) O ((hbase.1.ne (by decide)))
      ((hbase.2.2 0 1).mono (by omega)) ((hzb 0).mono (by omega)) ((hzb 1).mono (by omega))
      (cover_by_balls 0) (cover_by_balls 1)
      ⟨q⁻¹, by rw [inv_origin_distance, Complex.dist_eq, hq, Rat.cast_inv]⟩
    simpa only [inversion_about_point_involutive] using inv_order_to_origin this
  have hk : k ≤ G^[2] g := hG.entropy_subadditive (hG.le_iterate_self 1 g)
    (hG.entropy_subadditive (hG.le_iterate_self 0 g) (hG.le_iterate_self 0 g))
  have h_dim_bound : G k ≤ G^[3] g := hG.iterate_bound_apply_g hk
  have hm : m ≤ G^[5] g :=
    hG.c_plus_8_le_C (hG.c_plus_8_le_C h_dim_bound (hG.up hk (by norm_num))) (hG.le_iterate_self 4 g)
  have measurable_g : G m ≤ G^[6] g := hG.iterate_bound_apply_g hm
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h_z_in_o.mono (hGG'.le measurable_g (by norm_num))
  · refine (inv_preserves_order_backward (hzb j) h_z_in_o (hu.2.2 _ 2) h_xj_in_o (kernel_nonzero j)).mono
      (hGG'.le (i := 8) ?_ (by norm_num))
    exact hG.entropy_subadditive (hG.entropy_subadditive (hG.up h_dim_bound (by norm_num)) measurable_g) (hG.le_iterate_self 7 g)

end valuation_height_bounds_4.algebraic_height_bounds
