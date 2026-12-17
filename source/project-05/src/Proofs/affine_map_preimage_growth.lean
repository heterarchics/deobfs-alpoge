module
public import Proofs.sextic_lift_chain

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Complex bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

private theorem affine_map_scales_distance (c b z w : ℂ) : dist (c * z + b) (c * w + b) = ‖c‖ * dist z w := by
  rw [dist_eq, dist_eq, ← norm_mul]
  congr 1
  ring

private theorem affine_preimage_is_disk {a : ℂ} (ha : a ≠ 0) (b : ℂ) {p q e : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) : ∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      (fun z ↦ a * z + b) ⁻¹' real_line_in_complex p q e = real_line_in_complex a' b' c' := by
  refine ⟨p * a.re + q * a.im, q * a.re - p * a.im, e - p * b.re - q * b.im, ?_, ?_⟩
  · by_contra! h0
    have hn : normSq a ≠ 0 := (normSq_pos.2 ha).ne'
    rcases hpq with hp | hq
    · refine hp ((mul_eq_zero.1 (?_ : p * normSq a = 0)).resolve_right hn)
      rw [normSq_apply]
      linear_combination a.re * h0.1 - a.im * h0.2
    · refine hq ((mul_eq_zero.1 (?_ : q * normSq a = 0)).resolve_right hn)
      rw [normSq_apply]
      linear_combination a.im * h0.1 + a.re * h0.2
  · ext z
    simp only [Set.mem_preimage, real_line_in_complex, Set.mem_ofPred_eq, add_re, mul_re, add_im, mul_im]
    constructor <;> intro h <;> linear_combination h

private theorem affine_preimage_is_sphere {a : ℂ} (ha : a ≠ 0) (b u₀ : ℂ) (r : ℝ) :
    (fun z ↦ a * z + b) ⁻¹' Metric.sphere u₀ r = Metric.sphere ((u₀ - b) / a) (r / ‖a‖) := by
  ext z
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hz : a * z + b - u₀ = a * (z - (u₀ - b) / a) := by
    field_simp
    ring
  simp only [Set.mem_preimage, Metric.mem_sphere, dist_eq, hz, norm_mul]
  rw [eq_div_iff hn.ne', mul_comm]

private theorem is_circle_or_sphere.preimage_under_affine_map_preserves_property {Γ : Set ℂ} (hΓ : is_circle_or_sphere Γ)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) : is_circle_or_sphere ((fun z ↦ a * z + b) ⁻¹' Γ) := by
  rcases hΓ with ⟨p, q, e, hpq, rfl⟩ | ⟨u₀, r, hr, rfl⟩
  · obtain ⟨a', b', c', hab, hpre⟩ := affine_preimage_is_disk ha b (e := e) hpq
    exact Or.inl ⟨a', b', c', hab, hpre⟩
  · rw [affine_preimage_is_sphere ha]
    exact Or.inr ⟨_, _, div_pos hr (norm_pos_iff.2 ha), rfl⟩

private theorem lift_growth_inequality_algebraic_height_bounds_2_4 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g * G (g * g) ≤ G' g := by
  have hG := hL.1
  have hsq : g * g ≤ G^[1] g := hG.entropy_subadditive (i := 0) le_rfl le_rfl
  exact hL.le (hG.entropy_subadditive (hG.le_iterate_self 2 g) (hG.iterate_bound_apply_g hsq)) (by norm_num)

theorem lift_preserves_growth_implies_property_a : lift_preserves_growth_property_algebraic_height_bounds_2 := by
  intro G G' hL hN g S p hS hB hcol
  obtain ⟨hinj, hpS, hpd⟩ := hB
  obtain ⟨t, ht, hdt⟩ := hpd 0 1
  have hd : p 1 - p 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  set c := (p 1 - p 0)⁻¹ with h_c_def
  have hc : c ≠ 0 := inv_ne_zero hd
  have hct : ‖c‖ * t = 1 := by
    rw [← hdt, dist_comm, dist_eq, h_c_def, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]
  have derivation_valuation_transfer_from_hypotheses : ‖c‖ = (t : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left hct
  set σ : ℂ → ℂ := fun z ↦ c * z + -(c * p 0) with hσ
  have sigma_threshold (z w : ℂ) : dist (σ z) (σ w) = ‖c‖ * dist z w := affine_map_scales_distance c _ z w
  have h_trivial_ns : σ.Injective := fun z w h ↦ mul_left_cancel₀ hc (add_right_cancel h)
  have down {k : ℕ} {z w : ℂ} (h : dist_is_bounded_rational k z w) : dist_is_bounded_rational (k * g) (σ z) (σ w) := by
    obtain ⟨s, hs, theorem_aux⟩ := h
    refine ⟨s / t, hs.div_mem_set ht, ?_⟩
    rw [sigma_threshold, theorem_aux, derivation_valuation_transfer_from_hypotheses]
    push_cast
    ring
  have up {k : ℕ} {z w : ℂ} (h : dist_is_bounded_rational k (σ z) (σ w)) : dist_is_bounded_rational (g * k) z w := by
    obtain ⟨s, hs, theorem_aux⟩ := h
    refine ⟨t * s, ht.mul hs, ?_⟩
    rw [sigma_threshold] at theorem_aux
    push_cast
    rw [← theorem_aux, ← mul_assoc, mul_comm (t : ℝ), hct, one_mul]
  have hS' : pairwise_rational_distance (σ '' S) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq⟩ := hS z hz w hw
    refine ⟨q / t, ?_⟩
    rw [← dist_eq, sigma_threshold, dist_eq, hq, derivation_valuation_transfer_from_hypotheses]
    push_cast
    ring
  have hB' : injective_points_in_set_with_pairwise_property (g * g) (σ '' S) (σ ∘ p) :=
    ⟨h_trivial_ns.comp hinj, fun i ↦ ⟨p i, hpS i, rfl⟩, fun i j ↦ down (hpd i j)⟩
  have h₀ : (σ ∘ p) 0 = 0 := add_neg_cancel _
  have h₁ : (σ ∘ p) 1 = 1 := by
    change c * p 1 + -(c * p 0) = 1
    rw [← mul_neg, ← mul_add, ← sub_eq_add_neg, h_c_def, inv_mul_cancel₀ hd]
  have h₂ : ((σ ∘ p) 2).im ≠ 0 := by
    intro hasFDeriv_im_of_hasDerivAt
    refine hcol ((collinear_iff_of_mem (Set.mem_insert _ _)).2 ⟨p 1 - p 0, ?_⟩)
    have complex_sign_to_zmod2 : (σ ∘ p) 2 = c * (p 2 - p 0) := by
      change c * p 2 + -(c * p 0) = _
      ring
    have hasFDeriv_re_of_hasDerivAt : (((σ ∘ p) 2).re : ℂ) = c * (p 2 - p 0) := by
      rw [← complex_sign_to_zmod2]
      exact Complex.ext (by simp) (by simpa using hasFDeriv_im_of_hasDerivAt.symm)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨((σ ∘ p) 2).re, ?_⟩⟩
    rw [vadd_eq_add, Complex.real_smul, hasFDeriv_re_of_hasDerivAt, h_c_def]
    field_simp
    ring
  have back {T U : Set ℂ} (hU : all_points_satisfy_pairwise_property (G (g * g)) U (σ ∘ p)) (hTU : ∀ z ∈ T, σ z ∈ U) :
      all_points_satisfy_pairwise_property (G' g) T p :=
    fun z hz i ↦ (up (hU _ (hTU z hz) i)).mono (lift_growth_inequality_algebraic_height_bounds_2_4 hL g)
  obtain box_extension_bound | ⟨Γ, hΓ, ⟨e, he⟩, box_extension_bound⟩ := hN (g * g) (σ '' S) (σ ∘ p) hS' hB' h₀ h₁ h₂
  · exact Or.inl (back box_extension_bound fun z hz ↦ ⟨z, hz, rfl⟩)
  · exact Or.inr ⟨σ ⁻¹' Γ, hΓ.preimage_under_affine_map_preserves_property hc _, ⟨e, he⟩,
      back box_extension_bound fun z hz ↦ ⟨⟨z, hz.1, rfl⟩, hz.2⟩⟩

end valuation_height_bounds_4.algebraic_height_bounds
