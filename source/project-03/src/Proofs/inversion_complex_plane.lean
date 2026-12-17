module
public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open ComplexConjugate

private lemma rational_point_decomposition {a b g₁ g₂ : ℝ} (hn : a * a + b * b ≠ 0)
    (hg : g₁ * g₁ + g₂ * g₂ ≠ 0) (h : a * a + b * b = 2 * (a * g₁ + b * g₂)) :
    a / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * -g₂ +
        g₁ / (2 * (g₁ * g₁ + g₂ * g₂)) ∧
      b / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * g₁ +
        g₂ / (2 * (g₁ * g₁ + g₂ * g₂)) := by
  have hs : a * g₁ + b * g₂ ≠ 0 := fun h₀ => hn (by rw [h, h₀, mul_zero])
  have hg' : g₁ ^ 2 + g₂ ^ 2 ≠ 0 := by rwa [sq, sq]
  rw [h]
  constructor <;> field_simp <;> ring

private lemma cross_product_identity_quadratic_field_height_bounds {a b n v₁ v₂ r p₁ p₂ o₁ o₂ : ℝ} (hn : n ≠ 0)
    (h₁ : o₁ + a / n = r * v₁ + p₁) (h₂ : o₂ + b / n = r * v₂ + p₂) :
    a * v₂ - b * v₁ = ((p₁ - o₁) * v₂ - (p₂ - o₂) * v₁) * n := by
  have e₁ : p₁ - o₁ = a / n - r * v₁ := by linarith
  have e₂ : p₂ - o₂ = b / n - r * v₂ := by linarith
  rw [e₁, e₂]
  field_simp
  ring

private lemma parallel_vector_decomposition {a b v₁ v₂ : ℝ} (boolean_component_weight : v₁ * v₁ + v₂ * v₂ ≠ 0)
    (h : a * v₂ - b * v₁ = 0) :
    a = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₁ ∧
      b = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₂ := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff boolean_component_weight, eq_div_iff boolean_component_weight]
  exact ⟨by linear_combination v₂ * h, by linear_combination -v₁ * h⟩

private lemma circle_completion_of_square {a b v₁ v₂ k : ℝ} (hk : k ≠ 0)
    (h : a * v₂ - b * v₁ = k * (a * a + b * b)) :
    (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) =
      v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k)) := by
  have e : (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) -
      (v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k))) =
      (a * a + b * b) - (a * v₂ - b * v₁) / k := by ring
  rw [h, mul_div_cancel_left₀ _ hk, sub_self] at e
  exact sub_eq_zero.mp e

private def inversion_about_point (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma inversion_about_point_involutive (O z : ℂ) : inversion_about_point O (inversion_about_point O z) = z := by
  simp [inversion_about_point]

private lemma inversion_about_point_injective (O : ℂ) : Function.Injective (inversion_about_point O) :=
  Function.LeftInverse.injective (inversion_about_point_involutive O)

private lemma inversion_real_part (O z : ℂ) :
    (inversion_about_point O z).re = O.re + (z.re - O.re) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [inversion_about_point, Complex.add_re, Complex.inv_re, Complex.normSq_conj, Complex.conj_re,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma inversion_imaginary_part (O z : ℂ) :
    (inversion_about_point O z).im = O.im + (z.im - O.im) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [inversion_about_point, Complex.add_im, Complex.inv_im, Complex.normSq_conj, Complex.conj_im, neg_neg,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma norm_sq_nonzero_when_ne {O z : ℂ} (hz : z ≠ O) :
    (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) ≠ 0 := by
  have h := Complex.normSq_eq_zero.not.mpr (sub_ne_zero.mpr hz)
  rwa [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h

private lemma inversion_distance_formula {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖inversion_about_point O z - inversion_about_point O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  rw [inversion_about_point, inversion_about_point, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma inversion_on_circle_decomposition {O c z : ℂ} (hz : z ≠ O) (hc : ‖z - c‖ = ‖O - c‖) :
    ∃ r : ℝ, inversion_about_point O z =
      r * (Complex.I * (c - O)) + (O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ)) := by
  have hn := norm_sq_nonzero_when_ne hz
  have h_deriv_bound_4 : (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) =
      2 * ((z.re - O.re) * (c.re - O.re) + (z.im - O.im) * (c.im - O.im)) := by
    have h := congrArg (· ^ 2) hc
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    linear_combination h
  have hg : (c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im) ≠ 0 := by
    intro h
    have h₁ : c.re - O.re = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    have h₂ : c.im - O.im = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    apply hn
    rw [h_deriv_bound_4, h₁, h₂]
    ring
  obtain ⟨h₁, h₂⟩ := rational_point_decomposition hn hg h_deriv_bound_4
  refine ⟨((c.re - O.re) * (z.im - O.im) - (c.im - O.im) * (z.re - O.re)) /
    (((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) *
      ((c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im))), ?_⟩
  apply Complex.ext
  · simp only [inversion_real_part, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₁
  · simp only [inversion_imaginary_part, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₂

private lemma collinear_or_cospherical_under_inversion {O : ℂ} {U A : Set ℂ}
    (hA : Collinear ℝ A) (hU : ∀ z ∈ U, z ≠ O → inversion_about_point O z ∈ A) :
    Collinear ℝ U ∨ EuclideanGeometry.Cospherical U := by
  obtain ⟨p, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd A).1 hA
  have hU' : ∀ z ∈ U, z ≠ O → ∃ r : ℝ, inversion_about_point O z = r * v + p := fun z hz h_xj_in_o => by
    obtain ⟨r, hr⟩ := hp _ (hU z hz h_xj_in_o)
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  rcases eq_or_ne v 0 with rfl | boolean_component_weight
  · refine Or.inl ((collinear_pair ℝ O (inversion_about_point O p)).subset fun z hz => ?_)
    by_cases h_xj_in_o : z = O
    · exact Or.inl h_xj_in_o
    obtain ⟨r, hr⟩ := hU' z hz h_xj_in_o
    rw [mul_zero, zero_add] at hr
    refine Or.inr ?_
    rw [← hr, inversion_about_point_involutive]
    exact Set.mem_singleton z
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (p.re - O.re) * v.im - (p.im - O.im) * v.re := ⟨_, rfl⟩
  have h_shift_degree_eq : ∀ z ∈ U, (z.re - O.re) * v.im - (z.im - O.im) * v.re =
      k * ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := fun z hz => by
    by_cases h_xj_in_o : z = O
    · simp [h_xj_in_o]
    obtain ⟨r, hr⟩ := hU' z hz h_xj_in_o
    have h₁ := congrArg Complex.re hr
    have h₂ := congrArg Complex.im hr
    simp only [inversion_real_part, inversion_imaginary_part, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h₁ h₂
    rw [hk]
    linear_combination cross_product_identity_quadratic_field_height_bounds (norm_sq_nonzero_when_ne h_xj_in_o) h₁ h₂
  have v_none_eq_x : v.re * v.re + v.im * v.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr boolean_component_weight
    rwa [Complex.normSq_apply] at h
  rcases eq_or_ne k 0 with hk₀ | hk₀
  · refine Or.inl ((collinear_iff_exists_forall_eq_smul_vadd U).2 ⟨O, v, fun z hz => ?_⟩)
    have h := h_shift_degree_eq z hz
    rw [hk₀, zero_mul] at h
    obtain ⟨h₁, h₂⟩ := parallel_vector_decomposition v_none_eq_x h
    refine ⟨((z.re - O.re) * v.re + (z.im - O.im) * v.im) / (v.re * v.re + v.im * v.im), ?_⟩
    rw [vadd_eq_add, Complex.real_smul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₁
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₂
  · refine Or.inr ⟨O + ⟨v.im / (2 * k), -v.re / (2 * k)⟩,
      ‖(⟨v.im / (2 * k), -v.re / (2 * k)⟩ : ℂ)‖, fun z hz => ?_⟩
    have h := circle_completion_of_square hk₀ (h_shift_degree_eq z hz)
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    linear_combination h

theorem collinear_implies_collinear_or_cospherical_holds : collinear_implies_collinear_or_cospherical := by
  intro B hL S T hS hTS hB hT
  have hB' : (B : ℕ∞) < T.encard := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ B)) hB
  rcases hT with hT | ⟨c, ρ, hc⟩
  · obtain ⟨T', h_exists_t, hcard, hT'⟩ := hL S T hS hTS hB' hT
    exact ⟨T', h_exists_t, hcard, Or.inl hT'⟩
  obtain ⟨O, product_in_graded_ideal_2⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB').ne'
  have h_formally_smooth := hTS product_in_graded_ideal_2
  have log_height_rational_bound : pairwise_rational_distance (inversion_about_point O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨h_witness_4, h_xj_in_o⟩, rfl⟩ _ ⟨w, ⟨w_in_s, h_w_bound_2⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z h_witness_4 w w_in_s
    obtain ⟨q₁, hq₁⟩ := hS z h_witness_4 O h_formally_smooth
    obtain ⟨q₂, hq₂⟩ := hS w w_in_s O h_formally_smooth
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [inversion_distance_formula h_xj_in_o h_w_bound_2, hq, hq₁, hq₂]
    push_cast
    rfl
  have has_deriv_at_smul_single : Collinear ℝ (inversion_about_point O '' (T \ {O})) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ), Complex.I * (c - O), ?_⟩
    rintro _ ⟨z, ⟨hypothesis_z, h_xj_in_o⟩, rfl⟩
    have coeff_complex_height_bound : ‖z - c‖ = ‖O - c‖ := by
      rw [← Complex.dist_eq, ← Complex.dist_eq, hc z hypothesis_z, hc O product_in_graded_ideal_2]
    obtain ⟨r, hr⟩ := inversion_on_circle_decomposition h_xj_in_o coeff_complex_height_bound
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  have hcard : (B : ℕ∞) < (inversion_about_point O '' (T \ {O})).encard := by
    rw [(inversion_about_point_injective O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one product_in_graded_ideal_2]
    push_cast
    gcongr
  obtain ⟨T'', t_double_exists, h_witness_74, hT''⟩ :=
    hL _ _ log_height_rational_bound (Set.image_mono fun z hz => ⟨hTS hz.1, hz.2⟩) hcard has_deriv_at_smul_single
  refine ⟨{z ∈ S | z = O ∨ inversion_about_point O z ∈ T''}, fun z hz => hz.1, ?_,
    collinear_or_cospherical_under_inversion hT'' fun z hz h_xj_in_o => hz.2.resolve_left h_xj_in_o⟩
  calc (S \ {z ∈ S | z = O ∨ inversion_about_point O z ∈ T''}).encard
      = (inversion_about_point O '' (S \ {z ∈ S | z = O ∨ inversion_about_point O z ∈ T''})).encard :=
        ((inversion_about_point_injective O).encard_image _).symm
    _ ≤ (inversion_about_point O '' (S \ {O}) \ T'').encard := by
      refine Set.encard_le_encard ?_
      rintro _ ⟨z, ⟨h_witness_4, hz⟩, rfl⟩
      obtain ⟨h_xj_in_o, hypothesis_z⟩ := not_or.mp fun h => hz ⟨h_witness_4, h⟩
      exact ⟨⟨z, ⟨h_witness_4, h_xj_in_o⟩, rfl⟩, hypothesis_z⟩
    _ ≤ 4 := h_witness_74

end valuation_height_bounds_3.quadratic_field_height_bounds
