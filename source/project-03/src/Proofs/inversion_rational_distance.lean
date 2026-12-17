module
public import Proofs.collinear_cospherical_decomposition

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

private def inv_sub_center (O z : ℂ) : ℂ := (z - O)⁻¹

private lemma inv_sub_center_at_center (O : ℂ) : inv_sub_center O O = 0 := by
  simp [inv_sub_center]

private lemma inv_sub_center_injective (O : ℂ) : Function.Injective (inv_sub_center O) := by
  intro z w h
  simpa [inv_sub_center] using h

private lemma inv_sub_center_distance_formula {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖inv_sub_center O z - inv_sub_center O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  rw [inv_sub_center, inv_sub_center, inv_sub_inv (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw),
    norm_div, norm_mul, sub_sub_sub_cancel_right, norm_sub_rev w z]

private lemma affine_map_preserves_pairwise_rational_distance {O : ℂ} {S : Set ℂ}
    (hS : pairwise_rational_distance S) (hO : O ∈ S) :
    pairwise_rational_distance (inv_sub_center O '' S) := by
  rintro _ ⟨z, h_witness_4, rfl⟩ _ ⟨w, w_in_s, rfl⟩
  obtain ⟨q, hq⟩ := hS z h_witness_4 w w_in_s
  obtain ⟨q₁, hq₁⟩ := hS z h_witness_4 O hO
  obtain ⟨q₂, hq₂⟩ := hS w w_in_s O hO
  rcases eq_or_ne z O with rfl | h_xj_in_o
  · refine ⟨q₂⁻¹, ?_⟩
    rw [inv_sub_center_at_center, zero_sub, norm_neg, inv_sub_center, norm_inv, hq₂, Rat.cast_inv]
  rcases eq_or_ne w O with rfl | h_w_bound_2
  · refine ⟨q₁⁻¹, ?_⟩
    rw [inv_sub_center_at_center, sub_zero, inv_sub_center, norm_inv, hq₁, Rat.cast_inv]
  refine ⟨q / (q₁ * q₂), ?_⟩
  rw [inv_sub_center_distance_formula h_xj_in_o h_w_bound_2, hq, hq₁, hq₂, Rat.cast_div, Rat.cast_mul]

private lemma norm_eq_iff_re_half {w d : ℂ} (hw : w ≠ 0) :
    ‖w - d‖ = ‖d‖ ↔ (d * w⁻¹).re = 1 / 2 := by
  have hn : w.re * w.re + w.im * w.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hw
    rwa [Complex.normSq_apply] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    show d.re * (w.re / (w.re * w.re + w.im * w.im)) - d.im * (-w.im / (w.re * w.re + w.im * w.im))
      = (d.re * w.re + d.im * w.im) / (w.re * w.re + w.im * w.im) by ring, div_eq_iff hn]
  constructor <;> intro h <;> linarith

private lemma re_half_implies_collinear {d : ℂ} {A : Set ℂ} (hd : d ≠ 0)
    (hA : ∀ u ∈ A, (d * u).re = 1 / 2) : Collinear ℝ A := by
  have hn : d.re * d.re + d.im * d.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hd
    rwa [Complex.normSq_apply] at h
  have hn' : d.re ^ 2 + d.im ^ 2 ≠ 0 := by rwa [sq, sq]
  refine (collinear_iff_exists_forall_eq_smul_vadd A).2
    ⟨⟨d.re / (2 * (d.re * d.re + d.im * d.im)), -d.im / (2 * (d.re * d.re + d.im * d.im))⟩,
      ⟨d.im, d.re⟩, fun u hu => ⟨(d.re * u.im + d.im * u.re) / (d.re * d.re + d.im * d.im), ?_⟩⟩
  have h := hA u hu
  rw [Complex.mul_re] at h
  rw [vadd_eq_add, Complex.real_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (2 * d.re) * h
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (-(2 * d.im)) * h

private lemma re_half_two_points_implies_all {d u₁ sum_problem_instance_parameters : ℂ} {A : Set ℂ} (hA : Collinear ℝ A)
    (h₁ : u₁ ∈ A) (h₂ : sum_problem_instance_parameters ∈ A) (kernel_nonzero : u₁ ≠ sum_problem_instance_parameters) (hu₁ : (d * u₁).re = 1 / 2)
    (hu₂ : (d * sum_problem_instance_parameters).re = 1 / 2) : ∀ u ∈ A, (d * u).re = 1 / 2 := by
  intro u hu
  obtain ⟨r, rfl⟩ :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.1 (hA.mem_affineSpan_of_mem_of_ne h₁ h₂ hu kernel_nonzero)
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, mul_add,
    mul_left_comm, Complex.add_re, Complex.re_ofReal_mul, mul_sub, Complex.sub_re, hu₁, hu₂]
  ring

theorem uniform_cospherical_extraction_main : uniform_cospherical_extraction := by
  intro B hL S T hS hTS hB ⟨c, ρ, hc⟩
  obtain ⟨O, product_in_graded_ideal_2⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB).ne'
  have h_formally_smooth := hTS product_in_graded_ideal_2
  have hρ : ρ = ‖O - c‖ := by rw [← hc O product_in_graded_ideal_2, dist_eq_norm]
  have hd : c - O ≠ 0 := by
    intro h
    have hsub : T ⊆ {O} := fun z hz => by
      have h' := hc z hz
      rw [hρ, sub_eq_zero.mp h, sub_self, norm_zero, dist_eq_zero] at h'
      exact h'
    have h' := hB.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_singleton O))
    exact absurd (Nat.cast_lt.mp (h'.trans_eq Nat.cast_one.symm)) (by omega)
  have h_deriv_bound_4 : ∀ z ∈ T, z ≠ O → ((c - O) * inv_sub_center O z).re = 1 / 2 := fun z hz h_xj_in_o => by
    refine (norm_eq_iff_re_half (sub_ne_zero.mpr h_xj_in_o)).1 ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc z hz, hρ, norm_sub_rev]
  have hcard : ((B + 6 : ℕ) : ℕ∞) < (inv_sub_center O '' (T \ {O})).encard := by
    rw [(inv_sub_center_injective O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one product_in_graded_ideal_2]
    calc (T \ {O}).encard + 1 ≤ ((B + 6 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((B + 7 : ℕ) : ℕ∞) := by push_cast; ring
  obtain ⟨T'', t_double_exists, h_witness_74, hT''⟩ := hL _ _ (affine_map_preserves_pairwise_rational_distance hS h_formally_smooth)
    (Set.image_mono fun z hz => hTS hz.1) (lt_of_le_of_lt (by gcongr; omega) hcard)
    (re_half_implies_collinear hd (by rintro _ ⟨z, ⟨hypothesis_z, h_xj_in_o⟩, rfl⟩; exact h_deriv_bound_4 z hypothesis_z h_xj_in_o))
  have third_component_4 : 1 < (inv_sub_center O '' (T \ {O}) ∩ T'').encard := by
    refine lt_of_not_ge fun h => hcard.not_ge ?_
    calc (inv_sub_center O '' (T \ {O})).encard
        ≤ (inv_sub_center O '' (T \ {O}) ∩ T'' ∪ (inv_sub_center O '' S \ T'')).encard := by
          refine Set.encard_le_encard fun u hu => ?_
          by_cases hu_basis : u ∈ T''
          · exact Or.inl ⟨hu, hu_basis⟩
          · exact Or.inr ⟨Set.image_mono (fun z hz => hTS hz.1) hu, hu_basis⟩
      _ ≤ 1 + 4 := (Set.encard_union_le _ _).trans (add_le_add h h_witness_74)
      _ ≤ ((B + 6 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨u₁, sum_problem_instance_parameters, ⟨⟨z₁, ⟨hz_one, h_z1_eq⟩, rfl⟩, hu₁⟩, ⟨⟨z₂, ⟨z_proof, kernel_nonzero_proof⟩, rfl⟩, hu₂⟩, kernel_nonzero⟩ :=
    Set.one_lt_encard_iff.1 third_component_4
  have has_deriv_at_smul_single := re_half_two_points_implies_all hT'' hu₁ hu₂ kernel_nonzero (h_deriv_bound_4 z₁ hz_one h_z1_eq) (h_deriv_bound_4 z₂ z_proof kernel_nonzero_proof)
  have house_zero_eq_zero_house_function_and_theta_polynomials : (0 : ℂ) ∉ T'' := fun h => by simpa using has_deriv_at_smul_single 0 h
  refine ⟨{z ∈ S | dist z c = ρ}, fun z hz => hz.1, ?_, ⟨c, ρ, fun z hz => hz.2⟩⟩
  have hsub : insert 0 (inv_sub_center O '' (S \ {z ∈ S | dist z c = ρ})) ⊆
      inv_sub_center O '' S \ T'' := by
    rintro _ (rfl | ⟨z, ⟨h_witness_4, hz⟩, rfl⟩)
    · exact ⟨⟨O, h_formally_smooth, inv_sub_center_at_center O⟩, house_zero_eq_zero_house_function_and_theta_polynomials⟩
    refine ⟨⟨z, h_witness_4, rfl⟩, fun h => hz ⟨h_witness_4, ?_⟩⟩
    have h_xj_in_o : z ≠ O := by
      rintro rfl
      exact house_zero_eq_zero_house_function_and_theta_polynomials (inv_sub_center_at_center z ▸ h)
    have h' := (norm_eq_iff_re_half (sub_ne_zero.mpr h_xj_in_o)).2 (has_deriv_at_smul_single _ h)
    rw [sub_sub_sub_cancel_right] at h'
    rw [dist_eq_norm, h', hρ, norm_sub_rev]
  have hnot : (0 : ℂ) ∉ inv_sub_center O '' (S \ {z ∈ S | dist z c = ρ}) := by
    rintro ⟨z, ⟨h_witness_4, hz⟩, h⟩
    rw [← inv_sub_center_at_center O] at h
    exact hz ⟨h_witness_4, inv_sub_center_injective O h ▸ hc O product_in_graded_ideal_2⟩
  have h := (Set.encard_le_encard hsub).trans h_witness_74
  rw [Set.encard_insert_of_notMem hnot, (inv_sub_center_injective O).encard_image] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h.trans_eq (by norm_num))

end valuation_height_bounds_3.quadratic_field_height_bounds
