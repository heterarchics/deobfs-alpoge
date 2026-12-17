module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace cone_sigma_preimage

theorem rat_cast_pow_eq_nat_pow (x : ℝ) (n : ℕ) : x ^ (((n : ℚ)) : ℝ) = x ^ n := by
  rw [Rat.cast_natCast, Real.rpow_natCast]

variable {σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms} {n : ℕ} {a s : ℚ}

theorem sigma_image_cone_membership (hσ : ∀ z, half_module σ z = (s * z.1 + a * z.2 ^ n, z.2)) (κ c : ℝ) (w : ℚ × ℚ) :
    half_module σ w ∈ approximate_power_region n a κ c ↔ |(s : ℝ)| * |(w.1 : ℝ)| ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [approximate_power_region, Set.mem_ofPred_eq, hσ, rat_cast_pow_eq_nat_pow]
  push_cast
  rw [add_sub_cancel_right, abs_mul]

theorem cone_membership_characterization (κ c : ℝ) (w : ℚ × ℚ) :
    w ∈ single_map_equivalence_data n κ c ↔ 0 < w.1 ∧ (w.1 : ℝ) ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [single_map_equivalence_data, Set.mem_ofPred_eq, rat_cast_pow_eq_nat_pow]

theorem sigma_fixes_origin (hσ : ∀ z, half_module σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) :
    half_module σ 0 = 0 := by
  rw [hσ]
  simp [zero_pow (Nat.one_le_iff_ne_zero.1 hn)]

theorem sigma_left_inverse (hσ : ∀ z, half_module σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) (z : ℚ × ℚ) :
    half_module σ ((z.1 - a * z.2 ^ n) / s, z.2) = z := by
  rw [hσ]
  ext
  · simp only
    field_simp
    ring
  · rfl

theorem sigma_integer_preimage_exists (hσ : ∀ z, half_module σ z = (s * z.1 + a * z.2 ^ n, z.2)) (e : ℤ)
    (hs : s * (e * a.den) = 1) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, half_module σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(e * (a.den * z.1 - a.num * z.2 ^ n), z.2), ?_⟩
  rw [hσ]
  ext
  · simp only
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination ((z.1 : ℚ) - a * (z.2 : ℚ) ^ n) * hs
  · rfl

theorem cone_preimage_inclusion (hσ : ∀ z, half_module σ z = (s * z.1 + a * z.2 ^ n, z.2)) {r κ c : ℝ} (hr : 0 < r)
    (hs : |(s : ℝ)| = r) {S : Set (ℚ × ℚ)} (hS : approximate_power_region n a κ c ⊆ S) :
    single_map_equivalence_data n (κ / r) c ⊆ half_module σ ⁻¹' S := by
  intro w hw
  rw [cone_membership_characterization] at hw
  obtain ⟨h0, h1, h2⟩ := hw
  refine hS ((sigma_image_cone_membership hσ κ c w).2 ⟨?_, h2⟩)
  have k_nonneg : (0 : ℝ) < w.1 := by exact_mod_cast h0
  rw [hs, abs_of_pos k_nonneg]
  calc r * (w.1 : ℝ) ≤ r * (κ / r * (w.2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 hr.le
    _ = κ * (w.2 : ℝ) ^ n := by field_simp

theorem sigma_preimage_cone_property (hσ : ∀ z, half_module σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 2 ≤ n) {κ c : ℝ}
    (hκ : 0 < κ)
    {S : Set (ℚ × ℚ)} (hS : approximate_power_region n a κ c ⊆ S) : field_setup (half_module σ ⁻¹' S) := by
  intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max c 1) (|(s : ℝ)| * |(A : ℝ)| / κ))
  refine ⟨N, fun z hz hcz => hS ((sigma_image_cone_membership hσ κ c z).2 ⟨?_, ?_⟩)⟩
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    have h1 : 1 < (z.2 : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (hN.trans h2)
    have hA : |(z.1 : ℝ)| ≤ |(A : ℝ)| * z.2 := by
      have : |z.1| ≤ A * z.2 := hz
      have : |(z.1 : ℝ)| ≤ A * z.2 := by exact_mod_cast this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have hB : |(s : ℝ)| * |(A : ℝ)| < κ * z.2 := by
      rw [mul_comm κ, ← div_lt_iff₀ hκ]
      exact (le_max_right _ _).trans_lt (hN.trans h2)
    calc |(s : ℝ)| * |(z.1 : ℝ)| ≤ |(s : ℝ)| * (|(A : ℝ)| * z.2) :=
          mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      _ = (|(s : ℝ)| * |(A : ℝ)|) * z.2 := by ring
      _ ≤ (κ * z.2) * z.2 := mul_le_mul_of_nonneg_right hB.le (by linarith)
      _ = κ * (z.2 : ℝ) ^ 2 := by ring
      _ ≤ κ * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hn) hκ.le
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hN.trans h2)

theorem two_sigma_cone_covering {σ₁ σ₂ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms} (h_growth_2 : ∀ z, half_module σ₁ z = (s * z.1 + a * z.2 ^ n, z.2))
    (h_sigma_7 : ∀ z, half_module σ₂ z = (-s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) {κ₁ κ₂ c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    approximate_power_region n a (min κ₁ κ₂ * |(s : ℝ)|) (max c₁ c₂) ⊆
      half_module σ₁ '' single_map_equivalence_data n κ₁ c₁ ∪ half_module σ₂ '' single_map_equivalence_data n κ₂ c₂ ∪ half_module σ₁ '' {z | |z.1| ≤ 0} := by
  intro z hz
  have hs' : (0 : ℝ) < |(s : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  have key : ∀ (τ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (t : ℚ) (κ' c' : ℝ), |(t : ℝ)| = |(s : ℝ)| → min κ₁ κ₂ ≤ κ' →
      c' ≤ max c₁ c₂ →
      (∀ w, half_module τ w = (t * w.1 + a * w.2 ^ n, w.2)) → 0 < (z.1 - a * z.2 ^ n) / t →
      ((z.1 - a * z.2 ^ n) / t, z.2) ∈ single_map_equivalence_data n κ' c' := by
    intro τ t κ' c' ht hκ' hc' hτ hpos
    have htne : t ≠ 0 := by
      rintro rfl
      simp at hpos
    have hz' := hz
    rw [← sigma_left_inverse hτ htne z, sigma_image_cone_membership hτ, ht] at hz'
    obtain ⟨hb, hz2⟩ := hz'
    have log_house_bound_4 : (0 : ℝ) < z.2 := lt_of_le_of_lt (le_max_of_le_left hc₁) hz2
    rw [cone_membership_characterization]
    refine ⟨hpos, ?_, lt_of_le_of_lt hc' hz2⟩
    have hb' : |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := by
      simp only at hb
      have h3 : |(s : ℝ)| * |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤
          |(s : ℝ)| * (min κ₁ κ₂ * (z.2 : ℝ) ^ n) := by linarith
      exact le_of_mul_le_mul_left h3 hs'
    calc (((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)
          ≤ |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| := le_abs_self _
      _ ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := hb'
      _ ≤ κ' * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hκ' (by positivity)
  rcases lt_trichotomy ((z.1 - a * z.2 ^ n) / s) 0 with h | h | h
  · refine Or.inl (Or.inr ⟨_, key σ₂ (-s) κ₂ c₂ (by push_cast; exact abs_neg _) (min_le_right _ _)
      (le_max_right _ _) h_sigma_7 ?_, sigma_left_inverse h_sigma_7 (neg_ne_zero.2 hs) z⟩)
    rw [div_neg]
    exact neg_pos.2 h
  · refine Or.inr ⟨_, ?_, sigma_left_inverse h_growth_2 hs z⟩
    simp only [Set.mem_ofPred_eq, h, abs_zero, le_refl]
  · exact Or.inl (Or.inl ⟨_, key σ₁ s κ₁ c₁ rfl (min_le_left _ _) (le_max_left _ _) h_growth_2 h,
      sigma_left_inverse h_growth_2 hs z⟩)

theorem cycle_depth_indicator (hL : filter_properties_axiom) (hT : algebraic_equivariance_properties) {f : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} {κ c r : ℝ}
    (hσ : ∀ z, half_module σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) (hr : 0 < r)
    (hsr : |(s : ℝ)| = r) (hκ : 0 < κ) (hc : 0 < c) (hS : approximate_power_region n a κ c ⊆ S)
    (h_normal_form : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, half_module σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (total_coeff_degree : 3 ≤ f.totalDegree) (p_j_eq_two_false : n = 1 ∨ 2 ≤ f.degreeOf 0)
    (h_bound_6 : (σ f).degreeOf 0 = f.degreeOf 0) (h_sum_bound_9 : n = 1 → (σ f).totalDegree = f.totalDegree)
    (hst : base_case_inductive_step (σ f) n) :
    schneider_transcendence_height f S ∨ ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ bounded_value_set_cardinality f (half_module σ '' single_map_equivalence_data n κ' c') ∧
      bounded_value_set_cardinality f (half_module σ '' {z | |z.1| ≤ 0}) := by
  have h0 := sigma_fixes_origin hσ hn
  have hpre : (3 ≤ (σ f).totalDegree ∧ ((n : ℚ)) ≤ 1) ∨ field_setup (half_module σ ⁻¹' S) := by
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨(h_sum_bound_9 rfl).symm ▸ total_coeff_degree, by norm_num⟩
    · exact Or.inr (sigma_preimage_cone_property hσ (by omega) hκ hS)
  rcases hst (half_module σ ⁻¹' S) ⟨κ / r, c, div_pos hκ hr, hc, cone_preimage_inclusion hσ hr hsr hS⟩ hpre with
    ⟨κ', c', hκ', hc', homogeneous_submodule_as_span⟩ | h | ⟨h1, h2⟩
  · exact Or.inr ⟨κ', c', hκ', hc', (hT σ f _ h0).2.2.2.2.2.2 h_normal_form homogeneous_submodule_as_span,
      (hT σ f _ h0).2.2.2.2.2.2 h_normal_form ((hL (σ f)).2.2 0).1⟩
  · exact Or.inl ((hT σ f S h0).2.2.2.2.2.1 h)
  · exfalso
    by_cases hn1 : n = 1
    · subst hn1
      exact h1 ⟨(h_sum_bound_9 rfl).symm ▸ total_coeff_degree, by norm_num⟩
    · have := p_j_eq_two_false.resolve_left hn1
      omega

end cone_sigma_preimage

open cone_sigma_preimage in
theorem integer_degree_step_implication_holds : integer_degree_step_implication := by
  intro hL hT hC f n μ a S hf hn h_tail_span_2 total_coeff_degree p_j_eq_two_false h_intro_32
  obtain ⟨κ, c, hκ, hc, hS⟩ := h_tail_span_2
  have hd : (0 : ℚ) < a.den := by exact_mod_cast a.pos
  have hs : (1 / (a.den : ℚ)) ≠ 0 := by positivity
  obtain ⟨σ₁, h_growth_2, h_adjoin_eq_top, sigma_two, q1_nat_degree, approximation_result⟩ := hC f n μ a (1 / a.den) hf hn hs
  obtain ⟨σ₂, h_sigma_7, h_sigma_cond_2, sigma_exists, h_total_degree, h_sigma_bound_2⟩ := hC f n μ a (-(1 / a.den)) hf hn (neg_ne_zero.2 hs)
  have hr : (0 : ℝ) < |((1 / (a.den : ℚ) : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  rcases cycle_depth_indicator hL hT h_growth_2 hn hr rfl hκ hc hS (sigma_integer_preimage_exists h_growth_2 1 (by push_cast; field_simp))
      total_coeff_degree p_j_eq_two_false q1_nat_degree approximation_result (h_intro_32 _ h_adjoin_eq_top sigma_two) with h | ⟨κ₁, c₁, hκ₁, hc₁, h₁, hl⟩
  · exact Or.inr h
  rcases cycle_depth_indicator hL hT h_sigma_7 hn hr (by rw [Rat.cast_neg, abs_neg]) hκ hc hS
      (sigma_integer_preimage_exists h_sigma_7 (-1) (by push_cast; field_simp)) total_coeff_degree p_j_eq_two_false h_total_degree h_sigma_bound_2
      (h_intro_32 _ h_sigma_cond_2 sigma_exists) with h | ⟨κ₂, c₂, hκ₂, -, h₂, -⟩
  · exact Or.inr h
  refine Or.inl
    ⟨min κ₁ κ₂ * |((1 / (a.den : ℚ) : ℚ) : ℝ)|, max c₁ c₂, ?_, lt_max_of_lt_left hc₁, ?_⟩
  · exact mul_pos (lt_min hκ₁ hκ₂) hr
  · exact (hL f).1 _ _ (two_sigma_cone_covering h_growth_2 h_sigma_7 hs hc₁.le)
      ((hL f).2.1 _ _ ((hL f).2.1 _ _ h₁ h₂) hl)
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
