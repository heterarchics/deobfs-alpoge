import Proofs.scheme_derivation_covering

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain smooth_proper_integral_curve IsLocalRing

theorem prop_a13_unconditionally_holds : valuation_order_implies_height_bound := by
  intro hN hL hl F E _ _ _ _ _ C C' p 𝒳 f i hp hf h hh
  have fin := (hN E _ C' 𝒳 f i hf.1).2
  have iterate_set_finite : ∀ P : HeightOneSpectrum (𝓞 E), Finite (closed_point_data f P.asIdeal) := fun P =>
    .of_injective _ (sigma_mk_injective (β := fun P : PrimeSpectrum (𝓞 E) => closed_point_data f P.asIdeal) (i := ⟨_, P.isPrime⟩))
  have hS : {P : HeightOneSpectrum (𝓞 E) | Nonempty (closed_point_data f P.asIdeal)}.Finite :=
    ((Set.finite_range fun x : Σ P : PrimeSpectrum (𝓞 E), closed_point_data f P.asIdeal => x.1.asIdeal).preimage
      (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).subset
        fun P ⟨q⟩ => ⟨⟨⟨_, P.isPrime⟩, q⟩, rfl⟩
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos), weighted_log_norm_sum_extended_scheme_height_properties, finsum_eq_sum_of_support_subset (s := hS.toFinset) _
    fun P hP => by_contra fun e => hP (have := not_nonempty_iff.1 fun c => e (hS.mem_toFinset.2 c); finsum_of_isEmpty _)]
  convert hh E C' p hS.toFinset (fun P => ∑ᶠ q : closed_point_data f P.asIdeal, q.1.2) hp fun l _ => ?_ using 2 with P
  · have := Fintype.ofFinite (closed_point_data f P.asIdeal)
    simp only [finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_mul]
  obtain ⟨𝒴, g, j, e, h1, h2⟩ := hl E C' 𝒳 f i l hf
  refine ((hL E C' l).2.2.2 _).2 ⟨𝒴, g, j, h1, ?_⟩
  have := Fintype.ofFinite (closed_point_data f l.asIdeal)
  have := (hN E _ C' 𝒴 g j h1.1).2
  have : Finite (closed_point_data g (maximalIdeal _)) := .of_injective _ (sigma_mk_injective
    (β := fun P : PrimeSpectrum (modular_action_structure l) => closed_point_data g P.asIdeal) (i := ⟨maximalIdeal _, inferInstance⟩))
  have := Fintype.ofFinite (closed_point_data g (maximalIdeal _))
  simp only [finsum_eq_sum_of_fintype, ← h2]
  rw [← Finset.sum_map Finset.univ e fun q => q.1.2]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem implies_extended_scheme_height_properties_2 (hD : height_inequality_with_log_term) (hR : genus_rank_formula) (hL : height_one_spectrum_properties) (hδ : height_lower_bound_via_morphism) : bound_implies_height_implication := by
  rintro hF g d ε A hg h F E _ _ _ _ _ C C' p 𝒳 f i hp hd rfl hf n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f1 f2 hκ rfl hΔ hN
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := h F C Δ N hd rfl hΔ hN
  have hk : κ ≤ frame_degree C 2 - frame_degree C 1 := by
    obtain ⟨r1, r2⟩ := hR F E C C' p 𝒳 f i hp hf.1 hg
    have h1 : n₁ ≤ n₂ := by rw [← f1.rank, ← f2.rank, r1, r2 2 le_rfl]; omega
    have h2 : (n₁ : ℝ) * (1 : ℕ) / 2 ≤ n₂ * (2 : ℕ) / 2 := by
      have : (n₁ : ℝ) ≤ n₂ := Nat.cast_le.2 h1
      have : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
      push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg
      (show (1 : ℝ) ≤ (2 : NNReal) by norm_num))) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
    rw [hD F E C C' p 𝒳 f i hp hf.1 2 n₂ ξ₂ s₂ t₂ 2 two_pos f2 two_pos,
      hD F E C C' p 𝒳 f i hp hf.1 1 n₁ ξ₁ s₁ t₁ 2 one_pos f1 two_pos]
    linarith
  simp only [← (hL F C _).1, ← (hL F C _).2.1 hg]
  exact ⟨(hF F C).1, hk.trans exponential_size_bound, hδ F E C C' p 𝒳 f i hp hf _ product_le_exponential, hk.trans card_le_two_pow_threshold, hδ F E C C' p 𝒳 f i hp hf _ complex_expression_le_bound⟩

theorem height_bound_for_number_field.mono {F : Type} [Field F] [NumberField F] {C : smooth_proper_integral_curve F} {a b : ℝ} (h : height_bound_for_number_field C a)
    (e : a ≤ b) : height_bound_for_number_field C b := fun E _ _ _ C' p S n h1 h2 =>
  (h E C' p S n h1 h2).trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

theorem implies_extended_scheme_height_properties_3 (hS : bound_implies_height_implication) (hL : height_one_spectrum_properties) : main_conjunction_of_properties_extended_scheme_height_properties := by
  intro hF h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  refine ⟨fun g d ε hg hε => ?_, fun F _ _ g m hg hm => ?_, fun m => ?_⟩
  · obtain ⟨A1, a1⟩ := h1 g d ε hg hε
    obtain ⟨A2, a2⟩ := h3 g d ε hg hε
    obtain ⟨coeff_map_ideal_image, a3⟩ := h2 g d ε hg hε
    obtain ⟨homogeneous_ideal_membership, a_le_t_minus_invR_times_J_with_Q⟩ := h4 g d ε hg hε
    refine ⟨|A1| + |A2| + |coeff_map_ideal_image| + |homogeneous_ideal_membership|, hS hF g d ε _ hg fun F _ _ C Δ N hd hC hΔ hN => ?_⟩
    obtain rfl : N = _ := funext hN
    have hs : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, ∑ᶠ (l) (_ : count_in_N C l ≠ 0), φ l = ∑ l ∈ (hF F C).1.toFinset, φ l :=
      fun φ => finsum_mem_eq_finite_toFinset_sum φ (hF F C).1
    have hG : C.good_outside_finset (hF F C).1.toFinset := fun l hl => ((hF F C).2 l).1 (by simpa using hl)
    have := le_abs_self A1
    have := le_abs_self A2
    have := le_abs_self coeff_map_ideal_image
    have := le_abs_self homogeneous_ideal_membership
    have := abs_nonneg A1
    have := abs_nonneg A2
    have := abs_nonneg coeff_map_ideal_image
    have := abs_nonneg homogeneous_ideal_membership
    refine ⟨(a1 F C hd hC).trans (by rw [hΔ]; linarith), height_bound_for_number_field.mono (a2 F C _ _ hd hC hG rfl) ?_,
      (a3 F C hd hC).trans (by rw [hΔ]; linarith), height_bound_for_number_field.mono (a_le_t_minus_invR_times_J_with_Q F C _ _ hd hC hG rfl) ?_⟩
    · rw [hs, hΔ]
      linarith
    · simp only [hs, hΔ, add_mul _ ε, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      linarith
  · simpa only [(hL F _ _).1, (hL F _ _).2.2.1] using h5 F g m hg hm
  · obtain ⟨C, l, c1, c2, matrix_divisibility_implies_subspace_preservation, -⟩ := reduction_coordinate_height_dichotomy (m + 1) m.succ_pos
    obtain ⟨𝒳, f, i, four_element_fin_vector, shifted_cl_index⟩ := ((hL ℚ C l).2.2.1 _).1 matrix_divisibility_implies_subspace_preservation
    exact ⟨C, l, c1, (hL ℚ C l).1 ▸ c2, 𝒳, f, i, four_element_fin_vector, fun q => m.le_succ.trans (shifted_cl_index q)⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
