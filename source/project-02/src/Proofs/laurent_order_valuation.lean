import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



section
open CategoryTheory AlgebraicGeometry
open scoped LaurentSeries

theorem laurent_order_nonneg_iff {F : Type} [Field F] (g : F⸨X⸩) :
    0 ≤ g.order ↔ ∀ n : ℤ, n < 0 → g.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hg : g ≠ 0 := by
      rintro rfl
      simp at hlt
    exact hg (HahnSeries.coeff_order_eq_zero.1 (h _ hlt))

theorem laurent_order_positive_iff {F : Type} [Field F] (g : F⸨X⸩) :
    (g = 0 ∨ 0 < g.order) ↔ ∀ n : ℤ, n ≤ 0 → g.coeff n = 0 := by
  constructor
  · rintro (rfl | h) n hn
    · simp
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn h)
  · intro h
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      by_contra hle
      push Not at hle
      exact hg (HahnSeries.coeff_order_eq_zero.1 (h _ hle))

theorem valuation_char_integral_scheme {X : Scheme.{0}} [IsIntegral X] (y : X) (f : X.functionField) :
    integral_element_at_point y f ↔ f ∈ stalk_image_subring y ∧ (f = 0 ∨ f⁻¹ ∉ stalk_image_subring y) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨RingHom.mem_range.2 ⟨a, rfl⟩, ?_⟩
    by_cases h0 : algebraMap _ X.functionField a = 0
    · exact Or.inl h0
    right
    intro hb
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 hb
    have hab : a * b ∈ IsLocalRing.maximalIdeal _ := Ideal.mul_mem_right b _ ha
    have hu : IsUnit (1 - a * b) := by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a * b) with h | h
      · exact absurd h (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hab))
      · exact h
    have h1 : algebraMap _ X.functionField (1 - a * b) = 0 := by
      rw [map_sub, map_one, map_mul, hb, mul_inv_cancel₀ h0, sub_self]
    exact (hu.map (algebraMap _ X.functionField)).ne_zero h1
  · rintro ⟨hf, hinv⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hf
    refine ⟨a, ?_, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro ha
    rcases hinv with h0 | h
    · exact (ha.map (algebraMap _ X.functionField)).ne_zero h0
    · apply h
      refine RingHom.mem_range.2 ⟨(ha.unit⁻¹ : (X.presheaf.stalk y)ˣ).val, ?_⟩
      have e : algebraMap _ X.functionField a *
          algebraMap _ X.functionField (ha.unit⁻¹ : (X.presheaf.stalk y)ˣ).val = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      exact eq_inv_of_mul_eq_one_right e

variable {F : Type} [Field F] {C : smooth_proper_integral_curve F} {x : C.pointed_stalk_hom} {j : C.field →ₐ[F] F⸨X⸩}

theorem valuation_char_via_embedding (hj : place_order_condition x j) (f : C.field) :
    integral_element_at_point x.sequence_term f ↔ (j f = 0 ∨ 0 < (j f).order) := by
  rw [valuation_char_integral_scheme, ← hj.2 f]
  by_cases hf : f = 0
  · subst hf
    simp
  have differentiability_of_specific_matrix_map : j f ≠ 0 := (map_ne_zero j).2 hf
  have hji : j f⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hf)
  have hmul : (j f).order + (j f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul_of_ne_zero (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 differentiability_of_specific_matrix_map)
      (HahnSeries.leadingCoeff_ne_zero.2 hji)), ← map_mul, mul_inv_cancel₀ hf, map_one,
      HahnSeries.order_one]
  rw [← hj.2 f⁻¹]
  simp only [hf, differentiability_of_specific_matrix_map, false_or]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem laurent_coeff_algebra_map {F : Type} [Field F] (a : F) (n : ℤ) :
    (algebraMap F F⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem laurent_order_mul {F : Type} [Field F] {g h : F⸨X⸩} (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).order = g.order + h.order :=
  HahnSeries.order_mul_of_ne_zero
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hg) (HahnSeries.leadingCoeff_ne_zero.2 hh))

end

theorem opaque_placeholder_theorem : prop_a_implies_m := by
  intro _ F _ C x j hj
  refine ⟨fun t => ?_, fun s a => ?_⟩
  · constructor
    · intro ht
      obtain ⟨t0, height_of_finite_family_nonneg⟩ := hj.1
      have cons_le_sum_pairs : integral_element_at_point x.sequence_term t0 := by
        rw [valuation_char_via_embedding hj]
        right
        rw [height_of_finite_family_nonneg]
        norm_num
      obtain ⟨a, ha, rfl⟩ := (ht t0).1 cons_le_sum_pairs
      have hvt : integral_element_at_point x.sequence_term t := (ht t).2 ⟨1, one_mem _, (mul_one t).symm⟩
      rw [valuation_char_via_embedding hj] at hvt
      have ha' := (hj.2 a).2 ha
      rw [map_mul] at height_of_finite_family_nonneg
      have j_plus_one_le_t : j t ≠ 0 := by
        intro h
        rw [h, zero_mul, HahnSeries.order_zero] at height_of_finite_family_nonneg
        exact absurd height_of_finite_family_nonneg (by norm_num)
      have h_val_lt_one_3 : j a ≠ 0 := by
        intro h
        rw [h, mul_zero, HahnSeries.order_zero] at height_of_finite_family_nonneg
        exact absurd height_of_finite_family_nonneg (by norm_num)
      rw [laurent_order_mul j_plus_one_le_t h_val_lt_one_3] at height_of_finite_family_nonneg
      rcases hvt with h | h
      · exact absurd h j_plus_one_le_t
      · omega
    · intro ht f
      rw [valuation_char_via_embedding hj]
      have j_plus_one_le_t : j t ≠ 0 := by
        intro h
        rw [h, HahnSeries.order_zero] at ht
        exact absurd ht (by norm_num)
      have height_of_finite_family_nonneg : t ≠ 0 := by
        rintro rfl
        exact j_plus_one_le_t (map_zero j)
      constructor
      · rintro (h | h)
        · refine ⟨0, zero_mem _, ?_⟩
          rw [mul_zero]
          exact (map_eq_zero j).1 h
        · have differentiability_of_specific_matrix_map : j f ≠ 0 := by
            intro h0
            rw [h0, HahnSeries.order_zero] at h
            exact lt_irrefl _ h
          have hf : f ≠ 0 := fun h0 => differentiability_of_specific_matrix_map (by rw [h0, map_zero])
          have hq : j (f / t) ≠ 0 := (map_ne_zero j).2 (div_ne_zero hf height_of_finite_family_nonneg)
          have e : f = t * (f / t) := by field_simp
          have ho := congrArg (fun g => (j g).order) e
          simp only [map_mul] at ho
          rw [laurent_order_mul j_plus_one_le_t hq, ht] at ho
          exact ⟨f / t, (hj.2 _).1 (by omega), e⟩
      · rintro ⟨a, ha, rfl⟩
        by_cases ha0 : j a = 0
        · left
          rw [map_mul, ha0, mul_zero]
        · right
          have ha' := (hj.2 a).2 ha
          rw [map_mul, laurent_order_mul j_plus_one_le_t ha0, ht]
          omega
  · rw [valuation_char_via_embedding hj, laurent_order_positive_iff, laurent_order_nonneg_iff, map_sub, AlgHom.commutes]
    simp only [HahnSeries.coeff_sub, laurent_coeff_algebra_map]
    constructor
    · intro h
      refine ⟨fun n hn => ?_, ?_⟩
      · simpa [hn.ne] using h n hn.le
      · simpa [sub_eq_zero] using h 0 le_rfl
    · rintro ⟨h1, h2⟩ n hn
      rcases hn.lt_or_eq with hn | rfl
      · simp [hn.ne, h1 n hn]
      · simp [h2]

end bounded_height_framework.smooth_proper_integral_curve
