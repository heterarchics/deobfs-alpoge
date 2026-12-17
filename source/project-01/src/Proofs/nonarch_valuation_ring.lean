import Proofs.valuation_wronskian_implications

open bounded_height_framework_2.V

namespace bounded_height_framework_2.schneider_transcendence_height.nonarchimedean_valuation_ring_2

variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {w : AbsoluteValue F ℝ}

lemma nonzero_phi_implies_nonzero_element {s : z.A} (hs : z.φ s ≠ 0) : (s : K) ≠ 0 := fun e =>
  hs (by rw [show s = 0 from Subtype.ext e, map_zero])

def nonarchimedean_valuation_ring (hw : IsNonarchimedean w) : Subring K where
  carrier := {y | ∃ x s : z.A, z.φ s ≠ 0 ∧ y = x / s ∧ w (z.φ x) ≤ w (z.φ s)}
  mul_mem' := by
    rintro _ _ ⟨x, s, hs, rfl, h⟩ ⟨x', s', hs', rfl, h'⟩
    refine ⟨x * x', s * s', by simp [hs, hs'], by push_cast; rw [div_mul_div_comm], ?_⟩
    simp only [map_mul]
    exact mul_le_mul h h' (w.nonneg _) (w.nonneg _)
  one_mem' := ⟨1, 1, by simp, by simp, le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, s, hs, rfl, h⟩ ⟨x', s', hs', rfl, h'⟩
    have h0 := nonzero_phi_implies_nonzero_element z hs
    have k_nonneg_2 := nonzero_phi_implies_nonzero_element z hs'
    refine ⟨x * s' + x' * s, s * s', by simp [hs, hs'], by push_cast; field_simp, ?_⟩
    simp only [map_add, map_mul]
    refine (hw _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_right h (w.nonneg _)
    · rw [map_mul, mul_comm (w (z.φ s))]
      exact mul_le_mul_of_nonneg_right h' (w.nonneg _)
  zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, s, hs, rfl, h⟩
    exact ⟨-x, s, hs, by push_cast; ring, by simpa using h⟩

def valuation_ring_ideal (hw : IsNonarchimedean w) : Ideal (nonarchimedean_valuation_ring z hw) where
  carrier := {y | ∃ x s : z.A, z.φ s ≠ 0 ∧ (y : K) = x / s ∧ w (z.φ x) < w (z.φ s)}
  add_mem' := by
    rintro a b ⟨x, s, hs, ha, h⟩ ⟨x', s', hs', hb, h'⟩
    have h0 := nonzero_phi_implies_nonzero_element z hs
    have k_nonneg_2 := nonzero_phi_implies_nonzero_element z hs'
    refine ⟨x * s' + x' * s, s * s', by simp [hs, hs'], ?_, ?_⟩
    · rw [Subring.coe_add, ha, hb]
      push_cast
      field_simp
    · simp only [map_add, map_mul]
      refine (hw _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]
        exact mul_lt_mul_of_pos_right h (w.pos hs')
      · rw [map_mul, mul_comm (w (z.φ s))]
        exact mul_lt_mul_of_pos_right h' (w.pos hs)
  zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro ⟨c, x, s, hs, rfl, h⟩ b ⟨x', s', hs', hb, h'⟩
    refine ⟨x * x', s * s', by simp [hs, hs'], ?_, ?_⟩
    · rw [smul_eq_mul, Subring.coe_mul, hb]
      push_cast
      rw [div_mul_div_comm]
    · simp only [map_mul]
      exact mul_lt_mul' h h' (w.nonneg _) (w.pos hs)

lemma valuation_ring_ideal_ne_top (hw : IsNonarchimedean w) : valuation_ring_ideal z hw ≠ ⊤ := by
  intro htop
  have h1 : (1 : nonarchimedean_valuation_ring z hw) ∈ valuation_ring_ideal z hw := htop ▸ Submodule.mem_top
  obtain ⟨x, s, hs, e, hlt⟩ := h1
  have hxs : x = s := Subtype.ext ((div_eq_one_iff_eq (nonzero_phi_implies_nonzero_element z hs)).mp e.symm)
  rw [hxs] at hlt
  exact lt_irrefl _ hlt

end bounded_height_framework_2.schneider_transcendence_height.nonarchimedean_valuation_ring_2

namespace bounded_height_framework_2.schneider_transcendence_height

open nonarchimedean_valuation_ring_2 in
theorem main_result_138 : ax_nonarchimedean_valuation_subring := by
  intro K F _ _ z w hw
  obtain ⟨B, hle, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring _ (valuation_ring_ideal_ne_top z hw)
  refine ⟨B, fun a ha => ?_⟩
  have complex_sign_to_zmod2 : z.val a = z.φ ⟨a, ha⟩ := by simp [pointed_stalk_hom.val, ha]
  rw [complex_sign_to_zmod2]
  have hinv : 1 ≤ w (z.φ ⟨a, ha⟩) → a ≠ 0 ∧ a⁻¹ ∈ nonarchimedean_valuation_ring z hw := by
    intro h
    have hφ : z.φ ⟨a, ha⟩ ≠ 0 := fun e => by simp [e] at h; linarith
    exact ⟨fun e => hφ (by simp [show (⟨a, ha⟩ : z.A) = 0 from Subtype.ext e]),
      1, ⟨a, ha⟩, hφ, by simp, by simpa using h⟩
  refine ⟨⟨fun term_qcovee => ?_, fun h => hle ⟨⟨a, ha⟩, 1, by simp, by simp, by simpa using h⟩⟩,
    ⟨fun ratio_le_sum_cross => ?_, fun h => ?_⟩⟩
  · by_contra h
    push Not at h
    obtain ⟨ha0, hmem⟩ := hinv h.le
    have hI : (⟨a⁻¹, hmem⟩ : nonarchimedean_valuation_ring z hw) ∈ valuation_ring_ideal z hw :=
      ⟨1, ⟨a, ha⟩, fun e => by simp [e] at h; linarith,
      by simp, by simpa using h⟩
    have := hsub ⟨_, hI, rfl⟩
    exact ((B.inv_mem_nonunits_iff.mp this).resolve_left ha0) term_qcovee
  · by_contra h
    push Not at h
    obtain ⟨ha0, hmem⟩ := hinv h
    have h1 : B.valuation a⁻¹ ≤ 1 := (B.valuation_le_one_iff _).mpr (hle hmem)
    rw [map_inv₀] at h1
    have hpos : 0 < B.valuation a := B.valuation.pos_iff.mpr ha0
    exact absurd ((inv_le_one₀ hpos).mp h1) (not_le.mpr ratio_le_sum_cross)
  · have hD : a ∈ nonarchimedean_valuation_ring z hw := ⟨⟨a, ha⟩, 1, by simp, by simp, by simpa using h.le⟩
    have hI : (⟨a, hD⟩ : nonarchimedean_valuation_ring z hw) ∈ valuation_ring_ideal z hw :=
      ⟨⟨a, ha⟩, 1, by simp, by simp, by simpa using h⟩
    exact B.mem_nonunits_iff.mp (hsub ⟨_, hI, rfl⟩)

end bounded_height_framework_2.schneider_transcendence_height
