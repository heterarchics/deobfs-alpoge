import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_main_result

theorem valuation_eq_one_iff_unit_valuation_subring_unit_transfer {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff (x⁻¹), map_inv₀]
  constructor
  · intro h
    refine ⟨?_, h.le, by rw [h, inv_one]⟩
    rintro rfl
    simp at h
  · rintro ⟨h0, h1, h2⟩
    have hpos : 0 < A.valuation x := by
      rw [pos_iff_ne_zero, Ne, map_eq_zero]
      exact h0
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem ring_hom_preserves_invertibility {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (g h : V) (hgh : g.1 * h.1 = 1) : ρ g * ρ h = 1 := by
  rw [← map_mul]
  have : g * h = 1 := Subtype.ext hgh
  rw [this, map_one]

theorem unit_maps_to_unit {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (existence_of_differentiable_determinant_function : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1) (g : V) (hg : ρ g ≠ 0) :
    ∃ h : g.1⁻¹ ∈ V, ρ ⟨g.1⁻¹, h⟩ = (ρ g)⁻¹ := by
  have h1 : V.valuation g.1 = 1 :=
    le_antisymm (V.valuation_le_one g) (not_lt.1 fun h => hg ((existence_of_differentiable_determinant_function g).2 h))
  obtain ⟨h0, -, hinv⟩ := (valuation_eq_one_iff_unit_valuation_subring_unit_transfer V g.1).1 h1
  refine ⟨hinv, ?_⟩
  exact eq_inv_of_mul_eq_one_right (ring_hom_preserves_invertibility ρ g ⟨g.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0))

end valuation_subring_main_result

theorem valuation_subring_main_result : valuation_ring_homomorphism_property := by
  intro K L _ _ V ρ Q hρ
  have hm : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have existence_of_differentiable_determinant_function : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := by
    intro f
    rw [← V.valuation_lt_one_iff, ← hm, RingHom.mem_ker]
  refine ⟨existence_of_differentiable_determinant_function, ?_⟩
  let S : Subring K := (Q.toSubring.comap ρ).map V.toSubring.subtype
  have kernel_in_ideal : ∀ x : K, x ∈ S ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨h, hq⟩
      exact ⟨⟨x, h⟩, hq, rfl⟩
  have key : ∀ g : V, g.1 ∈ S ∨ g.1⁻¹ ∈ S := by
    intro g
    by_cases hg : ρ g = 0
    · left
      exact (kernel_in_ideal g.1).2 ⟨g.2, by rw [hg]; exact Q.zero_mem⟩
    · obtain ⟨hinv, h_zero_locus_prop⟩ := valuation_subring_main_result.unit_maps_to_unit ρ existence_of_differentiable_determinant_function g hg
      rcases Q.mem_or_inv_mem (ρ g) with hq | hq
      · left
        exact (kernel_in_ideal g.1).2 ⟨g.2, hq⟩
      · right
        exact (kernel_in_ideal _).2 ⟨hinv, by rw [h_zero_locus_prop]; exact hq⟩
  let W : ValuationSubring K := ValuationSubring.ofSubring S fun x => by
    rcases V.mem_or_inv_mem x with hx | hx
    · exact key ⟨x, hx⟩
    · rcases key ⟨x⁻¹, hx⟩ with h | h
      · exact Or.inr h
      · left
        simpa using h
  have replace_form_fixed : ∀ x : K, x ∈ W ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := kernel_in_ideal
  refine ⟨W, fun x hx => ((replace_form_fixed x).1 hx).1, fun f => ⟨?_, ?_⟩⟩
  · rw [replace_form_fixed]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨f.2, h⟩⟩
  · rw [valuation_subring_main_result.valuation_eq_one_iff_unit_valuation_subring_unit_transfer, valuation_subring_main_result.valuation_eq_one_iff_unit_valuation_subring_unit_transfer, replace_form_fixed, replace_form_fixed]
    constructor
    · rintro ⟨h0, ⟨_, hq⟩, ⟨hinv, hq'⟩⟩
      have H_product_rule := valuation_subring_main_result.ring_hom_preserves_invertibility ρ f ⟨f.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0)
      have kernel_nonzero : ρ f ≠ 0 := left_ne_zero_of_mul_eq_one H_product_rule
      refine ⟨kernel_nonzero, hq, ?_⟩
      rw [← eq_inv_of_mul_eq_one_right H_product_rule]
      exact hq'
    · rintro ⟨kernel_nonzero, hq, hq'⟩
      have h0 : f.1 ≠ 0 := by
        intro h
        apply kernel_nonzero
        have : f = 0 := Subtype.ext h
        rw [this, map_zero]
      obtain ⟨hinv, h_zero_locus_prop⟩ := valuation_subring_main_result.unit_maps_to_unit ρ existence_of_differentiable_determinant_function f kernel_nonzero
      exact ⟨h0, ⟨f.2, hq⟩, ⟨hinv, by rw [h_zero_locus_prop]; exact hq'⟩⟩

end bounded_height_framework.smooth_proper_integral_curve
