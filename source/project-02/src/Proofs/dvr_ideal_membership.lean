import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace dvr_unit_product
open CategoryTheory AlgebraicGeometry Module KaehlerDifferential

theorem discrete_valuation_ring_unit_product {K : Type} [Field K] (W : ValuationSubring K) [IsDiscreteValuationRing W]
    {z a : K} (hz : z ∉ W) (ha : a ∈ W) (ha0 : a ≠ 0) :
    ∃ e p : ℕ, 0 < p ∧ z ^ e * a ^ p ≠ 0 ∧ z ^ e * a ^ p ∈ W ∧ (z ^ e * a ^ p)⁻¹ ∈ W := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hzi : z⁻¹ ∈ W := (W.mem_or_inv_mem z).resolve_left hz
  have norm_nonneg_z : z ≠ 0 := fun h => hz (h ▸ W.zero_mem)
  have h_bound_19 : (⟨z⁻¹, hzi⟩ : W) ≠ 0 := fun h => norm_nonneg_z (inv_eq_zero.mp (congrArg Subtype.val h))
  have a_ne_zero_2 : (⟨a, ha⟩ : W) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨p, u₁, h₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_bound_19 hϖ
  obtain ⟨e, sum_problem_instance_parameters, h₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible a_ne_zero_2 hϖ
  have hinv : ∀ u : Wˣ, (W.subtype (u : W))⁻¹ = W.subtype ((u⁻¹ : Wˣ) : W) :=
    fun u => (map_units_inv W.subtype u).symm
  have kernel_nonzero : ∀ u : Wˣ, W.subtype (u : W) ≠ 0 := fun u => (u.isUnit.map W.subtype).ne_zero
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exfalso
      apply hz
      have h1 : z⁻¹ = W.subtype (u₁ : W) := by
        have := congrArg W.subtype h₁
        simpa using this
      have h2 : z = W.subtype ((u₁⁻¹ : Wˣ) : W) := by rw [← hinv, ← h1, inv_inv]
      rw [h2]
      exact SetLike.coe_mem _
    · exact hp
  have fiber_product_construction : (⟨a, ha⟩ : W) ^ p * (u₁ : W) ^ e = (⟨z⁻¹, hzi⟩ : W) ^ e * (sum_problem_instance_parameters : W) ^ p := by
    rw [h₁, h₂]
    ring
  have fiber_product_exists := congrArg W.subtype fiber_product_construction
  simp only [map_mul, map_pow] at fiber_product_exists
  change a ^ p * W.subtype (u₁ : W) ^ e = z⁻¹ ^ e * W.subtype (sum_problem_instance_parameters : W) ^ p at fiber_product_exists
  set v₁ := W.subtype (u₁ : W)
  set v₂ := W.subtype (sum_problem_instance_parameters : W)
  have hv1 : v₁ ≠ 0 := kernel_nonzero u₁
  have global_presentation_existence_conjecture_trivial : v₂ ≠ 0 := kernel_nonzero sum_problem_instance_parameters
  have key : z ^ e * a ^ p = v₂ ^ p * v₁⁻¹ ^ e := by
    calc z ^ e * a ^ p = z ^ e * a ^ p * (v₁ ^ e * (v₁ ^ e)⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hv1), mul_one]
      _ = z ^ e * (a ^ p * v₁ ^ e) * (v₁ ^ e)⁻¹ := by ring
      _ = z ^ e * ((z ^ e)⁻¹ * v₂ ^ p) * (v₁ ^ e)⁻¹ := by rw [fiber_product_exists, inv_pow]
      _ = v₂ ^ p * v₁⁻¹ ^ e := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ norm_nonneg_z), one_mul, inv_pow]
  have m1 : v₁⁻¹ ∈ W := by rw [hinv]; exact SetLike.coe_mem _
  have double_poly_map : v₂⁻¹ ∈ W := by rw [hinv]; exact SetLike.coe_mem _
  have n1 : v₁ ∈ W := SetLike.coe_mem _
  have shift_two_2 : v₂ ∈ W := SetLike.coe_mem _
  refine ⟨e, p, hp, ?_, ?_, ?_⟩
  · rw [key]
    exact mul_ne_zero (pow_ne_zero _ global_presentation_existence_conjecture_trivial) (pow_ne_zero _ (inv_ne_zero hv1))
  · rw [key]
    exact mul_mem (pow_mem shift_two_2 _) (pow_mem m1 _)
  · rw [key, mul_inv, inv_pow, inv_inv, ← inv_pow]
    exact mul_mem (pow_mem double_poly_map _) (pow_mem n1 _)

end dvr_unit_product

theorem dvr_unit_product : main_structure_to_positive_power_ideal_membership := by
  intro g F _ _ C t c hc hgen y
  obtain ⟨prime_spec_base_iff, e, he⟩ := g.valuation_local_props F C
  obtain ⟨hff, -⟩ := g.words' F C
  have mem : ∀ z x, x ∈ stalk_image_subring z ↔ x ∈ (e z).1 := fun z x => by
    rw [← (he z).1]
    rfl
  obtain ⟨hfin, -, hbij⟩ := g.conjecture_main_props F C.field prime_spec_base_iff
  have hsep : transcendental_separable_field_extension_valuation F t := by
    have : FiniteDimensional (IntermediateField.adjoin F {t}) C.field := hfin t hc.1
    exact ⟨hc.1, inferInstance⟩
  have hbot : C.triple_from_pair ≠ ⊥ := by
    intro h
    have h' : C.genus_2 = 0 := by
      unfold smooth_proper_integral_curve.genus_2
      rw [h]
      exact finrank_bot _ _
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨f, rfl⟩ := (hbij t hsep).2 w
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hw0 (zero_smul _ _)
  have hreg : ∀ z, f / c z ∈ (e z).1 := fun z => by
    rw [← mem]
    exact ((hc.2 z).2 f).mp (Submodule.mem_iInf _ |>.mp hw z)
  by_cases hW : (e y).1 = ⊤
  · refine ⟨1, one_pos, f, fun z => by rw [pow_one, mem]; exact hreg z, ?_⟩
    refine ⟨div_ne_zero rational_in_zmultiples_implies_zero (pow_ne_zero _ (hc.2 y).1), ?_, ?_⟩
    all_goals rw [mem, hW]; exact ValuationSubring.mem_top _
  · have : IsDiscreteValuationRing (e y).1 :=
      ((g.ramification_filtration F C.field prime_spec_base_iff).2.2.2 (e y).1 (e y).2).1 hW |>.1
    obtain ⟨off_diagonal_block, z_decomposition, hdet_eq⟩ := g.place_bounds F C.field prime_spec_base_iff hff (e y).1 (e y).2 hW
    have hc0 := (hc.2 y).1
    obtain ⟨e₀, p, hp, kernel_nonzero, hmem, hinv⟩ := dvr_unit_product.discrete_valuation_ring_unit_product (e y).1 z_decomposition (hreg y)
      (div_ne_zero rational_in_zmultiples_implies_zero hc0)
    have hs : ∀ z, off_diagonal_block ^ e₀ * f ^ p / c z ^ p = off_diagonal_block ^ e₀ * (f / c z) ^ p := fun z => by
      rw [div_pow, mul_div_assoc]
    refine ⟨p, hp, off_diagonal_block ^ e₀ * f ^ p, fun z => ?_, ?_⟩
    · rw [hs, mem]
      by_cases hzy : z = y
      · subst hzy
        exact hmem
      · have hne' : (e z).1 ≠ (e y).1 := fun h => hzy (e.injective (Subtype.ext h))
        exact mul_mem (pow_mem (hdet_eq _ hne' (e z).2) _) (pow_mem (hreg z) _)
    · rw [hs]
      exact ⟨kernel_nonzero, (mem y _).mpr hmem, (mem y _).mpr hinv⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
