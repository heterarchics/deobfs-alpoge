module
public import Proofs.weierstrass_parametrization_2

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

open diophantine_approximation_height_bounds Polynomial WeierstrassCurve

namespace torsion_rationality_chain_implication

theorem integral_element_lifts_to_integral_closure {S : Type} [Field S] [Algebra ℚ S] [Algebra S ℂ]
    [IsScalarTower ℚ S ℂ] [Algebra.IsAlgebraic ℚ S] {z : ℂ} (hz : IsIntegral S z) :
    ∃ z' : hypothesis_bundle_discriminant_height_main, (z' : ℂ) = z :=
  ⟨⟨z, mem_algebraicClosure_iff.2 (hz.trans_isAlgebraic (R := ℚ))⟩, rfl⟩

theorem torsion_point_coordinates_rational (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) (x y : ℂ) (h)
    (h2 : 2 • (.some x y h : (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).toAffine.Point) = 0) :
    (∃ x' : hypothesis_bundle_discriminant_height_main, (x' : ℂ) = x) ∧ ∃ y' : hypothesis_bundle_discriminant_height_main, (y' : ℂ) = y := by
  have hneg := eq_neg_of_add_eq_zero_left (by rwa [two_smul] at h2)
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
  have hy : 2 * y + algebraMap hypothesis_bundle_discriminant_height_main ℂ W.a₁ * x + algebraMap hypothesis_bundle_discriminant_height_main ℂ W.a₃ = 0 := by
    have := hneg.2
    simp only [Affine.negY, map_a₁, map_a₃] at this
    linear_combination this
  have heq := (Affine.equation_iff _ _).1 h.1
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
  set q : hypothesis_bundle_discriminant_height_main[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with hq
  have zero_character_bounded_denominator : q ≠ 0 := by
    intro h0
    have := congrArg (coeff · 3) h0
    simp [hq] at this
  have bounded_integral_power_and_root : aeval x q = 0 := by
    simp only [hq, map_add, map_mul, aeval_C, aeval_X, map_pow, b₂, b₄, b₆, map_ofNat]
    linear_combination (-4 : ℂ) * heq +
      (2 * y + algebraMap hypothesis_bundle_discriminant_height_main ℂ W.a₁ * x + algebraMap hypothesis_bundle_discriminant_height_main ℂ W.a₃) * hy
  obtain ⟨x', hx'⟩ := integral_element_lifts_to_integral_closure (S := hypothesis_bundle_discriminant_height_main)
    (isAlgebraic_iff_isIntegral.1 ⟨q, zero_character_bounded_denominator, bounded_integral_power_and_root⟩)
  refine ⟨⟨x', hx'⟩, -(W.a₁ * x' + W.a₃) / 2, ?_⟩
  simp only [IntermediateField.algebraMap_apply] at hy
  have c_lt_two_pow : ((2 : hypothesis_bundle_discriminant_height_main) : ℂ) = 2 := map_ofNat (algebraMap hypothesis_bundle_discriminant_height_main ℂ) 2
  push_cast
  rw [hx', c_lt_two_pow]
  linear_combination -hy / 2


theorem p_torsion_finite (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hA : weierstrass_parametrization_surjective) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] :
    ∃ g : ZMod p × ZMod p → W.toAffine.Point, ∀ T, p • T = 0 → T ∈ Set.range g := by
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, hsurj, existence_of_differentiable_determinant_function, -⟩ := hA W L hL
  refine ⟨fun index_map_fin2_to_fin7 => φ ((index_map_fin2_to_fin7.1.val * L.ω₁ + index_map_fin2_to_fin7.2.val * L.ω₂) / p), fun T hT => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj T
  rw [← map_nsmul, existence_of_differentiable_determinant_function, PeriodPair.mem_lattice] at hT
  obtain ⟨a, b, hab⟩ := hT
  refine ⟨((a : ZMod p), (b : ZMod p)), ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, existence_of_differentiable_determinant_function, PeriodPair.mem_lattice]
  refine ⟨a / p, b / p, ?_⟩
  have ha : (((a : ZMod p).val : ℤ) : ℂ) = ((a % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have hb : (((b : ZMod p).val : ℤ) : ℂ) = ((b % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have ha' : ((a : ℤ) : ℂ) = p * ((a / p : ℤ) : ℂ) + ((a % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a p).symm
  have hb' : ((b : ℤ) : ℂ) = p * ((b / p : ℤ) : ℂ) + ((b % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod b p).symm
  push_cast at ha hb
  rw [nsmul_eq_mul] at hab
  rw [ha, hb]
  field_simp
  linear_combination hab - L.ω₁ * ha' - L.ω₂ * hb'

theorem p_torsion_unique_large_set (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hA : weierstrass_parametrization_surjective) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] (S : Finset W.toAffine.Point) (hcard : p ^ 2 ≤ S.card)
    (hS : ∀ T ∈ S, p • T = 0) (T : W.toAffine.Point) (hT : p • T = 0) : T ∈ S := by
  classical
  obtain ⟨g, hg⟩ := p_torsion_finite hU hA W hΔ p
  have hsub : S ⊆ Finset.univ.image g := fun T' hT' => by
    obtain ⟨index_map_fin2_to_fin7, rfl⟩ := hg T' (hS T' hT')
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hle : (Finset.univ.image g).card ≤ S.card := by
    refine Finset.card_image_le.trans (le_trans ?_ hcard)
    simp [ZMod.card, sq]
  rw [Finset.eq_of_subset_of_card_le hsub hle]
  obtain ⟨index_map_fin2_to_fin7, rfl⟩ := hg T hT
  exact Finset.mem_image_of_mem g (Finset.mem_univ _)

noncomputable def weierstrass_coefficient_field (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(W.a₁ : ℂ), (W.a₂ : ℂ), (W.a₃ : ℂ), (W.a₄ : ℂ), (W.a₆ : ℂ)}

instance (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) : FiniteDimensional ℚ (weierstrass_coefficient_field W) := by
  refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact mem_algebraicClosure_iff'.1 (Subtype.prop _)

instance (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) : NumberField (weierstrass_coefficient_field W) where

noncomputable def weierstrass_curve_over_coefficient_field (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) : WeierstrassCurve (weierstrass_coefficient_field W) where
  a₁ := ⟨W.a₁, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₂ := ⟨W.a₂, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₃ := ⟨W.a₃, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₄ := ⟨W.a₄, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₆ := ⟨W.a₆, IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem base_change_eq_map_coefficient_field_and_torsion_rationality (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) :
    (weierstrass_curve_over_coefficient_field W).baseChange ℂ = W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ) :=
  rfl

theorem torsion_points_are_rational_coefficient_field_and_torsion_rationality (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hA : weierstrass_parametrization_surjective) (hB : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hΔ : W.Δ ≠ 0) (x y : ℂ)
    (h : ((weierstrass_curve_over_coefficient_field W).baseChange ℂ).toAffine.Nonsingular x y)
    (hP : p • (.some x y h : ((weierstrass_curve_over_coefficient_field W).baseChange ℂ).toAffine.Point) = 0) :
    (∃ x' : hypothesis_bundle_discriminant_height_main, (x' : ℂ) = x) ∧ ∃ y' : hypothesis_bundle_discriminant_height_main, (y' : ℂ) = y := by
  classical
  have delta_ne_zero_5 : ((weierstrass_curve_over_coefficient_field W).baseChange ℂ).Δ ≠ 0 := by
    rw [base_change_eq_map_coefficient_field_and_torsion_rationality, map_Δ]
    exact (_root_.map_ne_zero _).2 hΔ
  have h_prime_ideal_spec : (weierstrass_curve_over_coefficient_field W).Δ ≠ 0 := by
    intro h0
    apply delta_ne_zero_5
    rw [baseChange, map_Δ, h0, map_zero]
  obtain ⟨e, ⟨he, -⟩, -⟩ := hB (weierstrass_coefficient_field W) (weierstrass_curve_over_coefficient_field W) p h_prime_ideal_spec hp
  let ι : AlgebraicClosure (weierstrass_coefficient_field W) →ₐ[weierstrass_coefficient_field W] ℂ := IsAlgClosed.lift
  let S : Finset ((weierstrass_curve_over_coefficient_field W).baseChange ℂ).toAffine.Point :=
    Finset.univ.image fun v => Affine.Point.map ι (e v)
  have hcard : p ^ 2 ≤ S.card := by
    rw [Finset.card_image_of_injective (f := fun v => Affine.Point.map ι (e v)) _
      ((Affine.Point.map_injective ι).comp he)]
    simp [ZMod.card]
  have hS : ∀ T ∈ S, p • T = 0 := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨v, rfl⟩
    rw [← map_nsmul, ← map_nsmul, show p • v = 0 by ext i; simp, map_zero, map_zero]
  have hmem := p_torsion_unique_large_set hU hA _ delta_ne_zero_5 p S hcard hS (.some x y h) hP
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨v, fatou_component⟩ := hmem
  rcases aeval_height_bound_height_valuation_bounds : e v with _ | ⟨x₀, y₀, h₀⟩
  · rw [aeval_height_bound_height_valuation_bounds] at fatou_component
    cases fatou_component
  · rw [aeval_height_bound_height_valuation_bounds, Affine.Point.map_some, Affine.Point.some.injEq] at fatou_component
    obtain ⟨rfl, rfl⟩ := fatou_component
    exact ⟨integral_element_lifts_to_integral_closure ((Algebra.IsIntegral.isIntegral (R := weierstrass_coefficient_field W) x₀).map ι),
      integral_element_lifts_to_integral_closure ((Algebra.IsIntegral.isIntegral (R := weierstrass_coefficient_field W) y₀).map ι)⟩

end torsion_rationality_chain_implication

open torsion_rationality_chain_implication in
theorem main_torsion_rationality_result : torsion_rationality_chain_implication := by
  intro hU hA hB W p x y h hΔ hp hP
  have := Fact.mk hp
  rcases hp.two_le.eq_or_lt with rfl | h3
  · exact torsion_point_coordinates_rational W x y h hP
  · exact torsion_points_are_rational_coefficient_field_and_torsion_rationality hU hA hB W p h3 hΔ x y h hP


end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
