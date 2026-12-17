module
public import Proofs.weierstrass_torsion_height_bounds

public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

open diophantine_approximation_height_bounds Module NumberField

namespace torsion_preservation_lattice

lemma elliptic_curve_j_invariant_map {K : Type} [Field K] (f : K →+* ℂ) (c₄ c₆ : K) :
    (weierstrass_curve_from_c4_c6 c₄ c₆).map f = weierstrass_curve_from_c4_c6 (f c₄) (f c₆) := by
  simp [weierstrass_curve_from_c4_c6, WeierstrassCurve.map, map_ofNat f 27, map_ofNat f 54]

lemma torsion_point_preserved_under_map {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (W : WeierstrassCurve K)
    (W' : WeierstrassCurve ℂ) (hW : W.map f = W') {x y : K} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (f x) (f y)) (n : ℕ)
    (hn : n • (.some _ _ h' : W'.toAffine.Point) = 0) :
    n • (.some x y h : W.toAffine.Point) = 0 := by
  subst hW
  let := f.toAlgebra
  have e :=
    map_nsmul (WeierstrassCurve.Affine.Point.map (W' := W) (F := K) (Algebra.ofId K ℂ)) n
      (WeierstrassCurve.Affine.Point.some x y h : (W.baseChange K).toAffine.Point)
  exact WeierstrassCurve.Affine.Point.map_injective (W' := W) (F := K) (Algebra.ofId K ℂ)
    (e.trans hn)

lemma torsion_point_exists_for_mapped_c4_c6 {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (c₄ c₆ x y : K)
    (C₄ C₆ X Y : ℂ) (h₄ : f c₄ = C₄) (h₆ : f c₆ = C₆) (hx : f x = X) (hy : f y = Y) (n : ℕ)
    (hC : ∃ h, n • (.some X Y h : (weierstrass_curve_from_c4_c6 C₄ C₆).toAffine.Point) = 0) :
    ∃ h : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Nonsingular x y,
      n • (.some x y h : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Point) = 0 := by
  subst h₄ h₆ hx hy
  obtain ⟨h', hn⟩ := hC
  have h : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Nonsingular x y := by
    rw [← WeierstrassCurve.Affine.map_nonsingular (W := (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine) f.injective]
    rwa [WeierstrassCurve.Affine.map, elliptic_curve_j_invariant_map]
  exact ⟨h, torsion_point_preserved_under_map f _ _ (elliptic_curve_j_invariant_map f c₄ c₆) h h' n hn⟩

lemma two_p_times_linear_combination_in_lattice {p : ℕ} [NeZero p] (Λ : PeriodPair) (h : Fin 2 → ZMod 2)
    (a : Fin 2 → ZMod p) : ((2 * p : ℕ) : ℂ) * sum_of_two_lattice_shifts Λ h a ∈ Λ.lattice := by
  rw [PeriodPair.mem_lattice]
  refine ⟨p * (h 0).val + 2 * (a 0).val, p * (h 1).val + 2 * (a 1).val, ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [sum_of_two_lattice_shifts, combined_index_map]
  push_cast
  field_simp
  ring

end torsion_preservation_lattice

open torsion_preservation_lattice in
theorem torsion_extension_implication_instance : torsion_preservation_lattice := by
  intro hW p _ L _ j Λ A _ hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hdisc, -, ⟨u, v, hu, fatou_component⟩, x, y, hxy, -⟩ := hL
  let S : Set hypothesis_bundle_discriminant_height_main :=
    Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => x q.1 q.2) ∪
      Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => y q.1 q.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let M : IntermediateField ℚ hypothesis_bundle_discriminant_height_main := L ⊔ IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  have : NumberField M := ⟨⟩
  have h_extend_scalars_2 : L ≤ M := le_sup_left
  have hSM : ∀ z ∈ S, z ∈ M := fun z hz => le_sup_right (a := L) (IntermediateField.subset_adjoin ℚ S hz)
  let f : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hf : ∀ z : M, f z = ((z : hypothesis_bundle_discriminant_height_main) : ℂ) := fun _ => rfl
  let c₄ : M := IntermediateField.inclusion h_extend_scalars_2 u / 108
  let c₆ : M := IntermediateField.inclusion h_extend_scalars_2 v / 216
  have h₄ : f c₄ = Λ.g₂ / 108 := by
    simp only [c₄, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 108) hu
  have h₆ : f c₆ = Λ.g₃ / 216 := by
    simp only [c₆, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 216) fatou_component
  refine ⟨M, inferInstance, c₄, c₆, h_extend_scalars_2, h₄, h₆, fun h a hz => ?_⟩
  let xM : M := ⟨x h a, hSM _ (Or.inl ⟨(h, a), rfl⟩)⟩
  let default_sup_element : M := ⟨y h a, hSM _ (Or.inr ⟨(h, a), rfl⟩)⟩ / 2
  have hx : f xM = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) := (hxy h a).1
  have hy : f default_sup_element = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a) / 2 := by
    simp only [default_sup_element, map_div₀, map_ofNat]
    exact congrArg (· / 2) (hxy h a).2
  have ball_weighted_finsupp : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 := by rw [hdisc]; norm_num
  obtain ⟨hP, hn⟩ := torsion_point_exists_for_mapped_c4_c6 f c₄ c₆ xM default_sup_element _ _ _ _ h₄ h₆ hx hy (2 * p)
    (hW Λ _ (2 * p) ball_weighted_finsupp hz (two_p_times_linear_combination_in_lattice Λ h a))
  exact ⟨xM, default_sup_element, hP, hx, hy, hn⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
