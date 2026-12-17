module
public import Proofs.weierstrass_p_lattice_3
public import Proofs.theta_integrality_sl2z
import Proofs.torsion_algebraicity
import Proofs.lattice_quotient_projection
import Proofs.zeta_eisenstein_identities
import Proofs.weierstrass_p_differential
import Proofs.weierstrass_p_discriminant

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section Torsion

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def affine_point_x_coord_j_invariant_torsion {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some x _ _ => x

private noncomputable def affine_point_y_coord_j_invariant_torsion {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some _ y _ => y

private def weierstrass_curve_from_a_b {F : Type} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -(a / 4), -(b / 4)⟩

private lemma curve_map_commutes_with_construction {F : Type} [Field F] (σ : F →+* ℂ) (a b : F) :
    (weierstrass_curve_from_a_b a b).map σ = weierstrass_curve_from_a_b (σ a) (σ b) := by
  ext <;> simp [weierstrass_curve_from_a_b, map_div₀, map_ofNat]

private lemma period_pair_satisfies_curve_condition (M : PeriodPair) :
    period_pair_matches_invariants (weierstrass_curve_from_a_b M.g₂ M.g₃) M := by
  refine ⟨?_, ?_⟩ <;> simp only [weierstrass_curve_from_a_b, c₄, c₆, b₂, b₄, b₆] <;> ring

end Torsion

open WeierstrassCurve WeierstrassCurve.Affine in
theorem algebraic_weierstrass_values_in_subfield {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (M : PeriodPair) (hg₂ : IsAlgebraic ℚ M.g₂)
    (hg₃ : IsAlgebraic ℚ M.g₃) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v : Valuation K ℝ≥0), valuation_from_height_spectrum ι w K hK v ∧
      M.g₂ ∈ K ∧ M.g₃ ∈ K ∧ ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
        M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K := by
  have hF := weierstrass_p_main_result
  set E := IntermediateField.adjoin ℚ ({M.g₂, M.g₃} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro s (rfl | rfl)
    exacts [hg₂.isIntegral, hg₃.isIntegral])
  have : NumberField E := ⟨⟩
  let a : E := ⟨M.g₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨M.g₃, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let σ : E →+* ℂ := E.val.toRingHom
  set C := (weierstrass_curve_from_a_b a b).map σ with h_c_def_3
  have h_complexity_eq : C = weierstrass_curve_from_a_b M.g₂ M.g₃ := curve_map_commutes_with_construction σ a b
  have hL : period_pair_matches_invariants C M := h_complexity_eq ▸ period_pair_satisfies_curve_condition M
  have hΔ : (weierstrass_curve_from_a_b a b).Δ ≠ 0 := by
    intro h
    apply ((discriminant_zeros_main_result hF) M).1
    have hC : C.Δ = 0 := by rw [h_c_def_3, WeierstrassCurve.map_Δ, h, map_zero]
    rw [weierstrass_discriminant_valuation_height_bounds_5, hL.1, hL.2, ← hC]
    linear_combination -C.c_relation / 1728
  set T := {P : C.toAffine.Point | m • P = 0}
  have hT : T.Finite := torsion_points_finite hF hL hm
  have last_component_4 : ∀ P ∈ T, IsAlgebraic ℚ (affine_point_x_coord_j_invariant_torsion P) ∧ IsAlgebraic ℚ (affine_point_y_coord_j_invariant_torsion P) := by
    rintro (_ | ⟨x, y, h⟩) hP
    · exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
    · exact torsion_points_are_algebraic_over_Q existence_of_period_pair_valuation_height_bounds_5_3 hF (weierstrass_curve_from_a_b a b) σ hΔ hm h hP
  set S := affine_point_x_coord_j_invariant_torsion '' T ∪ affine_point_y_coord_j_invariant_torsion '' T ∪ {M.g₂, M.g₃}
  have hS : S.Finite := ((hT.image _).union (hT.image _)).union (by simp)
  have h_pair_4 : ∀ s ∈ S, IsAlgebraic ℚ s := by
    rintro s ((⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) | (rfl | rfl))
    exacts [(last_component_4 P hP).1, (last_component_4 P hP).2, hg₂, hg₃]
  obtain ⟨K, hK, v, hSK, group_morphism_eq_of_hom_eq⟩ := height_one_spectrum_valuation_existence ι w S hS h_pair_4
  refine ⟨K, hK, v, group_morphism_eq_of_hom_eq, hSK (by simp [S]), hSK (by simp [S]), fun z h_convolution_2 hz => ?_⟩
  obtain ⟨h, hP⟩ := nonzero_image_off_lattice hF hL hz
  have wronskian_vanishing_membership : shift_vector C M z ∈ T := by
    change m • shift_vector C M z = 0
    rw [← show add_monoid_hom_to_points hF hL z = shift_vector C M z from rfl, ← map_nsmul, nsmul_eq_mul]
    exact (kernel_equals_lattice hF hL _).2 h_convolution_2
  have hx : affine_point_x_coord_j_invariant_torsion (shift_vector C M z) = M.weierstrassP z := by
    rw [hP]
    change weierstrass_x_coord_valuation_height_bounds_5_2 C M z = _
    rw [weierstrass_x_coord_valuation_height_bounds_5_2, h_complexity_eq]
    simp [weierstrass_curve_from_a_b, b₂]
  have hy : 2 * affine_point_y_coord_j_invariant_torsion (shift_vector C M z) = M.derivWeierstrassP z := by
    rw [hP]
    change 2 * weierstrass_y_coord_valuation_height_bounds_5_2 C M z = _
    rw [weierstrass_y_coord_valuation_height_bounds_5_2, h_complexity_eq]
    simp [weierstrass_curve_from_a_b]
    ring
  refine ⟨hx ▸ hSK (Or.inl (Or.inl ⟨_, wronskian_vanishing_membership, rfl⟩)), hy ▸ K.mul_mem (ofNat_mem K 2) ?_⟩
  exact hSK (Or.inl (Or.inr ⟨_, wronskian_vanishing_membership, rfl⟩))

end valuation_height_bounds_4.entropy_structure
