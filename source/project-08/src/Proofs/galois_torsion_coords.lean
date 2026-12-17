module
public import Proofs.galois_torsion_height

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 IntermediateField
open scoped Classical

namespace torsion_point_coordinates

variable {F : Type} [Field F] (W : WeierstrassCurve F)

noncomputable def preimage_coeff : valuation_height_bounds_4.weierstrass_points_algebraic_closure W → Finset (AlgebraicClosure F)
  | WeierstrassCurve.Affine.Point.zero => ∅
  | WeierstrassCurve.Affine.Point.some x y _ => {x, y}

theorem galois_fix_torsion_iff_fix_coordinates (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : valuation_height_bounds_4.weierstrass_points_algebraic_closure W) : galois_action_on_weierstrass_points W σ T = T ↔ ∀ a ∈ preimage_coeff W T, σ a = a := by
  cases T with
  | zero => simp [preimage_coeff]; rfl
  | some x y h =>
    show WeierstrassCurve.Affine.Point.some (σ x) (σ y) _ = _ ↔ _
    simp only [preimage_coeff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · intro hxy
      injection hxy with h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hy⟩
      simp only [hx, hy]

theorem galois_maps_coordinates_to_scaled_point (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : valuation_height_bounds_4.weierstrass_points_algebraic_closure W) (a : AlgebraicClosure F) (ha : a ∈ preimage_coeff W T) :
    σ a ∈ preimage_coeff W (galois_action_on_weierstrass_points W σ T) := by
  cases T with
  | zero => simp [preimage_coeff] at ha
  | some x y h =>
    show σ a ∈ ({σ x, σ y} : Finset _)
    simp only [preimage_coeff, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp

end torsion_point_coordinates

open torsion_point_coordinates in
theorem main_implication_hypothesis : torsion_point_coordinates := by
  intro hbasis F _ _ W p _ hΔ hp
  obtain ⟨e, ⟨-, he⟩, -⟩ := hbasis F W p hΔ hp
  set S : Finset (AlgebraicClosure F) := Finset.univ.biUnion (fun v => preimage_coeff W (e v)) with h_s_def_3
  have hS : ∀ a, a ∈ S ↔ ∃ T : valuation_height_bounds_4.weierstrass_points_algebraic_closure W, p • T = 0 ∧ a ∈ preimage_coeff W T := by
    intro a
    simp only [h_s_def_3, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, boolean_component_weight⟩
      refine ⟨e v, ?_, boolean_component_weight⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp
    · rintro ⟨T, hT, ha⟩
      obtain ⟨v, rfl⟩ := he T hT
      exact ⟨v, ha⟩
  have hfin : FiniteDimensional F (adjoin F (S : Set (AlgebraicClosure F))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨adjoin F (S : Set (AlgebraicClosure F)), hfin, ?_, fun σ => ?_⟩
  · refine isGalois_iff.2 ⟨inferInstance, normal_iff_forall_map_le'.2 fun σ => ?_⟩
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, hT, h_15⟩ := (hS a).1 ha
    refine subset_adjoin F _ (Finset.mem_coe.2 ((hS _).2 ⟨galois_action_on_weierstrass_points W σ T, ?_, galois_maps_coordinates_to_scaled_point W σ T a h_15⟩))
    rw [← map_nsmul, hT, map_zero]
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ T hT
      rw [galois_fix_torsion_iff_fix_coordinates]
      exact fun a ha => hσ a (subset_adjoin F _ (Finset.mem_coe.2 ((hS a).2 ⟨T, hT, ha⟩)))
    · intro hσ x hx
      induction hx using adjoin_induction with
      | mem x hx =>
        obtain ⟨T, hT, ha⟩ := (hS x).1 hx
        exact (galois_fix_torsion_iff_fix_coordinates W σ T).1 (hσ T hT) x ha
      | algebraMap x => exact σ.commutes x
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
