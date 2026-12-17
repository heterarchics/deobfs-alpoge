import Proofs.bounded_complex_properties
import Proofs.root_integrality_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K.dependence_transfer
open Polynomial

theorem property_preserved_under_inverse {K : Type} [Field K] {R : ℕ} {z : K} (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R z⁻¹ := let ⟨_, a, b, c, e⟩ := h; action_preserves_membership a c b e
theorem algebraic_element_preserved_forward {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {R : ℕ} {z : K} (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R (f z) :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (aeval_algHom_apply f.toIntAlgHom z P).trans ((congrArg f u.2.2.2).trans f.map_zero)⟩
theorem height_of_map_injective {K K' : Type} [Field K] [Field K'] (f : K →+* K') {R : ℕ} {z : K} (h : vanishing_ideal_cone_geometry R (f z)) : vanishing_ideal_cone_geometry R z :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (map_eq_zero f).1 ((aeval_algHom_apply f.toIntAlgHom z P).symm.trans u.2.2.2)⟩
theorem bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number := fun R z h => by
  have n : ∀ w : ℂ, vanishing_ideal_cone_geometry R w → ‖w‖ ≤ R + 1 := fun w ⟨_, a, _, c, e⟩ => p_adic_norm_formula a c e
  have d : ∀ q : ℚ, vanishing_ideal_cone_geometry R q → q.den ≤ R := fun q ⟨_, a, _, c, e⟩ => den a c e
  have i : IsIntegral ℤ (R.factorial * z) := let ⟨_, a, _, c, e⟩ := h; int a c e
  refine ⟨n z h, fun z0 => ?_, property_preserved_under_inverse h, fun σ => algebraic_element_preserved_forward σ.toRingHom h, i,
    fun p hp l V v => lift_zero_mem v ((hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 l.not_ge)).symm) i, ?_⟩
  · have := n _ (property_preserved_under_inverse h)
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z0)] at this
  rintro q rfl
  have k : vanishing_ideal_cone_geometry R q := height_of_map_injective (Rat.castHom ℂ) h
  refine ⟨d q k, ?_⟩
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  have := d _ (property_preserved_under_inverse k)
  rw [Rat.den_inv_of_ne_zero q0] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

end fast_growing_bounds_algebraic.K.dependence_transfer
