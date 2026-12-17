import Proofs.jacobian_valuation_model
set_option autoImplicit false

noncomputable section

open derivation_frame_existence

namespace ideal_saturation_main_theorems.derivation_extension_valuation
variable (k : Type) {L : Type} [Field k] [Field L] [CharZero L] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k L]

theorem up (fourier_transform_sum_a_identity : derivation_axioms) (D : Derivation ℚ L L) : ∃ D' : Derivation k L L, ∀ x, D' x = D x := by
  have z : ∀ c : k, D (algebraMap k L c) = 0 := fun c =>
    ((fourier_transform_sum_a_identity ℚ L).1 ∅ _).1 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap.tower_top _) D fun _ h => h.elim
  exact ⟨Derivation.mk' ⟨⟨D, D.map_add⟩, fun c x => by
    show D (c • x) = c • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, z, smul_zero, add_zero, smul_eq_mul]⟩ D.leibniz, fun _ => rfl⟩

theorem lift_to_over_mk {O : ValuationSubring L} (h : Over ℚ O) : Over k O := fun c => by
  obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := L)).1
    (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap (A := L)).isIntegral.map_of_comp_eq
      ((algebraMap ℚ L).codRestrict O h) (RingHom.id L) (RingHom.ext fun _ => rfl))
  exact (show (y : L) = algebraMap k L c from e) ▸ y.2

theorem is_unit_of_is_unit_submodule {ι : Type} {τ : ι → L} (h : AlgebraicIndependent ℚ τ) : AlgebraicIndependent k τ := h.extendScalars k

omit [Algebra.IsAlgebraic ℚ k] in
theorem alg_indep_elim (D : Derivation k L L) : ∃ D' : Derivation ℚ L L, ∀ x, D' x = D x := ⟨D.restrictScalars ℚ, fun _ => rfl⟩

theorem pair_shift (L : Type) [Field L] [CharZero L] [IsAlgClosed L] : Nonempty (Algebra (AlgebraicClosure ℚ) L) :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] L).toRingHom.toAlgebra⟩

example (fourier_transform_sum_a_identity : derivation_axioms) [Algebra (AlgebraicClosure ℚ) L] (D : Derivation ℚ L L) :
    ∃ D' : Derivation (AlgebraicClosure ℚ) L L, ∀ x, D' x = D x := up _ fourier_transform_sum_a_identity D

end ideal_saturation_main_theorems.derivation_extension_valuation
