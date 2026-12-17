import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace monomial_encoding_properties

variable {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]

theorem flat_step_exists (hD : gluing_data_structure_effective_nullstellensatz_projective) (p m : ℕ) (τ : Fin p → K)
    (hτ : AlgebraicIndependent L τ) :
    ∃ ev : tensor_exterior_power L K p m →ₗ[K] K, ∀ f, ev (omega_tprod L m τ f) = f := by
  obtain ⟨D, hD1⟩ := (hD L K p).1 τ hτ
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (hD L K p).2.2 m D
  refine ⟨ev, fun f => ?_⟩
  have h1 : reindexed_matrix_det D τ = 1 := by
    have : (Matrix.of fun a i => D a (τ i)) = 1 := by
      ext a i
      simp [hD1, Matrix.one_apply]
    simp [reindexed_matrix_det, this]
  simp [omega_tprod, map_smul, homogeneous_form_eval_diophantine_approximation_main_2, h1]

theorem encoding_injective_monomial_encoding_properties (hD : gluing_data_structure_effective_nullstellensatz_projective) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f g : K} : omega_tprod L m τ f = omega_tprod L m τ g ↔ f = g := by
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := flat_step_exists hD p m τ hτ
  exact ⟨fun h => by simpa [homogeneous_form_eval_diophantine_approximation_main_2] using congrArg ev h, fun h => h ▸ rfl⟩

theorem encoding_nonzero_iff (hD : gluing_data_structure_effective_nullstellensatz_projective) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f : K} : omega_tprod L m τ f ≠ 0 ↔ f ≠ 0 := by
  have h0 : (0 : tensor_exterior_power L K p m) = omega_tprod L m τ 0 := by simp [omega_tprod]
  rw [h0, Ne, Ne, encoding_injective_monomial_encoding_properties hD hτ]

omit [CharZero L] in
theorem encoding_smul_compat {p m : ℕ} (τ : Fin p → K) (g f : K) :
    g • omega_tprod L m τ f = omega_tprod L m τ (g * f) := by
  simp [omega_tprod, smul_smul]

end monomial_encoding_properties

open monomial_encoding_properties in
theorem monomial_encoding_properties : transcendence_basis_implies_wronskian_valuation_equivalence := by
  intro hD L K _ _ _ _ E p m τ f hτ
  have h_quaternion_member : AlgebraicIndependent L fun a => (τ a : K) :=
    hτ.map' (f := E.val) Subtype.val_injective
  constructor
  · rintro ⟨h0, g, hg, hgi⟩
    have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := (encoding_nonzero_iff hD hτ).1 h0
    have hrel : ∀ i, f i.succ = g i * f 0 := fun i => by
      rw [← encoding_injective_monomial_encoding_properties hD hτ (m := m), ← encoding_smul_compat]; exact hgi i
    refine ⟨(encoding_nonzero_iff hD h_quaternion_member).2 (by simpa using rational_in_zmultiples_implies_zero), fun i => (g i : K),
      hg.map' (f := E.val) Subtype.val_injective, fun i => ?_⟩
    rw [encoding_smul_compat, encoding_injective_monomial_encoding_properties hD h_quaternion_member, hrel i]
    simp
  · rintro ⟨h0, g, hg, hgi⟩
    have rational_in_zmultiples_implies_zero : (f 0 : K) ≠ 0 := (encoding_nonzero_iff hD h_quaternion_member).1 h0
    have h_equiv_eq : f 0 ≠ 0 := fun h => rational_in_zmultiples_implies_zero (by simp [h])
    have hrel : ∀ i, (f i.succ : K) = g i * f 0 := fun i => by
      rw [← encoding_injective_monomial_encoding_properties hD h_quaternion_member (m := m), ← encoding_smul_compat]; exact hgi i
    have hg' : (fun i => ((f i.succ / f 0 : E) : K)) = g := by
      funext i
      simp [hrel i, rational_in_zmultiples_implies_zero]
    refine ⟨(encoding_nonzero_iff hD hτ).2 h_equiv_eq, fun i => f i.succ / f 0, ?_, fun i => ?_⟩
    · apply AlgebraicIndependent.of_comp E.val
      have hc : (E.val ∘ fun i => f i.succ / f 0) = g := hg'
      rw [hc]; exact hg
    · rw [encoding_smul_compat, encoding_injective_monomial_encoding_properties hD hτ, div_mul_cancel₀ _ h_equiv_eq]

end bounded_height_framework.height_valuation_transfer
