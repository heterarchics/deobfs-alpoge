import Proofs.good_valuation_transfer
import Proofs.derivation_determinant_transfer

set_option autoImplicit false
open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.B
open derivation_determinant_transfer

theorem ambient_hypotheses_imply_bounded_valuation : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → bounded_valuation_condition_prop := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω b_prime_anticommutes_with_a _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z _ pa _
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.derivation_axioms_2 k L).2.2 E).2 p τ δ b_prime_anticommutes_with_a.basis b_prime_anticommutes_with_a.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have g_at_base : ∀ j, aeval z (G' j) = 0 := fun j => (pa.build_monic_poly.2 _ _ (pa.fg_implies_finite_span.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → exponential_map_posdef N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, hβ⟩ := pa.cover L (algebraMap E L) z ⟨pa.build_monic_poly.1, on _ G' g_at_base⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.build_monic_poly.1
  obtain ⟨h0, -, hω⟩ := pa.val β fun e => hβ (by rw [e, eval₂_zero])
  obtain ⟨T, param_power, hT⟩ := finite_exceptional_set_for_specialization (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, param_power, fun A _ _ _ G₁ P₁ _ _ subspace_family_trivial _ _ _ gb_result eisenstein_e2 _ φ => ?_⟩
  subst gb_result eisenstein_e2
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, subspace_family_trivial h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [algebraic_patch_data.span_2, algebraic_patch_data.scaled_y0, span_2, aeval_def, eval₂_map] at g_at_base h0 hω hw
  have z0 := on _ G₁ g_at_base
  have threshold_k : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := derivation_determinant_transfer.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (parametrized_family_existence _ (D (.inr u)) (threshold_k u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((derivation_determinant_ratio_identity P₁ β _ (fun u => D (.inr u)) threshold_k z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end ideal_saturation_main_theorems.B
