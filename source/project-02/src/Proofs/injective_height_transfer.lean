import Proofs.roth_theorem_height

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)

namespace germ_transfer_property

theorem rename_injective_height_transfer_and_size_bounds {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : MainHypothesis X b P) {f : σ → τ}
    (hf : Function.Injective f) : MainHypothesis X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

end germ_transfer_property

theorem germ_transfer_property_holds : germ_transfer_property := by
  intro F _ _ 𝒢 𝒢' ε a X L k he h
  classical
  let σ : Fin 𝒢.s ≃ Fin 𝒢'.s := Equiv.ofBijective ε.e ⟨ε.e.injective, he⟩
  have hs : 𝒢'.s = 𝒢.s := by simpa using (Fintype.card_congr σ).symm
  have complex_sign_to_zmod2 : ∀ i, 𝒢'.z.val (𝒢'.T (σ i)) = algebraMap ℚ F (𝒢.z.val (𝒢.T i)) := fun i => by
    change 𝒢'.z.val (𝒢'.T (ε.e i)) = _
    rw [ε.coord]
    exact (ε.val _ (𝒢.mem i)).2
  have hcomp : 𝒢'.z.val ∘ 𝒢'.T = algebraMap ℚ F ∘ ((𝒢.z.val ∘ 𝒢.T) ∘ σ.symm) := by
    funext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    simp [complex_sign_to_zmod2]
  refine ⟨hs ▸ h.1, h.2.1, h.2.2.1, fun H hH aeval_homogeneous_scaling_span_integrality_transcendence h0 => ?_⟩
  have h_apply_27 : rename σ.symm H ≠ 0 := fun h' =>
    hH (rename_injective _ σ.symm.injective (by rw [h', map_zero]))
  refine h.2.2.2 _ h_apply_27 (germ_transfer_property.rename_injective_height_transfer_and_size_bounds aeval_homogeneous_scaling_span_integrality_transcendence σ.symm.injective) ?_
  apply (algebraMap ℚ F).injective
  rw [map_zero, aeval_rename, ← h0, hcomp]
  exact MvPolynomial.comp_aeval_apply _ (algebraMap ℚ F).toIntAlgHom H

end bounded_height_framework.V.height_bound_roth_theorem
