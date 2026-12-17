module
public import Proofs.effective_nullstellensatz_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

theorem weighted_homogeneous_aeval_preserves_homogeneity {σ τ R : Type*} [CommSemiring R] {w : σ → ℕ × ℕ}
    {φ : MvPolynomial σ R} {d : ℕ × ℕ} (hφ : φ.IsWeightedHomogeneous w d) (g : σ → MvPolynomial τ R)
    (hg : ∀ i, (g i).IsHomogeneous (w i).2) : (aeval g φ).IsHomogeneous d.2 := by
  rw [aeval_def]
  apply IsHomogeneous.sum
  intro μ hμ
  rw [← zero_add d.2]
  apply IsHomogeneous.mul (isHomogeneous_C _ _) _
  convert! IsHomogeneous.prod _ _ (fun k ↦ (w k).2 * μ k) _
  · rw [Finsupp.mem_support_iff] at hμ
    rw [← hφ hμ, Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum]
    simp [mul_comm]
  · rintro k -
    exact (hg k).pow _

theorem homogeneity_property_holds : homogeneity_property_sigma_ideal_homogeneous_decomposition := by
  intro F _ r ι ρ s n z y b a
  apply weighted_homogeneous_aeval_preserves_homogeneity (s.homogeneous a b)
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · exact IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
