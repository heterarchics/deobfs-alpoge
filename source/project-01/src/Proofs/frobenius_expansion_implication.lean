module
public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

theorem trivial_implication_frobenius_expansion : frobenius_expansion_implication := by
  intro hK p _ g n n' ι B S R K A _ _ _ _ _ _ _ _ 𝒟 π h hh hB
  obtain ⟨Λ, hΛ, hD⟩ := hK p B S A π h hh hB
  refine ⟨fun a => Λ (𝒟.coframe a), fun v => ?_, fun a m u v hd => ?_⟩
  · rw [← hD, 𝒟.expand, map_sum]
    simp [hΛ]
  · calc Λ (𝒟.coframe a) = Λ (∑ b, (∑ i, u i * 𝒟.derivation_family b (v i)) • 𝒟.coframe b) := by
          simp [hd]
      _ = ∑ i, π (u i) ^ p * h (v i) := by
          simp_rw [Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.smul_sum, ← 𝒟.expand, map_sum, hΛ, hD]

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
