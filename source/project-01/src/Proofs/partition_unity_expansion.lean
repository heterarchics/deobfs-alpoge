module

public import Proofs.theta_function_analyticity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

private theorem reconstruct_vector_from_span {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (a J : Fin n → K) (w : Fin n → W) (ω : W)
    (hw : ∀ k, w k = J k • ω) (hsum : ∑ k, a k * J k = 1) : ω = ∑ k, a k • w k := by
  simp_rw [hw, smul_smul, ← Finset.sum_smul, hsum, one_smul]

theorem partition_of_unity_implies_differential_form_expansion_gaussian_theta_transformations_3 : partition_of_unity_implies_differential_form_expansion_gaussian_theta_transformations_2 := by
  intro gaussian_theta_chain g
  obtain ⟨M₀, h_continuous_bound, h⟩ := gaussian_theta_chain g
  refine ⟨M₀, h_continuous_bound, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm b => ?_⟩
  obtain ⟨n, a, J, I, hk, hsum⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm b
  exact ⟨n, a, I, fun k => (hk k).1,
    reconstruct_vector_from_span a J _ _ (fun k => (hk k).2.2) hsum⟩

end bounded_height_framework_2.gaussian_theta_transformations
