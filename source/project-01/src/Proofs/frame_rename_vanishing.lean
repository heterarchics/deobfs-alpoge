module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

private theorem rename_inl_preserves_weighted_homogeneity {g M k : ℕ}
    {G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g M ⊕ Frame g M)
      G).IsWeightedHomogeneous (multiplicity_on_sum_type g M) k := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  have h := hG hu
  simp only [Finsupp.weight_apply, Pi.one_apply] at h
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • multiplicity_on_sum_type g M i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simpa [multiplicity_on_sum_type] using h

private theorem aeval_rename_inl_eq_eval_gaussian_theta_transformations {g M : ℕ} (G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ)
    (u : derivation_rank_kernel_structure g M → ℂ) (v : Frame g M → ℂ) :
    aeval (Sum.elim u v) (rename Sum.inl G) = eval u G := by
  rw [aeval_rename]
  rfl

theorem frame_to_matrix_vanishing_main : frame_to_matrix_reduction := by
  intro hV g M hM omega1_relation L hL
  obtain ⟨ρ, hρ⟩ := hV g M hM omega1_relation L hL
  refine ⟨ρ, fun k G hk hG hF τ hτ => ?_⟩
  have key := hρ k (rename Sum.inl G) hk (rename_inl_preserves_weighted_homogeneity hG) (fun σ ζ hζ => by
    obtain ⟨a, ha, hs⟩ := hF σ ζ hζ
    exact ⟨a, ha, fun τ hτ => by rw [aeval_rename_inl_eq_eval_gaussian_theta_transformations]; exact hs τ hτ⟩) τ hτ
  rwa [combined_theta_on_sum_type, aeval_rename_inl_eq_eval_gaussian_theta_transformations] at key

end bounded_height_framework_2.gaussian_theta_transformations
