module
public import Proofs.integral_closure_properties_2
public import Proofs.integral_dep_radical_surj
public import Proofs.associated_prime_height_one
public import Proofs.krull_dim_height_formula
public import Proofs.flat_localization_spreading

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space

open TensorProduct

theorem implication_integral_closure_weighted_homogeneous_2 (h₁ : integral_closure_finite_module_integral_closure_weighted_homogeneous)
    (h₂ : integral_closure_noetherian_integrally_closed_integral_closure_weighted_homogeneous_3) : integral_closure_full_properties_integral_closure_weighted_homogeneous_3 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁ k S K L, h₂ k S K L (h₁ k S K L)⟩

theorem implication_integral_closure_weighted_homogeneous_3 (h₁ : integral_dep_implies_radical_claim)
    (h₂ : localization_surjectivity_from_radical_condition) : localization_surjectivity_from_integral_dep_integral_closure_weighted_homogeneous_3 := by
  intro A _ ι φ σ θ W χ e ch hch hχ hint
  exact h₂ A θ W χ e ch hch hχ fun s a => h₁ A _ _ (hint s a)

theorem implication_integral_closure_weighted_homogeneous_4 (h₁ : local_maximal_associated_principal)
    (h₂ : principal_implies_height_one) : associated_prime_height_one_integral_closure_weighted_homogeneous_2 :=
  h₂ h₁

theorem implication_integral_closure_weighted_homogeneous_5 (h₁ : associated_prime_height_one_integral_closure_weighted_homogeneous_2)
    (h₂ : finite_avoidance_regular_element) (h₃ : infinite_field_nonzero_avoidance_integral_closure_weighted_homogeneous_2) : span_avoidance_regular_quotient := by
  intro k A _ _ _ _ _ _ _ σ χ h_complement_codiscrete h_sigma_2 hch₁ kernel_nonzero
  have hV : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {h_sigma_2}),
      ¬ ((Submodule.span k (Set.range χ) : Submodule k A) : Set A) ⊆ P := by
    intro P hP v_dvd_p
    have hP1 : P.height = 1 := h₁ A h_sigma_2 P kernel_nonzero hP
    have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hle : Ideal.span (Set.range χ) ≤ P :=
      Ideal.span_le.mpr fun x hx => v_dvd_p (Submodule.subset_span hx)
    have h2 := h_complement_codiscrete P hprime hle
    rw [hP1] at h2
    exact absurd h2 (by decide)
  obtain ⟨F, hF, hreg⟩ := h₂ k A (A ⧸ Ideal.span {h_sigma_2}) _ hV
  have hbot : Submodule.span k (Set.range χ) ≠ ⊥ := fun h =>
    kernel_nonzero ((Submodule.mem_bot k).mp (h ▸ hch₁))
  obtain ⟨c, c_in_span, hc0, hcF⟩ := h₃ k A _ F hbot hF
  exact ⟨F, hF, hreg, c, c_in_span, hc0, hreg c c_in_span hcF⟩

theorem implication_integral_closure_weighted_homogeneous_6 (h₁ : coprime_power_factorization)
    (h₂ : away_localization_coprime_lift_integral_closure_weighted_homogeneous_2) : away_localization_common_denominator := by
  intro A _ a b ha hb hab
  exact h₂ A a b ha hb (h₁ A a b ha hab)

theorem implication_integral_closure_weighted_homogeneous_7 (h₁ : krull_dim_hypersurface_in_polynomial_ring)
    (h₂ : krull_dim_preserved_under_integral_extension_integral_closure_weighted_homogeneous_3) (h₃ : conjecture_hypersurface_integral_height_one_implies)
    (h₄ : conjecture_height_one_integral_height_bound_implies) : height_bound_from_codimension_two :=
  h₄ (h₃ h₁ h₂) h₂

theorem smul_regular_spreading_from_auxiliary_hypotheses (h₁ : flat_localization_away_exists) (h₂ : nonzero_divisor_spreading)
    (h₃ : weakly_regular_spreading) (h : combined_spreading_implication_integral_closure_weighted_homogeneous_3) : smul_regular_spreading :=
  h h₁ h₂ h₃

theorem integral_closure_localization_criterion_integral_closure_weighted_homogeneous_2 (h₁ : smul_regular_spreading) (h₂ : away_localization_common_denominator) :
    integral_closure_localization_criterion_integral_closure_weighted_homogeneous_3 := by
  intro D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨f, hf, hF⟩ := h₁ D K A a b ha hb hab
  refine ⟨f, hf, fun F _ _ hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF F hu
  exact h₂ (F ⊗[D] A) _ _ h1 h2 h3

end bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space
