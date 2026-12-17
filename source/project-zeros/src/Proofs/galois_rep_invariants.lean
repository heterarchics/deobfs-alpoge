module

public import Proofs.artin_representation_2
public import Proofs.meromorphic_continuation
public import Proofs.galois_representation_invariants
public import Proofs.laplace_transform_uniqueness
public import Proofs.smoothness_multiplicative
public import Proofs.rep_invariants_dimension
public import Proofs.invariant_dim_realization
public import Proofs.invariant_coset_equivariance
public import Proofs.induced_function_trace

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

theorem implies_representation_invariants (h : galois_rep_L_function_property_spectral_character_approximation) : galois_artin_representation_conjecture := by
  intro K L _ _ _ _ _ _ s₀ _
  classical
  let N : invariant_function_on_reps (L ≃ₐ[K] L) := fun V _ _ _ ρ =>
    (analyticOrderAt (Classical.choose (galois_representation_invariants h ρ)) s₀).toNat
  have hN : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V) (f : ℂ → ℂ),
      is_laplace_transform_type (rep_character_value ρ) (Module.finrank ℂ ρ.invariants) f →
        analyticOrderAt f s₀ = (N V ρ : ℕ∞) := by
    intro V _ _ _ ρ f hf
    have h1 := Classical.choose_spec (galois_representation_invariants h ρ)
    rw [uniqueness_of_interpolating_function hf h1]
    exact (ENat.coe_toNat (analytic_order_finite_zero_factorization_in_ball h1 s₀)).symm
  have bound_add_diophantine_approximation_bounds_7 : is_additive_invariant N := by
    refine ⟨?_, ?_⟩
    · intro V V' _ _ _ _ _ _ ρ ρ' ⟨e⟩
      obtain ⟨hc, hm⟩ := equiv_rep_invariants_equal ρ ρ' e
      have key : ∀ f, is_laplace_transform_type (rep_character_value ρ) (Module.finrank ℂ ρ.invariants) f →
          is_laplace_transform_type (rep_character_value ρ') (Module.finrank ℂ ρ'.invariants) f := fun f hf => by
        rw [hc, hm] at hf
        exact hf
      have h2 := hN V' ρ' _ (key _ (Classical.choose_spec (galois_representation_invariants h ρ)))
      change (analyticOrderAt (Classical.choose (galois_representation_invariants h ρ)) s₀).toNat = N V' ρ'
      rw [h2, ENat.toNat_coe]
    · intro V W _ _ _ _ _ _ ρ σ
      have h1 := Classical.choose_spec (galois_representation_invariants h ρ)
      have h2 := Classical.choose_spec (galois_representation_invariants h σ)
      obtain ⟨hc, hm⟩ := prod_rep_invariants_additive ρ σ
      have h3 : is_laplace_transform_type (rep_character_value (ρ.prod σ)) (Module.finrank ℂ (ρ.prod σ).invariants)
          (Classical.choose (galois_representation_invariants h ρ) * Classical.choose (galois_representation_invariants h σ)) := by
        rw [hc, hm]
        exact smoothness_multiplicative h1 h2
      have h4 := hN (V × W) (ρ.prod σ) _ h3
      rw [analyticOrderAt_mul (h1.1.analyticAt s₀) (h2.1.analyticAt s₀), hN V ρ _ h1,
        hN W σ _ h2] at h4
      exact_mod_cast h4.symm
  obtain ⟨W, _, _, _, τ, hτ⟩ := invariant_dim_realized bound_add_diophantine_approximation_bounds_7
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro V _ _ _ ρ P hP f hf H_product_rule
    rw [hN V ρ f (arthin_lindelof_type_meromorphic_continuation ρ P hP f hf H_product_rule), hτ]
  · intro M Z one_point_weighted_sum_probabilistic_independence_bounds h_inj
    rw [hN _ _ Z (dedekind_zeta_invariant_equality M Z one_point_weighted_sum_probabilistic_independence_bounds h_inj), hτ, invariants_finrank_eq]

end

end spectral_character_approximation.representation_invariants
