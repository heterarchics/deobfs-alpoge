module

public import Proofs.rep_invariants_laplace
public import Proofs.meromorphic_continuation

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem galois_representation_invariants (h : galois_rep_L_function_property_spectral_character_approximation) [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ f : ℂ → ℂ, is_laplace_transform_type (rep_character_value ρ) (Module.finrank ℂ ρ.invariants) f := by
  obtain ⟨hex, cubic_diophantine_bound_for_helper_fn⟩ := h K L V ρ
  choose P hP using hex
  obtain ⟨f, hfd, H_product_rule⟩ := cubic_diophantine_bound_for_helper_fn P hP
  exact ⟨f, arthin_lindelof_type_meromorphic_continuation ρ P hP f hfd H_product_rule⟩

end

end spectral_character_approximation.representation_invariants
