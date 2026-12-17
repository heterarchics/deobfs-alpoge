module

public import Proofs.spectral_character_approx_2

@[expose] public section

namespace spectral_character_approximation.galois_compositum_lift

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace decomposition_restriction

variable (L M) in
noncomputable def restrict_normal_to_gal : decomposition_subgroup K M →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp decomposition_to_galois_hom

theorem surjective_decomposition_restriction_2 : Function.Surjective (decomposition_to_galois_hom (K := K) (L := M)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ M) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

theorem surjective_decomposition_restriction_3 : Function.Surjective (restrict_normal_to_gal (K := K) L M) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
  obtain ⟨h, rfl⟩ := surjective_decomposition_restriction_2 (K := K) (M := M) σ
  exact ⟨h, rfl⟩

theorem trace_eq_det_dim_one (h1 : Module.finrank ℂ V = 1) (φ : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V φ = LinearMap.det φ := by
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ h1
  let b := Module.finBasisOfFinrankEq ℂ V h1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_one,
    Matrix.det_fin_one]

end decomposition_restriction

open decomposition_restriction

theorem lift_representation_to_galois (hI : induction_preserves_invariants) [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ Gal(M/ℚ) W),
      (∀ g, ρ'.character g = def_spectral_character_approximation M ρ g) ∧
        Module.finrank ℂ ρ'.invariants = Module.finrank ℂ ρ.invariants := by
  let τ : Representation ℂ (decomposition_subgroup K M) V := MonoidHom.comp ρ (restrict_normal_to_gal L M)
  have hinv : τ.invariants = ρ.invariants := by
    ext v
    simp only [Representation.mem_invariants]
    constructor
    · intro h g
      obtain ⟨x, rfl⟩ := surjective_decomposition_restriction_3 (K := K) (L := L) (M := M) g
      exact h x
    · intro h x
      exact h (restrict_normal_to_gal L M x)
  obtain ⟨W, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, ρ', hch, hdim⟩ := hI Gal(M/ℚ) (decomposition_subgroup K M) V τ
  refine ⟨W, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, ρ', fun g => ?_, ?_⟩
  · rw [hch]
    rfl
  · rw [hdim, hinv]

theorem one_dim_rep_as_character [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (h1 : Module.finrank ℂ V = 1) :
    ∃ ψ : decomposition_subgroup K M →* ℂˣ, ∀ g, def_spectral_character_approximation M ρ g = induced_character (decomposition_subgroup K M) ψ g := by
  refine ⟨(Units.map (LinearMap.det : (V →ₗ[ℂ] V) →* ℂ)).comp
    ((Representation.asGroupHom ρ).comp (restrict_normal_to_gal L M)), fun g => ?_⟩
  refine congrArg (fun F => induced_function (decomposition_subgroup K M) F g) (funext fun h => ?_)
  simp only [phi_eval_on_decomposition, rep_character_value, MonoidHom.comp_apply, Units.coe_map,
    Representation.asGroupHom_apply]
  exact trace_eq_det_dim_one h1 _

end spectral_character_approximation.galois_compositum_lift
