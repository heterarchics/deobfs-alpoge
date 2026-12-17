module
public import Proofs.stabilizer_translation
public import Proofs.valuation_poly_annihilation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.galois_torsion_and_derivations

theorem automorphism_extension_alg_closed {F Ω : Type} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (K₀ : IntermediateField F Ω) (τ : K₀ ≃ₐ[F] K₀) : ∃ σ : Ω ≃ₐ[F] Ω, ∀ x : K₀, σ x = τ x := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K₀ Ω
  let A := Algebra.adjoin K₀ (Set.range ((↑) : t → Ω))
  have : IsAlgClosure A Ω := ⟨inferInstance, ht.isAlgebraic⟩
  let e : A ≃+* A := ht.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv t τ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv)
  have he : ∀ l : K₀, e (algebraMap K₀ A l) = algebraMap K₀ A (τ l) := by
    intro l
    simp [e, MvPolynomial.algebraMap_eq]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  let Φ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e
  have hΦ : ∀ l : K₀, Φ (l : Ω) = (τ l : Ω) := by
    intro l
    have h1 := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e (algebraMap K₀ A l)
    rw [he] at h1
    simpa using h1
  refine ⟨AlgEquiv.ofRingEquiv (f := Φ) fun c => ?_, hΦ⟩
  have h2 := hΦ (algebraMap F K₀ c)
  rw [AlgEquiv.commutes] at h2
  simpa using h2

theorem const_fixed_by_equiv {S : number_field_setup} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (f : K →ₐ[S.E] L) (c : S.G.pointed_stalk_hom S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold number_field_setup.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings, e]

theorem exists_automorphism_shift {S : number_field_setup} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) {s : S.G.pointed_stalk_hom S.E} (hs : s ∈ S.stabilizer_subgroup_transcendence_setup P) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s := by
  obtain ⟨K₀, P₀, hgen, hP⟩ := number_field_setup.specialization_equivalence.exists_base_change_polynomial S P
  have hl : S.lifted_data_construction P = S.lifted_data_construction P₀ := by
    rw [← hP]
    exact number_field_setup.specialization_equivalence.degree_invariant_under_map S K₀.val P₀
  have hs₀ : s ∈ S.stabilizer_subgroup_transcendence_setup P₀ := by
    unfold number_field_setup.stabilizer_subgroup_transcendence_setup
    rw [← hl]
    exact hs
  obtain ⟨τ, hτ⟩ := number_field_setup.stabilizer_translation.is_denominator.exists_aut_translating S hgen
  set t := τ (.ofAdd ⟨s, hs₀⟩) with ht
  obtain ⟨σ, hσ⟩ := automorphism_extension_alg_closed K₀ t
  refine ⟨σ, ?_⟩
  have hcomp : (σ : Ω →ₐ[S.E] Ω).comp K₀.val = K₀.val.comp (t : K₀ →ₐ[S.E] K₀) :=
    AlgHom.ext fun x => hσ x
  have hc : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (K₀.val.restrictScalars S.k) =
      (K₀.val.restrictScalars S.k).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => congrArg (fun g : K₀ →ₐ[S.E] Ω => g x) hcomp
  rw [← hP, S.G.map_map_composition_hahn_series_coefficients_and_embeddings, hc, ← S.G.map_map_composition_hahn_series_coefficients_and_embeddings, hτ, map_add, const_fixed_by_equiv]

end valuation_height_bounds_3.derivation_height_main.galois_torsion_and_derivations
