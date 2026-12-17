module
public import Proofs.algebraic_independence_vanishing
public import Proofs.local_uniformization
public import Proofs.derivation_algebraic_transfer
public import Proofs.derivation_vanishes_eta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding schur_vanishing_and_height_bounds

theorem invariant_under_equiv_aeval_homogeneous_invariance {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : bounded_dependence_with_constant g y a) : bounded_dependence_with_constant g (y ∘ e) a := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_alg_indep_apply ?_, h_second_component_16.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem schmidt_height_bound_multivariate {G : ℕ → ℕ} (hT : derivation_height_bounds G) (hG : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type}
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {matrix_transform_vanishing : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.valuation_data_structure_transcendence_setup g₁ matrix_transform_vanishing o ξ T) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)} {index_map_2 : Fin (S.r + 1) → Ω}
    (C : IntermediateField S.E Ω) (Γ : S.transcendence_data_transcendence_setup g₂ θ (R • matrix_transform_vanishing) o' index_map_2 C) {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (h_forall_b_y : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => ξ t) {e : ℕ} (hcard : T.card + N * (S.r + 1) + 1 ≤ e)
    (hsy : ∀ j l, bounded_dependence_with_constant e (fun t : T => ξ t) (algebraMap C Ω (y j l)))
    (hη : ∀ l, bounded_dependence_with_constant e (fun t : T => ξ t) (Ψ.η l)) (l : Fin (S.r + 1)) :
    ∃ numerator_index_type_filtered_submodule_main_theorem : Polynomial (MvPolynomial (Fin N × Fin (S.r + 1)) ℤ), poly_of_mv_poly_bounded_bounded_model_framework (G (G e)) numerator_index_type_filtered_submodule_main_theorem ∧
      (∃ k, aeval (fun q => algebraMap C Ω (y q.1 q.2)) (numerator_index_type_filtered_submodule_main_theorem.coeff k) ≠ 0) ∧
      numerator_index_type_filtered_submodule_main_theorem.eval₂ (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom (Ψ.η l) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨eT⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  have hc : T.card + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ e := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard
  let u : Fin T.card → Ω := (fun t : T => ξ t) ∘ eT
  exact schanuel_like_polynomial_relation hT.1 hG (E := S.E) u (hind.comp eT eT.injective) _ hc
    (fun q => invariant_under_equiv_aeval_homogeneous_invariance eT (hsy q.1 q.2)) (Ψ.η l) (invariant_under_equiv_aeval_homogeneous_invariance eT (hη l))
    fun D hD => derivation_vanishes_on_eta S Ψ hR C Γ y h_forall_b_y D (fun j l => hD (j, l)) l

theorem subalgebra_extension_homomorphism {E Ω ι ν : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] {W : ι → Ω} {x : ι → E} {T : Finset ι} {e : ℕ} (hgen : not_algebraically_independent_wrt_bound e W T x) (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (h_complexity_bound_3 : ∀ i, W i ∈ A)
    (h_image_in_nhds : ∀ i, φ ⟨W i, h_complexity_bound_3 i⟩ = x i) (hind : AlgebraicIndependent ℚ fun t : T => W t) (η : ν → Ω)
    (hη : ∀ l, bounded_dependence_with_constant e (fun t : T => W t) (η l)) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'), ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  choose h_single_poly h_vanishing_wit w_vanishing h_eta_nonneg using fun l => single_element_polynomial_vanishing hind (hη l)
  let sympl_alg_hom : MvPolynomial T ℤ →+* A := (aeval fun t : T => (⟨W t, h_complexity_bound_3 t⟩ : A)).toRingHom
  have h_rho_eval_nonzero : (algebraMap A Ω).comp sympl_alg_hom = (aeval fun t : T => W t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [sympl_alg_hom]) (fun t => by simp [sympl_alg_hom])
  have h_rho_comp_phi : ∀ q, φ (sympl_alg_hom q) = aeval (fun t : T => x t) q := fun q => by
    have h : φ.toRingHom.comp sympl_alg_hom = (aeval fun t : T => x t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp [sympl_alg_hom]) (fun t => by simp [sympl_alg_hom, h_image_in_nhds])
    exact RingHom.congr_fun h q
  refine symplectic_basis_extend A φ hunit η (fun l => (h_single_poly l).map sympl_alg_hom)
    (fun l => by rw [Polynomial.eval₂_map, h_rho_eval_nonzero]; exact h_eta_nonneg l) fun l => ?_
  have kernel_nonzero : sympl_alg_hom (h_single_poly l).leadingCoeff ≠ 0 := fun h0 => w_vanishing l (by
    have h := RingHom.congr_fun h_rho_eval_nonzero (h_single_poly l).leadingCoeff
    rw [RingHom.comp_apply, h0, map_zero] at h
    exact h.symm)
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero sympl_alg_hom kernel_nonzero, h_rho_comp_phi]
  intro h0
  refine hgen.2 ⟨(h_single_poly l).leadingCoeff, fun h1 => w_vanishing l ?_, (h_vanishing_wit l).2 _, h0⟩
  rw [h1, map_zero]

end valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
