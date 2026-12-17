import Proofs.transcendence_witness
import Proofs.separating_algebra_transitivity
import Proofs.fixed_field_transcendence
import Proofs.ultrafilter_field_hom

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.computable_field_resolution.algebraic_closure_resolution
open IntermediateField Set GT derivation_approximation_framework
open derivation_approximation_framework.computable_field_resolution (separating_algebra_pullback separating_algebra_implies_bounded_degree_decomposition)
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem hom {W : Type} [Field W] [Algebra k W] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (j : W →ₐ[k] R) (b : torus_embedding_data Ω R) (S : Finset W) :
    Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω) := by
  classical
  obtain ⟨T, t⟩ : ∃ T : Finset R, ∀ s ∈ S, j s ∈ T := ⟨S.image j, fun _ => Finset.mem_image_of_mem j⟩
  obtain ⟨φ⟩ := b T
  have l : Algebra.adjoin k (S : Set W) ≤ ((Algebra.adjoin Ω (T : Set R)).restrictScalars k).comap j := Algebra.adjoin_le fun s h => Algebra.subset_adjoin (R := Ω) (s := (T : Set R)) (t s h)
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set W) →+* Algebra.adjoin Ω (T : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(j.toRingHom.comp (algebraMap _ W)).codRestrict _ fun x => l x.2, fun c => Subtype.ext ((j.commutes c).trans (IsScalarTower.algebraMap_apply k Ω R c))⟩
  exact ⟨⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩⟩

theorem adjoin_algebraic_of_algebraically_independent (pow : steinberg_definition) (partial_sum_mul_element : intermediate_field_existence_for_large_n_derivation_approximation_framework) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (trace_ball : ∀ (W : Type) [Field W] [Algebra k W], transcendence_basis_derivation_property k W → (∀ S : Finset W, Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω)) → Algebra.IsAlgebraic k W)
    (b : torus_embedding_data Ω R) (g : transcendence_basis_derivation_property Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := partial_sum_mul_element k Ω R (separating_algebra_implies_bounded_degree_decomposition b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, inverse_and_lift_in_subring, al⟩ := h (n + 1) n.le_succ L ι p
  have w := trace_ball W inverse_and_lift_in_subring (hom W.val ((pow.2 Ω R g.1 (separating_algebra_implies_bounded_degree_decomposition b) L _ ι p).2.2.1 b))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem algebraic_extension_composite (resolution_transfer_to_subfield : transcendence_main_conjectures.subgroup_bound_via_pairing) (lc : transcendence_main_conjectures.lie_algebra_height_and_submodule) (pow : steinberg_definition) (partial_sum_mul_element : intermediate_field_existence_for_large_n_derivation_approximation_framework) [CharZero Ω] [Algebra Ω R] {E : ℕ → ℕ} (a : transcendence_main_conjectures.orbit_height_bound Ω E) (b : torus_embedding_data Ω R) :
    algebraic_elements_in_bottom Ω R ∧ ∀ C : IntermediateField Ω R, transcendence_basis_derivation_property Ω C → C = ⊥ := by
  refine ⟨separating_algebra_implies_bounded_degree_decomposition b, fun C g => eq_bot_iff.2 fun x m => separating_algebra_implies_bounded_degree_decomposition b x (((adjoin_algebraic_of_algebraically_independent (k := ℚ) pow partial_sum_mul_element (fun W _ i => ?_) (separating_algebra_pullback C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact fun g h => lc E W g (resolution_transfer_to_subfield E W Ω h a)

theorem _root_.transcendence_main_conjectures.computable_field_resolution.main_resolution_conclusion (resolution_transfer_to_subfield : transcendence_main_conjectures.subgroup_bound_via_pairing) (lc : transcendence_main_conjectures.lie_algebra_height_and_submodule) (pow : derivation_approximation_framework.steinberg_definition) (sub : derivation_approximation_framework.subgroup_from_local_data) (implies_4 : derivation_approximation_framework.torus_fourier_theta_series) (partial_sum_mul_element : derivation_approximation_framework.intermediate_field_existence_for_large_n_derivation_approximation_framework) : transcendence_main_conjectures.trivial_intermediate_field_under_resolution_transcendence_main_conjectures := by
  intro E Ω F L _ _ _ _ _ _ _ _ ac pt U hU ν _ ξ top h W gt
  obtain ⟨K, M, _, _, _, _, _, _, j, C, φ, fg, pc, hl, hφ⟩ := iterated_kernel_field_generation.from_avg U hU ξ top h
  obtain ⟨j', h1, h2⟩ := ultraproduct_transcendence_basis_valuation_bound.exists_alg_equiv_preserving_trdeg_ultraproduct_transcendence_basis_valuation_bound j hl C
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨φ'⟩ : Nonempty (L →ₐ[F] adjoin F (j '' C)) := ⟨φ.codRestrict (adjoin F (j '' C)).toSubalgebra hφ⟩
  have s := algebraic_extension_composite resolution_transfer_to_subfield lc pow partial_sum_mul_element pt pc
  have t : adjoin F (range (W.equivMap φ' : W →ₐ[F] W.map φ')) = ⊤ :=
    top_le_iff.1 fun a _ => subset_adjoin F _ ((W.equivMap φ').surjective a)
  have g' : transcendence_basis_derivation_property F (W.map φ') := sub F F (W.map φ') W _ gt (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation _ t gt.1) (ultraproduct_transcendence_basis_valuation_bound.algebraic_extension_from_algebraic_generators _ t)
  obtain ⟨C', g, le⟩ := implies_4 Ω F _ C j' ac (ultraproduct_transcendence_basis_valuation_bound.fg_top_of_fg_intermediate C fg) s.1 ⟨h1, h2⟩ _ g'
  rw [s.2 C' g] at le
  have b : adjoin F (j' '' (⊥ : IntermediateField Ω C)) ≤ ⊥ := adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := mem_bot.1 ha
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Ω F]
    exact IntermediateField.algebraMap_mem _ _)
  refine le_bot_iff.1 fun w hw => ?_
  obtain ⟨c, e⟩ := mem_bot.1 (b (le ⟨w, hw, rfl⟩))
  exact mem_bot.2 ⟨c, φ'.injective ((φ'.commutes c).trans e)⟩

end transcendence_main_conjectures.computable_field_resolution.algebraic_closure_resolution
