import Mathlib
import Proofs.germ_transcendence_foundation
import Proofs.zero_set_factorization
import Proofs.elliptic_curve_j_invariant
import Proofs.sl2_matrix_divisibility
import Proofs.hecke_algebraicity_countable

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z.complex_endomorphism_extension

open abc_analytic_foundation (j_related_by_hecke is_algebraic_conjugate algebraic_closure_Q_galois_stabilizer_arithmetic)

noncomputable section

theorem alg_closed_extension_of_independent_set {F E M ι : Type} [Field F] [Field E] [Field M] [IsAlgClosed M]
    [Algebra F E] (f : F →+* M) {b : ι → E} (hb : AlgebraicIndependent F b)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range b)) E) (t : ι → M)
    (ht : Function.Injective (MvPolynomial.eval₂Hom f t)) :
    ∃ φ : E →+* M, (∀ c : F, φ (algebraMap F E c) = f c) ∧ ∀ i, φ (b i) = t i := by
  let _ : Algebra F M := f.toAlgebra
  let ψ : Algebra.adjoin F (Set.range b) →ₐ[F] M :=
    (MvPolynomial.aeval t).comp hb.aevalEquiv.symm.toAlgHom
  have hψ : Function.Injective ψ := by
    intro u v huv
    exact hb.aevalEquiv.symm.injective (ht huv)
  let _ : Algebra (Algebra.adjoin F (Set.range b)) M := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower F (Algebra.adjoin F (Set.range b)) M :=
    IsScalarTower.of_algebraMap_eq (fun c => (ψ.commutes c).symm)
  have _ : FaithfulSMul (Algebra.adjoin F (Set.range b)) M :=
    (faithfulSMul_iff_algebraMap_injective _ M).2 hψ
  have _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range b)) E := halg
  let φ' : E →ₐ[Algebra.adjoin F (Set.range b)] M := IsAlgClosed.lift
  refine ⟨φ'.toRingHom, fun c => ?_, fun i => ?_⟩
  · have h1 : algebraMap F E c =
        algebraMap (Algebra.adjoin F (Set.range b)) E (algebraMap F _ c) := rfl
    show φ' (algebraMap F E c) = f c
    rw [h1, φ'.commutes]
    exact ψ.commutes c
  · have hmem : b i ∈ Algebra.adjoin F (Set.range b) := Algebra.subset_adjoin ⟨i, rfl⟩
    have h1 : b i = algebraMap (Algebra.adjoin F (Set.range b)) E ⟨b i, hmem⟩ := rfl
    show φ' (b i) = t i
    rw [h1, φ'.commutes]
    show ψ ⟨b i, hmem⟩ = t i
    have h2 : hb.aevalEquiv.symm ⟨b i, hmem⟩ = MvPolynomial.X i := by
      rw [AlgEquiv.symm_apply_eq, Subtype.ext_iff]
      exact ((hb.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)).symm
    show MvPolynomial.aeval t (hb.aevalEquiv.symm ⟨b i, hmem⟩) = t i
    rw [h2, MvPolynomial.aeval_X]

theorem transcendence_basis_cardinality_complex {F : Type} [Field F] [Algebra F ℂ] [Countable F] {s : Set ℂ}
    (hs : IsTranscendenceBasis F ((↑) : s → ℂ)) : Cardinal.mk s = Cardinal.mk ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem existence_bounded_section {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (algebraMap F ℂ y) = f y := by
  have _ : FaithfulSMul F ℂ :=
    (faithfulSMul_iff_algebraMap_injective F ℂ).2 (algebraMap F ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F ℂ
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  have _ : FaithfulSMul f.fieldRange ℂ :=
    (faithfulSMul_iff_algebraMap_injective f.fieldRange ℂ).2 (algebraMap f.fieldRange ℂ).injective
  obtain ⟨s2, pfaffian_as_determinant_of_submatrix⟩ := exists_isTranscendenceBasis f.fieldRange ℂ
  have hc : Cardinal.mk s = Cardinal.mk s2 := (transcendence_basis_cardinality_complex hs).trans (transcendence_basis_cardinality_complex pfaffian_as_determinant_of_submatrix).symm
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  have height_of_pair_u_one : AlgebraicIndependent f.fieldRange (fun i : s => ((e i : s2) : ℂ)) :=
    pfaffian_as_determinant_of_submatrix.1.comp e e.injective
  have hcomp : (algebraMap f.fieldRange ℂ).comp (f.rangeRestrictFieldEquiv : F →+* f.fieldRange) = f :=
    RingHom.ext fun _ => rfl
  have ht : Function.Injective
      (MvPolynomial.eval₂Hom f (fun i : s => ((e i : s2) : ℂ))) := by
    intro p q hpq
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Function.Injective
        (MvPolynomial.map (σ := s) (f.rangeRestrictFieldEquiv : F →+* f.fieldRange)) :=
      MvPolynomial.map_injective _ f.rangeRestrictFieldEquiv.injective
    apply map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    apply (algebraicIndependent_iff_injective_aeval.1 height_of_pair_u_one)
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
    exact hpq
  obtain ⟨σ, hσ, -⟩ := alg_closed_extension_of_independent_set f hs.1 hs.isAlgebraic _ ht
  exact ⟨σ, hσ⟩

theorem orthogonal_matrix_property {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (f y) = algebraMap F ℂ y := by
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  obtain ⟨σ, hσ⟩ := existence_bounded_section (F := f.fieldRange)
    ((algebraMap F ℂ).comp (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* F))
  refine ⟨σ, fun y => ?_⟩
  have h1 : f y = algebraMap f.fieldRange ℂ (f.rangeRestrictFieldEquiv y) := rfl
  rw [h1, hσ]
  simp

theorem countable_field_transcendence_bound_result : ideal_geometry_conjectures.Z.countable_field_transcendence_bound := by
  intro K hK r
  have _ : FaithfulSMul K ℂ :=
    (faithfulSMul_iff_algebraMap_injective K ℂ).2 (algebraMap K ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have hc := transcendence_basis_cardinality_complex hs
  have _ : Infinite s := by
    rw [Cardinal.infinite_iff, hc, Cardinal.mk_complex]
    exact Cardinal.aleph0_le_continuum
  let e : Fin r ↪ s := Fin.valEmbedding.trans (Infinite.natEmbedding s)
  exact ⟨fun i => (e i : ℂ), hs.1.comp e e.injective⟩

theorem algebraic_independent_extension_to_complex_result : ideal_geometry_conjectures.Z.lie_element_determined_by_data := by
  intro K L _ _ r b hb halg t ht
  have h_algebraic_independence : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range b)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  obtain ⟨φ, hφ, hb'⟩ := alg_closed_extension_of_independent_set (algebraMap K ℂ) hb h_algebraic_independence t
    (fun p q h => algebraicIndependent_iff_injective_aeval.1 ht h)
  exact ⟨⟨φ, hφ⟩, hb'⟩

theorem countable_subfield_embedding_split_result : ideal_geometry_conjectures.Z.countable_subfield_embedding_split := by
  intro K L hL ι
  obtain ⟨σ, hσ⟩ := existence_bounded_section (F := L) ι.toRingHom
  obtain ⟨σ', hσ'⟩ := orthogonal_matrix_property (F := L) ι.toRingHom
  exact ⟨σ, σ', fun y => hσ y, fun y => hσ' y⟩

theorem relation_preserved_under_ring_hom_complex_endomorphism_extension (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ) (h : j_related_by_hecke N (σ x) (σ y)) :
    j_related_by_hecke N x y := by
  have _ : Countable (Subfield.closure ({x, y} : Set ℂ)) := by
    have h1 := Subfield.cardinalMk_closure_le_max ({x, y} : Set ℂ)
    have h2 : Cardinal.mk ({x, y} : Set ℂ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    exact Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  obtain ⟨τ, hτ⟩ := orthogonal_matrix_property (F := Subfield.closure ({x, y} : Set ℂ))
    (σ.comp (Subfield.closure ({x, y} : Set ℂ)).subtype)
  have hx : x ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have hy : y ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have h3 := abc_analytic_foundation.G.bounded_separating_polynomial_bound τ N (σ x) (σ y) h
  have hx' : τ (σ x) = x := hτ ⟨x, hx⟩
  have hy' : τ (σ y) = y := hτ ⟨y, hy⟩
  rwa [hx', hy'] at h3

theorem ring_endomorphism_preserves_relations_result : ideal_geometry_conjectures.Z.ring_endomorphism_preserves_relations := by
  intro σ
  have hM : ∀ (N : ℕ) (x y : ℂ), j_related_by_hecke N (σ x) (σ y) ↔ j_related_by_hecke N x y :=
    fun N x y => ⟨relation_preserved_under_ring_hom_complex_endomorphism_extension σ N x y, abc_analytic_foundation.G.bounded_separating_polynomial_bound σ N x y⟩
  refine ⟨hM, fun x => ?_⟩
  rw [abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates (σ x), abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates x]
  simp only [hM]

theorem transcendence_degree_nondecreasing_under_embedding (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    ideal_geometry_conjectures.rank_in_subset K0 s ≤ ideal_geometry_conjectures.rank_in_subset K0 (σ '' s) := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  unfold ideal_geometry_conjectures.rank_in_subset
  obtain ⟨I, hIs, hI, hIc⟩ :=
    Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K0 ℂ).eRk s))
  refine Matroid.le_eRk_iff.2 ⟨σ '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
  rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
  have h1 : AlgebraicIndependent K0 (fun x : I => σ (x : ℂ)) := hI.map' hinj
  exact (algebraicIndependent_image hinj.injOn).1 h1

theorem linear_independence_preserved_under_ring_hom_complex_endomorphism_extension {n : ℕ} (σ : ℂ →+* ℂ) (v : Fin n → ℂ) (r : ℕ) (h : tuple_relation_property_singleton v r) :
    tuple_relation_property_singleton (fun i => σ (v i)) r := by
  unfold tuple_relation_property_singleton ideal_geometry_conjectures.bounded_coordinate_growth at h ⊢
  obtain ⟨T, hT, hi⟩ := h
  refine ⟨T, hT, fun i => ?_⟩
  rcases hi i with ⟨c, hc, h_s_c_ne_zero⟩ | ⟨a, ha, N, hN⟩
  · left
    refine ⟨σ c, ((ring_endomorphism_preserves_relations_result σ).2 c).2 hc, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact congrArg σ (h_s_c_ne_zero v (Set.mem_singleton v))
  · right
    refine ⟨a, ha, N, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact ((ring_endomorphism_preserves_relations_result σ).1 N _ _).2 (hN v (Set.mem_singleton v))

theorem endomorphism_invariance_asymptotic_condition_result : ideal_geometry_conjectures.Z.endomorphism_invariance_of_asymptotic_condition := by
  intro n K0 x r w σ
  have hinj : ∀ m, Function.Injective (σ m) := fun m => (σ m).toRingHom.injective
  refine ⟨fun h => ?_, ?_⟩
  · unfold asymptotic_independence_condition at h ⊢
    refine ⟨?_, ?_⟩
    · filter_upwards [h.1] with m hm
      refine ⟨linear_independence_preserved_under_ring_hom_complex_endomorphism_extension (σ m).toRingHom (x m) r hm.1, hm.2.trans ?_⟩
      have hr : Set.range (fun i => σ m (x m i)) = σ m '' Set.range (x m) := Set.range_comp _ _
      rw [hr]
      exact transcendence_degree_nondecreasing_under_embedding K0 (σ m) _
    · intro N i k hik
      filter_upwards [h.2 N i k hik] with m hm
      intro h'
      exact hm (((ring_endomorphism_preserves_relations_result (σ m).toRingHom).1 N _ _).1 h')
  · ext F
    simp only [germ_vanishing_ideal, Set.mem_setOf_eq]
    apply Filter.eventually_congr
    refine Filter.Eventually.of_forall fun m => ?_
    rw [show MvPolynomial.aeval (fun i => σ m (x m i)) F = σ m (MvPolynomial.aeval (x m) F) from
      (MvPolynomial.comp_aeval_apply (x m) (σ m) F).symm]
    exact map_eq_zero_iff (σ m) (hinj m)

theorem hecke_relation_implies_algebraicity_instance : ideal_geometry_conjectures.Z.polynomial_nor_bound := by
  intro N x y hxy
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (abc_analytic_foundation.no_hecke_zero _ _)
  obtain ⟨q, Ψ, hΨ⟩ := abc_analytic_foundation.C.C_holds N hN
  have hfin := abc_analytic_foundation.C.adic_approximation_ratios.fiber_of_relation_finite abc_analytic_foundation.J.j_invariant_fundamental_domain_alt abc_analytic_foundation.J.j_invariant_class_polynomial_property_alt N hN x
  have hex : ∃ j, (abc_analytic_foundation.C.double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j)).map (Polynomial.evalRingHom x) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply Set.infinite_univ (α := ℂ)
    apply hfin.subset
    intro z _
    show j_related_by_hecke N x z
    rw [hΨ]
    intro j
    rw [← Polynomial.map_evalRingHom_eval, hcon j, Polynomial.eval_zero]
  obtain ⟨j, hj⟩ := hex
  have hxK : x ∈ IntermediateField.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic ({x} : Set ℂ) :=
    IntermediateField.subset_adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x} (Set.mem_singleton x)
  let φ : Polynomial algebraic_closure_Q_galois_stabilizer_arithmetic →+* IntermediateField.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic ({x} : Set ℂ) :=
    Polynomial.eval₂RingHom (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic _) ⟨x, hxK⟩
  have hcomp : (algebraMap (IntermediateField.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic ({x} : Set ℂ)) ℂ).comp φ =
      (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ]
    · simp [φ]
  have h_map_composition : ((Ψ j).map φ).map (algebraMap (IntermediateField.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic ({x} : Set ℂ)) ℂ) =
      (abc_analytic_foundation.C.double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j)).map (Polynomial.evalRingHom x) := by
    rw [Polynomial.map_map, abc_analytic_foundation.C.double_polynomial_map, Polynomial.coe_mapRingHom, Polynomial.map_map, hcomp]
  refine ⟨(Ψ j).map φ, fun hP => hj ?_, ?_⟩
  · rw [← h_map_composition, hP, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h_map_composition, Polynomial.map_evalRingHom_eval]
    exact (hΨ x y).1 hxy j

end

end ideal_geometry_conjectures.Z.complex_endomorphism_extension
