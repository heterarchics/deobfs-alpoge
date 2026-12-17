import Proofs.transcendence_basis_transfer_2
import Proofs.transcendence_basis_transfer_3

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.transcendence_basis_module_bounds
open IntermediateField GT Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {q k F K K' L L' : Type} [Field q] [Field k] [Field F] [Field K] [Field K'] [Field L] [Field L']

theorem adjoin_mem_subfield [Algebra F L] (α : L →+* L') (E : Subfield L') {S : Set L} (hF : ∀ c, α (algebraMap F L c) ∈ E) (hS : ∀ a ∈ S, α a ∈ E) {a : L} (h : a ∈ adjoin F S) : α a ∈ E :=
  (adjoin_le_iff.2 hS : adjoin F S ≤ (E.comap α).toIntermediateField hF) h
theorem adjoin_is_algebraic_transcendence_basis_module_bounds [Algebra F L] [Algebra K L'] (α : L →+* L') {S : Set L} (hF : ∀ c, IsAlgebraic K (α (algebraMap F L c))) (hS : ∀ a ∈ S, IsAlgebraic K (α a)) {a : L}
    (h : a ∈ adjoin F S) : IsAlgebraic K (α a) :=
  mem_algebraicClosure_iff.1 (adjoin_mem_subfield α (algebraicClosure K L').toSubfield (fun c => mem_algebraicClosure_iff.2 (hF c)) (fun a m => mem_algebraicClosure_iff.2 (hS a m)) h)
theorem algebraic_preserved_under_hom_transcendence_basis_module_bounds [Algebra K L] [Algebra K' L'] (α : L →+* L') (hK : ∀ c, IsAlgebraic K' (α (algebraMap K L c))) {a : L} (h : IsAlgebraic K a) : IsAlgebraic K' (α a) :=
  let φ : K →+* algebraicClosure K' L' := (α.comp (algebraMap K L)).codRestrict _ fun c => mem_algebraicClosure_iff.2 (hK c)
  (h.ringHom_of_comp_eq φ α φ.injective rfl).restrictScalars K'
theorem mem_iff_algebraMap_mem [Algebra F L] {E : IntermediateField F L} {a : L} (h : a ∈ E) : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h⟩ : E)
theorem adjoin_eq_top_from_subcover [Algebra F L] (E : IntermediateField F L) (T : Set E) (h : E ≤ adjoin F (Subtype.val '' T)) : adjoin F T = ⊤ :=
  top_unique fun a _ => (mem_lift a).1 ((lift_adjoin F E T).ge (h a.2))
theorem factorial_2 (f : K →+* L) (g : F →+* L) (h : ∀ a, f a ∈ g.range) : ∃ φ : K →+* F, ∀ a, g (φ a) = f a := by
  choose φ e using h
  have i := g.injective
  exact ⟨⟨⟨⟨φ, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩, e⟩
theorem adjoin_of_independent_family [Algebra k K] [Algebra k L] {I : Type} [Fintype I] {ι : I → K →ₐ[k] L} (p : derivation_extension_data ι) : adjoin k (⋃ i, range (ι i)) = ⊤ :=
  top_unique (p.1.ge.trans (iSup_le fun i _ m => subset_adjoin _ _ (mem_iUnion.2 ⟨i, m⟩)))

theorem transcendence_basis_gives_independence [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (independent_2 : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) (top : adjoin k (⋃ i, range (ι i)) = ⊤) : derivation_extension_data ι := by
  have tb : IsTranscendenceBasis k fun p : I × κ => ι p.1 (y p.2) := independent_2.isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.is_algebraic_of_adjoin_top _ top fun x m => by
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 m
    have (c : adjoin k (range y)) : ι i c ∈ adjoin k (range fun p : I × κ => ι p.1 (y p.2)) := adjoin_mem_subfield (ι i : K →+* L) (adjoin k (range fun p : I × κ => ι p.1 (y p.2))).toSubfield
      (fun c => ((ι i).commutes c).symm ▸ IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun l => subset_adjoin k _ ⟨(i, l), rfl⟩) c.2
    exact isAlgebraic_adjoin_iff.1 (algebraic_preserved_under_hom_transcendence_basis_module_bounds (K := adjoin k (range y)) (ι i : K →+* L) (fun c => mem_iff_algebraMap_mem (this c)) (hy.isAlgebraic_field.isAlgebraic a)))
  refine ⟨top_unique (top.ge.trans (adjoin_le_iff.2 (iUnion_subset fun i => le_iSup (fun i => (ι i).fieldRange) i))), ?_⟩
  rw [← tb.cardinalMk_eq_trdeg, ← hy.cardinalMk_eq_trdeg]
  simp
theorem span_power_restrict_scalars [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (independent_2 : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (v : E →ₐ[k] L) (ι' : I → K →ₐ[k] E), derivation_extension_data ι' ∧ ∀ i a, v (ι' i a) = ι i a := by
  let E := adjoin k (⋃ i, range (ι i))
  let ι' : I → K →ₐ[k] E := fun i => ⟨(ι i : K →+* L).codRestrict E fun a => subset_adjoin _ _ (mem_iUnion.2 ⟨i, a, rfl⟩), fun c => Subtype.ext ((ι i).commutes c)⟩
  exact ⟨E, inferInstance, inferInstance, E.val, ι', transcendence_basis_gives_independence ι' hy (AlgebraicIndependent.of_comp E.val independent_2)
    (adjoin_eq_top_from_subcover E _ (adjoin.mono _ _ _ (iUnion_subset fun i => range_subset_iff.2 fun a => ⟨ι' i a, mem_iUnion.2 ⟨i, a, rfl⟩, rfl⟩))), fun _ _ => rfl⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
theorem transfer_via_adjoin_transcendence_basis_module_bounds_2 (j : K →ₐ[k] L) (f : field_extension_finitely_generated k K) (h : adjoin F (range j) = ⊤) : field_extension_finitely_generated F L := by
  classical
  obtain ⟨S, hS⟩ := f
  refine ⟨S.image j, top_unique (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => adjoin_mem_subfield (j : K →+* L) (adjoin F (S.image j : Set L)).toSubfield (fun c => ?_)
    (fun a m => subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem j m))) (hS.ge mem_top))))⟩
  exact ((j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)).symm ▸ IntermediateField.algebraMap_mem _ _
theorem transfer_via_adjoin_transcendence_basis_module_bounds_3 [Algebra.IsAlgebraic k F] (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) : independent_pair_structure F j := ⟨h, by
  obtain ⟨σ, z, hz⟩ := exists_isTranscendenceBasis' k K
  exact (((hz.1.map' j.toRingHom.injective).extendScalars F).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.algebraic_identity_TEPQ j hz h)).cardinalMk_eq_trdeg.symm.trans hz.cardinalMk_eq_trdeg⟩
theorem transcendence_basis_preserved_under_map {σ : Type} [Finite σ] {j : K →ₐ[k] L} (h : independent_pair_structure F j) {z : σ → K} (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis F (j ∘ z) :=
  (nonvanishing_rank_stop.algebraic_independent_composed_transcendence j hz h.1 h.2).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.algebraic_identity_TEPQ j hz h.1)
variable [CharZero k]
theorem aeval_adjoin_zero_iff (sub : height_transfer_through_algebraic_map_derivation_approximation_framework) (j : K →ₐ[k] L) (g : transcendence_basis_derivation_property k K) (h : adjoin F (range j) = ⊤) : transcendence_basis_derivation_property F L :=
  sub k F L K j g (transfer_via_adjoin_transcendence_basis_module_bounds_2 j g.1 h) ⟨fun _ => mem_iff_algebraMap_mem (h.ge mem_top)⟩
theorem transfer_to_adjoin (sub : height_transfer_through_algebraic_map_derivation_approximation_framework) (j : K →ₐ[k] L) (g : transcendence_basis_derivation_property k K) : transcendence_basis_derivation_property F (adjoin F (range j)) :=
  let j' : K →ₐ[k] adjoin F (range j) := ⟨(j : K →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, rfl⟩, fun c => Subtype.ext (j.commutes c)⟩
  aeval_adjoin_zero_iff sub j' g (adjoin_eq_top_from_subcover _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j' a, ⟨a, rfl⟩, rfl⟩)))

theorem lift_with_alg_closed_base (down : height_property_simplified_transfer) (gal_action_on_points : torus_fourier_theta_series) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (k₀ : Type) [Field k₀] [Algebra k k₀] [Algebra k₀ K] [IsScalarTower k k₀ K] [Algebra.IsAlgebraic k k₀]
    (property_transfer_to_module : algebraic_elements_in_bottom k₀ K) (f : field_extension_finitely_generated k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : transcendence_basis_derivation_property F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), transcendence_basis_derivation_property k C ∧ W ≤ adjoin F (range fun a => j (c a)) := by
  obtain ⟨φ, hφ⟩ := factorial_2 ((j : K →+* L).comp (algebraMap k₀ K)) (algebraMap F L) fun a => minpoly.mem_range_of_degree_eq_one F _ (IsAlgClosed.degree_eq_one_of_irreducible F
    (minpoly.irreducible ((((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := K)).algHom j).tower_top F).isIntegral))
  let _ : Algebra k₀ F := φ.toAlgebra
  let _ : Algebra k₀ L := ((j : K →+* L).comp (algebraMap k₀ K)).toAlgebra
  have : IsScalarTower k₀ F L := .of_algebraMap_eq fun c => (hφ c).symm
  have : IsScalarTower k k₀ F := .of_algebraMap_eq fun c => (algebraMap F L).injective ((IsScalarTower.algebraMap_apply k F L c).symm.trans
    (((j.commutes c).symm.trans (congrArg j (IsScalarTower.algebraMap_apply k k₀ K c))).trans (hφ _).symm))
  have : Algebra.IsAlgebraic k₀ F := Algebra.IsAlgebraic.tower_top (K := k) k₀
  have := char_zero_extension k k₀
  let j' : K →ₐ[k₀] L := ⟨j, fun _ => rfl⟩
  obtain ⟨C, gap_expression, le⟩ := gal_action_on_points k₀ F L K j' ‹_› (f.top k₀) property_transfer_to_module (transfer_via_adjoin_transcendence_basis_module_bounds_3 j' h) W g
  obtain ⟨S, hS⟩ := gap_expression.1
  let C₀ := adjoin k (S : Set C)
  refine ⟨C₀, inferInstance, inferInstance, (C.val.restrictScalars k).comp C₀.val, down k k₀ C C₀ C₀.val (fg_top_iff.2 (essFiniteType_iff.2 ⟨S, rfl⟩))
    (transfer_via_adjoin_transcendence_basis_module_bounds_3 _ (top_unique (hS.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin k _ m⟩, rfl⟩)))) gap_expression, le.trans (adjoin_le_iff.2 ?_)⟩
  rintro _ ⟨a, m, rfl⟩
  exact adjoin_mem_subfield ((j : K →+* L).comp (algebraMap C K)) (adjoin F (range fun a => j (((C.val.restrictScalars k).comp C₀.val) a))).toSubfield
    (fun c => hφ c ▸ IntermediateField.algebraMap_mem _ (φ c)) (fun b n => subset_adjoin _ _ ⟨⟨b, subset_adjoin k _ n⟩, rfl⟩) (hS.ge mem_top : (⟨a, m⟩ : C) ∈ _)
theorem lift_without_scalar_tower (down : height_property_simplified_transfer) (gal_action_on_points : torus_fourier_theta_series) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (f : field_extension_finitely_generated k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : transcendence_basis_derivation_property F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), transcendence_basis_derivation_property k C ∧ W ≤ adjoin F (range fun a => j (c a)) :=
  lift_with_alg_closed_base down gal_action_on_points (algebraicClosure k K) (fun a al => mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 (al.restrictScalars k)⟩, rfl⟩) f j h W g
end

variable (lifted_char_poly_eval : implies_full_data) (sub : height_transfer_through_algebraic_map_derivation_approximation_framework) (down : height_property_simplified_transfer) (to_function : height_property_existence_and_transfer_derivation_approximation_framework) (pow : steinberg_definition) (gal_action_on_points : torus_fourier_theta_series) (partial_sum_mul_element : existence_algebraic_intermediate_field) {q Ω R : Type} [Field q] [Field Ω] [Field R] [CharZero q] [Algebra q dual_algebraic_closure_Q] [Algebra.IsAlgebraic q dual_algebraic_closure_Q]
include lifted_char_poly_eval sub down to_function pow gal_action_on_points partial_sum_mul_element
theorem pair_def [Algebra q Ω] [Algebra Ω R] (f : field_extension_finitely_generated q Ω) (property_transfer_to_module : algebraic_elements_in_bottom Ω R) (g : transcendence_basis_derivation_property Ω R) : ∃ n > 0, ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : Fin n → R →ₐ[Ω] L), derivation_extension_data ι ∧
    ∃ (C : Type) (_ : Field C) (_ : Algebra q C) (c : C →+* L), (∀ x, c (algebraMap q C x) = algebraMap Ω L (algebraMap q Ω x)) ∧ transcendence_basis_derivation_property q C ∧ ∀ a : L, IsAlgebraic (adjoin Ω (range c)) a := by
  classical
  have := char_zero_extension q Ω
  obtain ⟨Ω', _, _, _, _, j₀, f₀⟩ := to_function.2 q Ω f dual_algebraic_closure_Q
  let _ : Algebra Ω Ω' := j₀.toRingHom.toAlgebra
  have := char_zero_extension q Ω'
  obtain ⟨R', _, _, _, _, j₁, f₁⟩ := to_function.2 Ω R g.1 Ω'
  let _ : Algebra dual_algebraic_closure_Q R' := ((algebraMap Ω' R').comp (algebraMap dual_algebraic_closure_Q Ω')).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q Ω' R' := .of_algebraMap_eq fun _ => rfl
  have tangent_struct : field_extension_finitely_generated dual_algebraic_closure_Q Ω' := transfer_via_adjoin_transcendence_basis_module_bounds_2 j₀ f f₀.1
  have cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated Ω' R' := transfer_via_adjoin_transcendence_basis_module_bounds_2 j₁ g.1 f₁.1
  have h_convex_comb_2 := (to_function.1 Ω Ω' R' R j₁ g.1 property_transfer_to_module f₁).1
  obtain ⟨τ, _, t, ht⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer tangent_struct
  obtain ⟨κ, _, y, hy⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer g.1
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  have hy' := transcendence_basis_preserved_under_map f₁ hy
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval Ω' R' cubic_polynomial_derivation_existence_localization κ _ hy').1
  obtain ⟨n, n0, hn⟩ := partial_sum_mul_element Ω' R' τ κ t _ D tangent_struct ht hD h_convex_comb_2 (aeval_adjoin_zero_iff sub j₁ g f₁.1)
  obtain ⟨L', _, _, ι', p'⟩ := pow.1 Ω' R' cubic_polynomial_derivation_existence_localization (Fin n)
  let _ : Algebra dual_algebraic_closure_Q L' := ((algebraMap Ω' L').comp (algebraMap dual_algebraic_closure_Q Ω')).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Ω L' := ((algebraMap Ω' L').comp (algebraMap Ω Ω')).toAlgebra
  have : IsScalarTower Ω Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L' := ((algebraMap Ω' L').comp (algebraMap q Ω')).toAlgebra
  have : IsScalarTower q dual_algebraic_closure_Q L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (IsScalarTower.algebraMap_apply q dual_algebraic_closure_Q Ω' c)
  have : IsScalarTower q Ω L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (j₀.commutes c).symm
  obtain ⟨W, inverse_and_lift_in_subring, scaled_height⟩ := hn L' ι' p'
  obtain ⟨L, _, _, v, ι, p, e⟩ := span_power_restrict_scalars (fun i => ((ι' i).restrictScalars Ω).comp j₁) hy
    (((pow.2 Ω' R' cubic_polynomial_derivation_existence_localization h_convex_comb_2 L' _ ι' p').2.2.2.1 κ _ hy').1.restrictScalars (algebraMap Ω Ω').injective)
  let _ : Algebra q L := ((algebraMap Ω L).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω L := .of_algebraMap_eq fun _ => rfl
  have top : adjoin dual_algebraic_closure_Q (range (v.restrictScalars q)) = ⊤ := by
    have m1 (x : Ω') : algebraMap Ω' L' x ∈ adjoin dual_algebraic_closure_Q (range (v.restrictScalars q)) := adjoin_mem_subfield (algebraMap Ω' L') (adjoin dual_algebraic_closure_Q (range (v.restrictScalars q))).toSubfield
      (fun c => IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun x => subset_adjoin _ _ ⟨algebraMap Ω L x, v.commutes x⟩) (f₀.1.ge mem_top)
    refine top_unique fun a _ => adjoin_mem_subfield (RingHom.id _) (adjoin dual_algebraic_closure_Q (range (v.restrictScalars q))).toSubfield m1 (fun b m => ?_) ((adjoin_of_independent_family p').ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    exact adjoin_mem_subfield (ι' i : R' →+* L') (adjoin dual_algebraic_closure_Q (range (v.restrictScalars q))).toSubfield (fun x => ((ι' i).commutes x).symm ▸ m1 x)
      (forall_mem_range.2 fun r => subset_adjoin dual_algebraic_closure_Q (range (v.restrictScalars q)) ⟨ι i r, e i r⟩) (f₁.1.ge mem_top)
  obtain ⟨C, _, _, c, gap_expression, le⟩ := lift_without_scalar_tower down gal_action_on_points (f.trans (pow.2 Ω R g.1 property_transfer_to_module L _ ι p).1) (v.restrictScalars q) top W inverse_and_lift_in_subring
  refine ⟨n, n0, L, _, _, ι, p, C, _, _, c, c.commutes, gap_expression, fun a => ?_⟩
  let _ : Algebra L L' := v.toRingHom.toAlgebra
  have m (b : L) (h : b ∈ adjoin Ω (range (c : C →+* L))) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (v b) := (mem_iff_algebraMap_mem h).algebraMap
  have sym_implies (x : Ω) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Ω L' x) := v.commutes x ▸ m _ (IntermediateField.algebraMap_mem _ x)
  have hq (x : dual_algebraic_closure_Q) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap dual_algebraic_closure_Q L' x) := algebraic_preserved_under_hom_transcendence_basis_module_bounds (algebraMap dual_algebraic_closure_Q L') (fun x => by
    rw [← IsScalarTower.algebraMap_apply q dual_algebraic_closure_Q L', IsScalarTower.algebraMap_apply q Ω L']
    exact sym_implies _) (Algebra.IsAlgebraic.isAlgebraic (R := q) x)
  exact (isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (algebraic_preserved_under_hom_transcendence_basis_module_bounds (RingHom.id L') (fun d => adjoin_is_algebraic_transcendence_basis_module_bounds (RingHom.id _)
    (fun x => adjoin_is_algebraic_transcendence_basis_module_bounds (algebraMap Ω' L') hq (forall_mem_range.2 sym_implies) (f₀.1.ge mem_top))
    (fun w n => adjoin_is_algebraic_transcendence_basis_module_bounds (RingHom.id _) hq (forall_mem_range.2 fun b => m _ (subset_adjoin _ _ ⟨b, rfl⟩)) (le n)) d.2) (scaled_height.isAlgebraic _))

theorem fin (cmp : property_closed_under_supremum) {k Ω₀ R₀ : Type} [Field k] [Field Ω₀] [Field R₀] [Algebra q k] [Algebra q Ω₀] [Algebra Ω₀ Ω] [Algebra k Ω] [Algebra Ω R] [Algebra Ω₀ R] [IsScalarTower Ω₀ Ω R] [Algebra Ω₀ R₀]
    (hq : ∀ x : q, algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x)) (j : R₀ →ₐ[Ω₀] R) (fr : independent_pair_structure Ω j) (f : field_extension_finitely_generated q Ω₀) (f₀ : field_extension_finitely_generated Ω₀ R₀) (compat_cond : algebraic_elements_in_bottom Ω₀ R₀)
    (property_transfer_to_module : algebraic_elements_in_bottom Ω R) (g : transcendence_basis_derivation_property Ω R) : ∃ n₀, ∀ n ≥ n₀, universal_embedding_property k Ω R (Fin n) fun L _ _ _ _ _ =>
      ∃ W : IntermediateField k L, transcendence_basis_derivation_property k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  have := char_zero_extension q k
  have := char_zero_extension q Ω₀
  have := char_zero_extension k Ω
  obtain ⟨n, n0, L₀, _, _, ι₀, p₀, C, _, _, c, hc, gap_expression, al⟩ := pair_def lifted_char_poly_eval sub down to_function pow gal_action_on_points partial_sum_mul_element f compat_cond (down Ω₀ Ω R R₀ j f₀ fr g)
  refine ⟨n, fun n' le L _ _ _ _ ι p => ?_⟩
  let _ : Algebra Ω₀ L := ((algebraMap Ω L).comp (algebraMap Ω₀ Ω)).toAlgebra
  have : IsScalarTower Ω₀ Ω L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨κ, _, y, hy⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer f₀
  obtain ⟨E, _, _, v, ι₁, p₁, e₁⟩ := span_power_restrict_scalars (fun i => ((ι i).restrictScalars Ω₀).comp j) hy
    (((pow.2 Ω R g.1 property_transfer_to_module L _ ι p).2.2.2.1 κ _ (transcendence_basis_preserved_under_map fr hy)).1.restrictScalars (algebraMap Ω₀ Ω).injective)
  choose α hα using fun e : Fin n ↪ Fin n' => (pow.2 Ω₀ R₀ f₀ compat_cond L₀ _ ι₀ p₀).2.2.2.2.2.2 E _ ι₁ e p₁
  let β : (Fin n ↪ Fin n') → C →ₐ[q] L := fun e => ⟨((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L).comp c, fun x => ((congrArg (v.comp (α e)) (hc x)).trans ((v.comp (α e)).commutes _)).trans
    ((congrArg (algebraMap Ω L) (hq x)).trans (IsScalarTower.algebraMap_apply k Ω L _).symm)⟩
  have h1 (x : Ω) : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (algebraMap Ω L x) := mem_iff_algebraMap_mem (IntermediateField.algebraMap_mem _ x)
  refine ⟨⨆ e, adjoin k (range (β e)), cmp k L _ _ fun e => transfer_to_adjoin sub (β e) gap_expression, ⟨fun a => adjoin_is_algebraic_transcendence_basis_module_bounds (RingHom.id L) h1 (fun b m => ?_) ((adjoin_of_independent_family p).ge mem_top)⟩⟩
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
  refine adjoin_is_algebraic_transcendence_basis_module_bounds (ι i : R →+* L) (fun x => ((ι i).commutes x).symm ▸ h1 x) (forall_mem_range.2 fun r => ?_) (fr.1.ge mem_top)
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ↪ Fin n', e ⟨0, n0⟩ = i := ⟨(Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le ⟨0, n0⟩) i).toEmbedding, Equiv.swap_apply_left (Fin.castLE le ⟨0, n0⟩) i⟩
  have h2 : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (v (α e (ι₀ ⟨0, n0⟩ r))) :=
    algebraic_preserved_under_hom_transcendence_basis_module_bounds ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun d => adjoin_is_algebraic_transcendence_basis_module_bounds (S := range c) ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun x => ((v.comp (α e)).commutes x).symm ▸ h1 (algebraMap Ω₀ Ω x))
      (forall_mem_range.2 fun b => mem_iff_algebraMap_mem (subset_adjoin Ω _ (le_iSup (fun e => adjoin k (range (β e))) e (subset_adjoin k (range (β e)) ⟨b, rfl⟩)))) d.2) (al _)
  rw [hα, e₁] at h2
  exact h2
end derivation_approximation_framework.transcendence_basis_module_bounds
