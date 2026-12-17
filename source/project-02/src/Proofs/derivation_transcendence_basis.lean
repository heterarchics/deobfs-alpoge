import Proofs.flat_derivation_extension

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_transcendence_basis

open IntermediateField

theorem independent_extension_from_spanning_set {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [FiniteDimensional Ω V] {r : ℕ} (hV : Module.finrank Ω V = r + 1) (v₀ : V) (hv₀ : v₀ ≠ 0)
    (S : Set V) (hS : ⊤ ≤ Submodule.span Ω (insert v₀ S)) :
    ∃ e : Fin r → V, (∀ i, e i ∈ S) ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), c₀ • v₀ + ∑ i, c i • e i = 0 → c₀ = 0 ∧ c = 0 := by
  classical
  obtain ⟨b, hbt, quadratic_form_bound_by_rank, h_deformation, hli⟩ := exists_linearIndepOn_extension (v := id)
    (s := {v₀}) (t := insert v₀ S) ((linearIndepOn_singleton_iff Ω).2 hv₀)
    (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  simp only [Set.image_id] at h_deformation
  have h_ring_extension : LinearIndependent Ω ((↑) : b → V) := hli
  have htop : ⊤ ≤ Submodule.span Ω (Set.range ((↑) : b → V)) := by
    rw [Subtype.range_coe]
    exact hS.trans (Submodule.span_le.2 h_deformation)
  let bas := Module.Basis.mk h_ring_extension htop
  have : Finite b := Module.Finite.finite_basis bas
  have : Fintype b := Fintype.ofFinite b
  have hcb : Fintype.card b = r + 1 := by
    rw [← hV, Module.finrank_eq_card_basis bas]
  let a : b := ⟨v₀, quadratic_form_bound_by_rank rfl⟩
  have hca : Fintype.card {x : b // x ≠ a} = r := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe a)
    rw [Fintype.card_option, hcb] at h
    omega
  let e' : Fin r ≃ {x : b // x ≠ a} := (Fintype.equivFinOfCardEq hca).symm
  refine ⟨fun i => ((e' i : b) : V), fun i => ?_, fun c₀ c h => ?_⟩
  · rcases hbt (e' i : b).2 with h | h
    · exact absurd (Subtype.ext h) (e' i).2
    · exact h
  · have hf : LinearIndependent Ω
        (fun o : Option (Fin r) => ((Equiv.optionSubtypeNe a (o.map e') : b) : V)) :=
      h_ring_extension.comp _ ((Equiv.optionSubtypeNe a).injective.comp (Option.map_injective e'.injective))
    have h0 := Fintype.linearIndependent_iff.1 hf (fun o => o.elim c₀ c)
      (by simpa [Fintype.sum_option, a] using h)
    exact ⟨h0 none, funext fun i => h0 (some i)⟩

variable {L Ω : Type} [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] {t : Ω}

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem derivation_sum_pointwise {ι : Type} (s : Finset ι) (f : ι → Derivation ℤ Ω Ω) (z : Ω) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem transcendence_basis_singleton_derivation_transcendence_basis (hb : transcendental_extension_setup L t) : IsTranscendenceBasis L (fun _ : Unit => t) := by
  have hai : AlgebraicIndependent L (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.2 hb.trans
  refine hai.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [Set.range_const]
  exact (IntermediateField.isAlgebraic_adjoin_iff_top (F := L) (s := {t}) (S := Ω)).1 hb.alg

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem derivation_unique_on_transcendence_basis (hD : derivation_nondegeneracy) (hb : transcendental_extension_setup L t) {D D' : Derivation ℤ Ω Ω}
    (h : ∀ c, D (algebraMap L Ω c) = 0) (h' : ∀ c, D' (algebraMap L Ω c) = 0) (ht : D t = D' t) :
    D = D' := by
  have := hb.char
  exact ((hD L Ω).1 Unit _ (transcendence_basis_singleton_derivation_transcendence_basis hb) 0 (fun _ => D t)).unique
    ⟨fun c => by simpa using h c, fun _ => rfl⟩ ⟨fun c => by simpa using h' c, fun _ => ht.symm⟩

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem existence_bounded_section (hD : derivation_nondegeneracy) (hb : transcendental_extension_setup L t) (δ : Derivation ℤ L L) :
    ∃ D : Derivation ℤ Ω Ω, D t = 0 ∧ ∀ c, D (algebraMap L Ω c) = algebraMap L Ω (δ c) := by
  have := hb.char
  obtain ⟨D, ⟨h1, h2⟩, -⟩ := (hD L Ω).1 Unit _ (transcendence_basis_singleton_derivation_transcendence_basis hb)
    ((Algebra.linearMap L Ω).compDer δ) (fun _ => 0)
  exact ⟨D, h2 (), fun c => h1 c⟩

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem derivation_nonzero_on_transcendental_derivation_transcendence_basis (hD : derivation_nondegeneracy) (hb : transcendental_extension_setup L t) {d₀ : Derivation ℤ Ω Ω}
    (h1 : d₀ t = 1) (h0 : ∀ c, d₀ (algebraMap L Ω c) = 0) {x : Ω} (hx : Transcendental L x) :
    d₀ x ≠ 0 := by
  have := hb.char
  intro hx0
  apply hx
  rw [(hD L Ω).2 x]
  intro D hD'
  have hD0 : D = D t • d₀ :=
    derivation_unique_on_transcendence_basis hD hb hD' (fun c => by simp [h0]) (by simp [h1])
  rw [hD0]
  simp [hx0]

variable (L t) in
def t_vanishing_derivations_image_set (Y : Set Ω) : Set (Y → Ω) :=
  {v | ∃ D : Derivation ℤ Ω Ω, linear_constraints D ∧ D t = 0 ∧ (∀ c, ∃ c', D (algebraMap L Ω c) = algebraMap L Ω c') ∧
    v = fun y : Y => D y}

theorem span_covers_top_with_derivations (hD : derivation_nondegeneracy) (hb : transcendental_extension_setup L t) {d₀ : Derivation ℤ Ω Ω}
    (h1 : d₀ t = 1) (h0 : ∀ c, d₀ (algebraMap L Ω c) = 0) (Y : Set Ω) (finite_set_x : Y.Finite)
    (hY : AlgebraicIndepOn ℂ id Y) :
    ⊤ ≤ Submodule.span Ω (insert (fun y : Y => d₀ y) (t_vanishing_derivations_image_set L t Y)) := by
  classical
  have := hb.char
  have : Finite Y := finite_set_x
  have h_diff_det_2 : FaithfulSMul ℂ L :=
    (faithfulSMul_iff_algebraMap_injective ℂ L).2 (algebraMap ℂ L).injective
  have h_kappa_exists : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).2 (algebraMap ℂ Ω).injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ L
  have hT := hB.sumElim_comp (transcendence_basis_singleton_derivation_transcendence_basis hb)
  set T : Unit ⊕ B → Ω := Sum.elim (fun _ : Unit => t) (algebraMap L Ω ∘ ((↑) : B → L)) with ht_def
  have matroid_is_base : (AlgebraicIndependent.matroid ℂ Ω).IsBase (Set.range T) :=
    AlgebraicIndependent.matroid_isBase_iff.2 hT.to_subtype_range
  have y_is_independent : (AlgebraicIndependent.matroid ℂ Ω).Indep Y :=
    AlgebraicIndependent.matroid_indep_iff.2 hY
  have homogeneous_submodule_as_span : (AlgebraicIndependent.matroid ℂ Ω).Spanning (Y ∪ Set.range T) :=
    matroid_is_base.spanning.superset Set.subset_union_right (by simp)
  obtain ⟨U, hU, hermitian_diag_result, h_mem_set_5⟩ := y_is_independent.exists_isBase_subset_spanning homogeneous_submodule_as_span Set.subset_union_left
  have b_in_k0 : IsTranscendenceBasis ℂ ((↑) : U → Ω) := AlgebraicIndependent.matroid_isBase_iff.1 hU
  have hfin : (Set.range T \ U).Finite := by
    rw [← Set.encard_lt_top_iff, matroid_is_base.encard_sdiff_comm hU]
    refine lt_of_le_of_lt (Set.encard_le_encard fun z hz => ?_) finite_set_x.encard_lt_top
    rcases h_mem_set_5 hz.1 with h | h
    · exact h
    · exact absurd h hz.2
  have hinj : Function.Injective fun b : B => algebraMap L Ω b :=
    (algebraMap L Ω).injective.comp Subtype.val_injective
  have hGf : ((fun b : B => algebraMap L Ω b) ⁻¹' ((Set.range T \ U) ∪ Y)).Finite :=
    (hfin.union finite_set_x).preimage hinj.injOn
  set G := hGf.toFinset with hG
  have hδ : ∀ b : B, ∃ δ : Derivation ℤ L L, (∀ c : ℂ, δ (algebraMap ℂ L c) = 0) ∧
      ∀ b' : B, δ b' = if b' = b then 1 else 0 := fun b => by
    obtain ⟨δ, ⟨h1, h2⟩, -⟩ := (hD ℂ L).1 B _ hB 0 (fun b' => if b' = b then 1 else 0)
    exact ⟨δ, fun c => by simpa using h1 c, h2⟩
  choose δ h_delta_nonneg hδ1 using hδ
  choose diophantine_approx_class h_diff_det hDL using fun b => existence_bounded_section hD hb (δ b)
  have diophantine_approx_zero : ∀ b (c : ℂ), diophantine_approx_class b (algebraMap ℂ Ω c) = 0 := fun b c => by
    rw [IsScalarTower.algebraMap_apply ℂ L Ω, hDL, h_delta_nonneg, map_zero]
  have hmem : ∀ b, (fun y : Y => diophantine_approx_class b y) ∈ t_vanishing_derivations_image_set L t Y :=
    fun b => ⟨diophantine_approx_class b, diophantine_approx_zero b, h_diff_det b, fun c => ⟨δ b c, hDL b c⟩, rfl⟩
  have h_d0_algebra_map : ∀ c : ℂ, d₀ (algebraMap ℂ Ω c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ L Ω, h0]
  rw [← (Pi.basisFun Ω Y).span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨residual_vector, rfl⟩
  obtain ⟨E, ⟨h_e_eq_zero, fourier_parity⟩, -⟩ :=
    (hD ℂ Ω).1 U _ b_in_k0 0 (fun z => if (z : Ω) = residual_vector then 1 else 0)
  have hrep : E = E t • d₀ + ∑ b ∈ G, E (algebraMap L Ω b) • diophantine_approx_class b := by
    refine ((hD ℂ Ω).1 _ T hT 0 (fun i => E (T i))).unique ⟨h_e_eq_zero, fun _ => rfl⟩ ⟨fun c => ?_, ?_⟩
    · simp [h_d0_algebra_map, diophantine_approx_zero]
    · rintro (u | b')
      · simp [T, h1, h_diff_det]
      · simp only [T, Sum.elim_inr, Function.comp_apply, Derivation.add_apply,
          Derivation.smul_apply, derivation_sum_pointwise, h0, hDL, hδ1, smul_eq_mul, mul_zero, zero_add]
        simp only [apply_ite (algebraMap L Ω), map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, hG, Set.Finite.mem_toFinset]
        split_ifs with hb'
        · rfl
        · have h_t_upper : algebraMap L Ω b' ∈ Set.range T := ⟨Sum.inr b', rfl⟩
          have h_exists_5 : algebraMap L Ω b' ∈ U := by
            by_contra hn
            exact hb' (Or.inl ⟨h_t_upper, hn⟩)
          have h_abs_le : algebraMap L Ω b' ∉ Y := fun hn => hb' (Or.inr hn)
          have := fourier_parity ⟨_, h_exists_5⟩
          simp only at this
          rw [this]
          split_ifs with h
          · exact absurd (h ▸ residual_vector.2) h_abs_le
          · rfl
  have height_bound_bilinear : Pi.basisFun Ω Y residual_vector = E t • (fun y : Y => d₀ y) +
      ∑ b ∈ G, E (algebraMap L Ω b) • (fun y : Y => diophantine_approx_class b y) := by
    funext y
    have hy := congrArg (fun D : Derivation ℤ Ω Ω => D (y : Ω)) hrep
    simp only [Derivation.add_apply, Derivation.smul_apply, derivation_sum_pointwise] at hy
    rw [fourier_parity ⟨y, hermitian_diag_result y.2⟩] at hy
    simp only [Pi.basisFun_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul] at hy ⊢
    rw [← hy]
    simp only [Subtype.ext_iff]
  rw [height_bound_bilinear]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (hmem b))))

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_transcendence_basis

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open derivation_transcendence_basis

theorem derivation_extension_independence_implication : prop_implication_c_derivation_extension_lattice_reduction := by
  unfold prop_implication_c_derivation_extension_lattice_reduction derivation_independence_on_transcendental_extension
  rintro hD L Ω _ _ _ _ _ _ t hb K r hK ⟨x, hxK, h_prod_ne_zero⟩
  classical
  have := hb.char
  obtain ⟨d₀, ⟨h0, h1⟩, -⟩ := (hD L Ω).1 Unit _ (transcendence_basis_singleton_derivation_transcendence_basis hb) 0 (fun _ => 1)
  replace h0 : ∀ c, d₀ (algebraMap L Ω c) = 0 := fun c => by simpa using h0 c
  replace h1 : d₀ t = 1 := h1 ()
  let img_of_X : K := ⟨x, hxK⟩
  have h_transcendental_2 : Transcendental ℂ img_of_X := fun h =>
    h_prod_ne_zero ((h.algHom K.val).extendScalars (algebraMap ℂ L).injective)
  obtain ⟨u, hxu, hu⟩ := exists_isTranscendenceBasis_superset (R := ℂ) (A := K) (s := {img_of_X})
    (by rw [AlgebraicIndepOn, algebraicIndependent_unique_type_iff]; exact h_transcendental_2)
  have hcard : Cardinal.mk u = (r + 1 : ℕ) := hu.cardinalMk_eq_trdeg.trans hK
  have h_finite_range_2 : u.Finite := Cardinal.mk_lt_aleph0_iff.1 (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
  have : Fintype u := h_finite_range_2.fintype
  have hcu : Fintype.card u = r + 1 := by
    have := Cardinal.mk_fintype u
    exact_mod_cast this.symm.trans hcard
  set Y : Set Ω := (Subtype.val : K → Ω) '' u with h_y_def_4
  have hY : AlgebraicIndepOn ℂ id Y :=
    (hu.1.map' (f := K.val) Subtype.val_injective).image
  have finite_set_x : Y.Finite := h_finite_range_2.image _
  have : Fintype Y := finite_set_x.fintype
  have hV : Module.finrank Ω (Y → Ω) = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card,
      ← Fintype.card_congr (Equiv.Set.image _ u Subtype.val_injective), hcu]
  have h_eval_nonzero_2 : x ∈ Y := ⟨img_of_X, hxu rfl, rfl⟩
  have r_nonneg : (fun y : Y => d₀ y) ≠ 0 := fun h =>
    derivation_nonzero_on_transcendental_derivation_transcendence_basis hD hb h1 h0 h_prod_ne_zero (congrFun h ⟨x, h_eval_nonzero_2⟩)
  obtain ⟨e, he, hind⟩ := independent_extension_from_spanning_set hV _ r_nonneg (t_vanishing_derivations_image_set L t Y) (span_covers_top_with_derivations hD hb h1 h0 Y finite_set_x hY)
  simp only [t_vanishing_derivations_image_set, Set.mem_ofPred_eq] at he
  choose D h_d_prop_2 h_diff_det hDL h_sigma_eval_sub using he
  refine ⟨d₀, D, ⟨h1, h0⟩, fun i => ⟨h_d_prop_2 i, h_diff_det i, hDL i⟩, fun c₀ c hc => hind c₀ c ?_⟩
  funext y
  obtain ⟨w, -, hw⟩ := y.2
  have := hc y (hw ▸ w.2)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, h_sigma_eval_sub, smul_eq_mul, Pi.zero_apply]
  exact this

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
