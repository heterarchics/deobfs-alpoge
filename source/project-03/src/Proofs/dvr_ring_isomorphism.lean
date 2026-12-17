module
public import Proofs.derivation_valuation_tower_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

private theorem dvr_ring_isomorphism_invariant {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (e : R ≃+* S) [IsDiscreteValuationRing R] :
    IsDiscreteValuationRing S := by
  have : IsPrincipalIdealRing S := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have kernel_nonzero : IsLocalRing.maximalIdeal S ≠ ⊥ := by
    intro h
    have hmem : e ϖ ∈ IsLocalRing.maximalIdeal S := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
      exact hϖ.not_isUnit
    rw [h, Ideal.mem_bot, EmbeddingLike.map_eq_zero_iff] at hmem
    exact hϖ.ne_zero hmem
  exact { not_a_field' := kernel_nonzero }

private theorem polynomial_eval_commutes_with_ring_equiv {R S : Type*} [CommRing R] [CommRing S] (g : S ≃+* R)
    (p : Polynomial S) (x : S) : (p.map g.toRingHom).eval (g x) = g (p.eval x) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (g : S →+* R) x

private theorem henselian_local_ring_isomorphism_invariant {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) [HenselianLocalRing R] : HenselianLocalRing S := by
  have : Nontrivial S := e.injective.nontrivial
  have : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hmem : ∀ x : S,
      e.symm x ∈ IsLocalRing.maximalIdeal R ↔ x ∈ IsLocalRing.maximalIdeal S := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_map_iff]
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  obtain ⟨b, hb, hb'⟩ := HenselianLocalRing.is_henselian (f.map e.symm.toRingHom)
    (hf.map _) (e.symm a₀) (by
      rw [polynomial_eval_commutes_with_ring_equiv]; exact (hmem _).2 h₁) (by
      rw [Polynomial.derivative_map, polynomial_eval_commutes_with_ring_equiv]
      exact (isUnit_map_iff e.symm _).2 h₂)
  have hf' : f = (f.map e.symm.toRingHom).map e.toRingHom := by
    rw [Polynomial.map_map]; ext n; simp
  refine ⟨e b, ?_, ?_⟩
  · rw [hf', Polynomial.IsRoot, polynomial_eval_commutes_with_ring_equiv, hb.eq_zero, map_zero]
  · rw [← hmem, map_sub, RingEquiv.symm_apply_apply]
    exact hb'

theorem strong_derivation_ext_implies_weak_gaussian_theta_transformations_3 : strong_derivation_ext_implies_weak_gaussian_theta_transformations_2 := by
  intro h L' K' _ _ _ _ F O h_discrete_val_ring hfin D hDF nonvanishing_log_representation
  obtain ⟨M, _, _, _, _, matrix_polynomial_growth_bounded_type_annihilators, E, h_triple_4, h_tail_span, hFE, hDE, h_annihilator_prop, h_annihilator, log_e_eq_bx⟩ :=
    h L' K' F O h_discrete_val_ring hfin D hDF nonvanishing_log_representation
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap L' M).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K'
  have h_finite_dim_3 : ∀ y : F, algebraMap K' M y ∈ E := fun y => hFE ⟨y, y.2, rfl⟩
  let φ : F →+* E := ((algebraMap K' M).comp (algebraMap F K')).codRestrict E h_finite_dim_3
  have hφ : (algebraMap E M).comp φ = (algebraMap K' M).comp (algebraMap F K') := rfl
  have alpha_eq_zero : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have h_root_set : Polynomial.aeval (algebraMap K' M α) ((minpoly F α).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hint : IsIntegral E (algebraMap K' M α) :=
    ⟨(minpoly F α).map φ, (minpoly.monic alpha_eq_zero).map φ, by simpa [Polynomial.aeval_def] using h_root_set⟩
  let S : IntermediateField E M := IntermediateField.adjoin E {algebraMap K' M α}
  have : FiniteDimensional E S := IntermediateField.adjoin.finiteDimensional hint
  have k_subset_s : ∀ x : K', algebraMap K' M x ∈ S := by
    let T : IntermediateField L' K' :=
      (S.restrictScalars L').comap (IsScalarTower.toAlgHom L' K' M)
    have h_obtain_6 : F ≤ T := fun y hy => S.algebraMap_mem ⟨_, h_finite_dim_3 ⟨y, hy⟩⟩
    have alpha_in_extend : α ∈ IntermediateField.extendScalars h_obtain_6 :=
      show algebraMap K' M α ∈ S from IntermediateField.mem_adjoin_simple_self E _
    intro x
    have hle : IntermediateField.adjoin F {α} ≤ IntermediateField.extendScalars h_obtain_6 :=
      IntermediateField.adjoin_simple_le_iff.2 alpha_in_extend
    exact hle (hα ▸ IntermediateField.mem_top : x ∈ IntermediateField.adjoin F {α})
  let ιS : K' →+* S := (algebraMap K' M).codRestrict S k_subset_s
  let _ : Algebra K' S := ιS.toAlgebra
  have : IsScalarTower L' K' S := IsScalarTower.of_algebraMap_eq fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply L' K' M c)
  let _ : Differential E := ⟨h_triple_4.restrictScalars ℤ⟩
  let _ : Differential S := Differential.differentialFiniteDimensional E S
  have : DifferentialAlgebra E S := Differential.differentialAlgebraFiniteDimensional
  have homogeneous_poly_deriv_at_zero : ∀ e : E, Differential.deriv (algebraMap E S e) = algebraMap E S (h_triple_4 e) :=
    fun e => DifferentialAlgebra.deriv_algebraMap e
  have hL : ∀ c : L', Differential.deriv (algebraMap L' S c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply L' E S, homogeneous_poly_deriv_at_zero, Derivation.map_algebraMap, map_zero]
  let D₁ : Derivation L' S S := Derivation.mk'
    { toFun := fun x => Differential.deriv x
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c x => by
        simp [Algebra.smul_def, Derivation.leibniz, hL] }
    (fun a b => Derivation.leibniz _ a b)
  have h_deriv_eq_2 : ∀ e : E, D₁ (algebraMap E S e) = algebraMap E S (h_triple_4 e) := homogeneous_poly_deriv_at_zero
  have h_deriv_commutes : ∀ y : F, D₁ (algebraMap K' S y) = algebraMap K' S (D y) := by
    intro y
    have hy : algebraMap K' S (y : K') = algebraMap E S (φ y) := rfl
    rw [hy, h_deriv_eq_2]
    exact Subtype.ext (hDE y (h_finite_dim_3 y))
  let _ : Algebra F S := ((algebraMap K' S).comp (algebraMap F K')).toAlgebra
  have : IsScalarTower F K' S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_deriv_map : ∀ c : F, D₁ (algebraMap K' S (algebraMap F K' c)) =
      algebraMap K' S (D (algebraMap F K' c)) := h_deriv_commutes
  let d : Derivation F K' S := Derivation.mk'
    { toFun := fun z => D₁ (algebraMap K' S z) - algebraMap K' S (D z)
      map_add' := fun a b => by simp only [map_add]; abel
      map_smul' := fun c z => by
        show D₁ (algebraMap K' S (c • z)) - algebraMap K' S (D (c • z)) =
          c • (D₁ (algebraMap K' S z) - algebraMap K' S (D z))
        have e2 : ∀ s : S, c • s = algebraMap K' S (algebraMap F K' c) * s := fun s => rfl
        rw [Algebra.smul_def c z, e2]
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, h_deriv_map, map_add]
        ring }
    (fun a b => by
      show D₁ (algebraMap K' S (a * b)) - algebraMap K' S (D (a * b)) =
        a • (D₁ (algebraMap K' S b) - algebraMap K' S (D b)) +
          b • (D₁ (algebraMap K' S a) - algebraMap K' S (D a))
      simp only [smul_eq_mul, Algebra.smul_def, map_mul, Derivation.leibniz, map_add]
      ring)
  have moller_character_formula : ∀ x : K', d x = 0 := by
    intro x
    have hsep : (minpoly F x).Separable := Algebra.IsSeparable.isSeparable F x
    have h0 := d.map_aeval (minpoly F x) x
    rw [minpoly.aeval, map_zero, Algebra.smul_def] at h0
    have kernel_nonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval F x)
    exact (mul_eq_zero.1 h0.symm).resolve_left ((map_ne_zero _).2 kernel_nonzero)
  have obtain_extra : ∀ z : K', D₁ (algebraMap K' S z) = algebraMap K' S (D z) :=
    fun z => sub_eq_zero.1 (moller_character_formula z : D₁ (algebraMap K' S z) - algebraMap K' S (D z) = 0)
  let F₁ : IntermediateField L' S := (⊥ : IntermediateField E S).restrictScalars L'
  let O₁ : ValuationSubring S := matrix_polynomial_growth_bounded_type_annihilators.comap (algebraMap S M)
  have h_f1_mem_iff : ∀ y : S, y ∈ F₁ ↔ ∃ e : E, algebraMap E S e = y :=
    fun y => IntermediateField.mem_bot
  let ψ : E →+* F₁ := (algebraMap E S).codRestrict F₁ (fun e => (h_f1_mem_iff _).2 ⟨e, rfl⟩)
  have hψ : Function.Bijective ψ := ⟨ψ.injective, fun y => by
    obtain ⟨e, he⟩ := (h_f1_mem_iff y).1 y.2
    exact ⟨e, Subtype.ext he⟩⟩
  let g : matrix_polynomial_growth_bounded_type_annihilators.comap (algebraMap E M) →+* O₁.comap (algebraMap F₁ S) :=
    ψ.restrict _ _ (fun x hx => hx)
  have hg : Function.Bijective g := ⟨fun x y hxy => Subtype.ext (hψ.1 (congrArg Subtype.val hxy)),
    fun y => by
      obtain ⟨e, he⟩ := hψ.2 y.1
      have hy := y.2
      rw [← he] at hy
      exact ⟨⟨e, hy⟩, Subtype.ext he⟩⟩
  let eqv := RingEquiv.ofBijective g hg
  have hfr : Module.finrank F₁ S = Module.finrank E S := IntermediateField.finrank_bot'
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, O₁, D₁, F₁, ?_, obtain_extra,
    dvr_ring_isomorphism_invariant eqv, henselian_local_ring_isomorphism_invariant eqv, ?_, ?_, ?_, ?_⟩
  · ext x
    show algebraMap K' M x ∈ matrix_polynomial_growth_bounded_type_annihilators ↔ x ∈ O
    rw [← h_tail_span]
    rfl
  · exact Module.finite_of_finrank_pos (hfr ▸ Module.finrank_pos)
  · rw [hfr]
    calc Module.finrank E S = (minpoly E (algebraMap K' M α)).natDegree :=
          IntermediateField.adjoin.finrank hint
      _ ≤ ((minpoly F α).map φ).natDegree := Polynomial.natDegree_le_of_dvd
          (minpoly.dvd E _ h_root_set) ((Polynomial.map_ne_zero_iff φ.injective).2 (minpoly.ne_zero alpha_eq_zero))
      _ = (minpoly F α).natDegree := Polynomial.natDegree_map φ
      _ ≤ Module.finrank F K' := minpoly.natDegree_le α
  · intro y hy
    obtain ⟨e, rfl⟩ := (h_f1_mem_iff y).1 hy
    rw [h_deriv_eq_2]
    exact (h_f1_mem_iff _).2 ⟨_, rfl⟩
  · intro y hy hy0
    obtain ⟨e, rfl⟩ := (h_f1_mem_iff y).1 hy
    have he0 : e ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [h_deriv_eq_2, ← map_inv₀, ← map_mul]
    exact log_e_eq_bx e he0

end bounded_height_framework.gaussian_theta_transformations
