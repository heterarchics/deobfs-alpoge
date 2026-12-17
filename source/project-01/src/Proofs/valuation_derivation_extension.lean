module
public import Proofs.derivation_valuation_tower_bound
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Henselian
public import Mathlib.GroupTheory.Sylow

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Polynomial KaehlerDifferential

private theorem valuation_subring_comap_exists_gaussian_theta_transformations {K N : Type} [Field K] [Field N] (f : K →+* N)
    (O : ValuationSubring K) : ∃ V : ValuationSubring N, V.comap f = O := by
  classical
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map f).exists_le_valuationSubring
  refine ⟨B, ?_⟩
  ext c
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hc => ?_, fun hc => hle ⟨c, hc, rfl⟩⟩
  by_contra ratio_le_sum_cross
  have hc0 : c ≠ 0 := by rintro rfl; exact ratio_le_sum_cross O.zero_mem
  have hinv : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left ratio_le_sum_cross
  have hmem : f c⁻¹ ∈ (O.toLocalSubring.map f).toSubring := ⟨c⁻¹, hinv, rfl⟩
  set x : (O.toLocalSubring.map f).toSubring := ⟨_, hmem⟩
  have hunit : IsUnit (Subring.inclusion hle x) :=
    IsUnit.of_mul_eq_one (b := (⟨f c, hc⟩ : B))
      (Subtype.ext (by
        change f c⁻¹ * f c = 1
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]))
  obtain ⟨y, hy⟩ := (hloc.map_nonunit x hunit).exists_right_inv
  obtain ⟨c', hc', h_smul_eq_2⟩ := y.2
  have complex_sign_to_zmod2 : f c⁻¹ * f c' = 1 := by
    rw [h_smul_eq_2]; exact congrArg Subtype.val hy
  have hcc : c' = c := by
    rw [← map_mul, ← map_one f] at complex_sign_to_zmod2
    have := f.injective complex_sign_to_zmod2
    field_simp at this
    exact this
  exact ratio_le_sum_cross (hcc ▸ hc')

private theorem extend_derivation_vanishing_on_independent (L' K N : Type) [Field L'] [Field K] [Field N]
    [Algebra L' K] [Algebra L' N] [Algebra K N] [IsScalarTower L' K N]
    [Algebra.FormallyEtale K N] (D : Derivation L' K K) :
    ∃ congruence_lift_existence : Derivation L' N N, ∀ z : K, congruence_lift_existence (algebraMap K N z) = algebraMap K N (D z) := by
  let f : Ω[K⁄L'] →ₗ[K] N := (Algebra.linearMap K N).comp D.liftKaehlerDifferential
  let g : Ω[N⁄L'] →ₗ[N] N :=
    (f.liftBaseChange N).comp (tensorKaehlerEquivOfFormallyEtale L' K N).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D L' N), fun x => ?_⟩
  change g (KaehlerDifferential.D L' N (algebraMap K N x)) = _
  simp only [g, f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Algebra.linearMap_apply, Derivation.liftKaehlerDifferential_comp_D]

private theorem poly_eval_in_intermediate_field {L' N : Type} [Field L'] [Field N] [Algebra L' N]
    (E : IntermediateField L' N) {y : N} (hy : y ∈ E) (r : N[X]) (hr : ∀ i, r.coeff i ∈ E) :
    r.eval y ∈ E := by
  rw [eval_eq_sum_range]
  exact E.sum_mem fun i _ => E.mul_mem (hr i) (pow_mem hy i)

private theorem derivation_poly_eval_identity {L' N : Type} [Field L'] [Field N] [Algebra L' N]
    (d : Derivation L' N N) (E : IntermediateField L' N) {y : N} (hy : y ∈ E) (r : N[X])
    (hr : ∀ i, r.coeff i ∈ E ∧ d (r.coeff i) ∈ E) :
    d (r.eval y) - (derivative r).eval y * d y ∈ E := by
  rw [r.as_sum_range' (r.natDegree + 1) (Nat.lt_succ_self _)]
  simp only [eval_finsetSum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine E.sum_mem fun i _ => ?_
  rw [eval_monomial, derivative_monomial, eval_monomial, Derivation.leibniz,
    Derivation.leibniz_pow]
  have h : r.coeff i • (i • y ^ (i - 1) • d y) + y ^ i • d (r.coeff i) -
      r.coeff i * (i : N) * y ^ (i - 1) * d y = y ^ i * d (r.coeff i) := by
    simp only [smul_eq_mul, nsmul_eq_mul]; ring
  rw [h]
  exact E.mul_mem (pow_mem hy i) (hr i).2

private theorem henselian_local_ring_isomorphism_invariant {R S : Type} [CommRing R] [CommRing S]
    [HenselianLocalRing R] (e : R ≃+* S) : HenselianLocalRing S := by
  have : IsLocalRing S := e.isLocalRing
  refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
  have aeval_homogeneous_scaling_independence_valuation : ∀ (g : S[X]) (a : S), (g.map e.symm.toRingHom).eval (e.symm a) = e.symm (g.eval a) :=
    fun g a => by rw [eval_map]; exact eval₂_at_apply _ _
  have hmax : ∀ a : S, e.symm a ∈ IsLocalRing.maximalIdeal R ↔ a ∈ IsLocalRing.maximalIdeal S :=
    fun a => by
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        mem_nonunits_iff]
      exact not_congr (isUnit_map_iff e.symm a)
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian (f.map e.symm.toRingHom) (hf.map _)
    (e.symm a₀) (by rw [aeval_homogeneous_scaling_independence_valuation, hmax]; exact h₁)
    (by rw [derivative_map, aeval_homogeneous_scaling_independence_valuation]; exact (isUnit_map_iff e.symm _).2 h₂)
  refine ⟨e a, ?_, ?_⟩
  · have h := aeval_homogeneous_scaling_independence_valuation f (e a)
    rw [RingEquiv.symm_apply_apply] at h
    rw [IsRoot, ← (e.symm).injective.eq_iff, ← h, map_zero]
    exact ha
  · rw [← hmax, map_sub, RingEquiv.symm_apply_apply]
    exact ha'

private theorem p_group_subgroup_chain {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Subgroup G) {k : ℕ} (hP : Nat.card P = p ^ k) :
    ∃ c : ℕ → Subgroup G, (∀ i ≤ k, Nat.card (c i) = p ^ i) ∧ (∀ i < k, c i ≤ c (i + 1)) ∧
      c k = P := by
  have step : ∀ j ≤ k, ∃ c : ℕ → Subgroup G, (∀ i ≤ j, Nat.card (c i) = p ^ i) ∧
      (∀ i < j, c i ≤ c (i + 1)) ∧ ∀ i ≤ j, c i ≤ P := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun _ => ⊥, fun i hi => by simp [Nat.le_zero.1 hi], fun i hi => by omega,
        fun _ _ => bot_le⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc, hcc, next_witness⟩ := ih (by omega)
      obtain ⟨K, hK, h_alg_map_in_e, hKP⟩ := Sylow.exists_subgroup_card_pow_prime_le_le (n := j + 1) hp
        (H := c j) (L := P) (by rw [hc j le_rfl]; exact pow_dvd_pow p (by omega))
        (by rw [hP]; exact pow_dvd_pow p hj) (next_witness j le_rfl)
      refine ⟨fun i => if i ≤ j then c i else K, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases h : i ≤ j
        · simp only [h, ↓reduceIte]; exact hc i h
        · simp only [h, ↓reduceIte]; rw [hK]; congr 1; omega
      · by_cases h : i + 1 ≤ j
        · simp only [h, (by omega : i ≤ j), ↓reduceIte]; exact hcc i (by omega)
        · have hij : i = j := by omega
          subst hij
          simp only [le_refl i, h, ↓reduceIte]; exact h_alg_map_in_e
      · by_cases h : i ≤ j
        · simp only [h, ↓reduceIte]; exact next_witness i h
        · simp only [h, ↓reduceIte]; exact hKP
  obtain ⟨c, hc, hcc, next_witness⟩ := step k le_rfl
  exact ⟨c, hc, hcc, Subgroup.eq_of_le_of_card_ge (next_witness k le_rfl) (by rw [hc k le_rfl, hP])⟩

private theorem existence_of_galois_extension_with_degree_dividing_factorial (ackermann_13 K0 : Type) [Field ackermann_13] [Field K0] [Algebra ackermann_13 K0]
    [CharZero ackermann_13] [FiniteDimensional ackermann_13 K0] :
    ∃ (N : Type) (_ : Field N) (_ : Algebra K0 N), ∀ (_ : Algebra ackermann_13 N),
      (∀ c : ackermann_13, algebraMap ackermann_13 N c = algebraMap K0 N (algebraMap ackermann_13 K0 c)) →
      IsGalois ackermann_13 N ∧ FiniteDimensional ackermann_13 N ∧
        Nat.card (N ≃ₐ[ackermann_13] N) ∣ (Module.finrank ackermann_13 K0).factorial := by
  classical
  have : Algebra.IsSeparable ackermann_13 K0 := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let pb := Field.powerBasisOfFiniteOfSeparable ackermann_13 K0
  let p := minpoly ackermann_13 pb.gen
  have h_separable_3 : p.Separable := Algebra.IsSeparable.isSeparable ackermann_13 pb.gen
  have h_extra_63 : IsGalois ackermann_13 p.SplittingField := IsGalois.of_separable_splitting_field h_separable_3
  have hfin : FiniteDimensional ackermann_13 p.SplittingField := inferInstance
  have hsplit : (p.map (algebraMap ackermann_13 p.SplittingField)).Splits := SplittingField.splits p
  have : Fact (p.map (algebraMap ackermann_13 p.SplittingField)).Splits := ⟨hsplit⟩
  have hcard : Nat.card (p.SplittingField ≃ₐ[ackermann_13] p.SplittingField) ∣
      (Module.finrank ackermann_13 K0).factorial := by
    have h1 : Nat.card (p.SplittingField ≃ₐ[ackermann_13] p.SplittingField) ∣
        (Nat.card (p.rootSet p.SplittingField)).factorial := by
      rw [← Nat.card_perm]
      exact Subgroup.card_dvd_of_injective (Polynomial.Gal.galActionHom p p.SplittingField)
        (Polynomial.Gal.galActionHom_injective p p.SplittingField)
    refine h1.trans (Nat.factorial_dvd_factorial ?_)
    rw [Nat.card_coe_set_eq]
    refine (ncard_rootSet_le p _).trans ?_
    rw [pb.natDegree_minpoly, ← pb.finrank]
  have total_coeff_degree : (p.map (algebraMap ackermann_13 p.SplittingField)).degree ≠ 0 := by
    rw [degree_map]; exact (minpoly.degree_pos (Algebra.IsIntegral.isIntegral pb.gen)).ne'
  have hy : aeval (rootOfSplits hsplit total_coeff_degree) p = 0 := by
    rw [aeval_def, ← eval_map]; exact eval_rootOfSplits hsplit total_coeff_degree
  let φ : K0 →ₐ[ackermann_13] p.SplittingField := pb.lift _ hy
  let _ : Algebra K0 p.SplittingField := φ.toRingHom.toAlgebra
  have hφc : ∀ c, φ (algebraMap ackermann_13 K0 c) = algebraMap ackermann_13 p.SplittingField c := φ.commutes
  refine ⟨p.SplittingField, inferInstance, inferInstance, fun i hi => ?_⟩
  have hij : SplittingField.instAlgebra_1 p = i :=
    @Algebra.algebra_ext ackermann_13 _ p.SplittingField _ (SplittingField.instAlgebra_1 p) i
      fun c => (hφc c).symm.trans (hi c).symm
  subst hij
  exact ⟨h_extra_63, hfin, hcard⟩

theorem tower_from_dvr_propagation_result : tower_from_dvr_propagation := by
  intro h_intro_11 L' K' _ _ _ _ δ l hl F O h_discrete_val_ring henselian_ring hfin hδ D hDF
  classical
  have : Fact l.Prime := ⟨hl⟩
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L' F).injective
  obtain ⟨N, _, _, hN⟩ := existence_of_galois_extension_with_degree_dividing_factorial F K'
  obtain ⟨h_extra_63, h_division_bound, log_height_division_bound⟩ := hN inferInstance fun c => IsScalarTower.algebraMap_apply F K' N c
  let _ : Algebra L' N := ((algebraMap K' N).comp (algebraMap L' K')).toAlgebra
  have : IsScalarTower L' K' N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L' F N := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F K' N (algebraMap L' F c)]
    rfl
  have : Algebra.IsAlgebraic K' N := Algebra.IsAlgebraic.tower_top (K := F) K'
  have : Algebra.IsSeparable K' N := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale K' N := Algebra.FormallyEtale.of_isSeparable K' N
  obtain ⟨h_val_subring_4, h_witness_4⟩ := valuation_subring_comap_exists_gaussian_theta_transformations (algebraMap K' N) O
  obtain ⟨congruence_lift_existence, hDN⟩ := extend_derivation_vanishing_on_independent L' K' N D
  have alg_map_in_range : ∀ c : F, algebraMap F N c ∈ F.map (IsScalarTower.toAlgHom L' K' N) := fun c =>
    (IntermediateField.mem_map F).2 ⟨c, c.2, (IsScalarTower.algebraMap_apply F K' N c).symm⟩
  have map_alg_hom : F.map (IsScalarTower.toAlgHom L' K' N) =
      (⊥ : IntermediateField F N).restrictScalars L' := by
    ext x
    rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map F).1 hx
      exact ⟨⟨z, hz⟩, IsScalarTower.algebraMap_apply F K' N ⟨z, hz⟩⟩
    · rintro ⟨c, rfl⟩
      exact alg_map_in_range c
  have hrs : ∀ {X Y : IntermediateField F N}, X ≤ Y →
      X.restrictScalars L' ≤ Y.restrictScalars L' := fun h _ hx => h hx
  have hfr : ∀ X : IntermediateField F N,
      Module.finrank (X.restrictScalars L') N = Module.finrank X N := fun _ => rfl
  have hG : Nat.card (N ≃ₐ[F] N) = Module.finrank F N := IsGalois.card_aut_eq_finrank F N
  have h_min_spec : Nat.card (N ≃ₐ[F] N) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨P⟩ : Nonempty (Sylow l (N ≃ₐ[F] N)) := inferInstance
  obtain ⟨c, hc, hcc, h_pair_elim⟩ := p_group_subgroup_chain hl (P : Subgroup (N ≃ₐ[F] N))
    (Sylow.card_eq_multiplicity P)
  set k := (Nat.card (N ≃ₐ[F] N)).factorization l with hk
  have hfix : ∀ H : Subgroup (N ≃ₐ[F] N),
      Module.finrank ((IntermediateField.fixedField H).restrictScalars L') N = Nat.card H :=
    fun H => by rw [hfr]; exact IntermediateField.finrank_fixedField_eq_card H
  let M : ℕ → IntermediateField L' N :=
    fun i => (IntermediateField.fixedField (c (k - i))).restrictScalars L'
  have finrank_eq_card_2 : ∀ j, Module.finrank (M j) N = Nat.card (c (k - j)) := fun j => hfix _
  have hc0 : c 0 = ⊥ := Subgroup.eq_bot_of_card_eq _ (by rw [hc 0 (Nat.zero_le _), pow_zero])
  have h_card_dvd_factorial : Nat.card (N ≃ₐ[F] N) ∣ δ.factorial :=
    log_height_division_bound.trans (Nat.factorial_dvd_factorial hδ)
  have h_k_delta_bound : k ≤ padicValNat l δ.factorial := by
    rw [← Nat.factorization_def _ hl]
    exact (Nat.factorization_le_iff_dvd h_min_spec (Nat.factorial_ne_zero δ)).2 h_card_dvd_factorial l
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, h_val_subring_4, congruence_lift_existence, M 0, k, M, h_witness_4,
    hDN, ?_, ?_, rfl, ?_, ?_, h_k_delta_bound, ?_, ?_⟩
  · rw [map_alg_hom]; exact hrs bot_le
  · intro hdvd
    rw [map_alg_hom] at hdvd
    have hle : (⊥ : IntermediateField F N).restrictScalars L' ≤ M 0 := hrs bot_le
    have hmul := IntermediateField.relfinrank_mul_finrank_top hle
    have hbot : Module.finrank ((⊥ : IntermediateField F N).restrictScalars L') N =
        Nat.card (N ≃ₐ[F] N) := (hfr ⊥).trans (IntermediateField.finrank_bot'.trans hG.symm)
    rw [finrank_eq_card_2, Nat.sub_zero, hc k le_rfl, hbot] at hmul
    have add_order_eq_n_2 := Nat.ordProj_mul_ordCompl_eq_self (Nat.card (N ≃ₐ[F] N)) l
    rw [← hk] at add_order_eq_n_2
    have heq : IntermediateField.relfinrank ((⊥ : IntermediateField F N).restrictScalars L')
        (M 0) = Nat.card (N ≃ₐ[F] N) / l ^ k :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos k) (by rw [mul_comm, hmul]; exact add_order_eq_n_2.symm)
    rw [heq] at hdvd
    exact Nat.not_dvd_ordCompl hl h_min_spec hdvd
  · intro i hi
    have hsub : c (k - (i + 1)) ≤ c (k - i) := by
      have := hcc (k - (i + 1)) (by omega)
      rwa [show k - (i + 1) + 1 = k - i by omega] at this
    have hle : M i ≤ M (i + 1) := hrs (IntermediateField.fixedField_antitone hsub)
    refine ⟨hle, ?_⟩
    have hmul := IntermediateField.relfinrank_mul_finrank_top hle
    rw [finrank_eq_card_2, finrank_eq_card_2, show k - i = k - (i + 1) + 1 by omega, hc (k - (i + 1)) (by omega),
      hc (k - (i + 1) + 1) (by omega), pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos _) (hmul.trans (mul_comm _ _))
  · show (IntermediateField.fixedField (c (k - k))).restrictScalars L' = ⊤
    rw [Nat.sub_self, hc0, IntermediateField.fixedField_bot,
      IntermediateField.restrictScalars_top]
  · intro E hE y hy
    set q := minpoly F y with hq
    have h_deg : ∀ i, (q.map (algebraMap F N)).coeff i ∈ E ∧
        congruence_lift_existence ((q.map (algebraMap F N)).coeff i) ∈ E := by
      intro i
      rw [coeff_map]
      refine ⟨hE (alg_map_in_range _), hE ?_⟩
      have h : congruence_lift_existence (algebraMap F N (q.coeff i)) =
          algebraMap F N ⟨D (q.coeff i), hDF _ (q.coeff i).2⟩ := by
        rw [IsScalarTower.algebraMap_apply F K' N, IsScalarTower.algebraMap_apply F K' N, hDN]
        rfl
      rw [h]
      exact alg_map_in_range _
    have h1 := derivation_poly_eval_identity congruence_lift_existence E hy (q.map (algebraMap F N)) h_deg
    have h0 : (q.map (algebraMap F N)).eval y = 0 := by
      rw [eval_map, ← aeval_def, hq, minpoly.aeval]
    rw [h0, map_zero, zero_sub] at h1
    have ha : (derivative (q.map (algebraMap F N))).eval y ≠ 0 := by
      rw [derivative_map, eval_map, ← aeval_def]
      exact (Algebra.IsSeparable.isSeparable F y).aeval_derivative_ne_zero (minpoly.aeval F y)
    have h_adjoin_mem : (derivative (q.map (algebraMap F N))).eval y ∈ E := by
      refine poly_eval_in_intermediate_field E hy _ fun i => ?_
      rw [coeff_derivative]
      exact E.mul_mem (h_deg (i + 1)).1 (E.add_mem (E.natCast_mem i) E.one_mem)
    have hdy : congruence_lift_existence y = -(-((derivative (q.map (algebraMap F N))).eval y * congruence_lift_existence y)) /
        (derivative (q.map (algebraMap F N))).eval y := by
      field_simp
    rw [hdy]
    exact E.div_mem (E.neg_mem h1) h_adjoin_mem
  · intro E hE
    have finrank_eq_2 : Module.finrank (F.map (IsScalarTower.toAlgHom L' K' N)) N =
        Module.finrank F N := by
      rw [map_alg_hom]; exact (hfr ⊥).trans IntermediateField.finrank_bot'
    have : FiniteDimensional (F.map (IsScalarTower.toAlgHom L' K' N)) N :=
      Module.finite_of_finrank_pos (by rw [finrank_eq_2]; exact Module.finrank_pos)
    let ψ := IntermediateField.equivMap F (IsScalarTower.toAlgHom L' K' N)
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (O.comap (algebraMap F K')).toSubring.map ψ.toRingEquiv.toRingHom =
        (h_val_subring_4.comap (algebraMap (F.map (IsScalarTower.toAlgHom L' K' N)) N)).toSubring := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        change algebraMap K' N (a : K') ∈ h_val_subring_4
        rw [← ValuationSubring.mem_comap, h_witness_4]
        exact ha
      · intro hx
        refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
        change ((ψ.symm x : F) : K') ∈ O
        rw [← h_witness_4, ValuationSubring.mem_comap]
        change ((ψ (ψ.symm x) : _) : N) ∈ h_val_subring_4
        rw [ψ.apply_symm_apply]
        exact hx
    let e : (O.comap (algebraMap F K')).toSubring ≃+*
        (h_val_subring_4.comap (algebraMap (F.map (IsScalarTower.toAlgHom L' K' N)) N)).toSubring :=
      RingEquiv.trans (RingEquiv.subringMap (e := ψ.toRingEquiv)
        (s := (O.comap (algebraMap F K')).toSubring)) (RingEquiv.subringCongr map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)
    have h_dvr_instance : IsDiscreteValuationRing
        (h_val_subring_4.comap (algebraMap (F.map (IsScalarTower.toAlgHom L' K' N)) N)) :=
      haveI : IsDiscreteValuationRing (O.comap (algebraMap F K')).toSubring := h_discrete_val_ring
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
    have h_henselian_ring_2 : HenselianLocalRing
        (h_val_subring_4.comap (algebraMap (F.map (IsScalarTower.toAlgHom L' K' N)) N)) :=
      haveI : HenselianLocalRing (O.comap (algebraMap F K')).toSubring := henselian_ring
      henselian_local_ring_isomorphism_invariant e
    exact h_intro_11 L' N _ h_val_subring_4 inferInstance h_dvr_instance h_henselian_ring_2 E hE

end bounded_height_framework_2.gaussian_theta_transformations
