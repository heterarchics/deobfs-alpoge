import Proofs.valuation_subring_transcendence
import Proofs.relative_degree_sup
import Proofs.valuation_subring_hom_2
import Proofs.valuation_rank_bound
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.geometric_setup_reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : geometric_setup_reduction_valuation_roth k) {Ω : Type} [Field Ω] [Algebra k Ω]

theorem gen_from_step_converse : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (y : S.ι → Ω), S.field_data y ∧ S.subfield_gen y = ⊤ := by
  have := S.prime
  let A := S.R ⧸ S.I
  let Ω := FractionRing A
  let y : S.ι → Ω := fun i => algebraMap A Ω (Ideal.Quotient.mk S.I (X i))
  have hc : (aeval y : S.R →ₐ[k] Ω) =
      (IsScalarTower.toAlgHom k A Ω).comp (Ideal.Quotient.mkₐ k S.I) := by
    ext i; simp [y]; rfl
  refine ⟨Ω, inferInstance, inferInstance, y, ?_, ?_⟩
  · show RingHom.ker (aeval y : S.R →ₐ[k] Ω) = S.I
    rw [hc]
    ext p
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
      IsScalarTower.coe_toAlgHom']
    rw [← (algebraMap A Ω).map_zero, (IsFractionRing.injective A Ω).eq_iff,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  · have hA : ∀ a : A, algebraMap A Ω a ∈ S.subfield_gen y := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have : algebraMap A Ω (Ideal.Quotient.mk S.I p) = aeval y p := by
        rw [hc]; rfl
      rw [this]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    exact div_mem (hA a) (hA b)
theorem is_pull_family.primrec_fst_of_tuple {S : geometric_setup_reduction_valuation_roth k} {y : S.ι → Ω} (h : S.is_pull_family y) : S.is_pull_family (S.primrec_fst_of_tuple y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ witt_ideal k y := h (S.maps P hP)
  simp only [witt_ideal, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1
theorem commutation_of_transform_and_push (y : S.ι → Ω) : witt_ideal k (S.primrec_fst_of_tuple y) = S.push (witt_ideal k y) := by
  ext P
  show aeval (S.primrec_fst_of_tuple y) P = 0 ↔ aeval y (bind₁ S.F P) = 0
  rw [aeval_bind₁]
  rfl
theorem aeval_quotient_rename_inl (Q : Ideal S.R) (P : MvPolynomial (Fin S.n) k) :
    aeval (fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) P =
      Ideal.Quotient.mk Q (rename Sum.inl P) := by
  have e : (aeval fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) =
      (Ideal.Quotient.mkₐ k Q).comp (rename Sum.inl) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [e]
  simp

theorem integral_adjoin_quotient (Q : Ideal S.R) (hQ : S.I ≤ Q) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i : Fin S.n =>
      Ideal.Quotient.mk Q (X (Sum.inl i) : S.R))) (S.R ⧸ Q) := by
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  set B := Algebra.adjoin k (Set.range x) with hB
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] B := aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hφ : (algebraMap B (S.R ⧸ Q)).comp φ.toRingHom =
      (Ideal.Quotient.mk Q).comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ]
      rfl
    · intro i
      simp [φ, x]
  have hgen : ∀ j : S.ι, IsIntegral B (Ideal.Quotient.mk Q (X j : S.R)) := by
    rintro (i | j)
    · exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q)
        (x := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
      rw [Polynomial.eval₂_map, hφ]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hχ)
      rw [Polynomial.hom_eval₂] at h0
      exact h0
  refine ⟨fun a => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction r using MvPolynomial.induction_on with
  | C c =>
    exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q) (x := algebraMap k B c)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul (hgen j)

theorem prime_ideal_trdeg_characterization (Q : Ideal S.R) [Q.IsPrime] (hQ : S.I ≤ Q) :
    Q = S.I ↔ Algebra.trdeg k (S.R ⧸ Q) = S.n := by
  have := S.prime
  have hint := integral_adjoin_quotient S Q hQ
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (S.R ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul k (S.R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have hle : Algebra.trdeg k (S.R ⧸ Q) ≤ S.n :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans
      (Cardinal.mk_range_le.trans (by simp))
  constructor
  · intro weighted_sum_def
    have hind : AlgebraicIndependent k x := by
      refine algebraicIndependent_iff.mpr fun P hP => S.indep P ?_
      rw [← weighted_sum_def]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((aeval_quotient_rename_inl S Q P).symm.trans hP)
    exact le_antisymm hle (by simpa using hind.cardinalMk_le_trdeg)
  · intro pred_trace
    have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
      (by rw [pred_trace]; simp)
    have hind : AlgebraicIndependent k x := hbasis.1
    set x' : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i)) with hx'
    have hint' := integral_adjoin_quotient S S.I le_rfl
    let J : Ideal (S.R ⧸ S.I) := Q.map (Ideal.Quotient.mk S.I)
    have under_eq_p'' : J.under (Algebra.adjoin k (Set.range x')) = ⊥ := by
      refine eq_bot_iff.mpr fun b hb => ?_
      have hb2 : (b : S.R ⧸ S.I) ∈ (aeval (R := k) x').range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact b.2
      obtain ⟨P, hP⟩ := hb2
      have hPJ : Ideal.Quotient.mk S.I (rename Sum.inl P) ∈ J := by
        rw [← aeval_quotient_rename_inl S S.I P]
        exact hP ▸ hb
      have hPQ := (Ideal.mem_quotient_iff_mem hQ).mp hPJ
      have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P
        ((aeval_quotient_rename_inl S Q P).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hPQ))
      refine Ideal.mem_bot.mpr (Subtype.ext ?_)
      rw [← hP]
      simp [hP0]
    have left_kernel_of_one_minus_eps : J = ⊥ := Ideal.eq_bot_of_under_eq_bot under_eq_p''
    refine le_antisymm (fun r hr => ?_) hQ
    have hr' : Ideal.Quotient.mk S.I r ∈ J := Ideal.mem_map_of_mem _ hr
    rw [left_kernel_of_one_minus_eps, Ideal.mem_bot] at hr'
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr'

theorem spanning_set_iff_vanishing {y : S.ι → Ω} (h : S.is_pull_family y) : S.field_data y ↔ sqrt_eight_lambda_eta k (Set.range y) = S.n := by
  have : (witt_ideal k y).IsPrime := RingHom.ker_isPrime _
  rw [reduction_valuation_roth.D.eq_trdeg_quotient y]
  exact prime_ideal_trdeg_characterization S (witt_ideal k y) h
theorem aeval_in_valuation_subring_ideal_transform_2 {κ : Type} (O : ValuationSubring Ω) (hO : Over k O) (z : κ → Ω)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial κ k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

theorem root_of_monic_in_valuation_subring_ideal_transform (O : ValuationSubring Ω) (p : Polynomial Ω) (hp : p.Monic)
    (hc : ∀ n, p.coeff n ∈ O) (x : Ω) (hx : p.eval x = 0) : x ∈ O := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O Ω)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  have hint : IsIntegral O x := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hx]⟩
  have ratio_le_sum_cross : O.valuation.Integers O :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun a => O.valuation_le_one a
      exists_of_le_one := fun r h => ⟨⟨r, O.mem_of_valuation_le_one r h⟩, rfl⟩ }
  exact (O.valuation_le_one_iff x).1 ((Valuation.mem_integer_iff _ _).1 (ratio_le_sum_cross.mem_of_integral hint))

theorem integral_element_under_transform {y : S.ι → Ω} (h : S.is_pull_family y) (i) : IsIntegral (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y))) (y i) := by
  rw [D.integral_iff_valuation_subring]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hF : ∀ i, O.valuation (S.primrec_fst_of_tuple y i) ≤ 1 := fun i =>
    (O.valuation_le_one_iff _).2 (hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have degree_bound_eq_3 := S.pole Ω y O hO h
  have h1 : value_group_of_family O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => hF (.inl i)
  rw [max_eq_left h1] at degree_bound_eq_3
  have h2 : max 1 (value_group_of_family O fun i => y (.inl i)) ≤ 1 :=
    calc _ ≤ max 1 (value_group_of_family O fun i => y (.inl i)) ^ S.d :=
          le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
      _ = 1 := degree_bound_eq_3.symm
  have hinl : ∀ i, y (.inl i) ∈ O := fun i => (O.valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans h2))
  rcases i with i | j
  · exact hinl i
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h0 := RingHom.mem_ker.1 (h hI)
    refine root_of_monic_in_valuation_subring_ideal_transform O (χ.map (aeval fun i => y (.inl i)).toRingHom) (hχ.map _)
      (fun n => by rw [Polynomial.coeff_map]; exact aeval_in_valuation_subring_ideal_transform_2 O hO _ hinl _) _ ?_
    rw [Polynomial.eval_map, ← h0]
    have hc : (aeval y).toRingHom.comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom =
          (aeval fun i => y (.inl i)).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, Function.comp_def]
    have := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (aeval y).toRingHom (X (Sum.inr j))
    rw [hc] at this
    simpa using this.symm
theorem transform_decreases_ideal (y : S.ι → Ω) : S.subfield_gen (S.primrec_fst_of_tuple y) ≤ S.subfield_gen y := by
  rw [subfield_gen, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

theorem algebraic_element_of_independent_family {y : S.ι → Ω} (h : S.is_pull_family y) (i : S.ι) :
    IsAlgebraic (S.subfield_gen (S.primrec_fst_of_tuple y)) (y i) :=
  (S.integral_element_under_transform h i).isAlgebraic.tower_top_of_subalgebra_le
    (B := (S.subfield_gen (S.primrec_fst_of_tuple y)).toSubalgebra) (algebra_adjoin_le_adjoin k _)

theorem trdeg_eq_of_algebraic_extension_ideal_transform (K L : IntermediateField k Ω) (hKL : K ≤ L)
    (halg : ∀ x ∈ L, IsAlgebraic K x) : Algebra.trdeg k K = Algebra.trdeg k L := by
  have : Algebra.IsAlgebraic K (IntermediateField.extendScalars hKL) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.mpr (halg x.1 x.2)⟩
  have : FaithfulSMul k K :=
    (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  have : FaithfulSMul K (IntermediateField.extendScalars hKL) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K _).injective
  have e := trdeg_add_eq k K (A := IntermediateField.extendScalars hKL)
  rw [trdeg_eq_zero (R := K) (A := IntermediateField.extendScalars hKL), add_zero] at e
  exact e

theorem trans_degree_preserved_by {y : S.ι → Ω} (h : S.is_pull_family y) :
    sqrt_eight_lambda_eta k (Set.range (S.primrec_fst_of_tuple y)) = sqrt_eight_lambda_eta k (Set.range y) := by
  refine trdeg_eq_of_algebraic_extension_ideal_transform _ _ (transform_decreases_ideal S y) fun x hx => ?_
  have hc : S.subfield_gen y ≤ (algebraicClosure (S.subfield_gen (S.primrec_fst_of_tuple y)) Ω).restrictScalars k := by
    rw [subfield_gen, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (algebraic_element_of_independent_family S h i)
  exact mem_algebraicClosure_iff.mp (hc hx)

theorem algebraic_independence_iff_after {y : S.ι → Ω} (h : S.is_pull_family y) : S.field_data (S.primrec_fst_of_tuple y) ↔ S.field_data y := by
  rw [S.spanning_set_iff_vanishing h.primrec_fst_of_tuple, S.spanning_set_iff_vanishing h, trans_degree_preserved_by S h]
theorem ring_hom_lift_to_alg_closed {T A K : Type} [CommRing T] [CommRing A] [IsDomain A] [Algebra T A]
    [Algebra.IsIntegral T A] [Field K] [IsAlgClosed K] (ζ : T →+* K)
    (existence_of_differentiable_determinant_function : RingHom.ker (algebraMap T A) ≤ RingHom.ker ζ) :
    ∃ h : A →+* K, h.comp (algebraMap T A) = ζ := by
  classical
  set P := RingHom.ker ζ with h_p_def_4
  have : P.IsPrime := RingHom.ker_isPrime ζ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A)
    (by
      intro t ht
      apply existence_of_differentiable_determinant_function
      simpa [Ideal.mem_comap, RingHom.mem_ker] using ht)
  have := hQ
  have : Q.LiesOver P := ⟨hQP.symm⟩
  letI : Algebra (T ⧸ P) K := (RingHom.kerLift ζ).toAlgebra
  have : Module.IsTorsionFree (T ⧸ P) K :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.kerLift_injective ζ)
  have : Module.IsTorsionFree (T ⧸ P) (A ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2
      ((faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance)
  have : Algebra.IsAlgebraic (T ⧸ P) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : (A ⧸ Q) →ₐ[T ⧸ P] K := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext t
  have h1 : Ideal.Quotient.mk Q (algebraMap T A t) =
      algebraMap (T ⧸ P) (A ⧸ Q) (Ideal.Quotient.mk P t) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

theorem mvpoly_eq_sum_monomials_from_support [IsAlgClosed Ω] {z : S.ι → Ω} (h : S.is_pull_family z) : ∃ y, S.is_pull_family y ∧ S.primrec_fst_of_tuple y = z := by
  classical
  obtain ⟨h_omega_nonneg, _, _, residual_vector, hy0, -⟩ := S.gen_from_step_converse
  have h_is_pull_family_8 : S.is_pull_family residual_vector := hy0.ge
  have h_span_relation_cone : S.field_data (S.primrec_fst_of_tuple residual_vector) := (S.algebraic_independence_iff_after h_is_pull_family_8).2 hy0
  set B := Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple residual_vector)) with hB
  let w : S.ι → B := fun i => ⟨S.primrec_fst_of_tuple residual_vector i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : S.R →ₐ[k] B := aeval w
  have hφ : ∀ t, ((φ t : B) : h_omega_nonneg) = aeval (S.primrec_fst_of_tuple residual_vector) t := by
    intro t
    have := congrArg (fun f : S.R →ₐ[k] h_omega_nonneg => f t) (MvPolynomial.comp_aeval (R := k) w B.val)
    simpa [φ, w, Function.comp_def] using this
  have hsurj : Function.Surjective φ := by
    intro b
    have hb : (b : h_omega_nonneg) ∈ (aeval (S.primrec_fst_of_tuple residual_vector) : S.R →ₐ[k] h_omega_nonneg).range := by
      rw [MvPolynomial.aeval_range]; exact b.2
    obtain ⟨t, ht⟩ := hb
    exact ⟨t, Subtype.ext ((hφ t).trans ht)⟩
  letI : Algebra S.R B := φ.toRingHom.toAlgebra
  letI : Algebra S.R h_omega_nonneg := (B.val.comp φ).toRingHom.toAlgebra
  have : IsScalarTower S.R B h_omega_nonneg := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral S.R B := Algebra.isIntegral_of_surjective hsurj
  have hcoe : ∀ t, algebraMap S.R h_omega_nonneg t = aeval (S.primrec_fst_of_tuple residual_vector) t := hφ
  have hint : ∀ i, residual_vector i ∈ integralClosure S.R h_omega_nonneg := fun i =>
    isIntegral_trans (R := S.R) (A := B) (residual_vector i) (S.integral_element_under_transform h_is_pull_family_8 i)
  set A' := integralClosure S.R h_omega_nonneg
  obtain ⟨hh, term_ckstkk⟩ := ring_hom_lift_to_alg_closed (T := S.R) (A := A') (K := Ω) (aeval z).toRingHom (by
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    have h0 : algebraMap S.R h_omega_nonneg t = 0 := by
      rw [IsScalarTower.algebraMap_apply S.R A' h_omega_nonneg, ht, map_zero]
    rw [hcoe] at h0
    have : t ∈ witt_ideal k (S.primrec_fst_of_tuple residual_vector) := RingHom.mem_ker.2 h0
    rw [h_span_relation_cone] at this
    exact RingHom.mem_ker.1 (h this))
  have hζ : ∀ t, hh (algebraMap S.R A' t) = aeval z t := fun t => RingHom.congr_fun term_ckstkk t
  let ψ : S.R →+* A' := eval₂Hom ((algebraMap S.R A').comp C) (fun i => ⟨residual_vector i, hint i⟩)
  have hψ : ∀ p, ((ψ p : A') : h_omega_nonneg) = aeval residual_vector p := by
    intro p
    have : (A'.val.toRingHom.comp ψ) = (aeval residual_vector : S.R →ₐ[k] h_omega_nonneg).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hcoe]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  have hy : ∀ p, aeval (fun i => hh ⟨residual_vector i, hint i⟩) p = hh (ψ p) := by
    intro p
    have : (aeval (fun i => hh ⟨residual_vector i, hint i⟩) : S.R →ₐ[k] Ω).toRingHom = hh.comp ψ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hζ]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  refine ⟨fun i => hh ⟨residual_vector i, hint i⟩, ?_, ?_⟩
  · intro p hp
    rw [witt_ideal, RingHom.mem_ker, hy]
    have : ψ p = 0 := Subtype.ext (by rw [hψ]; exact RingHom.mem_ker.1 (h_is_pull_family_8 hp))
    rw [this, map_zero]
  · funext i
    change aeval _ (S.F i) = z i
    rw [hy]
    have : ψ (S.F i) = algebraMap S.R A' (X i) := Subtype.ext (by
      rw [hψ]
      change _ = algebraMap S.R h_omega_nonneg (X i)
      rw [hcoe, aeval_X]
      rfl)
    rw [this, hζ, aeval_X]
theorem polynomial_relation_for_independent_family (i : S.ι) :
    ∃ (N : ℕ) (q : Fin N → S.R), ∀ (y : S.ι → Ω), S.is_pull_family y → y i ^ N + ∑ m : Fin N, aeval (S.primrec_fst_of_tuple y) (q m) * y i ^ (m : ℕ) = 0 := by
  obtain ⟨Ω₀, _, _, y₀, hg, -⟩ := S.gen_from_step_converse
  have hon : S.is_pull_family y₀ := hg.ge
  obtain ⟨p, pm_intertwining_2, hp⟩ := S.integral_element_under_transform hon i
  have hc : ∀ m, ∃ q : S.R, aeval (S.primrec_fst_of_tuple y₀) q = (p.coeff m : Ω₀) := by
    intro m
    have h : (p.coeff m : Ω₀) ∈ (aeval (R := k) (S.primrec_fst_of_tuple y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff m).2
    exact h
  choose q hq using hc
  refine ⟨p.natDegree, fun m => q m, fun y hy => ?_⟩
  set Q : S.R := X i ^ p.natDegree + ∑ m : Fin p.natDegree, bind₁ S.F (q m) * X i ^ (m : ℕ)
    with hQ
  have f_eval_zero : aeval y₀ Q =
      y₀ i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.primrec_fst_of_tuple y₀) (q m) * y₀ i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have aeval_homogeneous_scaling_independence_valuation : aeval y Q =
      y i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.primrec_fst_of_tuple y) (q m) * y i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have h0 : aeval y₀ Q = 0 := by
    rw [f_eval_zero]
    have h1 := hp
    rw [pm_intertwining_2.as_sum] at h1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Finset.sum_range] at h1
    simpa [hq] using h1
  have hI : Q ∈ S.I := hg ▸ (RingHom.mem_ker.2 h0)
  rw [← aeval_homogeneous_scaling_independence_valuation]
  exact RingHom.mem_ker.1 (hy hI)

theorem fiber_of_is_finite (z : S.ι → Ω) : {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple y = z}.Finite := by
  have h : ∀ i, ∃ s : Set Ω, s.Finite ∧ ∀ y, S.is_pull_family y → S.primrec_fst_of_tuple y = z → y i ∈ s := by
    intro i
    obtain ⟨N, q, hq⟩ := S.polynomial_relation_for_independent_family (Ω := Ω) i
    let P : Polynomial Ω := Polynomial.X ^ N +
      ∑ m : Fin N, Polynomial.C (aeval z (q m)) * Polynomial.X ^ (m : ℕ)
    have hP : P.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
    refine ⟨{x | P.IsRoot x}, Polynomial.finite_setOfPred_isRoot hP.ne_zero,
      fun y hy hz => ?_⟩
    have h2 := hq y hy
    subst hz
    show P.IsRoot (y i)
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact h2
  choose s hs hmem using h
  refine (Set.Finite.pi (t := s) (fun i => hs i)).subset ?_
  rintro y ⟨hy, hz⟩
  exact Set.mem_univ_pi.2 fun i => hmem i y hy hz

theorem fiber_of_relation_finite (l : ℕ) (z : S.ι → Ω) : {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z}.Finite := by
  induction l with
  | zero => exact (Set.finite_singleton z).subset fun y hy => hy.2
  | succ l ih =>
    refine (ih.biUnion fun w _ => S.fiber_of_is_finite w).subset ?_
    rintro y ⟨hy, hz⟩
    rw [Function.iterate_succ_apply] at hz
    exact Set.mem_biUnion (x := S.primrec_fst_of_tuple y) ⟨hy.primrec_fst_of_tuple, hz⟩ ⟨hy, rfl⟩
theorem trdeg_eq_of_algebraic_subfield {K : Type} [Field K] [Algebra k K] {E' E : IntermediateField k K}
    (hle : E' ≤ E) (halg : ∀ x ∈ E, IsAlgebraic E' x) :
    Algebra.trdeg k E' = Algebra.trdeg k E := by
  letI : Algebra E' E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E' E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E' E := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E' E K) (algebraMap E K).injective).mp
      (halg x x.2)⟩
  have key := _root_.trdeg_add_eq k E' (A := E)
  rw [_root_.trdeg_eq_zero (R := E') (A := E), add_zero] at key
  exact key

theorem integral_over_subalgebra_implies_integral_over_field {K : Type} [Field K] [Algebra k K] {A : Subalgebra k K}
    {E : IntermediateField k K} (hle : A ≤ E.toSubalgebra) {x : K} (hx : IsIntegral A x) :
    IsIntegral E x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem push_preserves_for_prime_containing_I {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) : S.is_good_prime (S.push D) ↔ S.is_good_prime D := by
  have hI : S.I ≤ S.push D := fun P hP => h' (S.maps P hP)
  have hp : (S.push D).IsPrime := by
    have := h
    exact Ideal.comap_isPrime _ _
  suffices e : Algebra.trdeg k (S.R ⧸ S.push D) = Algebra.trdeg k (S.R ⧸ D) by
    unfold is_good_prime
    rw [e]
    exact ⟨fun H => ⟨h, h', H.2.2⟩, fun H => ⟨hp, hI, H.2.2⟩⟩
  haveI := h
  let K := FractionRing (S.R ⧸ D)
  let y : S.ι → K := fun i => algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D (X i))
  have hay : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D P) := by
    intro P
    have hh : (aeval y : S.R →ₐ[k] K) =
        (IsScalarTower.toAlgHom k (S.R ⧸ D) K).comp (Ideal.Quotient.mkₐ k D) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [y]
    rw [hh]
    rfl
  have hy : witt_ideal k y = D := by
    ext P
    simp only [witt_ideal, RingHom.mem_ker, hay]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hy' : witt_ideal k (S.primrec_fst_of_tuple y) = S.push D := by
    ext P
    simp only [witt_ideal, RingHom.mem_ker]
    show aeval (fun i => aeval y (S.F i)) P = 0 ↔ bind₁ S.F P ∈ D
    rw [← MvPolynomial.aeval_bind₁, hay, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.is_pull_family y := by
    unfold is_pull_family
    rw [hy]
    exact h'
  have t1 := reduction_valuation_roth.D.eq_trdeg_quotient (k := k) y
  have t2 := reduction_valuation_roth.D.eq_trdeg_quotient (k := k) (S.primrec_fst_of_tuple y)
  rw [hy] at t1
  rw [hy'] at t2
  rw [← t1, ← t2]
  have hsub : Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y)) ≤ (adjoin k (Set.range y)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm : S.primrec_fst_of_tuple y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [← MvPolynomial.aeval_range]
      exact ⟨S.F i, rfl⟩
    exact algebra_adjoin_le_adjoin k _ hm
  have h_support_subset_2 : Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y)) ≤
      (adjoin k (Set.range (S.primrec_fst_of_tuple y))).toSubalgebra := algebra_adjoin_le_adjoin k _
  apply trdeg_eq_of_algebraic_subfield (adjoin_le_iff.mpr fun _ hx => hsub (Algebra.subset_adjoin hx))
  intro x hx
  have hle : adjoin k (Set.range y) ≤
      (algebraicClosure (adjoin k (Set.range (S.primrec_fst_of_tuple y))) K).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (integral_over_subalgebra_implies_integral_over_field h_support_subset_2 (S.integral_element_under_transform hon i)).isAlgebraic
  exact mem_algebraicClosure_iff.mp (hle hx)
theorem finite_primes_with_containing_element {g : S.R} (hg : g ∉ S.I) : {D | S.is_good_prime D ∧ g ∈ D}.Finite := by
  obtain ⟨Ω, _, _, y, hy, htop⟩ := S.gen_from_step_converse
  have hfd : ∀ E : IntermediateField k Ω, E = ⊤ → FiniteDimensional E Ω := by
    rintro E rfl
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  have htd : ∀ E : IntermediateField k Ω, E = ⊤ →
      Algebra.trdeg k E = Algebra.trdeg k Ω := by
    rintro E rfl
    exact IntermediateField.topEquiv.trdeg_eq
  have _ : FiniteDimensional (adjoin k (Set.range y)) Ω := hfd _ htop
  have pred_trace : Algebra.trdeg k Ω = S.n := by
    rw [← htd _ htop]
    exact (S.spanning_set_iff_vanishing hy.ge).1 hy
  have hg' : aeval y g ≠ 0 := fun h0 => hg (hy ▸ (RingHom.mem_ker).2 h0)
  have hfin := (nonzero_valuation_finite_reduction_valuation_roth y hg').image
    (fun v : surjective_valuation_structure k Ω => {P : S.R | (valuation_subring_of_valuation_reduction_valuation_roth v).valuation (aeval y P) < 1})
  refine Set.Finite.of_finite_image (f := fun D : Ideal S.R => (D : Set S.R)) (hfin.subset ?_)
    SetLike.coe_injective.injOn
  rintro _ ⟨D, ⟨hD, h_g_d_bound⟩, rfl⟩
  obtain ⟨O, hO⟩ := reduction_valuation_roth.D.shift_by_neg_mean y hD.1 (hy.le.trans hD.2.1)
  obtain ⟨v, h_val_psi_iff, ratio_le_sum_cross⟩ := valuation_ring_extension_exists_reduction_valuation_roth y O D hO (hD.2.2.trans pred_trace.symm)
  refine ⟨v, ⟨ratio_le_sum_cross, ?_⟩, ?_⟩
  · have h1 : (valuation_subring_of_valuation_reduction_valuation_roth v).valuation (aeval y g) < 1 := h_val_psi_iff ▸ (hO.2.2 g).1 h_g_d_bound
    have h2 : v.val (aeval y g) < 1 :=
      (Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one.2 h1
    intro h0
    have h3 := v.maps_to_val_eq hg'
    rw [h0] at h3
    rw [h3] at h2
    simp at h2
  · ext P
    show (valuation_subring_of_valuation_reduction_valuation_roth v).valuation (aeval y P) < 1 ↔ P ∈ D
    rw [h_val_psi_iff]
    exact (hO.2.2 P).symm
theorem trdeg_eq_under_integral_extension {K A B : Type} [Field K] [CommRing A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] : Algebra.trdeg K B = Algebra.trdeg K A := by
  have : Nontrivial A := nontrivial_of_ne (0 : A) 1 (fun h => by
    have := congrArg (algebraMap A B) h
    simp at this)
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  rw [← trdeg_add_eq K A (A := B), trdeg_eq_zero (R := A) (A := B), add_zero]

theorem quotient_mk_eq_aeval {K σ : Type} [Field K] (I : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    Ideal.Quotient.mk I p = aeval (fun i => Ideal.Quotient.mk I (X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem eval2_optionEquiv_aeval {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]
    {n : ℕ} (j : Fin n) (v : Fin n → Q) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval₂ (aeval fun i : {b // b ≠ j} => v i).toRingHom (v j)
      (optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm p)) = aeval v p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp, rename_X]
    by_cases h : i = j
    · subst h; simp [optionEquivLeft_X_none]
    · simp [Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

theorem no_nonzero_poly_avoids_var_under_divisibility {K : Type} [Field K] {n : ℕ} {j : Fin n}
    {f : MvPolynomial (Fin n) K} (hj : f.degreeOf j ≠ 0) (p : MvPolynomial {b // b ≠ j} K)
    (h : f ∣ rename Subtype.val p) : p = 0 := by
  classical
  obtain ⟨c, hc⟩ := h
  by_contra hp
  have h0 : rename Subtype.val p ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)]
  have hf : f ≠ 0 := by rintro rfl; rw [zero_mul] at hc; exact h0 hc
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact h0 hc
  have h1 : (rename Subtype.val p).degreeOf j = 0 := by
    by_contra kernel_nonzero
    obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr kernel_nonzero)
    exact i.2 hi
  rw [hc, degreeOf_mul_eq hf hc0] at h1
  omega

theorem alg_indep_vars_mod_principal_ideal {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) : AlgebraicIndependent K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  apply no_nonzero_poly_avoids_var_under_divisibility hj p
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, quotient_mk_eq_aeval,
    aeval_rename]
  exact hp

theorem X_j_algebraic_over_other_vars_mod_f {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) :
    IsAlgebraic (Algebra.adjoin K (Set.range
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1))))
      (Ideal.Quotient.mk (Ideal.span {f}) (X j)) := by
  classical
  let x : {b // b ≠ j} → MvPolynomial (Fin n) K ⧸ Ideal.span {f} :=
    fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)
  have hind : AlgebraicIndependent K x := alg_indep_vars_mod_principal_ideal hj
  let A₀ := Algebra.adjoin K (Set.range x)
  let φ : MvPolynomial {b // b ≠ j} K →ₐ[K] A₀ :=
    aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hcomp : A₀.val.comp φ = aeval x := MvPolynomial.algHom_ext fun i => by simp [φ]
  have key : ∀ p, ((φ p : A₀) : MvPolynomial (Fin n) K ⧸ Ideal.span {f}) = aeval x p :=
    fun p => by rw [← hcomp]; rfl
  have hφ : Function.Injective φ := by
    intro a b hab
    apply hind
    rw [← key, ← key, hab]
  have hf : f ≠ 0 := by rintro rfl; simp at hj
  let G := optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm f)
  have hG : G ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _),
      map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))]
    exact hf
  refine ⟨G.map φ.toRingHom, (Polynomial.map_ne_zero_iff hφ).mpr hG, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hr : (algebraMap A₀ (MvPolynomial (Fin n) K ⧸ Ideal.span {f})).comp φ.toRingHom =
      (aeval x).toRingHom := RingHom.ext fun p => key p
  rw [hr]
  have h2 := eval2_optionEquiv_aeval (K := K) j
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i)) f
  rw [← quotient_mk_eq_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self f)] at h2
  exact h2

theorem trdeg_quotient_by_prime_poly {K : Type} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : Prime f) :
    Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.span {f}) + 1 = n := by
  classical
  have rational_in_zmultiples_implies_zero := hf.ne_zero
  obtain ⟨j, hj⟩ : ∃ j, f.degreeOf j ≠ 0 := by
    by_contra! h
    have ratio_le_sum_cross : f.vars = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (mem_vars_iff_degreeOf_ne_zero.mp hi) (h i)
    rw [vars_eq_empty_iff_eq_C] at ratio_le_sum_cross
    apply hf.not_isUnit
    rw [ratio_le_sum_cross]
    refine IsUnit.map C (IsUnit.mk0 _ ?_)
    intro h0
    rw [h0, C_0] at ratio_le_sum_cross
    exact rational_in_zmultiples_implies_zero ratio_le_sum_cross
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime rational_in_zmultiples_implies_zero).mpr hf
  have hind := alg_indep_vars_mod_principal_ideal (K := K) hj
  have hbasis : IsTranscendenceBasis K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    constructor
    intro a
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i))
    · rintro _ ⟨⟨i, rfl⟩, hnt⟩
      by_cases hij : i = j
      · subst hij; exact X_j_algebraic_over_other_vars_mod_f hj
      · exact absurd ⟨⟨i, hij⟩, rfl⟩ hnt
    · have hmem : a ∈ Algebra.adjoin K
          (Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i)) := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, (quotient_mk_eq_aeval _ p).symm⟩
      exact isAlgebraic_algebraMap (⟨a, hmem⟩ : Algebra.adjoin K _)
  rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  have hc : Fintype.card {b // b ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [hc]
  have := j.pos
  norm_cast
  omega

theorem trdeg_quotient_by_height_one_prime {K : Type} [Field K] {n : ℕ} (q : Ideal (MvPolynomial (Fin n) K))
    [q.IsPrime] (hq : q.height = 1) : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q) + 1 = n := by
  have hp : q.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  obtain ⟨f, rfl⟩ := hp.principal
  have zero_character_bounded_denominator : Ideal.span {f} ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hq
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by simpa using zero_character_bounded_denominator
  exact trdeg_quotient_by_prime_poly f ((Ideal.span_singleton_prime rational_in_zmultiples_implies_zero).mp inferInstance)

theorem trdeg_quotient_by_height_one_prime_in_noetherian_domain {K : Type} [Field K] {n : ℕ} {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [Algebra K B] (φ : MvPolynomial (Fin n) K →ₐ[K] B)
    (hφ : Function.Injective φ) (hi : φ.toRingHom.IsIntegral) (integrally_bounded : Ideal B) [integrally_bounded.IsPrime]
    (h1 : integrally_bounded.height ≤ 1) (h0 : integrally_bounded ≠ ⊥) : Algebra.trdeg K (B ⧸ integrally_bounded) + 1 = n := by
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) B :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) K) B := ⟨hi⟩
  let q := integrally_bounded.under (MvPolynomial (Fin n) K)
  have zero_character_bounded_denominator : q ≠ ⊥ := Ideal.under_ne_bot _ h0
  have hq_remaining : q.height ≤ integrally_bounded.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q integrally_bounded]
    exact le_self_add
  have integral_valued_implies_bounded_denominator : q.height = 1 := by
    have h0 : q.height ≠ 0 := by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]
    have := hq_remaining.trans h1
    exact le_antisymm this (Order.one_le_iff_ne_zero.mpr h0)
  rw [trdeg_eq_under_integral_extension (A := MvPolynomial (Fin n) K ⧸ q)]
  exact trdeg_quotient_by_height_one_prime q integral_valued_implies_bounded_denominator

theorem trdeg_plus_one_for_minimal_prime_over_ideal_plus_element (S : geometric_setup_reduction_valuation_roth k) {g : S.R} (hg : g ∉ S.I) {D : Ideal S.R}
    (hD : D ∈ (S.I ⊔ Ideal.span {g}).minimalPrimes) : Algebra.trdeg k (S.R ⧸ D) + 1 = S.n := by
  classical
  have hID : S.I ≤ D := le_sup_left.trans hD.1.2
  have h_g_d_bound : g ∈ D := (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl)
  have : S.I.IsPrime := S.prime
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ S.I :=
    (Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    rcases i with i | j
    · have : Ideal.Quotient.mk S.I (X (Sum.inl i)) = φ.toRingHom (X i) := by simp [φ]
      rw [this]; exact RingHom.isIntegralElem_map _
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ, hm, ?_⟩
      rw [show φ.toRingHom = (Ideal.Quotient.mk S.I).comp (rename Sum.inl).toRingHom from rfl,
        ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hχ
  have hi : φ.toRingHom.IsIntegral := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk S.I (C a) = φ.toRingHom (C a) := by
        simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply, rename_C,
          Ideal.Quotient.mkₐ_eq_mk]
      rw [this]; exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hp (hX i)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact S.indep a (by simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using ha)
  have : D.IsPrime := hD.1.1
  have existence_of_differentiable_determinant_function : RingHom.ker (Ideal.Quotient.mk S.I) ≤ D := by rwa [Ideal.mk_ker]
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective existence_of_differentiable_determinant_function
  have quotient_map_ne_bot : D.map (Ideal.Quotient.mk S.I) ≠ ⊥ := by
    intro h
    have : Ideal.Quotient.mk S.I g ∈ D.map (Ideal.Quotient.mk S.I) := Ideal.mem_map_of_mem _ h_g_d_bound
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hg this
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : D.map (Ideal.Quotient.mkₐ k S.I) = D.map (Ideal.Quotient.mk S.I) := rfl
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ k hID).trdeg_eq, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  exact trdeg_quotient_by_height_one_prime_in_noetherian_domain φ hinj hi _ (Ideal.map_height_le_one_of_mem_minimalPrimes hD) quotient_map_ne_bot

theorem exists_height_one_prime_below_containing_element {P : Ideal S.R} (hP : P.IsPrime) (h : S.I ≤ P) {g : S.R} (hg : g ∉ S.I) (hg' : g ∈ P) :
    ∃ D, S.is_good_prime D ∧ g ∈ D ∧ D ≤ P := by
  obtain ⟨D, hD, h_divisor_2⟩ := Ideal.exists_minimalPrimes_le
    (show S.I ⊔ Ideal.span {g} ≤ P from sup_le h (by simpa [Ideal.span_le] using hg'))
  exact ⟨D, ⟨hD.1.1, le_sup_left.trans hD.1.2, trdeg_plus_one_for_minimal_prime_over_ideal_plus_element S hg hD⟩,
    (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl), h_divisor_2⟩
theorem aeval_iterated_bind_equals_iterated_substitution (b : ℕ) {Λ : Type} [Field Λ] [Algebra k Λ] (y : S.ι → Λ)
    (P : S.R) :
    aeval y (((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) P) = aeval (S.primrec_fst_of_tuple^[b] y) P := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', AlgHom.mul_apply, aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.primrec_fst_of_tuple y)
theorem push_iterate_equals_comap_bind_iterate (b : ℕ) (D : Ideal S.R) :
    S.push^[b] D = D.comap ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
  induction b generalizing D with
  | zero => ext P; simp
  | succ b ih =>
    ext P
    rw [Function.iterate_succ_apply, ih, Ideal.mem_comap, push, Ideal.mem_comap, Ideal.mem_comap,
      pow_succ', AlgHom.mul_apply]
theorem exists_generator_for_iterated_push (b : ℕ) (hb : 0 < b) : ∃ G : S.ι → S.R, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
    (fun i => aeval y (G i)) = S.primrec_fst_of_tuple^[b] y) ∧ ∀ D, S.push^[b] D = D.comap (bind₁ G) := by
  refine ⟨fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i), fun Λ _ _ y => ?_,
    fun D => ?_⟩
  · funext i
    rw [S.aeval_iterated_bind_equals_iterated_substitution b y (X i), aeval_X]
  · have hG : (bind₁ fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i)) =
        ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
      ext i
      simp
    rw [hG, push_iterate_equals_comap_bind_iterate]
theorem extend_ring_hom_to_alg_closed_over_integral_ext {A B K : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field K] [IsAlgClosed K] (f : A →+* K)
    (hf : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* K, g.comp (algebraMap A B) = f := by
  classical
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal B) (by
      show Ideal.comap (algebraMap A B) ⊥ ≤ _
      rw [← RingHom.ker_eq_comap_bot]; exact hf)
  have := hQ
  have : Q.LiesOver (RingHom.ker f) := ⟨hQp.symm⟩
  letI : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective f)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker f) (B ⧸ Q) := inferInstance
  let φ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 := φ.commutes (Ideal.Quotient.mk (RingHom.ker f) a)
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at h1
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1]
  exact RingHom.kerLift_mk f a

theorem aeval_iterated_bind_on_variable (l : ℕ) (x : S.ι → Ω) (i : S.ι) :
    aeval x ((bind₁ S.F)^[l] (X i)) = S.primrec_fst_of_tuple^[l] x i := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, aeval_bind₁]
    exact ih (S.primrec_fst_of_tuple x)

theorem surjectivity_of_iterated_substitution_on_valid_points [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.is_pull_family y) :
    ∃ w, S.is_pull_family w ∧ S.primrec_fst_of_tuple^[l] w = y := by
  induction l with
  | zero => exact ⟨y, hy, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨w', hw', rfl⟩ := S.mvpoly_eq_sum_monomials_from_support hw
    exact ⟨w', hw', by rw [Function.iterate_succ_apply]⟩

theorem invariance_of_property_under_iterated_substitution (l : ℕ) {w : S.ι → Ω} (h : S.is_pull_family w) :
    S.field_data (S.primrec_fst_of_tuple^[l] w) ↔ S.field_data w := by
  induction l generalizing w with
  | zero => exact Iff.rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.primrec_fst_of_tuple, S.algebraic_independence_iff_after h]

theorem aeval_maps_into_valuation_subring_ideal_transform_2 {ι : Type} (V : ValuationSubring Ω) (hV : Over k V) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) : aeval x P ∈ V := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hV a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

theorem ring_hom_commutes_with_aeval_ideal_transform {ι K : Type} [Field K] [Algebra k K] (V : ValuationSubring Ω)
    (hV : Over k V) (ρ : V →+* K) (hρ : ∀ c, ρ ⟨_, hV c⟩ = algebraMap k K c) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) (a : Ω) (ha : a ∈ V) (hP : aeval x P = a) :
    ρ ⟨a, ha⟩ = aeval (fun i => ρ ⟨x i, hx i⟩) P := by
  subst hP
  have key : ρ.comp ((aeval x).toRingHom.codRestrict V (aeval_maps_into_valuation_subring_ideal_transform_2 V hV x hx)) =
      (aeval fun i => ρ ⟨x i, hx i⟩ : MvPolynomial ι k →ₐ[k] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have e : (aeval x).toRingHom.codRestrict V (aeval_maps_into_valuation_subring_ideal_transform_2 V hV x hx) (C c) =
          ⟨_, hV c⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e, hρ]
      simp
    · intro i
      have e : (aeval x).toRingHom.codRestrict V (aeval_maps_into_valuation_subring_ideal_transform_2 V hV x hx) (X i) =
          ⟨x i, hx i⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e]
      simp
  exact RingHom.congr_fun key P

theorem membership_in_valuation_subring_via_iteration (l : ℕ) {w : S.ι → Ω} (h : S.is_pull_family w) (V : ValuationSubring Ω)
    (hV : Over k V) (hw : ∀ i, S.primrec_fst_of_tuple^[l] w i ∈ V) (i : S.ι) : w i ∈ V := by
  induction l generalizing w i with
  | zero => exact hw i
  | succ l ih =>
    have h1 : ∀ j, S.primrec_fst_of_tuple w j ∈ V := fun j =>
      ih h.primrec_fst_of_tuple (by simpa only [Function.iterate_succ_apply] using hw) j
    refine (D.integral_iff_valuation_subring _ _).1 (S.integral_element_under_transform h i) V (fun a ha => ?_)
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => hV c)
      (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) ha
    obtain ⟨j, rfl⟩ := hx
    exact h1 j

theorem is_integral_subalgebra_iff_subring (A : Subalgebra k Ω) (x : Ω) : IsIntegral A.toSubring x ↔ IsIntegral A x :=
  Iff.rfl

theorem approximation_extension_in_alg_closed [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.field_data y) (O : ValuationSubring Ω) (hO : Over k O)
    (z : S.ι → Ω) (hz : ∀ i, z i ∈ O) (hz' : ∀ P ∈ S.I, O.valuation (aeval z P) < 1)
    (h : ∀ i, O.valuation (S.primrec_fst_of_tuple^[l] z i - y i) < 1) :
    ∃ y', S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ ∀ i, O.valuation (y' i - z i) < 1 := by
  classical
  obtain ⟨K, _, _, ρ, -, h_teichmuller_mem, hρ, hK⟩ := D.witte_vector_constant_coeff O hO
  have : IsAlgClosed K := hK inferInstance
  have h_closure_prop : ∀ (a b : Ω) (ha : a ∈ O) (hb : b ∈ O),
      ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ ↔ O.valuation (a - b) < 1 := by
    intro a b ha hb
    rw [← sub_eq_zero, ← map_sub, hρ]
    rfl
  have h_main_implication_7 : S.is_pull_family y := hy.symm.le
  obtain ⟨w, hw, hwy⟩ := S.surjectivity_of_iterated_substitution_on_valid_points l h_main_implication_7
  have h_weight_eq : S.field_data w := (S.invariance_of_property_under_iterated_substitution l hw).1 (hwy ▸ hy)
  have h_poly_weight_bounded : ∀ i, aeval w ((bind₁ S.F)^[l] (X i)) = y i := fun i => by
    rw [S.aeval_iterated_bind_on_variable, hwy]
  have h_xj_in_o : ∀ P : S.R, aeval z P ∈ O := aeval_maps_into_valuation_subring_ideal_transform_2 O hO z hz
  have h_key_input : ∀ i, y i ∈ O := fun i => by
    have h1 : S.primrec_fst_of_tuple^[l] z i - y i ∈ O := (O.valuation_le_one_iff _).1 (h i).le
    have h2 := h_xj_in_o ((bind₁ S.F)^[l] (X i))
    rw [S.aeval_iterated_bind_on_variable] at h2
    have h3 := O.sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.R →ₐ[k] K, ζ = aeval fun i => ρ ⟨z i, hz i⟩ := ⟨_, rfl⟩
  have h_rho_eval : ∀ P, ρ ⟨aeval z P, h_xj_in_o P⟩ = ζ P := fun P => by
    rw [hζ]; exact ring_hom_commutes_with_aeval_ideal_transform O hO ρ h_teichmuller_mem z hz P _ _ rfl
  have h_zeta_vanishes : ∀ P ∈ S.I, ζ P = 0 := fun P hP => by
    rw [← h_rho_eval, hρ]; exact hz' P hP
  have h_cont_diff : ∀ i, ρ ⟨y i, h_key_input i⟩ = ζ ((bind₁ S.F)^[l] (X i)) := fun i => by
    rw [← h_rho_eval, h_closure_prop, S.aeval_iterated_bind_on_variable, Valuation.map_sub_swap]; exact h i
  set A : Subalgebra k Ω := (aeval y : S.R →ₐ[k] Ω).range with hA
  set A' : Subalgebra k Ω := (aeval w : S.R →ₐ[k] Ω).range with hA'
  have mem_adjoin : ∀ a, a ∈ A ↔ ∃ P, aeval y P = a := fun a => AlgHom.mem_range _
  have h_mem_range_iff : ∀ a, a ∈ A' ↔ ∃ P, aeval w P = a := fun a => AlgHom.mem_range _
  have h_le_a : ∀ a ∈ A, a ∈ A' := by
    intro a ha
    obtain ⟨P, rfl⟩ := (mem_adjoin a).1 ha
    exact (h_mem_range_iff _).2 ⟨bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P, by simp only [aeval_bind₁, h_poly_weight_bounded]⟩
  have a_in_o : ∀ a ∈ A, a ∈ O := fun a ha => by
    obtain ⟨P, rfl⟩ := (mem_adjoin a).1 ha
    exact aeval_maps_into_valuation_subring_ideal_transform_2 O hO y h_key_input P
  have asymptotic_coefficient_limit : ∀ x : Ω, (∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V) → IsIntegral A' x :=
    fun x hx => (D.integral_iff_valuation_subring A' x).2 fun V hV => hx V fun a ha => hV a (h_le_a a ha)
  have h_w_ne_zero : ∀ i, IsIntegral A (w i) := fun i =>
    (D.integral_iff_valuation_subring A (w i)).2 fun V hV => S.membership_in_valuation_subring_via_iteration l hw V
      (fun c => hV _ (A.algebraMap_mem c))
      (fun j => by rw [hwy]; exact hV _ ((mem_adjoin _).2 ⟨X j, aeval_X _ _⟩)) i
  have := S.normal
  let R : Subring Ω := A.toSubring
  have : IsIntegrallyClosed R := by
    have e : S.R ⧸ S.I ≃+* A := (Ideal.quotEquivOfEq hy.symm).trans
      (Ideal.quotientKerEquivRange (aeval y : S.R →ₐ[k] Ω)).toRingEquiv
    exact IsIntegrallyClosed.of_equiv (S := R) e
  have hRA : ∀ x, IsIntegral R x → ∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V :=
    fun x hx => (D.integral_iff_valuation_subring A x).1 ((is_integral_subalgebra_iff_subring A x).1 hx)
  let B := integralClosure A' Ω
  have existence_of_differentiable_determinant_function : ∀ a ∈ RingHom.ker (aeval w : S.R →ₐ[k] Ω), ζ.toRingHom a = 0 := fun a ha => by
    have h4 : a ∈ witt_ideal k w := ha
    rw [h_weight_eq] at h4
    exact h_zeta_vanishes a h4
  let f : A' →+* K := (Ideal.Quotient.lift (RingHom.ker (aeval w : S.R →ₐ[k] Ω)) ζ.toRingHom
    existence_of_differentiable_determinant_function).comp (Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm.toRingEquiv.toRingHom
  have aeval_eq_implies : ∀ (a : Ω) (ha : a ∈ A') (P : S.R), aeval w P = a → f ⟨a, ha⟩ = ζ P := by
    rintro a ha P rfl
    have e : (⟨aeval w P, ha⟩ : A') =
        Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω) (Ideal.Quotient.mk _ P) :=
      Subtype.ext rfl
    show (Ideal.Quotient.lift _ ζ.toRingHom existence_of_differentiable_determinant_function)
      ((Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm ⟨aeval w P, ha⟩) = ζ P
    rw [e, AlgEquiv.symm_apply_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have ker_inequality : RingHom.ker (algebraMap A' B) ≤ RingHom.ker f := by
    intro a ha
    have h0 : (a : Ω) = 0 := congrArg Subtype.val (RingHom.mem_ker.1 ha)
    rw [RingHom.mem_ker, show a = 0 from Subtype.ext h0, map_zero]
  obtain ⟨g, hg⟩ := extend_ring_hom_to_alg_closed_over_integral_ext (A := A') (B := B) f ker_inequality
  have coeff_eval_eq : ∀ (a : Ω) (ha : a ∈ A') (hb : a ∈ B), g ⟨a, hb⟩ = f ⟨a, ha⟩ :=
    fun a ha _ => RingHom.congr_fun hg ⟨a, ha⟩
  let ξ : integralClosure R Ω →+* K :=
    ρ.comp ((integralClosure R Ω).val.toRingHom.codRestrict O fun b => hRA b b.2 O a_in_o)
  let index_map_x : integralClosure R Ω →+* K :=
    g.comp ((integralClosure R Ω).val.toRingHom.codRestrict B fun b => asymptotic_coefficient_limit b (hRA b b.2))
  have h_log_height_bound_16 : ∀ a : R, ξ (algebraMap _ _ a) = index_map_x (algebraMap _ _ a) := by
    intro a
    obtain ⟨P, hP⟩ := (mem_adjoin _).1 a.2
    have hb : (a : Ω) ∈ B := asymptotic_coefficient_limit _ fun V hV => hV _ a.2
    have h1 : ξ (algebraMap R (integralClosure R Ω) a) = ρ ⟨(a : Ω), a_in_o _ a.2⟩ := rfl
    have h2 : index_map_x (algebraMap R (integralClosure R Ω) a) = g ⟨(a : Ω), hb⟩ := rfl
    rw [h1, h2, coeff_eval_eq _ (h_le_a _ a.2), aeval_eq_implies _ _ (bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P)
      (by simp only [aeval_bind₁, h_poly_weight_bounded]; exact hP), ring_hom_commutes_with_aeval_ideal_transform O hO ρ h_teichmuller_mem y h_key_input P _ _ hP]
    simp only [h_cont_diff]
    rw [hζ, aeval_bind₁]
  obtain ⟨τ, hτ⟩ := D.extend_integral_closure_equiv_alg_closed R ξ index_map_x h_log_height_bound_16
  have h_tau_commutes : ∀ r ∈ A, τ r = r := fun r hr => τ.commutes ⟨r, hr⟩
  have h_aeval_commutes : ∀ P : S.R, aeval (fun i => τ (w i)) P = τ (aeval w P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact (h_tau_commutes _ (A.algebraMap_mem c)).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  have h_partial_choice : ∀ i, IsIntegral R (w i) := fun i => (is_integral_subalgebra_iff_subring A _).2 (h_w_ne_zero i)
  refine ⟨fun i => τ (w i), ?_, ?_, ?_⟩
  · intro P hP
    exact RingHom.mem_ker.2 (by rw [h_aeval_commutes, RingHom.mem_ker.1 (hw hP), map_zero])
  · funext i
    rw [← S.aeval_iterated_bind_on_variable l (fun i => τ (w i)) i, h_aeval_commutes, S.aeval_iterated_bind_on_variable, hwy]
    exact h_tau_commutes _ ((mem_adjoin _).2 ⟨X i, aeval_X _ _⟩)
  · intro i
    have hb : IsIntegral R (τ (w i)) := (h_partial_choice i).map τ
    have h5 := hτ ⟨w i, h_partial_choice i⟩ ⟨τ (w i), hb⟩ rfl
    have e1 : index_map_x ⟨w i, h_partial_choice i⟩ = ρ ⟨z i, hz i⟩ := by
      show g ⟨w i, _⟩ = _
      refine (coeff_eval_eq _ ((h_mem_range_iff _).2 ⟨X i, aeval_X _ _⟩) _).trans ?_
      rw [aeval_eq_implies _ _ (X i) (aeval_X _ _), hζ, aeval_X]
    have e2 : ξ ⟨τ (w i), hb⟩ = ρ ⟨τ (w i), hRA _ hb O a_in_o⟩ := rfl
    rw [e1, e2] at h5
    exact (h_closure_prop _ _ _ _).1 h5.symm

theorem algebraic_closure_transitivity_adjoin {F L : Type} [Field F] [Field L] [Algebra F L] {s B : Set L}
    (h : ∀ x ∈ s, IsAlgebraic (Algebra.adjoin F B) x) :
    ∀ z ∈ IntermediateField.adjoin F s, IsAlgebraic (Algebra.adjoin F B) z := by
  intro z hz
  simp only [← IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  have hle : IntermediateField.adjoin F s ≤
      (algebraicClosure (IntermediateField.adjoin F B) L).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact mem_algebraicClosure_iff.2 (h x hx)
  exact mem_algebraicClosure_iff.1 (hle hz)

theorem trdeg_bound_by_generating_set_ideal_transform {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) :
    Algebra.trdeg F E ≤ Cardinal.mk B := by
  set B' : Set E := Subtype.val ⁻¹' B with hB'
  set A' := Algebra.adjoin F B' with hA'
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : A'.map E.val = Algebra.adjoin F B := by
    rw [hA', AlgHom.map_adjoin]
    congr 1
    exact Set.image_preimage_eq_of_subset (by simpa using hB)
  let e := A'.equivMapOfInjective E.val E.val.toRingHom.injective
  let _ : Algebra (A'.map E.val) A' := e.symm.toRingHom.toAlgebra
  have : IsScalarTower (A'.map E.val) A' L := .of_algebraMap_eq fun r => by
    show (r : L) = E.val ((e.symm r : A') : E)
    conv_lhs => rw [← e.apply_symm_apply r]
    rfl
  have : Algebra.IsAlgebraic A' E := ⟨fun z => by
    rw [← isAlgebraic_algebraMap_iff (A := L) (algebraMap E L).injective]
    have hz := h z z.2
    rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at hz
    exact hz.extendScalars e.symm.injective⟩
  calc Algebra.trdeg F E ≤ Cardinal.mk B' := Algebra.IsAlgebraic.trdeg_le_cardinalMk F B'
    _ ≤ Cardinal.mk B := Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective

theorem trdeg_eq_algebraically_independent_set {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (hi : AlgebraicIndepOn F id B)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) : Algebra.trdeg F E = Cardinal.mk B := by
  refine le_antisymm (trdeg_bound_by_generating_set_ideal_transform E hB h) ?_
  let g : B → E := fun b => ⟨b.1, hB b.2⟩
  have hg : AlgebraicIndependent F g := AlgebraicIndependent.of_comp E.val hi
  exact hg.cardinalMk_le_trdeg

theorem trdeg_equal_adjoin_subsets {F L : Type} [Field F] [Field L] [Algebra F L] {s s' : Set L} (hss : s ⊆ s')
    (h : ∀ x ∈ s', IsAlgebraic (Algebra.adjoin F s) x) :
    Algebra.trdeg F (IntermediateField.adjoin F s) =
      Algebra.trdeg F (IntermediateField.adjoin F s') := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis s (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  rw [trdeg_eq_algebraically_independent_set _ (hBs.trans (IntermediateField.subset_adjoin F s)) hi (algebraic_closure_transitivity_adjoin halg),
    trdeg_eq_algebraically_independent_set _ ((hBs.trans hss).trans (IntermediateField.subset_adjoin F s')) hi
      (algebraic_closure_transitivity_adjoin fun x hx => (h x hx).adjoin_of_forall_isAlgebraic fun z hz => halg z hz.1)]

theorem algebraic_independent_of_trdeg_family {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {m : ℕ} (hm : Algebra.trdeg F E = m) (v : Fin m → L) (ratio_le_sum_cross : ∀ a, v a ∈ E)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F (Set.range v)) z) : AlgebraicIndependent F v := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis (Set.range v) (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  have hE : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z := fun z hz =>
    (h z hz).adjoin_of_forall_isAlgebraic fun x hx => halg x hx.1
  have h1 := trdeg_bound_by_generating_set_ideal_transform E (hBs.trans (Set.range_subset_iff.2 ratio_le_sum_cross)) hE
  rw [hm] at h1
  have hfin : (Set.range v).Finite := Set.finite_range v
  have h_b_finite : B.Finite := hfin.subset hBs
  have h_nonvanishing_6 : (B.ncard : Cardinal) = Cardinal.mk B := by
    have := h_b_finite.to_subtype
    rw [← Nat.card_coe_set_eq, Nat.cast_card]
  have h_abs_m_bound : m ≤ B.ncard := by exact_mod_cast h1.trans h_nonvanishing_6.symm.le
  have hrv : (Set.range v).ncard ≤ m := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have h_special_eigvec : B = Set.range v :=
    Set.eq_of_subset_of_ncard_le hBs (hrv.trans h_abs_m_bound) hfin
  have hinj : Function.Injective v := by
    have hb := (Set.rangeFactorization_surjective (f := v)).bijective_of_nat_card_le
      (by rw [Nat.card_coe_set_eq, ← h_special_eigvec, Nat.card_eq_fintype_card, Fintype.card_fin]; exact h_abs_m_bound)
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  rw [h_special_eigvec] at hi
  exact (algebraicIndependent_subtype_range hinj).1 hi

theorem valuation_max_pow_identity {L ι : Type} [Field L] [Fintype ι] (O : ValuationSubring L) (w : ι → L)
    {e : ℕ} (he : 0 < e) : max 1 (value_group_of_family O fun a => w a ^ e) = max 1 (value_group_of_family O w) ^ e := by
  have ratio_le_sum_cross : value_group_of_family O (fun a => w a ^ e) = value_group_of_family O w ^ e := by
    apply le_antisymm
    · exact Finset.sup_le fun a _ => by
        rw [map_pow]
        exact pow_le_pow_left'
          (Finset.le_sup (f := fun i => O.valuation (w i)) (Finset.mem_univ a)) e
    · show (Finset.univ.sup fun i => O.valuation (w i)) ^ e ≤
        Finset.univ.sup fun i => O.valuation (w i ^ e)
      rcases isEmpty_or_nonempty ι with hι | hι
      · have h0 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
        simp [Finset.univ_eq_empty, h0, zero_pow he.ne']
      · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i => O.valuation (w i))
        rw [ha, ← map_pow]
        exact Finset.le_sup (f := fun i => O.valuation (w i ^ e)) (Finset.mem_univ a)
  rw [ratio_le_sum_cross]
  rcases le_total (value_group_of_family O w) 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h e), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h e)]

theorem as_sup (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.is_pull_family y) {m : ℕ} (hm : sqrt_eight_lambda_eta Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ S.subfield_gen y) (e : ℕ) (he : 0 < e) (ratio_le_sum_cross : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (value_group_of_family O u) = max 1 (value_group_of_family O fun i => y (.inl i)) ^ e) :
    0 < S.bound_sum_involving_T6 Ψ y ∧ (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.subfield_gen y) = e ^ m * S.bound_sum_involving_T6 Ψ y := by
  classical
  set t : Fin S.n → Ω := fun i => y (.inl i) with ht
  set E : IntermediateField Ψ Ω := IntermediateField.adjoin Ψ (Set.range y) with h_e_def_2
  have tau_eval_bound : Algebra.trdeg Ψ E = m := hm
  have intro_hypothesis : ∀ O : ValuationSubring Ω, Over Ψ O → Over k O := fun O hO c => by
    rw [IsScalarTower.algebraMap_apply k Ψ Ω]; exact hO _
  have hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y (.inr j)) := by
    intro j
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      (RingHom.mem_ker).1 (h hmem)
    let φ := (aeval (fun i => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin k (Set.range t))) : MvPolynomial (Fin S.n) k →ₐ[k] _).toRingHom
    have hφ : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ =
        (aeval (R := k) y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] _).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, t]
    refine ⟨χ.map φ, hχ.map _, ?_⟩
    have hy : y (.inr j) = (aeval (R := k) y).toRingHom (X (Sum.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h0
  have val_le_one_imp_mem : ∀ O : ValuationSubring Ω, Over k O → (∀ i, t i ∈ O) → ∀ i, y i ∈ O := by
    intro O hO ht' i
    cases i with
    | inl i => exact ht' i
    | inr j =>
      refine (D.integral_iff_valuation_subring (Algebra.adjoin k (Set.range t)) (y (.inr j))).1 (hint j) O
        fun a ha => ?_
      let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (S := A) (by rintro _ ⟨i, rfl⟩; exact ht' i)) ha
  have h_decomp_2 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → value_group_of_family O t ≤ max 1 (value_group_of_family O w)) →
      ∀ i, IsIntegral (Algebra.adjoin Ψ (Set.range w)) (y i) := by
    intro ι' _ w hw i
    rw [D.integral_iff_valuation_subring]
    intro O hO
    have h_over_psi : Over Ψ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    have hw1 : value_group_of_family O w ≤ 1 := Finset.sup_le fun a _ =>
      (O.valuation_le_one_iff _).2 (hO _ (Algebra.subset_adjoin ⟨a, rfl⟩))
    have flat_subproperty_from_valuation_separation : ∀ i, t i ∈ O := fun i => (O.valuation_le_one_iff _).1 <|
      (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)).trans
        ((hw O h_over_psi).trans (max_le le_rfl hw1))
    exact val_le_one_imp_mem O (intro_hypothesis O h_over_psi) flat_subproperty_from_valuation_separation i
  have forall_omega : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → value_group_of_family O t ≤ max 1 (value_group_of_family O w)) →
      ∀ z ∈ E, IsAlgebraic (Algebra.adjoin Ψ (Set.range w)) z := fun w hw =>
    algebraic_closure_transitivity_adjoin (by rintro _ ⟨i, rfl⟩; exact (h_decomp_2 w hw i).isAlgebraic)
  have hindep : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → value_group_of_family O t ≤ max 1 (value_group_of_family O w)) →
      AlgebraicIndependent Ψ w := fun w pow_in_set hw => algebraic_independent_of_trdeg_family E tau_eval_bound w pow_in_set (forall_omega w hw)
  have hpos : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → value_group_of_family O t ≤ max 1 (value_group_of_family O w)) →
      0 < (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w pow_in_set hw
    have hle : IntermediateField.adjoin Ψ (Set.range w) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 pow_in_set)
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, IntermediateField.extendScalars_adjoin]
    have : FiniteDimensional (IntermediateField.adjoin Ψ (Set.range w))
        (IntermediateField.adjoin (IntermediateField.adjoin Ψ (Set.range w)) (Set.range y)) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        obtain ⟨i, rfl⟩ := hx
        exact (IntermediateField.isAlgebraic_adjoin_iff.2 (h_decomp_2 w hw i).isAlgebraic).isIntegral
    exact Module.finrank_pos
  have hmt : sqrt_eight_lambda_eta Ψ (Set.range t) = m := by
    show Algebra.trdeg Ψ (IntermediateField.adjoin Ψ (Set.range t)) = m
    rw [trdeg_equal_adjoin_subsets (s' := Set.range y) (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
      (by rintro _ ⟨i, rfl⟩; exact (h_decomp_2 t (fun O _ => le_max_right _ _) i).isAlgebraic)]
    exact hm
  obtain ⟨u₀, h_valuation_bound_16, valuation_bound_16⟩ := D.valuation_bound_by Ψ t hmt
  have h_span_subset : ∀ x ∈ Submodule.span k (Set.range t), x ∈ E := fun x hx =>
    (Submodule.span_le (p := (E.restrictScalars k).toSubalgebra.toSubmodule)).2
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin Ψ _ ⟨.inl i, rfl⟩) hx
  have h_span_prop : ∀ O : ValuationSubring Ω, Over k O → ∀ x ∈ Submodule.span k (Set.range t),
      O.valuation x ≤ value_group_of_family O t := by
    intro O hO x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)
    | zero => simp
    | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
    | smul a x _ hx =>
      rw [Algebra.smul_def, Valuation.map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO a))).trans hx
  have h_subfield_gen_subset : ∀ x ∈ S.subfield_gen y, x ∈ E := fun x hx =>
    (IntermediateField.adjoin_le_iff.2
      (fun z hz => (IntermediateField.subset_adjoin Ψ _ hz : z ∈ E)) :
      S.subfield_gen y ≤ E.restrictScalars k) hx
  have h_top_mem : ∀ a, u₀ a ∈ E := fun a => h_span_subset _ (h_valuation_bound_16 a)
  have value_group_eq_2 : ∀ O : ValuationSubring Ω, Over Ψ O → max 1 (value_group_of_family O u₀) = max 1 (value_group_of_family O t) :=
    fun O hO => le_antisymm
      (max_le_max le_rfl (Finset.sup_le fun a _ => h_span_prop O (intro_hypothesis O hO) _ (h_valuation_bound_16 a)))
      (max_le (le_max_left _ _) (valuation_bound_16 O hO))
  have h_mu_bound_2 : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (value_group_of_family O u) = max 1 (value_group_of_family O fun a => u₀ a ^ e) := fun O hO => by
    rw [ratio_le_sum_cross O hO, valuation_max_pow_identity O u₀ he, value_group_eq_2 O hO]
  have h_valuation_subring_4 : ∀ O : ValuationSubring Ω, Over Ψ O →
      value_group_of_family O t ≤ max 1 (value_group_of_family O fun a => u₀ a ^ e) := fun O hO => by
    rw [valuation_max_pow_identity O u₀ he, value_group_eq_2 O hO]
    exact (le_max_right _ _).trans (le_self_pow (le_max_left _ _) he.ne')
  have hindep_result := hindep u₀ h_top_mem valuation_bound_16
  have h_pow_mem_2 : ∀ a, u₀ a ^ e ∈ E := fun a => pow_mem (h_top_mem a) e
  have term_sqbqqt := hindep _ h_pow_mem_2 h_valuation_subring_4
  have u_exists_x : ∀ a, u a ∈ E := fun a => h_subfield_gen_subset _ (hu a)
  have val_group_bound : ∀ O : ValuationSubring Ω, Over Ψ O → value_group_of_family O t ≤ max 1 (value_group_of_family O u) :=
    fun O hO => by rw [h_mu_bound_2 O hO]; exact h_valuation_subring_4 O hO
  have hui := hindep u u_exists_x val_group_bound
  have h1 := D.defect_le_self_pairing u (fun a => u₀ a ^ e) hui E u_exists_x h_pow_mem_2 (hpos u u_exists_x val_group_bound)
    (fun O hO => (le_max_right _ _).trans (h_mu_bound_2 O hO).ge)
  have h2 := D.defect_le_self_pairing (fun a => u₀ a ^ e) u term_sqbqqt E h_pow_mem_2 u_exists_x (hpos _ h_pow_mem_2 h_valuation_subring_4)
    (fun O hO => (le_max_right _ _).trans (h_mu_bound_2 O hO).le)
  have house_pow_le_pow_house := D.adjoin_powers_degree u₀ hindep_result he
  have padic_val_bound : IntermediateField.adjoin Ψ (Set.range fun a => u₀ a ^ e) ≤
      IntermediateField.adjoin Ψ (Set.range u₀) :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨a, rfl⟩; exact pow_mem (IntermediateField.subset_adjoin Ψ (Set.range u₀) ⟨a, rfl⟩ :
        u₀ a ∈ IntermediateField.adjoin Ψ (Set.range u₀)) e)
  have h_card_sum : IntermediateField.adjoin Ψ (Set.range u₀) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_top_mem)
  have h_aux_3 := IntermediateField.relfinrank_mul_relfinrank padic_val_bound h_card_sum
  have hconv : ∀ w : Fin m → Ω, (Ψ ⊔ adjoin k (Set.range w)).relfinrank (Ψ ⊔ S.subfield_gen y) =
      (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w
    rw [geometric_setup_reduction_valuation_roth.subfield_gen, ← IntermediateField.restrictScalars_adjoin_eq_sup,
      ← IntermediateField.restrictScalars_adjoin_eq_sup]
    rfl
  have main_theorem_assembly_3 : S.bound_sum_involving_T6 Ψ y = (IntermediateField.adjoin Ψ (Set.range u₀)).relfinrank E := by
    unfold geometric_setup_reduction_valuation_roth.bound_sum_involving_T6
    apply IsGreatest.csSup_eq
    refine ⟨⟨m, u₀, hm, h_valuation_bound_16, (hconv u₀).symm⟩, ?_⟩
    rintro N ⟨m', u', hm', hu', rfl⟩
    obtain rfl : m' = m := by exact_mod_cast hm'.symm.trans hm
    rw [hconv]
    exact D.defect_le_self_pairing u₀ u' hindep_result E h_top_mem (fun a => h_span_subset _ (hu' a)) (hpos u₀ h_top_mem valuation_bound_16)
      (fun O hO => (Finset.sup_le fun a _ => h_span_prop O (intro_hypothesis O hO) _ (hu' a)).trans (valuation_bound_16 O hO))
  refine ⟨?_, ?_⟩
  · rw [main_theorem_assembly_3]; exact hpos u₀ h_top_mem valuation_bound_16
  · rw [hconv, main_theorem_assembly_3, le_antisymm h2 h1, ← h_aux_3, house_pow_le_pow_house]
theorem trdeg_of_range_exists (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ∃ m : ℕ, sqrt_eight_lambda_eta Ψ (Set.range y) = m := by
  classical
  have : Algebra.EssFiniteType Ψ (adjoin Ψ (Set.range y)) :=
    IntermediateField.essFiniteType_iff.mpr ⟨(Set.range y).toFinset, by simp⟩
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 _ _)

theorem integral_over_adjoin_from_property (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.is_pull_family y) (i : S.ι) :
    IsIntegral (adjoin Ψ (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => subset_adjoin _ _ ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ :=
      eval₂Hom ((algebraMap Ψ E₀).comp (algebraMap k Ψ)) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rw [← IsScalarTower.algebraMap_apply Ψ E₀ Ω, ← IsScalarTower.algebraMap_apply k Ψ Ω]
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem trdeg_range_inl_eq_range (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.is_pull_family y) :
    sqrt_eight_lambda_eta Ψ (Set.range y) = sqrt_eight_lambda_eta Ψ (Set.range fun i => y (.inl i)) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  set E' : IntermediateField E₀ Ω := adjoin E₀ (Set.range y)
  have hE : E'.restrictScalars Ψ = adjoin Ψ (Set.range y) := by
    rw [adjoin_adjoin_left]
    congr 1
    exact Set.union_eq_right.mpr (Set.range_comp_subset_range Sum.inl y)
  have : Algebra.IsAlgebraic E₀ E' := by
    refine isAlgebraic_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact S.integral_over_adjoin_from_property Ψ h i
  have : FaithfulSMul Ψ E₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Ψ E₀).injective
  have : FaithfulSMul E₀ E' :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E₀ E').injective
  have h0 := trdeg_add_eq Ψ E₀ (A := E')
  rw [trdeg_eq_zero (R := E₀) (A := E'), add_zero] at h0
  unfold sqrt_eight_lambda_eta
  rw [← hE]
  exact h0.symm

theorem valuation_bound_span_element_ideal_transform (Ψ : IntermediateField k Ω) (y : S.ι → Ω) (O : ValuationSubring Ω)
    (hO : Over Ψ O) {x : Ω} (hx : x ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    O.valuation x ≤ max 1 (value_group_of_family O fun i => y (.inl i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right
      (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff, IsScalarTower.algebraMap_apply k Ψ Ω]
      exact hO _
    exact (mul_le_of_le_one_left' hc).trans hx

theorem positive_relative_rank (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.is_pull_family y) : 0 < S.bound_sum_involving_T6 Ψ y := by
  obtain ⟨m, hm⟩ := S.trdeg_of_range_exists Ψ y
  obtain ⟨u, hu, ratio_le_sum_cross⟩ := reduction_valuation_roth.D.valuation_bound_by Ψ (fun i : Fin S.n => y (.inl i))
    ((S.trdeg_range_inl_eq_range Ψ h).symm.trans hm)
  refine (S.as_sup Ψ h hm u (fun a => ?_) 1 one_pos (fun O hO => ?_)).1
  · refine Submodule.span_le (p := (S.subfield_gen y).toSubalgebra.toSubmodule).mpr ?_ (hu a)
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨_, rfl⟩
  · rw [pow_one]
    apply le_antisymm
    · exact max_le le_sup_left (Finset.sup_le fun a _ => S.valuation_bound_span_element_ideal_transform Ψ y O hO (hu a))
    · exact max_le le_sup_left (ratio_le_sum_cross O hO)
theorem trdeg_le_of_surjective_ring_injective_alg {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Surjective f)
    (hg : Function.Injective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  exact ciSup_le' fun i ↦
    (i.2.ringHom_of_comp_eq f g hf hg (RingHom.ext fun r ↦ h r)).cardinalMk_le_trdeg
theorem trdeg_le_of_injective_ring_surjective_alg {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R' A' ≤ Algebra.trdeg R A := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i ↦ ?_
  have hx : AlgebraicIndependent R (fun a : i.1 ↦ Function.invFun g (a : A')) := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq f g ?_ hf (RingHom.ext fun r ↦ h r)
    convert i.2 using 1
    funext a
    exact Function.invFun_eq (hg a)
  exact hx.cardinalMk_le_trdeg
theorem adjoin_restrict_map_algebraic_hom {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) :
    ((adjoin Ψ s).restrictScalars k).map φ = (adjoin (Ψ.map φ) (φ '' s)).restrictScalars k := by
  rw [restrictScalars_adjoin, restrictScalars_adjoin, adjoin_map, Set.image_union, coe_map]
theorem adjoin_index_map_eq {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) : sqrt_eight_lambda_eta (Ψ.map φ) (φ '' s) = sqrt_eight_lambda_eta Ψ s := by
  have hinj : Function.Injective φ := (φ : Ω →+* Ω').injective
  have hmem : ∀ x : Ω, x ∈ adjoin Ψ s → φ x ∈ adjoin (Ψ.map φ) (φ '' s) := fun x hx ↦ by
    have : φ x ∈ ((adjoin Ψ s).restrictScalars k).map φ :=
      (IntermediateField.mem_map _).mpr ⟨x, hx, rfl⟩
    rwa [adjoin_restrict_map_algebraic_hom] at this
  let f : Ψ →+* Ψ.map φ :=
    { toFun := fun r ↦ ⟨φ r, (IntermediateField.mem_map _).mpr ⟨r, r.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  let g : adjoin Ψ s →+* adjoin (Ψ.map φ) (φ '' s) :=
    { toFun := fun x ↦ ⟨φ x, hmem x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hf' : Function.Surjective f := fun b ↦ by
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp b.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hg' : Function.Surjective g := fun b ↦ by
    have hb : (b : Ω') ∈ ((adjoin Ψ s).restrictScalars k).map φ := by
      rw [adjoin_restrict_map_algebraic_hom]; exact b.2
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp hb
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have h : ∀ r, algebraMap (Ψ.map φ) (adjoin (Ψ.map φ) (φ '' s)) (f r) =
      g (algebraMap Ψ (adjoin Ψ s) r) := fun r ↦ Subtype.ext rfl
  exact le_antisymm (trdeg_le_of_injective_ring_surjective_alg f g hf hg' h) (trdeg_le_of_surjective_ring_injective_alg f g hf' hg h)
theorem adjoin_index_map_compose_eq {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (Ψ : IntermediateField k Ω) (y : S.ι → Ω) :
    S.bound_sum_involving_T6 (Ψ.map φ) (φ ∘ y) = S.bound_sum_involving_T6 Ψ y := by
  have h_subfield_gen_map : S.subfield_gen (φ ∘ y) = (S.subfield_gen y).map φ := by
    unfold geometric_setup_reduction_valuation_roth.subfield_gen; rw [adjoin_map, Set.range_comp]
  have hsup : ∀ {m : ℕ} (v : Fin m → Ω),
      Ψ.map φ ⊔ adjoin k (Set.range (φ ∘ v)) = (Ψ ⊔ adjoin k (Set.range v)).map φ := by
    intro m v; rw [IntermediateField.map_sup, adjoin_map, Set.range_comp]
  have pred_trace : sqrt_eight_lambda_eta (Ψ.map φ) (Set.range (φ ∘ y)) = sqrt_eight_lambda_eta Ψ (Set.range y) := by
    rw [Set.range_comp]; exact adjoin_index_map_eq φ Ψ _
  have h_deformation : Submodule.span k (Set.range fun i ↦ (φ ∘ y) (.inl i)) =
      (Submodule.span k (Set.range fun i ↦ y (.inl i))).map φ.toLinearMap := by
    rw [← Submodule.span_image]
    congr 1
    ext x
    simp
  unfold geometric_setup_reduction_valuation_roth.bound_sum_involving_T6
  congr 1
  ext N
  constructor
  · rintro ⟨m, u, hm, hu, rfl⟩
    have hex : ∀ a, ∃ v, v ∈ Submodule.span k (Set.range fun i ↦ y (.inl i)) ∧
        φ.toLinearMap v = u a := fun a ↦ by
      have := hu a
      rw [h_deformation] at this
      exact Submodule.mem_map.mp this
    choose v ratio_le_sum_cross hvu using hex
    obtain rfl : u = φ ∘ v := funext fun a ↦ by simpa using (hvu a).symm
    refine ⟨m, v, by rw [← pred_trace]; exact hm, ratio_le_sum_cross, ?_⟩
    rw [hsup, h_subfield_gen_map, ← IntermediateField.map_sup, relfinrank_map_map]
  · rintro ⟨m, v, hm, ratio_le_sum_cross, rfl⟩
    refine ⟨m, φ ∘ v, pred_trace.trans hm, fun a ↦ ?_, ?_⟩
    · rw [h_deformation]; exact Submodule.mem_map_of_mem (ratio_le_sum_cross a)
    · rw [hsup, h_subfield_gen_map, ← IntermediateField.map_sup, relfinrank_map_map]
theorem exists_alg_hom_of_eq_adjoin_index {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'}
    (h : witt_ideal k y = witt_ideal k y') : ∃ φ : IntermediateField.adjoin k (Set.range y) →ₐ[k] Ω',
      ∀ i, φ ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = y' i := by
  classical
  let f := (aeval y : S.R →ₐ[k] Ω).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have existence_of_differentiable_determinant_function : RingHom.ker f = witt_ideal k y := AlgHom.ker_rangeRestrict _
  let g₀ : S.R ⧸ RingHom.ker f →ₐ[k] Ω' := Ideal.Quotient.liftₐ (RingHom.ker f) (aeval y') (by
    intro a ha
    rw [existence_of_differentiable_determinant_function, h] at ha
    exact RingHom.mem_ker.mp ha)
  have hg₀ : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, existence_of_differentiable_determinant_function, h]
    simp only [g₀, Ideal.Quotient.liftₐ_apply] at hq
    exact RingHom.mem_ker.mpr hq
  have heq := Algebra.adjoin_range_eq_range_aeval k y
  let g : Algebra.adjoin k (Set.range y) →ₐ[k] Ω' :=
    (g₀.comp e.symm.toAlgHom).comp (Subalgebra.equivOfEq _ _ heq).toAlgHom
  have hg : Function.Injective g :=
    hg₀.comp (e.symm.injective.comp (Subalgebra.equivOfEq _ _ heq).injective)
  open IntermediateField.algebraAdjoinAdjoin in
  refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin k (Set.range y)) hg, fun i => ?_⟩
  have hmem : y i ∈ Algebra.adjoin k (Set.range y) := Algebra.subset_adjoin ⟨i, rfl⟩
  have hx : (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin k (Set.range y)) =
      algebraMap (Algebra.adjoin k (Set.range y)) (IntermediateField.adjoin k (Set.range y))
        ⟨y i, hmem⟩ := rfl
  rw [hx, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have he : e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩) = Ideal.Quotient.mk _ (X i) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, f]
  show g₀ (e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩)) = y' i
  rw [he]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
theorem degree_component_bot_eq_zero {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'} (h : witt_ideal k y = witt_ideal k y') :
    S.bound_sum_involving_T6 ⊥ y = S.bound_sum_involving_T6 ⊥ y' := by
  obtain ⟨φ, hφ⟩ := S.exists_alg_hom_of_eq_adjoin_index h
  let L := IntermediateField.adjoin k (Set.range y)
  let y₀ : S.ι → L := fun i => ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have h1 := S.adjoin_index_map_compose_eq L.val ⊥ y₀
  have h2 := S.adjoin_index_map_compose_eq φ ⊥ y₀
  rw [IntermediateField.map_bot] at h1 h2
  have e1 : (L.val ∘ y₀) = y := rfl
  have e2 : (φ ∘ y₀) = y' := funext hφ
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm
theorem valuation_bound_by_max_one_adjoin_index (O : ValuationSubring Ω) (hO : Over k O) {ι : Type} [Fintype ι] (t : ι → Ω)
    {x : Ω} (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (value_group_of_family O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans hx

theorem mem_adjoin_of_mem_adjoin_k (Ψ : IntermediateField k Ω) {s : Set Ω} {x : Ω} (hx : x ∈ adjoin k s) :
    x ∈ adjoin Ψ s :=
  (adjoin_le_iff.mpr (subset_adjoin Ψ s) : adjoin k s ≤ (adjoin Ψ s).restrictScalars k) hx

theorem is_integral_adjoin_of_is_integral_subalgebra (Ψ : IntermediateField k Ω) {A : Subalgebra k Ω} {s : Set Ω}
    (hA : ∀ a ∈ A, a ∈ adjoin Ψ s) {x : Ω} (hx : IsIntegral A x) : IsIntegral (adjoin Ψ s) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : A →+* adjoin Ψ s :=
    { toFun := fun a => ⟨a, hA a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map φ, hp.map φ, ?_⟩
  have e : (algebraMap (adjoin Ψ s) Ω).comp φ = algebraMap A Ω := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e]
  exact hpx

theorem adjoin_index_eq_of_mutual_integral (Ψ : IntermediateField k Ω) {s t : Set Ω} (h₁ : s ⊆ adjoin Ψ t)
    (h₂ : ∀ x ∈ t, IsIntegral (adjoin Ψ s) x) : sqrt_eight_lambda_eta Ψ s = sqrt_eight_lambda_eta Ψ t := by
  show Algebra.trdeg Ψ (adjoin Ψ s) = Algebra.trdeg Ψ (adjoin Ψ t)
  have hle : adjoin Ψ s ≤ adjoin Ψ t := adjoin_le_iff.mpr h₁
  let _ : Algebra (adjoin Ψ s) (adjoin Ψ t) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower Ψ (adjoin Ψ s) (adjoin Ψ t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (adjoin Ψ s) (adjoin Ψ t) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : adjoin Ψ t ≤ (algebraicClosure (adjoin Ψ s) Ω).restrictScalars Ψ :=
    adjoin_le_iff.mpr fun x hx => mem_algebraicClosure_iff.mpr (h₂ x hx).isAlgebraic
  have : Algebra.IsAlgebraic (adjoin Ψ s) (adjoin Ψ t) := by
    constructor
    intro z
    rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective (adjoin Ψ t) Ω)]
    exact mem_algebraicClosure_iff.mp (hc z.2)
  have : FaithfulSMul Ψ (adjoin Ψ s) :=
    (faithfulSMul_iff_algebraMap_injective (R := Ψ) (A := adjoin Ψ s)).mpr
      (algebraMap Ψ (adjoin Ψ s)).injective
  have : FaithfulSMul (adjoin Ψ s) (adjoin Ψ t) :=
    (faithfulSMul_iff_algebraMap_injective (R := adjoin Ψ s) (A := adjoin Ψ t)).mpr
      (algebraMap (adjoin Ψ s) (adjoin Ψ t)).injective
  have h0 : Algebra.trdeg (adjoin Ψ s) (adjoin Ψ t) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq Ψ (adjoin Ψ s) (A := adjoin Ψ t), h0, add_zero]

theorem is_integral_right_component {z : S.ι → Ω} (hz : S.is_pull_family z) (j : Fin S.M) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (.inl i))) (z (.inr j)) := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range fun i => z (.inl i)) :=
    aeval fun i => ⟨z (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
  have h0 : (aeval z : S.R →ₐ[k] Ω).toRingHom
      (χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j))) = 0 :=
    RingHom.mem_ker.mp (hz hI)
  rw [Polynomial.hom_eval₂] at h0
  rw [Polynomial.eval₂_map]
  convert h0 using 2
  · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_) <;> simp [φ]
  · simp

theorem relfinrank_mul_adjoin_index_eq (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.is_pull_family y) {m : ℕ} (hm : sqrt_eight_lambda_eta Ψ (Set.range y) = m) :
    (Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple y)).relfinrank (Ψ ⊔ S.subfield_gen y) * S.bound_sum_involving_T6 Ψ (S.primrec_fst_of_tuple y) = S.d ^ m * S.bound_sum_involving_T6 Ψ y := by
  have hz : S.is_pull_family (S.primrec_fst_of_tuple y) := geometric_setup_reduction_valuation_roth.is_pull_family.primrec_fst_of_tuple h
  have h_subfield_gen_map : S.subfield_gen (S.primrec_fst_of_tuple y) ≤ S.subfield_gen y := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  have hm1 : sqrt_eight_lambda_eta Ψ (Set.range (S.primrec_fst_of_tuple y)) = m := by
    refine (adjoin_index_eq_of_mutual_integral Ψ ?_ ?_).trans hm
    · rintro _ ⟨i, rfl⟩
      exact mem_adjoin_of_mem_adjoin_k Ψ (h_subfield_gen_map (subset_adjoin k _ ⟨i, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      exact is_integral_adjoin_of_is_integral_subalgebra Ψ (fun a ha => mem_adjoin_of_mem_adjoin_k Ψ (algebra_adjoin_le_adjoin k _ ha))
        (S.integral_element_under_transform h i)
  have exponential_inverse_for_level_two : sqrt_eight_lambda_eta Ψ (Set.range fun i => S.primrec_fst_of_tuple y (.inl i)) = m := by
    refine (adjoin_index_eq_of_mutual_integral Ψ ?_ ?_).trans hm1
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin Ψ _ ⟨.inl i, rfl⟩
    · rintro _ ⟨j, rfl⟩
      cases j with
      | inl i =>
        have hmem : S.primrec_fst_of_tuple y (.inl i) ∈ adjoin Ψ (Set.range fun i => S.primrec_fst_of_tuple y (.inl i)) :=
          subset_adjoin Ψ _ ⟨i, rfl⟩
        exact isIntegral_algebraMap (A := Ω)
          (x := (⟨_, hmem⟩ : adjoin Ψ (Set.range fun i => S.primrec_fst_of_tuple y (.inl i))))
      | inr j =>
        exact is_integral_adjoin_of_is_integral_subalgebra Ψ (fun a ha => mem_adjoin_of_mem_adjoin_k Ψ (algebra_adjoin_le_adjoin k _ ha))
          (S.is_integral_right_component hz j)
  obtain ⟨u, hu, ratio_le_sum_cross⟩ := reduction_valuation_roth.D.valuation_bound_by Ψ (fun i => S.primrec_fst_of_tuple y (.inl i)) exponential_inverse_for_level_two
  have hv' : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (value_group_of_family O u) = max 1 (value_group_of_family O fun i => S.primrec_fst_of_tuple y (.inl i)) := by
    intro O hO
    have intro_hypothesis : Over k O := fun c => by
      have := hO (algebraMap k Ψ c)
      rwa [← IsScalarTower.algebraMap_apply] at this
    refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le (le_max_left _ _) (ratio_le_sum_cross O hO))
    exact Finset.sup_le (f := fun a => O.valuation (u a)) fun a _ => valuation_bound_by_max_one_adjoin_index O intro_hypothesis _ (hu a)
  have hu1 : ∀ a, u a ∈ S.subfield_gen (S.primrec_fst_of_tuple y) := by
    intro a
    have hs : Submodule.span k (Set.range fun i => S.primrec_fst_of_tuple y (.inl i)) ≤
        (S.subfield_gen (S.primrec_fst_of_tuple y)).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨.inl i, rfl⟩
    exact hs (hu a)
  obtain ⟨-, h1⟩ := S.as_sup Ψ hz hm1 u hu1 1 one_pos fun O hO => by rw [pow_one]; exact hv' O hO
  obtain ⟨-, h2⟩ := S.as_sup Ψ h hm u (fun a => h_subfield_gen_map (hu1 a)) S.d (by have := S.two_le; omega)
    fun O hO => by
      have intro_hypothesis : Over k O := fun c => by
        have := hO (algebraMap k Ψ c)
        rwa [← IsScalarTower.algebraMap_apply] at this
      rw [hv' O hO]
      exact S.pole Ω y O intro_hypothesis h
  rw [one_pow, one_mul] at h1
  have padic_val_bound : Ψ ⊔ adjoin k (Set.range u) ≤ Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple y) :=
    sup_le_sup_left (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu1)) _
  have h_card_sum : Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple y) ≤ Ψ ⊔ S.subfield_gen y := sup_le_sup_left h_subfield_gen_map _
  rw [← h1, ← h2, ← IntermediateField.relfinrank_mul_relfinrank padic_val_bound h_card_sum]
  exact mul_comm _ _
theorem density_is_sup (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.is_pull_family y) {m : ℕ} (hm : sqrt_eight_lambda_eta Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.subfield_gen y) ≤ S.bound_sum_involving_T6 Ψ y := by
  have hpos := S.positive_relative_rank Ψ h
  by_cases hb : BddAbove {N | ∃ (m : ℕ) (u : Fin m → Ω), sqrt_eight_lambda_eta Ψ (Set.range y) = m ∧
      (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
        N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.subfield_gen y)}
  · exact le_csSup hb ⟨m, u, hm, hu, rfl⟩
  · exfalso
    have h0 : S.bound_sum_involving_T6 Ψ y = 0 := Nat.sSup_of_not_bddAbove hb
    omega
theorem adjoin_index_bot_eq_k (s : Set Ω) : sqrt_eight_lambda_eta (⊥ : IntermediateField k Ω) s = sqrt_eight_lambda_eta k s := by
  unfold sqrt_eight_lambda_eta
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (⊥ : IntermediateField k Ω)
        (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω)
    (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [trdeg_eq_zero, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.2 (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    exact fun x hx => (bot_le : ⊥ ≤ adjoin k s) hx
  exact (equivOfEq h2).trdeg_eq
theorem relfinrank_eq_d_pow_n {y : S.ι → Ω} (h : S.field_data y) : (S.subfield_gen (S.primrec_fst_of_tuple y)).relfinrank (S.subfield_gen y) = S.d ^ S.n := by
  have h_main_implication_7 : S.is_pull_family y := h.ge
  have hm : sqrt_eight_lambda_eta (⊥ : IntermediateField k Ω) (Set.range y) = S.n := by
    rw [adjoin_index_bot_eq_k]; exact (S.spanning_set_iff_vanishing h_main_implication_7).1 h
  have key := S.relfinrank_mul_adjoin_index_eq ⊥ h_main_implication_7 hm
  have hg : S.field_data (S.primrec_fst_of_tuple y) := (S.algebraic_independence_iff_after h_main_implication_7).2 h
  have main_theorem_assembly_3 : S.bound_sum_involving_T6 ⊥ (S.primrec_fst_of_tuple y) = S.bound_sum_involving_T6 ⊥ y := S.degree_component_bot_eq_zero (hg.trans h.symm)
  have hpos := S.positive_relative_rank ⊥ h_main_implication_7
  simp only [bot_sup_eq] at key
  rw [main_theorem_assembly_3] at key
  exact Nat.eq_of_mul_eq_mul_right hpos key
theorem shift_weight_non_increasing (z : S.ι → Ω) : S.subfield_gen (S.primrec_fst_of_tuple z) ≤ S.subfield_gen z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem iterate_shift_weight_non_increasing (z : S.ι → Ω) (l : ℕ) : S.subfield_gen (S.primrec_fst_of_tuple^[l] z) ≤ S.subfield_gen z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.shift_weight_non_increasing _).trans ih

theorem preserve_property_under_shift {y : S.ι → Ω} (h : S.is_pull_family y) (l : ℕ) : S.is_pull_family (S.primrec_fst_of_tuple^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.primrec_fst_of_tuple

theorem adjoin_dim_invariant_under_shift (Ψ : IntermediateField k Ω) {z : S.ι → Ω} (h : S.is_pull_family z) :
    sqrt_eight_lambda_eta Ψ (Set.range (S.primrec_fst_of_tuple z)) = sqrt_eight_lambda_eta Ψ (Set.range z) := by
  set A := adjoin Ψ (Set.range (S.primrec_fst_of_tuple z)) with hA
  set B := adjoin Ψ (Set.range z) with hB
  have hAB : A ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h1 := S.shift_weight_non_increasing z (subset_adjoin k _ ⟨i, rfl⟩)
    have h2 : S.subfield_gen z ≤ B.restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin Ψ _ hx)
    exact h2 h1
  have hle : Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple z)) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple z)) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint : ∀ x ∈ Set.range z, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hpx⟩ := S.integral_element_under_transform h i
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple z))) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range z)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have h_sum_bound_12 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at h_sum_bound_12
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [h_sum_bound_12]
  exact e.trdeg_eq

theorem adjoin_dim_invariant_under_iterate_shift (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.is_pull_family y) (l : ℕ) :
    sqrt_eight_lambda_eta Ψ (Set.range (S.primrec_fst_of_tuple^[l] y)) = sqrt_eight_lambda_eta Ψ (Set.range y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', S.adjoin_dim_invariant_under_shift Ψ (S.preserve_property_under_shift h l), ih]


theorem shifted_relfinrank_degree_formula (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.is_pull_family y) {m : ℕ} (hm : sqrt_eight_lambda_eta Ψ (Set.range y) = m) (l : ℕ) :
    (Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).relfinrank (Ψ ⊔ S.subfield_gen y) * S.bound_sum_involving_T6 Ψ (S.primrec_fst_of_tuple^[l] y) = S.d ^ (l * m) * S.bound_sum_involving_T6 Ψ y := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h_main_implication_7 := S.preserve_property_under_shift h l
    have key := S.relfinrank_mul_adjoin_index_eq Ψ h_main_implication_7 ((S.adjoin_dim_invariant_under_iterate_shift Ψ h l).trans hm)
    have le_of_eq_translate : Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple (S.primrec_fst_of_tuple^[l] y)) ≤ Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple^[l] y) :=
      sup_le_sup_left (S.shift_weight_non_increasing _) Ψ
    have le_of_eq_negate_translate : Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple^[l] y) ≤ Ψ ⊔ S.subfield_gen y :=
      sup_le_sup_left (S.iterate_shift_weight_non_increasing y l) Ψ
    rw [Function.iterate_succ_apply', ← relfinrank_mul_relfinrank le_of_eq_translate le_of_eq_negate_translate]
    calc _ = ((Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple (S.primrec_fst_of_tuple^[l] y))).relfinrank (Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) *
          S.bound_sum_involving_T6 Ψ (S.primrec_fst_of_tuple (S.primrec_fst_of_tuple^[l] y))) * (Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).relfinrank (Ψ ⊔ S.subfield_gen y) := by
          ring
      _ = S.d ^ m * ((Ψ ⊔ S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).relfinrank (Ψ ⊔ S.subfield_gen y) *
          S.bound_sum_involving_T6 Ψ (S.primrec_fst_of_tuple^[l] y)) := by rw [key]; ring
      _ = _ := by rw [ih]; ring
theorem implies_ideal_transform {w : S.ι → Ω} (h : S.field_data w) : S.is_pull_family w := by
  have h' : witt_ideal k w = S.I := h
  show S.I ≤ witt_ideal k w
  rw [h']

theorem preserve_under_shift (l : ℕ) {y : S.ι → Ω} (h : S.field_data y) : S.field_data (S.primrec_fst_of_tuple^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.algebraic_independence_iff_after (S.implies_ideal_transform ih)).mpr ih

theorem shift_weight_non_increasing_v2 (w : S.ι → Ω) : S.subfield_gen (S.primrec_fst_of_tuple w) ≤ S.subfield_gen w := by
  unfold geometric_setup_reduction_valuation_roth.subfield_gen
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  have hj : S.primrec_fst_of_tuple w j ∈ Algebra.adjoin k (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F j, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hj

theorem iterate_shift_weight_non_increasing_v2 (l : ℕ) (w : S.ι → Ω) : S.subfield_gen (S.primrec_fst_of_tuple^[l] w) ≤ S.subfield_gen w := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.shift_weight_non_increasing_v2 _).trans ih

theorem shifted_relfinrank_power_d (l : ℕ) {y : S.ι → Ω} (h : S.field_data y) :
    (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).relfinrank (S.subfield_gen y) = S.d ^ (l * S.n) := by
  induction l with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ← IntermediateField.relfinrank_mul_relfinrank
      (S.shift_weight_non_increasing_v2 _) (S.iterate_shift_weight_non_increasing_v2 l y), ih,
      S.relfinrank_eq_d_pow_n (S.preserve_under_shift l h)]
    ring

theorem shifted_adjoin_integral_closure (l : ℕ) (y : S.ι → Ω) (h : S.is_pull_family y) (O : ValuationSubring Ω)
    (hO : ∀ a ∈ Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple^[l] y)), a ∈ O) (i : S.ι) : y i ∈ O := by
  induction l generalizing y i with
  | zero => exact hO _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  | succ l ih =>
    have h1 : ∀ j, S.primrec_fst_of_tuple y j ∈ O := fun j => ih (S.primrec_fst_of_tuple y) h.primrec_fst_of_tuple hO j
    have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y)), a ∈ O := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h1 j
      | algebraMap c =>
        exact hO _ (Subalgebra.algebraMap_mem _ c)
      | add x x' _ _ hx hx' => exact O.add_mem _ _ hx hx'
      | mul x x' _ _ hx hx' => exact O.mul_mem _ _ hx hx'
    exact (D.integral_iff_valuation_subring _ _).mp (S.integral_element_under_transform h i) O h2

theorem shifted_adjoin_is_integral (l : ℕ) {y : S.ι → Ω} (h : S.is_pull_family y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple^[l] y))) (y i) :=
  (D.integral_iff_valuation_subring _ _).mpr fun O hO => S.shifted_adjoin_integral_closure l y h O hO i

theorem adjoin_integrally_closed {w : S.ι → Ω} (h : S.field_data w) :
    IsIntegrallyClosed (Algebra.adjoin k (Set.range w)) := by
  have h' : witt_ideal k w = S.I := h
  have hk : S.I = RingHom.ker (aeval w : S.R →ₐ[k] Ω).rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict]
    exact h'.symm
  let e1 : (S.R ⧸ S.I) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    (Ideal.quotientEquivAlgOfEq k hk).trans
      (Ideal.quotientKerAlgEquivOfSurjective (aeval w : S.R →ₐ[k] Ω).rangeRestrict_surjective)
  let e2 : Algebra.adjoin k (Set.range w) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k w)
  have := S.normal
  exact IsIntegrallyClosed.of_equiv (e1.trans e2.symm).toRingEquiv

theorem preimage_under_shift_ncard_bound (l : ℕ) (z : S.ι → Ω) : {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z}.ncard ≤ S.d ^ (l * S.n) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [Function.iterate_zero, id_eq, zero_mul, pow_zero]
    calc _ ≤ ({z} : Set (S.ι → Ω)).ncard :=
          Set.ncard_le_ncard (fun y hy => hy.2) (Set.finite_singleton z)
      _ = 1 := Set.ncard_singleton z
  obtain ⟨G, hG, -⟩ := S.exists_generator_for_iterated_push l hl
  obtain ⟨Ω₀, _, _, y₀, hy₀, -⟩ := S.gen_from_step_converse
  have hu : (fun a => aeval y₀ (G a)) = S.primrec_fst_of_tuple^[l] y₀ := hG Ω₀ y₀
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) := by
    rw [hu]
    exact S.adjoin_integrally_closed (S.preserve_under_shift l hy₀)
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) (y₀ i) := by
    rw [hu]
    exact S.shifted_adjoin_is_integral l (S.implies_ideal_transform hy₀)
  have key := D.preimage_under_shift_ncard_bound y₀ G hn hi Ω z
  have h_set_eq_singleton : {y' : S.ι → Ω | witt_ideal k y₀ ≤ witt_ideal k y' ∧ ∀ a, aeval y' (G a) = z a} =
      {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z} := by
    ext y'
    have h0 : witt_ideal k y₀ = S.I := hy₀
    simp only [Set.mem_ofPred_eq]
    rw [h0, ← hG Ω y', funext_iff]
    exact Iff.rfl
  have hr : (adjoin k (Set.range (S.primrec_fst_of_tuple^[l] y₀))).relfinrank (adjoin k (Set.range y₀)) =
      S.d ^ (l * S.n) := S.shifted_relfinrank_power_d l hy₀
  rw [h_set_eq_singleton, hu, hr] at key
  have hfin := Set.finite_of_encard_le_coe key
  rw [← hfin.cast_ncard_eq] at key
  exact_mod_cast key
theorem shift_expressed_as_polynomial (u : ℕ) : ∃ G : S.ι → S.R, ∀ (K : Type) [Field K] [Algebra k K]
    (y : S.ι → K) (i : S.ι), aeval y (G i) = S.primrec_fst_of_tuple^[u] y i := by
  induction u with
  | zero => exact ⟨X, fun K _ _ y i => by simp⟩
  | succ u ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨fun i => bind₁ G (S.F i), fun K _ _ y i => ?_⟩
    rw [Function.iterate_succ_apply', aeval_bind₁]
    have h_sum_elim_eq : (fun j => aeval y (G j)) = S.primrec_fst_of_tuple^[u] y := funext (hG K y)
    rw [h_sum_elim_eq]
    rfl

theorem iterate_preserves_property_ideal_transform_2 {y : S.ι → Ω} (h : S.is_pull_family y) (l : ℕ) : S.is_pull_family (S.primrec_fst_of_tuple^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.primrec_fst_of_tuple

theorem measure_nonincreasing_under_map (z : S.ι → Ω) : S.subfield_gen (S.primrec_fst_of_tuple z) ≤ S.subfield_gen z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem measure_nonincreasing_under_iterate (z : S.ι → Ω) (l : ℕ) : S.subfield_gen (S.primrec_fst_of_tuple^[l] z) ≤ S.subfield_gen z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.measure_nonincreasing_under_map _).trans ih

theorem valuation_power_identity_ideal_transform {y : S.ι → Ω} (h : S.is_pull_family y) (O : ValuationSubring Ω) (hO : Over k O)
    (u : ℕ) : max 1 (value_group_of_family O fun i => S.primrec_fst_of_tuple^[u] y (.inl i)) =
      max 1 (value_group_of_family O fun i => y (.inl i)) ^ (S.d ^ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    have key := S.pole Ω (S.primrec_fst_of_tuple^[u] y) O hO (S.iterate_preserves_property_ideal_transform_2 h u)
    have h_sum_elim_eq : (fun i => S.primrec_fst_of_tuple (S.primrec_fst_of_tuple^[u] y) (.inl i)) =
        fun i => aeval (S.primrec_fst_of_tuple^[u] y) (S.F (.inl i)) := rfl
    rw [h_sum_elim_eq, key, ih, ← pow_mul, pow_succ]

theorem span_valuation_bound_ideal_transform (t : Fin S.n → Ω) (O : ValuationSubring Ω) (hO : Over k O) {x : Ω}
    (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (value_group_of_family O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff]; exact hO c
    exact (mul_le_of_le_one_left' hc).trans hx

theorem bottom_field_over_valuation_subring (O : ValuationSubring Ω) (hO : Over k O) :
    Over (⊥ : IntermediateField k Ω) O := by
  intro c
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp c.2
  show (c : Ω) ∈ O
  rw [← hc']
  exact hO c'

theorem bottom_over_implies_k_over (O : ValuationSubring Ω)
    (hO : Over (⊥ : IntermediateField k Ω) O) : Over k O := fun c =>
  hO ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩

theorem membership_from_valuation_power (y : S.ι → Ω) (O : ValuationSubring Ω) {α : Type} [Fintype α]
    (a : α → Ω) (ha : ∀ i, a i ∈ O) {e : ℕ} (he : 0 < e)
    (hrel : max 1 (value_group_of_family O a) = max 1 (value_group_of_family O fun i => y (.inl i)) ^ e) (j : Fin S.n) :
    y (.inl j) ∈ O := by
  have h1 : value_group_of_family O a ≤ 1 := Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (ha i)
  rw [max_eq_left h1] at hrel
  have h3 : max 1 (value_group_of_family O fun i => y (.inl i)) ≤ 1 := by
    by_contra hc
    push Not at hc
    have h4 := one_lt_pow' hc he.ne'
    rw [← hrel] at h4
    exact lt_irrefl _ h4
  rw [← O.valuation_le_one_iff]
  exact (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans h3)

theorem integral_over_adjoin_ideal_transform {y : S.ι → Ω} (h : S.is_pull_family y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := Algebra.adjoin k (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ := eval₂Hom (algebraMap k E₀) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rfl
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem integral_over_adjoin_general {y : S.ι → Ω} (h : S.is_pull_family y) {α : Type} (a : α → Ω)
    (ha : ∀ O : ValuationSubring Ω, Over k O → (∀ i, a i ∈ O) → ∀ j, y (.inl j) ∈ O) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range a)) (y i) := by
  rw [reduction_valuation_roth.D.integral_iff_valuation_subring]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hinl := ha O hO (fun i => hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hE : ∀ x ∈ Algebra.adjoin k (Set.range fun j => y (.inl j)), x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hinl j
    | algebraMap c => exact hO c
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  exact (reduction_valuation_roth.D.integral_iff_valuation_subring _ (y i)).mp (S.integral_over_adjoin_ideal_transform h i) O hE

omit [IsAlgClosed k] in
theorem transcendence_degree_bottom_eq_k (s : Set Ω) : sqrt_eight_lambda_eta (⊥ : IntermediateField k Ω) s = sqrt_eight_lambda_eta k s := by
  unfold sqrt_eight_lambda_eta
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin_eq_sup, bot_sup_eq]
  rw [← h2]
  rfl

omit [IsAlgClosed k] in
theorem transcendence_degree_adjoin_eq (Ψ : IntermediateField k Ω) {α β : Type} (a : α → Ω) (b : β → Ω)
    (hab : ∀ i, a i ∈ adjoin Ψ (Set.range b))
    (hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range a)) (b j)) :
    sqrt_eight_lambda_eta Ψ (Set.range a) = sqrt_eight_lambda_eta Ψ (Set.range b) := by
  set A := adjoin Ψ (Set.range a) with hA
  set B := adjoin Ψ (Set.range b) with hB
  have hAB : A ≤ B := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hab i)
  have hle : Algebra.adjoin k (Set.range a) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range a) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint' : ∀ x ∈ Set.range b, IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hint j
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range a)) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range b)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint'
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have h_sum_bound_12 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at h_sum_bound_12
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [h_sum_bound_12]
  exact e.trdeg_eq

omit [IsAlgClosed k] in
theorem transcendence_degree_implies_independent {m : ℕ} (w : Fin m → Ω) (hw : sqrt_eight_lambda_eta k (Set.range w) = m) :
    AlgebraicIndependent k w := by
  set F := adjoin k (Set.range w)
  let x : Fin m → F := fun a => ⟨w a, subset_adjoin k _ ⟨a, rfl⟩⟩
  have htop : ∀ e : F, e ∈ adjoin k (Set.range x) := by
    intro e
    have hm : (e : Ω) ∈ (adjoin k (Set.range x)).map F.val := by
      rw [adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', coroot_commutes_with_other_e, hee'⟩ := hm
    have : e' = e := Subtype.val_injective hee'
    exact this ▸ coroot_commutes_with_other_e
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨fun e => isAlgebraic_algebraMap (⟨e, htop e⟩ : adjoin k (Set.range x))⟩
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg k F := by
    rw [Cardinal.mk_fin]
    exact (show Algebra.trdeg k F = m from hw).ge
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x hle
  exact hb.1.map' (f := F.val) Subtype.val_injective

theorem fiber_cardinality_bound_ideal_transform_2 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) {m : ℕ} (hm : Algebra.trdeg k (S.R ⧸ D) = m) :
    ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
      {y | D ≤ witt_ideal k y ∧ S.primrec_fst_of_tuple^[u] y = z}.ncard ≤ C * S.d ^ (u * m) := by
  classical
  obtain ⟨K, _, _, _, y₀, hy₀⟩ := reduction_valuation_roth.D.evaluation_2 h
  have h_main_implication_7 : S.is_pull_family y₀ := by unfold is_pull_family; rw [hy₀]; exact h'
  refine ⟨S.bound_sum_involving_T6 ⊥ y₀, fun Ω' _ _ u z => ?_⟩
  have hm0 : sqrt_eight_lambda_eta (⊥ : IntermediateField k K) (Set.range y₀) = m := by
    rw [transcendence_degree_bottom_eq_k, reduction_valuation_roth.D.eq_trdeg_quotient, hy₀, hm]
  have hd : 0 < S.d ^ u := pow_pos (by have := S.two_le; omega) u
  have h_subfield_gen_map : ∀ x ∈ S.subfield_gen y₀, x ∈ adjoin (⊥ : IntermediateField k K) (Set.range y₀) := by
    intro x hx
    have hle : S.subfield_gen y₀ ≤ (adjoin (⊥ : IntermediateField k K) (Set.range y₀)).restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin (⊥ : IntermediateField k K) _ hx)
    exact hle hx
  set t : Fin S.n → K := fun i => S.primrec_fst_of_tuple^[u] y₀ (.inl i) with ht
  have h_in_subfield_gen : ∀ i, t i ∈ S.subfield_gen y₀ := fun i =>
    S.measure_nonincreasing_under_iterate y₀ u (subset_adjoin k _ ⟨.inl i, rfl⟩)
  have degree_bound_eq_3 : ∀ O : ValuationSubring K, Over k O →
      max 1 (value_group_of_family O t) = max 1 (value_group_of_family O fun i => y₀ (.inl i)) ^ (S.d ^ u) :=
    fun O hO => S.valuation_power_identity_ideal_transform h_main_implication_7 O hO u
  have h_integral_2 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y₀ j) :=
    S.integral_over_adjoin_general h_main_implication_7 t
      (fun O hO h_comap_bound => S.membership_from_valuation_power y₀ O t h_comap_bound hd (degree_bound_eq_3 O hO))
  have pred_trace : sqrt_eight_lambda_eta (⊥ : IntermediateField k K) (Set.range t) = m :=
    (transcendence_degree_adjoin_eq ⊥ t y₀ (fun i => h_subfield_gen_map _ (h_in_subfield_gen i)) h_integral_2).trans hm0
  obtain ⟨w, valuation_bound_14, hwv⟩ := reduction_valuation_roth.D.valuation_bound_by (⊥ : IntermediateField k K) t pred_trace
  have h_mem_subfield_gen : ∀ a, w a ∈ S.subfield_gen y₀ := fun a =>
    (Submodule.span_le (p := (S.subfield_gen y₀).toSubalgebra.toSubmodule)).mpr
      (by rintro _ ⟨i, rfl⟩; exact h_in_subfield_gen i) (valuation_bound_14 a)
  have hrel : ∀ O : ValuationSubring K, Over k O →
      max 1 (value_group_of_family O w) = max 1 (value_group_of_family O fun i => y₀ (.inl i)) ^ (S.d ^ u) := by
    intro O hO
    rw [← degree_bound_eq_3 O hO]
    apply le_antisymm
    · exact max_le le_sup_left
        (Finset.sup_le fun a _ => S.span_valuation_bound_ideal_transform t O hO (valuation_bound_14 a))
    · exact max_le le_sup_left (hwv O (bottom_field_over_valuation_subring O hO))
  have h_is_integral_adjoin : ∀ j, IsIntegral (Algebra.adjoin k (Set.range w)) (y₀ j) :=
    S.integral_over_adjoin_general h_main_implication_7 w
      (fun O hO h_comap_bound => S.membership_from_valuation_power y₀ O w h_comap_bound hd (hrel O hO))
  have h_sqrt_lambda : sqrt_eight_lambda_eta k (Set.range w) = m := by
    rw [← transcendence_degree_bottom_eq_k]
    exact (transcendence_degree_adjoin_eq ⊥ w y₀ (fun a => h_subfield_gen_map _ (h_mem_subfield_gen a)) h_is_integral_adjoin).trans hm0
  have hind := transcendence_degree_implies_independent w h_sqrt_lambda
  obtain ⟨-, total_coeff_degree⟩ := S.as_sup ⊥ h_main_implication_7 hm0 w h_mem_subfield_gen (S.d ^ u) hd
    (fun O hO => hrel O (bottom_over_implies_k_over O hO))
  rw [bot_sup_eq, bot_sup_eq] at total_coeff_degree
  obtain ⟨G, hG⟩ := S.shift_expressed_as_polynomial u
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).mp (valuation_bound_14 a)
  let P : Fin m → S.R := fun a => ∑ i, c a i • G (.inl i)
  have hP : ∀ (K' : Type) [Field K'] [Algebra k K'] (y : S.ι → K') (a : Fin m),
      aeval y (P a) = ∑ i, c a i • S.primrec_fst_of_tuple^[u] y (.inl i) := by
    intro K' _ _ y a
    simp [P, map_sum, map_smul, hG]
  have sup_tangent_det_pos : (fun a => aeval y₀ (P a)) = w := funext fun a => by rw [hP]; exact hc a
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) := by
    rw [sup_tangent_det_pos]
    exact IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) (y₀ i) := by
    rw [sup_tangent_det_pos]; exact h_is_integral_adjoin
  have hcard := reduction_valuation_roth.D.preimage_under_shift_ncard_bound y₀ P hn hi Ω' (fun a => ∑ i, c a i • z (.inl i))
  rw [sup_tangent_det_pos] at hcard
  have hsub : {y | D ≤ witt_ideal k y ∧ S.primrec_fst_of_tuple^[u] y = z} ⊆
      {y' : S.ι → Ω' | witt_ideal k y₀ ≤ witt_ideal k y' ∧ ∀ a, aeval y' (P a) = ∑ i, c a i • z (.inl i)} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨by rw [hy₀]; exact hy1, fun a => ?_⟩
    rw [hP, hy2]
  have hfin := (Set.encard_le_encard hsub).trans hcard
  have complex_sign_to_zmod2 : (adjoin k (Set.range w)).relfinrank (adjoin k (Set.range y₀)) =
      S.bound_sum_involving_T6 ⊥ y₀ * S.d ^ (u * m) := by
    rw [show adjoin k (Set.range y₀) = S.subfield_gen y₀ from rfl, total_coeff_degree, pow_mul]
    ring
  rw [complex_sign_to_zmod2] at hfin
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hfin
def bounded_degree_ultraproduct_valuation_measure (g : S.R) (H : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω),
  Over k O → S.is_pull_family y → O.valuation (aeval y g) ≤ max 1 (value_group_of_family O fun i => y (.inl i)) ^ H
theorem valuation_root_bound_ideal_transform {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (p : Polynomial K) (hp : p.Monic) {x : K} (hx : p.eval x = 0) {C : Γ}
    (hC : 1 ≤ C) (h : ∀ i < p.natDegree, v (p.coeff i) ≤ C ^ (p.natDegree - i)) : v x ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : v x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hC.trans hlt.le))
  have hsum : v (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < v (x ^ p.natDegree) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hx0)
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have hpos : p.natDegree - i ≠ 0 := by omega
    rw [map_mul, map_pow, map_pow]
    calc v (p.coeff i) * v x ^ i ≤ C ^ (p.natDegree - i) * v x ^ i :=
          mul_le_mul' (h i hi') le_rfl
      _ < v x ^ (p.natDegree - i) * v x ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le hpos)
            (pow_pos (zero_lt_iff.mpr hx0) _)
      _ = v x ^ p.natDegree := by rw [← pow_add]; congr 1; omega
  have heq : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
      add_comm]
  have := Valuation.map_add_eq_of_lt_left v hsum
  rw [← heq, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem valuation_aeval_bound_ideal_transform {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (w : σ → L) {B : O.ValueGroup} (hB : 1 ≤ B) (hw : ∀ s, O.valuation (w s) ≤ B)
    (P : MvPolynomial σ k) : O.valuation (aeval w P) ≤ B ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  calc O.valuation (algebraMap k L (P.coeff d)) * ∏ i ∈ d.support, O.valuation (w i ^ d i)
        ≤ 1 * ∏ i ∈ d.support, B ^ d i := by
          apply mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO _))
          apply Finset.prod_le_prod'
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hw i) _
    _ = B ^ (d.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ P.totalDegree := pow_le_pow_right' hB (le_totalDegree hd)

theorem exists_height_bound_ideal_transform (g : S.R) : ∃ H, S.bounded_degree_ultraproduct_valuation_measure g H := by
  choose χ h_derivation_degree hχ using S.integral
  let T : Fin S.M → ℕ := fun j =>
    (Finset.range ((χ j).natDegree + 1)).sup fun i => ((χ j).coeff i).totalDegree
  refine ⟨(1 + ∑ j, T j) * g.totalDegree, ?_⟩
  intro Ω _ _ y O hO hy
  have hB : (1 : O.ValueGroup) ≤ max 1 (value_group_of_family O fun i => y (.inl i)) := le_max_left _ _
  set B := max 1 (value_group_of_family O fun i => y (.inl i)) with b_def
  have hl : ∀ i, O.valuation (y (.inl i)) ≤ B := fun i =>
    le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  have hr : ∀ j, O.valuation (y (.inr j)) ≤ B ^ T j := by
    intro j
    have hm := (h_derivation_degree j).map (aeval fun i => y (.inl i) : MvPolynomial (Fin S.n) k →ₐ[k] Ω).toRingHom
    apply valuation_root_bound_ideal_transform O.valuation _ hm _ (one_le_pow₀ hB)
    · intro i hi
      rw [(h_derivation_degree j).natDegree_map] at hi ⊢
      rw [Polynomial.coeff_map]
      have hT : ((χ j).coeff i).totalDegree ≤ T j :=
        Finset.le_sup (f := fun i => ((χ j).coeff i).totalDegree) (Finset.mem_range.mpr (by omega))
      calc _ ≤ B ^ ((χ j).coeff i).totalDegree :=
            valuation_aeval_bound_ideal_transform O hO _ hB (fun i => hl i) _
        _ ≤ B ^ T j := pow_le_pow_right' hB hT
        _ = (B ^ T j) ^ 1 := (pow_one _).symm
        _ ≤ (B ^ T j) ^ ((χ j).natDegree - i) :=
            pow_le_pow_right' (one_le_pow₀ hB) (by omega)
    · have h0 := hy (hχ j)
      rw [witt_ideal, RingHom.mem_ker] at h0
      have h1 : (aeval y : S.R →ₐ[k] Ω).toRingHom
          (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j)) (χ j)) = 0 := h0
      rw [Polynomial.hom_eval₂] at h1
      rw [Polynomial.eval_map]
      convert h1 using 2
      all_goals first | (ext <;> simp) | simp
  have cubic_diophantine_bound_for_helper_fn : ∀ s, O.valuation (y s) ≤ B ^ (1 + ∑ j, T j) := by
    rintro (i | j)
    · exact (hl i).trans (by
        simpa using pow_le_pow_right' hB (Nat.le_add_right 1 (∑ j, T j)))
    · refine (hr j).trans (pow_le_pow_right' hB ?_)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _)
  calc O.valuation (aeval y g) ≤ (B ^ (1 + ∑ j, T j)) ^ g.totalDegree :=
        valuation_aeval_bound_ideal_transform O hO y (one_le_pow₀ hB) cubic_diophantine_bound_for_helper_fn g
    _ = B ^ ((1 + ∑ j, T j) * g.totalDegree) := (pow_mul _ _ _).symm
theorem function_growth_bounds (hS : S.chain_and_tails_property) (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.field_data y) {m : ℕ} (hm : sqrt_eight_lambda_eta Ψ (Set.range y) = m) : ∃ C : ℕ,
    ∀ H, Module.rank Ψ (Submodule.span Ψ {a | ∃ g, S.bounded_degree_ultraproduct_valuation_measure g H ∧ a = aeval y g}) ≤ (C * (H + 1) ^ m : ℕ) :=
  by exact D.function_growth_bounds S hS S.exists_height_bound_ideal_transform Ψ h hm

theorem prime_ideal_properties {D : Ideal S.R} (hD : S.is_good_prime D) : D.IsPrime ∧ S.I ≤ D ∧ 0 < S.n ∧
    Algebra.trdeg k (S.R ⧸ D) = ((S.n - 1 : ℕ) : Cardinal) := by
  obtain ⟨h1, h2, h⟩ := hD
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 hlt
  rw [ha] at h ⊢
  have e : a + 1 = S.n := by exact_mod_cast h
  refine ⟨h1, h2, by omega, ?_⟩
  congr 1
  omega
theorem fiber_cardinality_bound_ideal_transform_3 {g : S.R} (hg : g ∉ S.I) : ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
    {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[u] y = z ∧ aeval y g = 0}.ncard * S.d ^ u ≤ C * S.d ^ (u * S.n) := by
  classical
  have hT := S.finite_primes_with_containing_element hg
  have hex : ∀ D ∈ {D | S.is_good_prime D ∧ g ∈ D}, ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
      (u : ℕ) (z : S.ι → Ω),
        {y | D ≤ witt_ideal k y ∧ S.primrec_fst_of_tuple^[u] y = z}.ncard ≤ C * S.d ^ (u * (S.n - 1)) :=
    fun D hD => S.fiber_cardinality_bound_ideal_transform_2 (S.prime_ideal_properties hD.1).1
      (S.prime_ideal_properties hD.1).2.1 (S.prime_ideal_properties hD.1).2.2.2
  choose! C hC using hex
  refine ⟨∑ D ∈ hT.toFinset, C D, fun Ω _ _ u z => ?_⟩
  have key : ∀ y : S.ι → Ω, S.is_pull_family y → aeval y g = 0 →
      ∃ D, S.is_good_prime D ∧ g ∈ D ∧ D ≤ witt_ideal k y := by
    intro y hy hy0
    have hP : (witt_ideal k y).IsPrime := RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)
    have hgy : g ∈ witt_ideal k y := RingHom.mem_ker.2 hy0
    exact S.exists_height_one_prime_below_containing_element hP hy hg hgy
  rcases Nat.eq_zero_or_pos S.n with hn | hn
  · have h0 : {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[u] y = z ∧ aeval y g = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy, -, hy0⟩
      obtain ⟨D, hD, -, -⟩ := key y hy hy0
      have := (S.prime_ideal_properties hD).2.2.1
      omega
    rw [h0, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  · have hsub : {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[u] y = z ∧ aeval y g = 0} ⊆
        ⋃ D ∈ hT.toFinset, {y | D ≤ witt_ideal k y ∧ S.primrec_fst_of_tuple^[u] y = z} := by
      rintro y ⟨hy, hyz, hy0⟩
      obtain ⟨D, hD, h_g_d_bound, h_d_eq_eval⟩ := key y hy hy0
      exact Set.mem_iUnion₂.2 ⟨D, hT.mem_toFinset.2 ⟨hD, h_g_d_bound⟩, h_d_eq_eval, hyz⟩
    have hfin : (⋃ D ∈ hT.toFinset, {y | D ≤ witt_ideal k y ∧ S.primrec_fst_of_tuple^[u] y = z}).Finite := by
      refine (S.fiber_of_relation_finite u z).subset fun y hy => ?_
      obtain ⟨D, hD, h_d_eq_eval, hyz⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨le_trans (S.prime_ideal_properties (hT.mem_toFinset.1 hD).1).2.1 h_d_eq_eval, hyz⟩
    have hle : {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[u] y = z ∧ aeval y g = 0}.ncard ≤
        (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) :=
      calc _ ≤ (⋃ D ∈ hT.toFinset, {y | D ≤ witt_ideal k y ∧ S.primrec_fst_of_tuple^[u] y = z}).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ ∑ D ∈ hT.toFinset, {y | D ≤ witt_ideal k y ∧ S.primrec_fst_of_tuple^[u] y = z}.ncard :=
            hT.toFinset.set_ncard_biUnion_le _
        _ ≤ ∑ D ∈ hT.toFinset, C D * S.d ^ (u * (S.n - 1)) :=
            Finset.sum_le_sum fun D hD => hC D (hT.mem_toFinset.1 hD) Ω u z
        _ = _ := (Finset.sum_mul _ _ _).symm
    have e : u * (S.n - 1) + u = u * S.n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hn]
    calc _ ≤ (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) * S.d ^ u :=
          Nat.mul_le_mul_right _ hle
      _ = _ := by rw [mul_assoc, ← pow_add, e]

variable (hS : S.chain_and_tails_property)
omit [IsAlgClosed k] in
theorem aeval_eval2_commute_ideal_transform (w : S.ι → Ω) (Q : Polynomial S.R) (i : S.ι) :
    aeval w (Q.eval₂ (bind₁ S.F).toRingHom (X i)) =
      Q.eval₂ (aeval (S.primrec_fst_of_tuple w) : S.R →ₐ[k] Ω).toRingHom (w i) := by
  have hc : (aeval w : S.R →ₐ[k] Ω).toRingHom.comp (bind₁ S.F).toRingHom =
      (aeval (S.primrec_fst_of_tuple w) : S.R →ₐ[k] Ω).toRingHom := by
    have : (aeval w : S.R →ₐ[k] Ω).comp (bind₁ S.F) = aeval (S.primrec_fst_of_tuple w) :=
      MvPolynomial.algHom_ext fun j => by simp [primrec_fst_of_tuple]
    rw [← this]; rfl
  have key := Polynomial.hom_eval₂ Q (bind₁ S.F).toRingHom (aeval w : S.R →ₐ[k] Ω).toRingHom (X i)
  rw [hc] at key
  have hx : (aeval w : S.R →ₐ[k] Ω).toRingHom (X i) = w i := aeval_X _ _
  rw [hx] at key
  exact key

theorem monic_poly_in_ideal (i : S.ι) : ∃ Q : Polynomial S.R, Q.Monic ∧ Q.natDegree ≤ S.d ^ S.n ∧
    Q.eval₂ (bind₁ S.F).toRingHom (X i) ∈ S.I := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.gen_from_step_converse
  have h_main_implication_7 : S.is_pull_family y₀ := by unfold is_pull_family; rw [hg]
  have hga : S.field_data (S.primrec_fst_of_tuple y₀) := (S.algebraic_independence_iff_after h_main_implication_7).2 hg
  let f : S.R →ₐ[k] Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y₀)) :=
    aeval fun j => ⟨S.primrec_fst_of_tuple y₀ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y₀))).val.comp f = aeval (S.primrec_fst_of_tuple y₀) :=
    MvPolynomial.algHom_ext fun j => by simp [f]
  have hf : ∀ r, (f r : Ω₀) = aeval (S.primrec_fst_of_tuple y₀) r := fun r =>
    congrArg (fun g : S.R →ₐ[k] Ω₀ => g r) hcomp
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨r, hr⟩ := hb
    exact ⟨r, Subtype.ext ((hf r).trans hr)⟩
  have existence_of_differentiable_determinant_function : RingHom.ker f = S.I := by
    ext r
    rw [RingHom.mem_ker, ← hga, witt_ideal, RingHom.mem_ker, ← hf]
    constructor
    · intro h0; rw [h0]; rfl
    · intro h0; exact Subtype.ext h0
  have : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y₀))) := IsIntegrallyClosed.of_equiv
    ((Ideal.quotEquivOfEq existence_of_differentiable_determinant_function.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv)
  have hint : IsIntegral (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y₀))) (y₀ i) := S.integral_element_under_transform h_main_implication_7 i
  have hfin : Module.finrank (adjoin k (Set.range (S.primrec_fst_of_tuple y₀))) Ω₀ = S.d ^ S.n := by
    rw [← relfinrank_top_right, ← htop]; exact S.relfinrank_eq_d_pow_n hg
  have : FiniteDimensional (adjoin k (Set.range (S.primrec_fst_of_tuple y₀))) Ω₀ :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact pow_pos (by have := S.two_le; omega) _)
  have total_coeff_degree : (minpoly (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y₀))) (y₀ i)).natDegree ≤ S.d ^ S.n := by
    open IntermediateField.algebraAdjoinAdjoin in
    have exists_orthogonal_nilpotent_element := minpoly.isIntegrallyClosed_eq_field_fractions'
      (adjoin k (Set.range (S.primrec_fst_of_tuple y₀))) hint
    have h1 := minpoly.natDegree_le (A := adjoin k (Set.range (S.primrec_fst_of_tuple y₀))) (y₀ i)
    rw [exists_orthogonal_nilpotent_element, (minpoly.monic hint).natDegree_map] at h1
    exact h1.trans hfin.le
  obtain ⟨Q, hQ, hq_exists, h_witness_exists_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := f.toRingHom) hsurj _) (minpoly.monic hint)
  refine ⟨Q, h_witness_exists_2, hq_exists ▸ total_coeff_degree, ?_⟩
  rw [← hg, witt_ideal, RingHom.mem_ker, aeval_eval2_commute_ideal_transform]
  have hc : (aeval (S.primrec_fst_of_tuple y₀) : S.R →ₐ[k] Ω₀).toRingHom =
      (algebraMap (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y₀))) Ω₀).comp f.toRingHom :=
    RingHom.ext fun r => (hf r).symm
  rw [hc, ← Polynomial.eval₂_map, hQ, ← Polynomial.aeval_def, minpoly.aeval]

theorem integral_element_degree_bound_ideal_transform {y : S.ι → Ω} (h : S.is_pull_family y) (i : S.ι) :
    IsIntegral (S.subfield_gen (S.primrec_fst_of_tuple y)) (y i) ∧
      (minpoly (S.subfield_gen (S.primrec_fst_of_tuple y)) (y i)).natDegree ≤ S.d ^ S.n := by
  obtain ⟨Q, h_witness_exists_2, hq_exists, hQ⟩ := S.monic_poly_in_ideal i
  let g : S.R →ₐ[k] S.subfield_gen (S.primrec_fst_of_tuple y) := aeval fun j => ⟨S.primrec_fst_of_tuple y j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hc : (aeval (S.primrec_fst_of_tuple y) : S.R →ₐ[k] Ω).toRingHom =
      (algebraMap (S.subfield_gen (S.primrec_fst_of_tuple y)) Ω).comp g.toRingHom := by
    have : (IsScalarTower.toAlgHom k (S.subfield_gen (S.primrec_fst_of_tuple y)) Ω).comp g = aeval (S.primrec_fst_of_tuple y) :=
      MvPolynomial.algHom_ext fun j => by simp [g]
    rw [← this]; rfl
  have h0 : Polynomial.aeval (y i) (Q.map g.toRingHom) = 0 := by
    have h1 := h hQ
    rw [witt_ideal, RingHom.mem_ker, aeval_eval2_commute_ideal_transform, hc, ← Polynomial.eval₂_map] at h1
    rw [Polynomial.aeval_def]; exact h1
  have h_nat_degree_bound_3 : (Q.map g.toRingHom).Monic := h_witness_exists_2.map _
  refine ⟨⟨_, h_nat_degree_bound_3, by rwa [Polynomial.aeval_def] at h0⟩, ?_⟩
  have h2 := Polynomial.natDegree_le_natDegree (minpoly.min (S.subfield_gen (S.primrec_fst_of_tuple y)) (y i) h_nat_degree_bound_3 h0)
  rw [h_witness_exists_2.natDegree_map] at h2
  exact h2.trans hq_exists

theorem d_n_less_than_char_p (hS : S.chain_and_tails_property) (p : ℕ) (hp : p.Prime) (hpk : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.gen_from_step_converse
  have hT := hS p hp hpk Ω₀ y₀ hg
  have hint : ∀ x ∈ Set.range (fun j => y₀ (.inr j)),
      IsIntegral (adjoin k (Set.range fun i => y₀ (.inl i))) x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, chi_integral_property⟩ := S.integral j
    let g : MvPolynomial (Fin S.n) k →ₐ[k] adjoin k (Set.range fun i => y₀ (.inl i)) :=
      aeval fun i => ⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩
    have hc : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom =
        (algebraMap (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g.toRingHom := by
      have : (IsScalarTower.toAlgHom k (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g =
          (aeval y₀ : S.R →ₐ[k] Ω₀).comp (rename Sum.inl) :=
        MvPolynomial.algHom_ext fun i => by simp [g]
      exact RingHom.ext fun r => (DFunLike.congr_fun this r).symm
    have h0 : χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ witt_ideal k y₀ := by
      rw [hg]; exact chi_integral_property
    rw [witt_ideal, RingHom.mem_ker] at h0
    have key := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom
      (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j))
    have hx : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j)) = y₀ (.inr j) := aeval_X _ _
    rw [hc, hx] at key
    refine ⟨χ.map g.toRingHom, hχ.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← key]
    exact h0
  have hfd : FiniteDimensional (adjoin k (Set.range fun i => y₀ (.inl i)))
      (adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j))) :=
    finiteDimensional_adjoin hint
  have h_adjoin_range : adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
      (Set.range fun j => y₀ (.inr j)) = ⊤ := by
    rw [eq_top_iff]
    have hle : S.subfield_gen y₀ ≤ (adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
        (Set.range fun j => y₀ (.inr j))).restrictScalars k := by
      rw [subfield_gen, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rcases j with i | j
      · exact IntermediateField.algebraMap_mem _
          (⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range fun i => y₀ (.inl i)))
      · rw [SetLike.mem_coe, mem_restrictScalars]; exact subset_adjoin _ _ ⟨j, rfl⟩
    intro x _
    have hx : x ∈ S.subfield_gen y₀ := by rw [htop]; trivial
    exact hle hx
  have hpos := Module.finrank_pos (R := adjoin k (Set.range fun i => y₀ (.inl i)))
    (M := adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j)))
  rw [h_adjoin_range, IntermediateField.finrank_top', ← relfinrank_top_right, ← htop] at hpos
  calc S.d ^ S.n ≤ (adjoin k (Set.range fun i => y₀ (.inl i))).relfinrank (S.subfield_gen y₀) * S.d ^ S.n :=
        Nat.le_mul_of_pos_left _ hpos
    _ < p := hT

theorem coordinate_separable (hS : S.chain_and_tails_property) {y : S.ι → Ω} (h : S.is_pull_family y) (i : S.ι) :
    IsSeparable (S.subfield_gen (S.primrec_fst_of_tuple y)) (y i) := by
  obtain ⟨hint, total_coeff_degree⟩ := S.integral_element_degree_bound_ideal_transform h i
  have hirr := minpoly.irreducible hint
  have hpos := minpoly.natDegree_pos hint
  have minpoly_nat_degree_ne_zero : (((minpoly (S.subfield_gen (S.primrec_fst_of_tuple y)) (y i)).natDegree : ℕ) : S.subfield_gen (S.primrec_fst_of_tuple y)) ≠ 0 := by
    intro h0
    have hdvd := (ringChar.spec (S.subfield_gen (S.primrec_fst_of_tuple y)) _).1 h0
    have hcp : CharP (S.subfield_gen (S.primrec_fst_of_tuple y)) (ringChar (S.subfield_gen (S.primrec_fst_of_tuple y))) := ringChar.charP _
    rcases CharP.char_is_prime_or_zero (S.subfield_gen (S.primrec_fst_of_tuple y)) (ringChar (S.subfield_gen (S.primrec_fst_of_tuple y))) with hp | hp
    · have hpk : ((ringChar (S.subfield_gen (S.primrec_fst_of_tuple y)) : ℕ) : k) = 0 := by
        apply (algebraMap k (S.subfield_gen (S.primrec_fst_of_tuple y))).injective
        rw [map_natCast, map_zero]; exact ringChar.Nat.cast_ringChar
      have h3 := S.d_n_less_than_char_p hS _ hp hpk
      have h4 := Nat.le_of_dvd hpos hdvd
      omega
    · rw [hp, zero_dvd_iff] at hdvd; omega
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero hirr]
  intro hd
  have h5 := congrArg (fun q => q.coeff ((minpoly (S.subfield_gen (S.primrec_fst_of_tuple y)) (y i)).natDegree - 1)) hd
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h5
  rw [← Nat.cast_succ, Nat.sub_add_cancel hpos, (minpoly.monic hint).coeff_natDegree, one_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at h5
  exact minpoly_nat_degree_ne_zero h5

omit [IsAlgClosed k] in
theorem separable_transitivity_ideal_transform {K : Type} [Field K] [Algebra K Ω] (A : IntermediateField k Ω)
    (hA : ∀ a ∈ A, IsSeparable K a) {x : Ω} (hx : IsSeparable A x) : IsSeparable K x := by
  let φ : A →+* separableClosure K Ω := (algebraMap A Ω).codRestrict (separableClosure K Ω)
    (fun a => mem_separableClosure_iff.2 (hA a a.2))
  have h0 : Polynomial.aeval x ((minpoly A x).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (separableClosure K Ω) Ω).comp φ = algebraMap A Ω :=
      RingHom.ext fun _ => rfl
    rw [hc, ← Polynomial.aeval_def, minpoly.aeval]
  have hE : IsSeparable (separableClosure K Ω) x :=
    (Polynomial.Separable.map hx (f := φ)).of_dvd (minpoly.dvd _ x h0)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable K hE

include hS
theorem separable_and_degree_iterate {y : S.ι → Ω} (h : S.is_pull_family y) (l : ℕ) (i) : IsSeparable (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) (y i) ∧
    (minpoly (S.subfield_gen (S.primrec_fst_of_tuple y)) (y i)).natDegree ≤ S.d ^ S.n := by
  refine ⟨?_, (S.integral_element_degree_bound_ideal_transform h i).2⟩
  induction l generalizing y i with
  | zero =>
    show IsSeparable (S.subfield_gen y) (y i)
    exact isSeparable_algebraMap (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : S.subfield_gen y)
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine separable_transitivity_ideal_transform (S.subfield_gen (S.primrec_fst_of_tuple y)) (fun a ha => ?_) (S.coordinate_separable hS h i)
    have hle : S.subfield_gen (S.primrec_fst_of_tuple y) ≤
        (separableClosure (S.subfield_gen (S.primrec_fst_of_tuple^[l] (S.primrec_fst_of_tuple y))) Ω).restrictScalars k := by
      rw [subfield_gen, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact mem_separableClosure_iff.2 (ih h.primrec_fst_of_tuple j)
    exact mem_separableClosure_iff.1 (hle ha)
omit [IsAlgClosed k] hS in
theorem alg_hom_commutes_iterate {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (y : S.ι → Ω) (l : ℕ) :
    S.primrec_fst_of_tuple^[l] (φ ∘ y) = φ ∘ S.primrec_fst_of_tuple^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval y φ).symm (S.F i)

omit [IsAlgClosed k] hS in
theorem field_degree_monotone_iterate (y : S.ι → Ω) (l : ℕ) : S.subfield_gen (S.primrec_fst_of_tuple^[l] y) ≤ S.subfield_gen y := by
  induction l generalizing y with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (S.primrec_fst_of_tuple y)).trans ?_
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hm : S.primrec_fst_of_tuple y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨S.F i, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hm

theorem orbit_cardinality_eq_finrank [IsAlgClosed Ω] {y : S.ι → Ω} (h : S.is_pull_family y) (l : ℕ) :
    {y' | witt_ideal k y' = witt_ideal k y ∧ S.primrec_fst_of_tuple^[l] y' = S.primrec_fst_of_tuple^[l] y}.ncard = (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).relfinrank (S.subfield_gen y) := by
  classical
  have hK := S.field_degree_monotone_iterate y l
  set K := S.subfield_gen (S.primrec_fst_of_tuple^[l] y) with h_k_def_2
  have hsep : ∀ i, IsSeparable K (y i) := fun i => (S.separable_and_degree_iterate hS h l i).1
  have key := reduction_valuation_roth.D.orbit_cardinality_eq_finrank (k := K) (Ω := Ω) y hsep
  have h_set_eq_singleton : {y' | witt_ideal k y' = witt_ideal k y ∧ S.primrec_fst_of_tuple^[l] y' = S.primrec_fst_of_tuple^[l] y} =
      {y' | ∃ τ : Ω ≃ₐ[K] Ω, y' = τ ∘ y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel h1.symm
      have e : (⇑(τ : Ω →ₐ[k] Ω) ∘ y) = y' := hτ
      have h3 := S.alg_hom_commutes_iterate (τ : Ω →ₐ[k] Ω) y l
      rw [e, h2] at h3
      have hz : ∀ i, τ (S.primrec_fst_of_tuple^[l] y i) = S.primrec_fst_of_tuple^[l] y i := fun i => (congrFun h3 i).symm
      let M : IntermediateField k Ω :=
        (AlgHom.equalizer (τ : Ω →ₐ[k] Ω) (AlgHom.id k Ω)).toIntermediateField
          (fun x hx => by
            have hx' : τ x = x := hx
            show τ x⁻¹ = x⁻¹
            rw [map_inv₀, hx'])
      have hKM : K ≤ M := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hz i
      refine ⟨{ τ with commutes' := fun c => hKM c.2 }, ?_⟩
      rw [← hτ]
      rfl
    · rintro ⟨τ, rfl⟩
      let tau_algebra_equiv : Ω →ₐ[k] Ω := ((τ.restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω)
      have ev : ∀ P : S.R, aeval (⇑tau_algebra_equiv ∘ y) P = tau_algebra_equiv (aeval y P) := fun P =>
        DFunLike.congr_fun (MvPolynomial.comp_aeval y tau_algebra_equiv).symm P
      refine ⟨?_, ?_⟩
      · ext P
        change aeval (⇑tau_algebra_equiv ∘ y) P = 0 ↔ aeval y P = 0
        rw [ev]
        exact map_eq_zero_iff tau_algebra_equiv (RingHom.injective (tau_algebra_equiv : Ω →+* Ω))
      · change S.primrec_fst_of_tuple^[l] (⇑tau_algebra_equiv ∘ y) = S.primrec_fst_of_tuple^[l] y
        rw [S.alg_hom_commutes_iterate tau_algebra_equiv y l]
        funext i
        exact τ.commutes ⟨S.primrec_fst_of_tuple^[l] y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  rw [h_set_eq_singleton, key, IntermediateField.relfinrank_eq_finrank_of_le hK,
    ← IntermediateField.extendScalars_adjoin (S := Set.range y) hK]
  rfl
theorem d_n_less_than_char_p_dup (p : ℕ) (hp : p.Prime) (h0 : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.gen_from_step_converse
  have ht := hS p hp h0 Ω' y hy
  set A := adjoin k (Set.range fun i => y (.inl i)) with hA
  have hle : A ≤ S.subfield_gen y :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin _ _ ⟨_, rfl⟩)
  have heq : extendScalars hle = adjoin A (Set.range fun j => y (.inr j)) := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, adjoin_adjoin_left, geometric_setup_reduction_valuation_roth.subfield_gen]
    congr 1
    ext x
    simp [Sum.exists]
  have hint : ∀ x ∈ Set.range (fun j => y (.inr j)), IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    rw [← hy] at hmem
    let φ : MvPolynomial (Fin S.n) k →+* A :=
      (aeval fun i => (⟨y (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have h1 : (aeval y : S.R →ₐ[k] Ω').toRingHom
        (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      RingHom.mem_ker.1 hmem
    rw [Polynomial.hom_eval₂] at h1
    rw [Polynomial.eval₂_map]
    convert h1 using 2
    · apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ]
      · intro i
        simp [φ]
    · simp
  have : FiniteDimensional A (extendScalars hle) := by
    rw [heq]
    exact finiteDimensional_adjoin hint
  have hpos : 0 < A.relfinrank (S.subfield_gen y) := by
    rw [relfinrank_eq_finrank_of_le hle]
    exact Module.finrank_pos
  calc S.d ^ S.n ≤ A.relfinrank (S.subfield_gen y) * S.d ^ S.n := Nat.le_mul_of_pos_left _ hpos
    _ < p := ht

theorem minpoly_natDegree_le_of_field_extension {K : IntermediateField k Ω} (E : IntermediateField k Ω)
    (G : IntermediateField K Ω) (hle : ∀ a ∈ E, a ∈ G) {x : Ω} (hx : IsIntegral E x) :
    (minpoly G x).natDegree ≤ (minpoly E x).natDegree := by
  let f : E →+* G :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hm := minpoly.monic hx
  have hf : (algebraMap G Ω).comp f = algebraMap E Ω := RingHom.ext fun _ => rfl
  have hq : Polynomial.aeval x ((minpoly E x).map f) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hf]
    exact minpoly.aeval E x
  have h_g_def : IsIntegral G x := ⟨_, hm.map f, hq⟩
  calc (minpoly G x).natDegree ≤ ((minpoly E x).map f).natDegree :=
        Polynomial.Monic.natDegree_le_of_dvd (minpoly.monic h_g_def) (hm.map f).ne_zero
          (minpoly.dvd G x hq)
    _ = (minpoly E x).natDegree := hm.natDegree_map f

theorem iterate_shift_commutes_with_algHom (σ : Ω →ₐ[k] Ω) (y : S.ι → Ω) (j : ℕ) :
    S.primrec_fst_of_tuple^[j] (fun a => σ (y a)) = fun a => σ (S.primrec_fst_of_tuple^[j] y a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext a
    show aeval (fun b => σ (S.primrec_fst_of_tuple^[j] y b)) (S.F a) = σ (aeval (S.primrec_fst_of_tuple^[j] y) (S.F a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem exists_preimage_with_prescribed_value_ideal_transform [IsAlgClosed Ω] (j : ℕ) {z w : S.ι → Ω} (hw : S.is_pull_family w)
    (hwz : S.primrec_fst_of_tuple^[j] w = z) (i : S.ι) {x : Ω}
    (hx : Polynomial.aeval x (minpoly (S.subfield_gen z) (w i)) = 0) :
    ∃ w', S.is_pull_family w' ∧ S.primrec_fst_of_tuple^[j] w' = z ∧ w' i = x := by
  have hsep := (S.separable_and_degree_iterate hS hw j i).1
  rw [hwz] at hsep
  have hint := hsep.isIntegral
  have exists_orthogonal_nilpotent_element : minpoly (S.subfield_gen z) x = minpoly (S.subfield_gen z) (w i) :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hx (minpoly.monic hint)).symm
  have key : ∀ (a : Ω) (P : MvPolynomial Unit (S.subfield_gen z)), aeval (fun _ => a) P =
      Polynomial.aeval a (aeval (fun _ => (Polynomial.X : Polynomial (S.subfield_gen z))) P) := by
    intro a P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hidl : witt_ideal (S.subfield_gen z) (fun _ : Unit => w i) = witt_ideal (S.subfield_gen z) (fun _ : Unit => x) := by
    ext P
    simp only [witt_ideal, RingHom.mem_ker]
    rw [key, key, ← minpoly.dvd_iff, ← minpoly.dvd_iff, exists_orthogonal_nilpotent_element]
  obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel hidl
  let σ : Ω →ₐ[k] Ω := τ.toAlgHom.restrictScalars k
  refine ⟨fun a => σ (w a), ?_, ?_, congrFun hτ ()⟩
  · intro P hP
    have h1 : aeval w P = 0 := RingHom.mem_ker.1 (hw hP)
    show aeval (fun a => σ (w a)) P = 0
    rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, h1, map_zero]
  · rw [S.iterate_shift_commutes_with_algHom hS σ w j, hwz]
    funext a
    exact τ.commutes ⟨z a, subset_adjoin _ _ ⟨a, rfl⟩⟩

theorem exists_galois_extension_containing_shift_orbit [IsAlgClosed Ω] {z : S.ι → Ω} (j : ℕ) :
    ∃ G : IntermediateField (S.subfield_gen z) Ω, FiniteDimensional (S.subfield_gen z) G ∧
      IsGalois (S.subfield_gen z) G ∧ ((Module.finrank (S.subfield_gen z) G : ℕ) : S.subfield_gen z) ≠ 0 ∧
        ∀ w, S.is_pull_family w → S.primrec_fst_of_tuple^[j] w = z → ∀ i, w i ∈ G := by
  induction j with
  | zero =>
    refine ⟨⊥, inferInstance, inferInstance, by simp, ?_⟩
    intro w _ hwz i
    have diff_nonzero : w = z := hwz
    exact IntermediateField.mem_bot.2
      ⟨⟨w i, by rw [diff_nonzero]; exact subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  | succ j ih =>
    obtain ⟨G, hfin, h_extra_63, total_coeff_degree, hmem⟩ := ih
    have := hfin
    have := h_extra_63
    have hT := S.fiber_of_relation_finite (j + 1) z
    set s : Set Ω := ⋃ w ∈ {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j + 1] y = z}, Set.range w with hs
    have approximation_bound_transfer : s.Finite := hT.biUnion fun w _ => Set.finite_range w
    have eval_homogeneous_scaling_integral_nullstellensatz : ∀ x, x ∈ s ↔ ∃ w, (S.is_pull_family w ∧ S.primrec_fst_of_tuple^[j + 1] w = z) ∧ ∃ i, w i = x := by
      intro x
      simp [hs]
    have hsep : ∀ x ∈ s, IsSeparable (S.subfield_gen z) x := by
      intro x hx
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (eval_homogeneous_scaling_integral_nullstellensatz x).1 hx
      have := (S.separable_and_degree_iterate hS hw (j + 1) i).1
      rwa [hwz] at this
    set P : Polynomial (S.subfield_gen z) := ∏ x ∈ approximation_bound_transfer.toFinset, minpoly (S.subfield_gen z) x with h_p_def_4
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
      minpoly.ne_zero (hsep x (approximation_bound_transfer.mem_toFinset.1 hx)).isIntegral
    set H := adjoin (S.subfield_gen z) (P.rootSet Ω) with hH
    have : Polynomial.IsSplittingField (S.subfield_gen z) H P :=
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : FiniteDimensional (S.subfield_gen z) H := Polynomial.IsSplittingField.finiteDimensional H P
    have bounded_integral_power_and_root : ∀ y ∈ P.rootSet Ω, ∃ x ∈ s, Polynomial.aeval y (minpoly (S.subfield_gen z) x) = 0 := by
      intro y hy
      rw [Polynomial.mem_rootSet, h_p_def_4, map_prod] at hy
      obtain ⟨x, hx, h⟩ := Finset.prod_eq_zero_iff.1 hy.2
      exact ⟨x, approximation_bound_transfer.mem_toFinset.1 hx, h⟩
    have : Algebra.IsSeparable (S.subfield_gen z) H :=
      (isSeparable_adjoin_iff_isSeparable (S.subfield_gen z) _).2 fun y hy => by
        obtain ⟨x, hx, hyx⟩ := bounded_integral_power_and_root y hy
        have hi := (hsep x hx).isIntegral
        have : minpoly (S.subfield_gen z) y = minpoly (S.subfield_gen z) x :=
          (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hyx (minpoly.monic hi)).symm
        unfold IsSeparable
        rw [this]
        exact hsep x hx
    have : Normal (S.subfield_gen z) H := Normal.of_isSplittingField P
    have : IsGalois (S.subfield_gen z) H := ⟨⟩
    have h_prime_root_set : ∀ p : ℕ, p.Prime → (p : S.subfield_gen z) = 0 → ∀ x ∈ P.rootSet Ω,
        (minpoly G x).natDegree < p := by
      intro p hp hp0 y hy
      have hpk : (p : k) = 0 := by
        apply (algebraMap k (S.subfield_gen z)).injective
        rw [map_natCast, hp0, map_zero]
      obtain ⟨x, hx, hyx⟩ := bounded_integral_power_and_root y hy
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (eval_homogeneous_scaling_integral_nullstellensatz x).1 hx
      obtain ⟨w', hw', diff_nonzero, rfl⟩ := S.exists_preimage_with_prescribed_value_ideal_transform hS (j + 1) hw hwz i hyx
      have happ : S.is_pull_family (S.primrec_fst_of_tuple w') := hw'.primrec_fst_of_tuple
      have hE : ∀ a ∈ S.subfield_gen (S.primrec_fst_of_tuple w'), a ∈ G := by
        intro a ha
        refine (adjoin_le_iff.2 ?_ : S.subfield_gen (S.primrec_fst_of_tuple w') ≤ G.restrictScalars k) ha
        rintro _ ⟨b, rfl⟩
        exact hmem _ happ (by rw [← Function.iterate_succ_apply]; exact diff_nonzero) b
      have hs1 := S.separable_and_degree_iterate hS hw' 1 i
      have hint : IsIntegral (S.subfield_gen (S.primrec_fst_of_tuple w')) (w' i) := hs1.1.isIntegral
      calc (minpoly G (w' i)).natDegree
          ≤ (minpoly (S.subfield_gen (S.primrec_fst_of_tuple w')) (w' i)).natDegree := S.minpoly_natDegree_le_of_field_extension hS _ G hE hint
        _ ≤ S.d ^ S.n := hs1.2
        _ < p := S.d_n_less_than_char_p_dup hS p hp hpk
    refine ⟨G ⊔ H, inferInstance, inferInstance,
      reduction_valuation_roth.D.galois_char_zero_preservation G (G ⊔ H) (P.rootSet Ω) rfl total_coeff_degree h_prime_root_set, ?_⟩
    intro w hw hwz i
    apply (le_sup_right : H ≤ G ⊔ H)
    apply subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hP0, ?_⟩
    rw [h_p_def_4, map_prod]
    exact Finset.prod_eq_zero (approximation_bound_transfer.mem_toFinset.2 ((eval_homogeneous_scaling_integral_nullstellensatz _).2 ⟨w, ⟨hw, hwz⟩, i, rfl⟩))
      (minpoly.aeval _ _)


theorem is_galois_extension_galois_ring_of_integers [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.is_pull_family z) : ∃ (M : IntermediateField k Ω) (h : S.subfield_gen z ≤ M),
    IsGalois (S.subfield_gen z) (extendScalars h) ∧ (((S.subfield_gen z).relfinrank M : ℕ) : k) ≠ 0 ∧
      ∀ w, S.is_pull_family w → S.primrec_fst_of_tuple^[l] w = z → S.subfield_gen w ≤ M := by
  obtain ⟨G, hfin, h_extra_63, total_coeff_degree, hmem⟩ := S.exists_galois_extension_containing_shift_orbit hS (z := z) l
  have h : S.subfield_gen z ≤ G.restrictScalars k := fun a ha => G.algebraMap_mem ⟨a, ha⟩
  have he : extendScalars h = G :=
    restrictScalars_injective k (extendScalars_restrictScalars h)
  refine ⟨G.restrictScalars k, h, by rw [he]; exact h_extra_63, ?_, ?_⟩
  · rw [relfinrank_eq_finrank_of_le h, he]
    intro h0
    apply total_coeff_degree
    rw [← map_natCast (algebraMap k (S.subfield_gen z)), h0, map_zero]
  · intro w hw hwz
    exact adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hmem w hw hwz i)
theorem adjoin_le_of_shift (y : S.ι → Ω) : S.subfield_gen (S.primrec_fst_of_tuple y) ≤ S.subfield_gen y := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hm : aeval y (S.F i) ∈ Algebra.adjoin k (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hm
theorem shift_preserves_predicate_and_equivalence (l : ℕ) {y : S.ι → Ω} (h : S.is_pull_family y) :
    S.is_pull_family (S.primrec_fst_of_tuple^[l] y) ∧ (S.field_data (S.primrec_fst_of_tuple^[l] y) ↔ S.field_data y) := by
  induction l generalizing y with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih h.primrec_fst_of_tuple
    exact ⟨h1, h2.trans (S.algebraic_independence_iff_after h)⟩
theorem shift_adjoin_relfinrank_formula (l : ℕ) {y : S.ι → Ω} (h : S.field_data y) :
    S.subfield_gen (S.primrec_fst_of_tuple^[l] y) ≤ S.subfield_gen y ∧
      (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).relfinrank (S.subfield_gen y) = S.d ^ (l * S.n) := by
  induction l generalizing y with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    have hon : S.is_pull_family y := le_of_eq (show witt_ideal k y = S.I from h).symm
    have hg : S.field_data (S.primrec_fst_of_tuple y) := (S.algebraic_independence_iff_after hon).mpr h
    obtain ⟨h1, h2⟩ := ih hg
    have h3 := S.adjoin_le_of_shift hS y
    rw [Function.iterate_succ_apply]
    refine ⟨h1.trans h3, ?_⟩
    rw [← IntermediateField.relfinrank_mul_relfinrank h1 h3, h2, S.relfinrank_eq_d_pow_n h]
    ring
theorem exists_shift_preimage [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.is_pull_family z) :
    ∃ y, S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z := by
  induction l generalizing z with
  | zero => exact ⟨z, hz, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := S.mvpoly_eq_sum_monomials_from_support hz
    obtain ⟨y, hy, rfl⟩ := ih hw
    exact ⟨y, hy, Function.iterate_succ_apply' _ _ _⟩
theorem ncard_shift_preimage_set [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.field_data z) :
    {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z}.ncard = S.d ^ (l * S.n) := by
  obtain ⟨y, hy, rfl⟩ := S.exists_shift_preimage hS l (le_of_eq (show witt_ideal k z = S.I from hz).symm)
  have hg : S.field_data y := (S.shift_preserves_predicate_and_equivalence hS l hy).2.mp hz
  have h_set_eq_singleton : {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = S.primrec_fst_of_tuple^[l] y} =
      {y' | witt_ideal k y' = witt_ideal k y ∧ S.primrec_fst_of_tuple^[l] y' = S.primrec_fst_of_tuple^[l] y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hz' : S.field_data (S.primrec_fst_of_tuple^[l] y') := by rw [h2]; exact hz
      have hg' : S.field_data y' := (S.shift_preserves_predicate_and_equivalence hS l h1).2.mp hz'
      exact (show witt_ideal k y' = S.I from hg').trans (show witt_ideal k y = S.I from hg).symm
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_eq (h1.trans (show witt_ideal k y = S.I from hg)).symm, h2⟩
  rw [h_set_eq_singleton, S.orbit_cardinality_eq_finrank hS hy l, (S.shift_adjoin_relfinrank_formula hS l hg).2]
omit hS in
theorem valuation_lt_one_iff_not_in_subring {K : Type} [Field K] (O : ValuationSubring K) (a : K) :
    O.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
    simp only [ha, false_or]
    rw [← O.valuation_le_one_iff a⁻¹, not_le, O.valuation.one_lt_val_iff ha', inv_inv]
omit hS in
theorem valuation_lt_one_comap_equiv {K L : Type} [Field K] [Field L] (f : K →+* L) {O₁ : ValuationSubring K}
    {O₂ : ValuationSubring L} (hO : O₂.comap f = O₁) (a : K) :
    O₂.valuation (f a) < 1 ↔ O₁.valuation a < 1 := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  rw [valuation_lt_one_iff_not_in_subring, valuation_lt_one_iff_not_in_subring, ← map_inv₀, hm, map_eq_zero_iff f f.injective]
omit hS in
theorem aeval_algHom_commutes {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) (P : S.R) : aeval (f ∘ y) P = f (aeval y P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
omit hS in
theorem ideal_of_adjoin_algHom_invariant {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) : witt_ideal k (f ∘ y) = witt_ideal k y := by
  ext P
  simp only [witt_ideal, RingHom.mem_ker]
  rw [S.aeval_algHom_commutes f y P]
  exact map_eq_zero_iff f f.toRingHom.injective
omit hS in
theorem iterate_shift_algHom_commutes {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (l : ℕ) (y : S.ι → Ω₁) : S.primrec_fst_of_tuple^[l] (f ∘ y) = f ∘ S.primrec_fst_of_tuple^[l] y := by
  have h1 : ∀ y : S.ι → Ω₁, S.primrec_fst_of_tuple (f ∘ y) = f ∘ S.primrec_fst_of_tuple y := fun y => by
    funext i; exact S.aeval_algHom_commutes f y (S.F i)
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]
omit hS in
theorem ideal_membership_preserved_under_algHom {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂}
    (hO : O₂.comap f.toRingHom = O₁) {y : S.ι → Ω₁} {D : Ideal S.R} (h : valuation_ideal_condition O₁ y D) :
    valuation_ideal_condition O₂ (f ∘ y) D := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  refine ⟨fun c => ?_, fun i => (hm _).2 (h.2.1 i), fun P => ?_⟩
  · rw [← f.commutes]; exact (hm _).2 (h.1 c)
  · rw [h.2.2 P, S.aeval_algHom_commutes f y P]
    exact (valuation_lt_one_comap_equiv f.toRingHom hO _).symm
omit hS in
theorem iterate_preserves_property_ideal_transform_3 (l : ℕ) {y : S.ι → Ω} (hy : S.field_data y) : S.field_data (S.primrec_fst_of_tuple^[l] y) := by
  induction l generalizing y with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((S.algebraic_independence_iff_after hy.ge).2 hy)
theorem ncard_invariant_under_alg_equiv {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] [Field Ω₂]
    [Algebra k Ω₂] [IsAlgClosed Ω₂] (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁}
    {O₂ : ValuationSubring Ω₂} (hO : O₂.comap f.toRingHom = O₁) (l : ℕ) {y : S.ι → Ω₁}
    (hy : S.field_data y) : (S.of_target O₂ l (f ∘ y)).ncard = (S.of_target O₁ l y).ncard := by
  have hinj : Function.Injective fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂) :=
    fun a b hab => funext fun i => f.toRingHom.injective (congrFun hab i)
  have hz : S.field_data (S.primrec_fst_of_tuple^[l] y) := S.iterate_preserves_property_ideal_transform_3 l hy
  have hz' : S.field_data (f ∘ S.primrec_fst_of_tuple^[l] y) := (S.ideal_of_adjoin_algHom_invariant f _).trans hz
  have c₁ := S.ncard_shift_preimage_set hS l hz
  have c₂ := S.ncard_shift_preimage_set hS l hz'
  have hsub : (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) ''
      {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = S.primrec_fst_of_tuple^[l] y} ⊆
        {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = f ∘ S.primrec_fst_of_tuple^[l] y} := by
    rintro _ ⟨y', ⟨h1, h2⟩, rfl⟩
    exact ⟨by unfold is_pull_family; rw [S.ideal_of_adjoin_algHom_invariant]; exact h1, by rw [S.iterate_shift_algHom_commutes, h2]⟩
  have fiber_finite := S.fiber_of_relation_finite l (f ∘ S.primrec_fst_of_tuple^[l] y)
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_image_of_injective _ hinj, c₁, c₂]) fiber_finite
  have box_extension_bound : S.of_target O₂ l (f ∘ y) =
      (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) '' S.of_target O₁ l y := by
    ext w
    constructor
    · rintro ⟨period_matrix_col0, period_matrix_col1, third_moment_residual⟩
      have : w ∈ {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = f ∘ S.primrec_fst_of_tuple^[l] y} :=
        ⟨period_matrix_col0, by rw [period_matrix_col1, S.iterate_shift_algHom_commutes]⟩
      rw [← heq] at this
      obtain ⟨y', ⟨h1, h2⟩, rfl⟩ := this
      refine ⟨y', ⟨h1, h2, fun i => ?_⟩, rfl⟩
      have := third_moment_residual i
      simp only [Function.comp_apply] at this
      rw [← map_sub] at this
      exact (valuation_lt_one_comap_equiv f.toRingHom hO _).1 this
    · rintro ⟨y', ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by unfold is_pull_family; rw [S.ideal_of_adjoin_algHom_invariant]; exact h1,
        by rw [S.iterate_shift_algHom_commutes, S.iterate_shift_algHom_commutes, h2], fun i => ?_⟩
      simp only [Function.comp_apply]
      rw [← map_sub]
      exact (valuation_lt_one_comap_equiv f.toRingHom hO _).2 (h3 i)
  rw [box_extension_bound, Set.ncard_image_of_injective _ hinj]
omit hS in
theorem aeval_stays_in_subalgebra {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (P : S.R) : aeval w P ∈ T := by
  induction P using MvPolynomial.induction_on
  next c => simp
  next p q hp hq => simpa using T.add_mem hp hq
  next p i hp => simpa using T.mul_mem hp (hw i)
omit hS in
theorem iterate_stays_in_subalgebra {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁) (l : ℕ)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (i : S.ι) : S.primrec_fst_of_tuple^[l] w i ∈ T := by
  induction l generalizing w with
  | zero => exact hw i
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ fun j => S.aeval_stays_in_subalgebra T w hw (S.F j)
omit hS in
theorem valuation_membership_from_iterate {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (O : ValuationSubring Ω₁)
    (hO : Over k O) (l : ℕ) {w : S.ι → Ω₁} (hw : S.is_pull_family w) (h : ∀ i, S.primrec_fst_of_tuple^[l] w i ∈ O) (i : S.ι) :
    w i ∈ O := by
  let T : Subalgebra k Ω₁ := { O.toSubring with algebraMap_mem' := hO }
  induction l generalizing w i with
  | zero => exact h i
  | succ l ih =>
    have h1 : ∀ j, S.primrec_fst_of_tuple w j ∈ O := fun j =>
      ih (w := S.primrec_fst_of_tuple w) (i := j) hw.primrec_fst_of_tuple (by simpa [Function.iterate_succ_apply] using h)
    refine (reduction_valuation_roth.D.integral_iff_valuation_subring _ _).1 (S.integral_element_under_transform hw i) O fun a ha => ?_
    have hle : Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple w)) ≤ T :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact hle ha
theorem ncard_inequality_from_two_valuations {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] (l : ℕ)
    {y : S.ι → Ω₁} (hy : S.field_data y) {D : Ideal S.R} {O O' : ValuationSubring Ω₁} (hO : valuation_ideal_condition O y D)
    (h_comap_bound : valuation_ideal_condition O' y D) : (S.of_target O' l y).ncard ≤ (S.of_target O l y).ncard := by
  classical
  let finite_gen_and_algebraic_trivial : Subalgebra k Ω₁ := (aeval y : S.R →ₐ[k] Ω₁).range
  let R : Subring Ω₁ := finite_gen_and_algebraic_trivial.toSubring
  have hyR : ∀ i, y i ∈ finite_gen_and_algebraic_trivial := fun i => ⟨X i, by simp⟩
  have : IsIntegrallyClosed R := by
    have := S.normal
    have e : (S.R ⧸ S.I) ≃+* (aeval y : S.R →ₐ[k] Ω₁).toRingHom.range :=
      (Ideal.quotEquivOfEq (show S.I = RingHom.ker (aeval y : S.R →ₐ[k] Ω₁) from hy.symm)).trans
        (RingHom.quotientKerEquivRange _)
    have := IsIntegrallyClosed.of_equiv e
    exact this
  have h_o_exists : ∀ (V : ValuationSubring Ω₁), valuation_ideal_condition V y D → ∀ b ∈ finite_gen_and_algebraic_trivial, b ∈ V := by
    intro V hV b hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
    exact S.aeval_stays_in_subalgebra ({ V.toSubring with algebraMap_mem' := hV.1 } : Subalgebra k Ω₁)
      y hV.2.1 P
  let A := integralClosure R Ω₁
  have mem_v_all : ∀ (V : ValuationSubring Ω₁), valuation_ideal_condition V y D → ∀ a : A, (a : Ω₁) ∈ V := by
    intro V hV a
    exact (reduction_valuation_roth.D.integral_iff_valuation_subring finite_gen_and_algebraic_trivial a).1 a.2 V (h_o_exists V hV)
  obtain ⟨K, _, _, ρ, -, -, h_delta_bound_7, h_tsupport_subset⟩ := reduction_valuation_roth.D.witte_vector_constant_coeff O hO.1
  have := h_tsupport_subset ‹_›
  obtain ⟨K', _, _, ρ', -, -, h_rho_pos_2, -⟩ := reduction_valuation_roth.D.witte_vector_constant_coeff O' h_comap_bound.1
  let ι : A →+* O :=
    { toFun := fun a => ⟨a, mem_v_all O hO a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ι' : A →+* O' :=
    { toFun := fun a => ⟨a, mem_v_all O' h_comap_bound a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ξ : A →+* K := ρ.comp ι
  let index_map_x : A →+* K' := ρ'.comp ι'
  have hξ : ∀ a b : A, ξ a = ξ b ↔ O.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact h_delta_bound_7 (ι (a - b))
  have neg_varpi_le_xi : ∀ a b : A, index_map_x a = index_map_x b ↔ O'.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact h_rho_pos_2 (ι' (a - b))
  have existence_of_differentiable_determinant_function : ∀ r : R, ξ (algebraMap R A r) = 0 ↔ index_map_x (algebraMap R A r) = 0 := by
    intro r
    obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 r.2
    have e1 := h_delta_bound_7 (ι (algebraMap R A r))
    have e2 := h_rho_pos_2 (ι' (algebraMap R A r))
    have c1 := (hO.2.2 P).symm
    have c2 := (h_comap_bound.2.2 P)
    rw [hP] at c1 c2
    exact e1.trans (c1.trans (c2.trans e2.symm))
  let Q' : Ideal A := RingHom.ker index_map_x
  have hQ' : Q'.IsPrime := RingHom.ker_isPrime index_map_x
  let p : Ideal R := Q'.comap (algebraMap R A)
  let ring_hom_comp : R →+* K := ξ.comp (algebraMap R A)
  have hp : ∀ r, r ∈ p ↔ ring_hom_comp r = 0 := fun r => by
    show index_map_x (algebraMap R A r) = 0 ↔ _
    exact (existence_of_differentiable_determinant_function r).symm
  let theta_nonvanishing_teichmuller_lift_congruence : (R ⧸ p) →+* K := Ideal.Quotient.lift p ring_hom_comp fun r hr => (hp r).1 hr
  let : Algebra (R ⧸ p) K := theta_nonvanishing_teichmuller_lift_congruence.toAlgebra
  have : FaithfulSMul (R ⧸ p) K := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine (injective_iff_map_eq_zero theta_nonvanishing_teichmuller_lift_congruence).2 fun c hc => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hp r).2 hc)
  have : FaithfulSMul (R ⧸ p) (A ⧸ Q') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.quotient
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : IsDomain (A ⧸ Q') := Ideal.Quotient.isDomain Q'
  have : Module.IsTorsionFree (R ⧸ p) (A ⧸ Q') := FaithfulSMul.to_isTorsionFree (R ⧸ p) (A ⧸ Q')
  have : Module.IsTorsionFree (R ⧸ p) K := FaithfulSMul.to_isTorsionFree (R ⧸ p) K
  have : Algebra.IsAlgebraic (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.isAlgebraic
  let θ := IsAlgClosed.lift (M := K) (R := R ⧸ p) (S := A ⧸ Q')
  let ring_hom_comp_2 : A →+* K := θ.toRingHom.comp (Ideal.Quotient.mk Q')
  have h'' : ∀ r : R, ξ (algebraMap R A r) = ring_hom_comp_2 (algebraMap R A r) := by
    intro r
    have := θ.commutes (Ideal.Quotient.mk p r)
    exact this.symm
  have heq : ∀ a b : A, index_map_x a = index_map_x b → ring_hom_comp_2 a = ring_hom_comp_2 b := by
    intro a b hab
    show θ (Ideal.Quotient.mk Q' a) = θ (Ideal.Quotient.mk Q' b)
    congr 1
    refine Ideal.Quotient.eq.2 ?_
    show index_map_x (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.extend_integral_closure_equiv_alg_closed R ξ ring_hom_comp_2 h''
  let tau_algebra_equiv : Ω₁ →ₐ[k] Ω₁ := { τ.toRingHom with
    commutes' := fun c => τ.commutes (⟨algebraMap k Ω₁ c, finite_gen_and_algebraic_trivial.algebraMap_mem c⟩ : R) }
  have h_tau_commutes : ∀ x ∈ finite_gen_and_algebraic_trivial, τ x = x := fun x hx => τ.commutes (⟨x, hx⟩ : R)
  have hyA : ∀ i, y i ∈ A := fun i => A.algebraMap_mem (⟨y i, hyR i⟩ : R)
  have hint : ∀ y' : S.ι → Ω₁, S.is_pull_family y' → S.primrec_fst_of_tuple^[l] y' = S.primrec_fst_of_tuple^[l] y → ∀ i, y' i ∈ A := by
    intro y' hy' h i
    refine (reduction_valuation_roth.D.integral_iff_valuation_subring finite_gen_and_algebraic_trivial (y' i)).2 fun V hV => ?_
    refine S.valuation_membership_from_iterate V (fun c => hV _ (finite_gen_and_algebraic_trivial.algebraMap_mem c)) l hy' (fun j => ?_) i
    rw [h]
    exact hV _ (S.iterate_stays_in_subalgebra finite_gen_and_algebraic_trivial l y hyR j)
  have hfin : (S.of_target O l y).Finite :=
    (S.fiber_of_relation_finite l (S.primrec_fst_of_tuple^[l] y)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  refine Set.ncard_le_ncard_of_injOn (fun y' => tau_algebra_equiv ∘ y') ?_ ?_ hfin
  · intro y' hy'
    obtain ⟨h_main_implication_7, hap, ratio_le_sum_cross⟩ := hy'
    have hA := hint y' h_main_implication_7 hap
    refine ⟨?_, ?_, ?_⟩
    · show S.I ≤ witt_ideal k (tau_algebra_equiv ∘ y')
      rw [S.ideal_of_adjoin_algHom_invariant tau_algebra_equiv y']
      exact h_main_implication_7
    · show S.primrec_fst_of_tuple^[l] (tau_algebra_equiv ∘ y') = S.primrec_fst_of_tuple^[l] y
      rw [S.iterate_shift_algHom_commutes tau_algebra_equiv l y', hap]
      funext i
      exact h_tau_commutes _ (S.iterate_stays_in_subalgebra finite_gen_and_algebraic_trivial l y hyR i)
    · intro i
      let a : A := ⟨y' i, hA i⟩
      let y_coord : A := ⟨y i, hyA i⟩
      let A_j_is_valid_bound : A := ⟨τ (y' i), (hA i).map τ.toAlgHom⟩
      have e1 : index_map_x a = index_map_x y_coord := (neg_varpi_le_xi a y_coord).2 (ratio_le_sum_cross i)
      have e2 : ring_hom_comp_2 a = ring_hom_comp_2 y_coord := heq a y_coord e1
      have phi_preserves_sum_condition : ring_hom_comp_2 a = ξ A_j_is_valid_bound := hτ a A_j_is_valid_bound rfl
      have bounded_rational_projection_from_linear_map : ring_hom_comp_2 y_coord = ξ y_coord := hτ y_coord y_coord (h_tau_commutes _ (hyR i)).symm
      exact (hξ A_j_is_valid_bound y_coord).1 (phi_preserves_sum_condition.symm.trans (e2.trans bounded_rational_projection_from_linear_map))
  · intro a _ b _ hab
    funext i
    exact τ.injective (congrFun hab i)
omit hS in
theorem common_alg_closed_extension_exists (Ω₁ Ω₂ : Type) [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂] :
    ∃ (alg_closed_field : Type) (_ : Field alg_closed_field) (_ : Algebra k alg_closed_field) (_ : IsAlgClosed alg_closed_field) (_ : Ω₁ →ₐ[k] alg_closed_field),
      Nonempty (Ω₂ →ₐ[k] alg_closed_field) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct k Ω₁ Ω₂)
  let _ : Field (TensorProduct k Ω₁ Ω₂ ⧸ M) := Ideal.Quotient.field M
  let q : TensorProduct k Ω₁ Ω₂ →ₐ[k] TensorProduct k Ω₁ Ω₂ ⧸ M := Ideal.Quotient.mkₐ k M
  let j := (IsScalarTower.toAlgHom k (TensorProduct k Ω₁ Ω₂ ⧸ M)
    (AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M))).comp q
  exact ⟨AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M), inferInstance, inferInstance, inferInstance,
    j.comp Algebra.TensorProduct.includeLeft, ⟨j.comp Algebra.TensorProduct.includeRight⟩⟩
omit hS in
theorem valuation_subring_comap_exists_ideal_transform {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (f : Ω₁ →+* Ω₂)
    (O : ValuationSubring Ω₁) : ∃ O₂ : ValuationSubring Ω₂, O₂.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, le_antisymm ?_ fun a ha => hA ⟨a, ha⟩⟩
  intro a ha
  rw [ValuationSubring.mem_comap] at ha
  by_contra hna
  have ha0 : a ≠ 0 := fun e => hna (e ▸ O.zero_mem)
  have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left hna
  have hu : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (b := ⟨f a, ha⟩) ?_
    apply Subtype.ext
    simp [ha0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
  have hb' : a⁻¹ * (b : Ω₁) = 1 := congrArg Subtype.val hb
  rw [inv_mul_eq_one₀ ha0] at hb'
  exact hna (hb' ▸ b.2)
omit hS in
theorem prime_ideal_realization_exists {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ (Ω₁ : Type) (_ : Field Ω₁) (_ : Algebra k Ω₁) (_ : IsAlgClosed Ω₁) (y : S.ι → Ω₁)
      (O : ValuationSubring Ω₁), S.field_data y ∧ valuation_ideal_condition O y D := by
  obtain ⟨K, _, _, hK, z, hz⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) S.prime
  obtain ⟨O, hO⟩ := reduction_valuation_roth.D.shift_by_neg_mean z h (hz ▸ h')
  exact ⟨K, _, _, hK, z, O, hz, hO⟩
theorem ncard_equal_across_realizations (l : ℕ) {D : Ideal S.R} {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁]
    [IsAlgClosed Ω₁] [Field Ω₂] [Algebra k Ω₂] [IsAlgClosed Ω₂] {y₁ : S.ι → Ω₁} {y₂ : S.ι → Ω₂}
    {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂} (h₁ : S.field_data y₁) (h₂ : S.field_data y₂)
    (c₁ : valuation_ideal_condition O₁ y₁ D) (c₂ : valuation_ideal_condition O₂ y₂ D) :
    (S.of_target O₁ l y₁).ncard = (S.of_target O₂ l y₂).ncard := by
  obtain ⟨alg_closed_field, _, _, _, f₁, ⟨f₂⟩⟩ := common_alg_closed_extension_exists (k := k) Ω₁ Ω₂
  obtain ⟨P₁, hP₁⟩ := valuation_subring_comap_exists_ideal_transform f₁.toRingHom O₁
  obtain ⟨P₂, hP₂⟩ := valuation_subring_comap_exists_ideal_transform f₂.toRingHom O₂
  have g₁ : S.field_data (f₁ ∘ y₁) := (S.ideal_of_adjoin_algHom_invariant f₁ y₁).trans h₁
  have g₂ : S.field_data (f₂ ∘ y₂) := (S.ideal_of_adjoin_algHom_invariant f₂ y₂).trans h₂
  obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (g₁.trans g₂.symm)
  have e₁ := S.ncard_invariant_under_alg_equiv hS f₁ hP₁ l h₁
  have e₂ := S.ncard_invariant_under_alg_equiv hS f₂ hP₂ l h₂
  have hc : (P₁.comap τ.symm.toAlgHom.toRingHom).comap τ.toAlgHom.toRingHom = P₁ := by
    ext a; simp [ValuationSubring.mem_comap]
  have e₃ := S.ncard_invariant_under_alg_equiv hS τ.toAlgHom hc l g₁
  have d₁ := S.ideal_membership_preserved_under_algHom τ.toAlgHom hc (S.ideal_membership_preserved_under_algHom f₁ hP₁ c₁)
  have d₂ := S.ideal_membership_preserved_under_algHom f₂ hP₂ c₂
  have hτ' : (τ.toAlgHom : alg_closed_field → alg_closed_field) ∘ (f₁ ∘ y₁) = f₂ ∘ y₂ := hτ
  rw [hτ'] at e₃ d₁
  rw [← e₁, ← e₂, ← e₃]
  exact le_antisymm (S.ncard_inequality_from_two_valuations hS l g₂ d₂ d₁) (S.ncard_inequality_from_two_valuations hS l g₂ d₁ d₂)
theorem exists_loc_at_point (l : ℕ) {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l D e ∧ ∀ e', S.Loc l D e' → e' = e := by
  obtain ⟨Ω₀, _, _, _, y₀, h_valuation_subring_6, hg₀, hc₀⟩ := S.prime_ideal_realization_exists h h'
  have hfin : (S.of_target h_valuation_subring_6 l y₀).Finite :=
    (S.fiber_of_relation_finite l (S.primrec_fst_of_tuple^[l] y₀)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  have hmem : y₀ ∈ S.of_target h_valuation_subring_6 l y₀ := ⟨hg₀.ge, rfl, fun i => by simp⟩
  refine ⟨(S.of_target h_valuation_subring_6 l y₀).ncard, (Set.ncard_pos hfin).2 ⟨_, hmem⟩, ?_, ?_, ?_⟩
  · exact (Set.ncard_le_ncard (fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩) (S.fiber_of_relation_finite l _)).trans
      (S.preimage_under_shift_ncard_bound l _)
  · intro Ω _ _ _ y O hy hO
    exact S.ncard_equal_across_realizations hS l hy hg₀ hO hc₀
  · intro e' coroot_commutes_with_other_e
    exact (coroot_commutes_with_other_e Ω₀ y₀ h_valuation_subring_6 hg₀ hc₀).symm
omit hS in
theorem product_linear_coefficient_in_subring {T : Type} (B : Subring Ω) (s : Finset T) (f : T → Ω) (h : ∀ y ∈ s, f y ∈ B) (n : ℕ) :
    (∏ y ∈ s, (Polynomial.X - Polynomial.C (f y))).coeff n ∈ B := by
  have : ∏ y ∈ s, (Polynomial.X - Polynomial.C (f y)) ∈ Polynomial.lifts B.subtype := prod_mem fun y hy =>
    (Polynomial.mem_lifts _).2 ⟨Polynomial.X - Polynomial.C ⟨f y, h y hy⟩, by simp⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 this
  rw [← hq, Polynomial.coeff_map]; exact (q.coeff n).2

theorem monic_polynomial_factorization_exists [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.field_data z) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧
    χ.natDegree = S.d ^ (l * S.n) ∧ χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
      ∏ y ∈ (S.fiber_of_relation_finite l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ y ∈ (S.fiber_of_relation_finite l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := ⟨_, rfl⟩
  have hT : ∀ {y}, y ∈ (S.fiber_of_relation_finite l z).toFinset ↔ S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z := (S.fiber_of_relation_finite l z).mem_toFinset
  have hst : ∀ (τ : Ω ≃ₐ[S.subfield_gen z] Ω), ∀ y ∈ (S.fiber_of_relation_finite l z).toFinset, τ ∘ y ∈ (S.fiber_of_relation_finite l z).toFinset :=
    fun τ y hy => hT.2 ⟨(hT.1 hy).1.trans (zeta_theta_valuation_subring.transcendence_degree_comap_rename (τ.restrictScalars k).toAlgHom y).ge,
      (zeta_theta_valuation_subring.iterate_commutes_with_alg_hom_valuation_subring_ring_homomorphism S (τ.restrictScalars k).toAlgHom y l).trans (by
        rw [(hT.1 hy).2]; exact funext fun i => τ.commutes (zeta_theta_valuation_subring.alg_indep_elim k z i))⟩
  have hfix : ∀ (τ : Ω ≃ₐ[S.subfield_gen z] Ω) n, τ (p.coeff n) = p.coeff n := fun τ n => by
    have : p.map (τ : Ω →+* Ω) = p := by
      rw [hp, Polynomial.map_prod]
      refine Finset.prod_bij (fun y _ => τ ∘ y) (hst τ) (fun a _ b _ h => τ.injective.comp_left h)
        (fun b hb => ⟨τ.symm ∘ b, hst τ.symm b hb, funext fun i => τ.apply_symm_apply _⟩) fun a _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun c => Polynomial.X - Polynomial.C c) (zeta_theta_valuation_subring.aeval_composition_aeval_homogeneous_representation (τ.restrictScalars k).toAlgHom a θ).symm
    exact (Polynomial.coeff_map (τ : Ω →+* Ω) n).symm.trans (congrArg (·.coeff n) this)
  have hF : ∀ n, p.coeff n ∈ S.subfield_gen z := fun n => by
    have hs : p.coeff n ∈ separableClosure (S.subfield_gen z) Ω := by
      rw [hp]
      refine product_linear_coefficient_in_subring (separableClosure (S.subfield_gen z) Ω).toSubring _ _ (fun y hy => ?_) n
      have : aeval y θ ∈ Algebra.adjoin k (Set.range y) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨θ, rfl⟩
      refine Algebra.adjoin_le (S := ((separableClosure (S.subfield_gen z) Ω).restrictScalars k).toSubalgebra) ?_ this
      rintro _ ⟨i, rfl⟩
      have := (S.separable_and_degree_iterate hS (hT.1 hy).1 l i).1
      rwa [(hT.1 hy).2] at this
    have h1 := D.orbit_cardinality_eq_finrank (k := S.subfield_gen z) (fun _ : Unit => p.coeff n) fun _ => hs
    replace h1 := h1.symm.trans (Set.ncard_eq_one.2 ⟨fun _ => p.coeff n, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, rfl⟩, by
      rintro _ ⟨τ, rfl⟩; exact funext fun _ => hfix τ n⟩⟩)
    have h2 : p.coeff n ∈ adjoin (S.subfield_gen z) (Set.range fun _ : Unit => p.coeff n) := subset_adjoin _ _ ⟨(), rfl⟩
    rw [finrank_eq_one_iff.1 h1] at h2
    obtain ⟨c, hc⟩ := mem_bot.1 h2
    exact hc ▸ c.2
  have hl : p ∈ Polynomial.lifts (aeval z : S.R →ₐ[k] Ω).toRingHom := (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := zeta_theta_valuation_subring.integral_element_is_aeval (y := zeta_theta_valuation_subring.alg_indep_elim k z) (a := ⟨p.coeff n, hF n⟩)
      (by rw [zeta_theta_valuation_subring.ker_eq_descends_to_subfield, hz]; exact S.normal) (zeta_theta_valuation_subring.adjoin_adjoin_is_top z) ((D.integral_iff_valuation_subring _ _).2 fun O' h_comap_bound => by
        obtain ⟨O, rfl, -⟩ := valuation_subring_extension_comap O' (Empty.elim : Empty → Ω) algebraicIndependent_empty_type
        have o : Over k O := fun c => h_comap_bound _ (Subalgebra.algebraMap_mem _ c)
        change p.coeff n ∈ O.toSubring
        rw [hp]
        exact product_linear_coefficient_in_subring _ _ _ (fun y hy => zeta_theta_valuation_subring.aeval_in_over_ring o (S.membership_in_valuation_subring_via_iteration l (hT.1 hy).1 O o (by
          rw [(hT.1 hy).2]; exact fun i => h_comap_bound _ (Algebra.subset_adjoin ⟨i, rfl⟩))) θ) n)
    exact ⟨P, (zeta_theta_valuation_subring.aeval_composition_aeval_homogeneous_representation (adjoin k (Set.range z)).val (zeta_theta_valuation_subring.alg_indep_elim k z) P).trans (congrArg Subtype.val hP)⟩
  obtain ⟨χ, h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    (hp ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _)
  refine ⟨χ, h3, ?_, h1.trans hp⟩
  rw [h2, hp, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _, ← S.ncard_shift_preimage_set hS l hz,
    Set.ncard_eq_toFinset_card _ (S.fiber_of_relation_finite l z)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem universal_monic_polynomial_with_multiplicities (l : ℕ) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧ χ.natDegree = S.d ^ (l * S.n) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω) (e : (S.ι → Ω) → ℕ), S.is_pull_family z →
      (∀ y, S.is_pull_family y → S.primrec_fst_of_tuple^[l] y = z → S.Loc l (witt_ideal k y) (e y)) → χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.fiber_of_relation_finite l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
  classical
  obtain ⟨L, _, _, _, z₀, hz₀⟩ := D.evaluation_2 S.prime
  obtain ⟨χ, h1, h2, h3⟩ := S.monic_polynomial_factorization_exists hS l hz₀ θ
  refine ⟨χ, h1, h2, fun Ω _ _ _ z e hz he => ?_⟩
  have hT : ∀ {y}, y ∈ (S.fiber_of_relation_finite l z₀).toFinset ↔ S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z₀ := (S.fiber_of_relation_finite l z₀).mem_toFinset
  have hT' : ∀ {y}, y ∈ (S.fiber_of_relation_finite l z).toFinset ↔ S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z := (S.fiber_of_relation_finite l z).mem_toFinset
  let f := (aeval z₀ : S.R →ₐ[k] L).toRingHom
  let ξ : f.range →+* Ω := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨(aeval z : S.R →ₐ[k] Ω).toRingHom, fun P hP => hz (hz₀.le (congrArg Subtype.val hP))⟩
  have hξ : ∀ P, ξ (f.rangeRestrict P) = aeval z P := fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P
  obtain ⟨O, hle, ρ, r1, r2⟩ := valuation_subring_extension_alg_closed f.range ξ
  have o : Over k O := fun c => hle ⟨C c, aeval_C _ c⟩
  have hρ : ∀ c, ρ ⟨_, o c⟩ = algebraMap k Ω c := fun c => by
    have := (r1 (f.rangeRestrict (C c))).trans (hξ _)
    rw [aeval_C] at this
    rw [← this]; congr 1; exact Subtype.ext (aeval_C _ c).symm
  have z_in_o : ∀ i, z₀ i ∈ O := fun i => hle ⟨X i, aeval_X _ i⟩
  let r : L → Ω := fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0
  have hr : ∀ {a} (h : a ∈ O), r a = ρ ⟨a, h⟩ := fun h => dif_pos h
  have aeval_homogeneous_scaling_independence_valuation : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → ∀ P : S.R, aeval (r ∘ y) P = r (aeval y P) := fun {y} hy P => by
    rw [hr (zeta_theta_valuation_subring.aeval_in_over_ring o hy P), ring_hom_commutes_with_aeval_ideal_transform O o ρ hρ y hy P _ _ rfl]
    congr 2; exact funext fun i => hr (hy i)
  have z_decomposition : r ∘ z₀ = z := funext fun i => by
    have := (r1 (f.rangeRestrict (X i))).trans (hξ _)
    rw [aeval_X] at this
    rw [← this, Function.comp, hr (z_in_o i)]; congr 1; exact Subtype.ext (aeval_X _ i).symm
  have hO : ∀ {y}, y ∈ (S.fiber_of_relation_finite l z₀).toFinset → ∀ i, y i ∈ O := fun hy =>
    S.membership_in_valuation_subring_via_iteration l (hT.1 hy).1 O o ((hT.1 hy).2.symm ▸ z_in_o)
  have hc : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → valuation_ideal_condition O y (witt_ideal k (r ∘ y)) := fun hy => ⟨o, hy, fun P => by
    change aeval _ P = 0 ↔ _
    rw [aeval_homogeneous_scaling_independence_valuation hy, hr (zeta_theta_valuation_subring.aeval_in_over_ring o hy P), r2]⟩
  obtain ⟨G, hG⟩ := zeta_theta_valuation_subring.iterate_is_polynomial_evaluation S l
  have hm : ∀ y ∈ (S.fiber_of_relation_finite l z₀).toFinset, r ∘ y ∈ (S.fiber_of_relation_finite l z).toFinset := fun y hy => hT'.2
    ⟨fun P hP => ((hc (hO hy)).2.2 P).2 (by rw [show aeval y P = 0 from (hT.1 hy).1 hP, map_zero]; exact zero_lt_one), by
      rw [← hG, ← z_decomposition, ← (hT.1 hy).2, ← hG]; exact funext fun i => aeval_homogeneous_scaling_independence_valuation (hO hy) _⟩
  have h_main_bound_3 : ∀ (θ : S.R) (χ : Polynomial S.R), χ.map f =
      ∏ y ∈ (S.fiber_of_relation_finite l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) →
      χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.fiber_of_relation_finite l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval (r ∘ y) θ)) := fun θ χ h => by
    let g : S.R →+* O := f.codRestrict O fun P => zeta_theta_valuation_subring.aeval_in_over_ring o z_in_o P
    have e1 : χ.map g = ∏ y ∈ (S.fiber_of_relation_finite l z₀).toFinset.attach,
        (Polynomial.X - Polynomial.C (⟨aeval y.1 θ, zeta_theta_valuation_subring.aeval_in_over_ring o (hO y.2) θ⟩ : O)) := by
      apply Polynomial.map_injective O.subtype O.subtype_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      refine h.trans ((Finset.prod_attach _ _).symm.trans (Finset.prod_congr rfl fun y _ => ?_))
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have e2 : (aeval z : S.R →ₐ[k] Ω).toRingHom = ρ.comp g :=
      RingHom.ext fun P => ((r1 (f.rangeRestrict P)).trans (hξ P)).symm
    rw [e2, ← Polynomial.map_map, e1, Polynomial.map_prod, ← Finset.prod_attach (S.fiber_of_relation_finite l z₀).toFinset]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, aeval_homogeneous_scaling_independence_valuation (hO y.2), hr]
  have hsur : ∀ w ∈ (S.fiber_of_relation_finite l z).toFinset, ∃ y ∈ (S.fiber_of_relation_finite l z₀).toFinset, r ∘ y = w := fun w hw => by
    obtain ⟨c, hc⟩ := D.separation_valuation_existence (k := k) _ (S.fiber_of_relation_finite l z)
    obtain ⟨ψ, -, -, hψ⟩ := S.monic_polynomial_factorization_exists hS l hz₀ (∑ i, c i • X i)
    obtain ⟨y₁, a1, a2⟩ := S.surjectivity_of_iterated_substitution_on_valid_points l (y := z₀) hz₀.ge
    have key : ∀ (K : Type) [Field K] [Algebra k K] (y : S.ι → K), aeval y (ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom
        (∑ i, c i • X i)) = (ψ.map (aeval (S.primrec_fst_of_tuple^[l] y) : S.R →ₐ[k] K).toRingHom).eval (aeval y (∑ i, c i • X i : S.R)) := by
      intro K _ _ y
      refine (Polynomial.hom_eval₂ ψ _ (aeval y : S.R →ₐ[k] K).toRingHom _).trans ?_
      rw [Polynomial.eval_map, ← hG]
      congr 1
      exact RingHom.ext fun P => comp_aeval_apply G (aeval y) P
    have box_power : ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom (∑ i, c i • X i) ∈ S.I :=
      ((S.invariance_of_property_under_iterated_substitution l a1).1 (a2.symm ▸ hz₀)).le ((key L y₁).trans (by
        rw [a2, hψ, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (hT.2 ⟨a1, a2⟩) (by
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])))
    have box_scalar_multiple := (key Ω w).symm.trans ((hT'.1 hw).1 box_power)
    rw [(hT'.1 hw).2, h_main_bound_3 _ ψ hψ, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at box_scalar_multiple
    obtain ⟨y, hy, card_le_two_pow_threshold⟩ := box_scalar_multiple
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at card_le_two_pow_threshold
    simp only [map_sum, map_smul, aeval_X] at card_le_two_pow_threshold
    exact ⟨y, hy, hc (hT'.1 (hm y hy)) (hT'.1 hw) card_le_two_pow_threshold.symm⟩
  rw [h_main_bound_3 θ χ h3, ← Finset.prod_fiberwise_of_maps_to hm]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Finset.prod_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.prod_const]
  congr 1
  obtain ⟨y, hy, rfl⟩ := hsur w hw
  rw [← he _ (hT'.1 hw).1 (hT'.1 hw).2 L y O ((S.invariance_of_property_under_iterated_substitution l (hT.1 hy).1).1 ((hT.1 hy).2.symm ▸ hz₀)) (hc (hO hy)),
    ← Set.ncard_coe_finset]
  congr 1
  ext y'
  rw [Finset.mem_coe, Finset.mem_filter, of_target, Set.mem_setOf_eq, (hT.1 hy).2, ← and_assoc, ← hT]
  refine and_congr_right fun hy' => funext_iff.trans (forall_congr' fun i => ?_)
  rw [Function.comp, Function.comp, hr (hO hy' i), hr (hO hy i), ← sub_eq_zero, ← map_sub, r2]; rfl

omit hS in
theorem root_multiplicity_of_linear_product {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K) (e : T → ℕ)
    (b : K) : (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b =
      ∑ a ∈ s, if f a = b then e a else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul, ih, Finset.sum_insert ha]
    · congr 1
      split_ifs with h
      · subst h; exact Polynomial.rootMultiplicity_X_sub_C_pow _ _
      · apply Polynomial.rootMultiplicity_eq_zero
        rw [Polynomial.IsRoot.def]
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact fun h' => h (sub_eq_zero.mp (pow_eq_zero_iff'.mp h').1).symm
    · exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))

omit hS in
theorem root_multiplicity_bounded_by_max_exponent {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (Λ : ℕ) (hf : Set.InjOn f s) (he : ∀ a ∈ s, e a ≤ Λ) (b : K) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b ≤ Λ := by
  rw [root_multiplicity_of_linear_product]
  by_cases hb : ∃ a ∈ s, f a = b
  · obtain ⟨a, ha, hab⟩ := hb
    rw [Finset.sum_eq_single a]
    · rw [if_pos hab]; exact he a ha
    · intro c hc hca
      rw [if_neg]
      intro hcb
      exact hca (hf hc ha (hcb.trans hab.symm))
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro a ha; rw [if_neg]; exact fun h => hb ⟨a, ha, h⟩

omit hS in
theorem root_multiplicity_bound_from_roots {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (he : ∀ a ∈ s, 0 < e a) (b : K) (t : Set T)
    (ht : ∀ a ∈ t, a ∈ s ∧ f a = b) :
    t.ncard ≤ (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b := by
  classical
  rw [root_multiplicity_of_linear_product, ← Finset.sum_filter]
  calc t.ncard ≤ (s.filter fun a => f a = b).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun a ha => by simpa using ht a ha) (Finset.finite_toSet _)
    _ = ∑ a ∈ s.filter (fun a => f a = b), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha => he a (Finset.mem_filter.mp ha).1

omit hS in
theorem evaluated_ideal_is_prime {T L : Type} [Field L] [Algebra k L] (y : T → L) : (witt_ideal k y).IsPrime :=
  RingHom.ker_isPrime _

omit hS in
theorem eval_commutes_with_shift (l : ℕ) (y : S.ι → Ω) :
    witt_ideal k (S.primrec_fst_of_tuple^[l] y) = S.push^[l] (witt_ideal k y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' S.primrec_fst_of_tuple, Function.iterate_succ_apply' S.push, S.commutation_of_transform_and_push, ih]

omit hS in
theorem shift_preserves_property_ideal_transform_2 (l : ℕ) {y : S.ι → Ω} (h : S.is_pull_family y) : S.is_pull_family (S.primrec_fst_of_tuple^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [Function.iterate_succ_apply' S.primrec_fst_of_tuple]; exact ih.primrec_fst_of_tuple

omit hS in
theorem push_iterate_membership_iff_bind_iterate (l : ℕ) (P : Ideal S.R) (ρ : S.R) :
    ρ ∈ S.push^[l] P ↔ (⇑(bind₁ S.F))^[l] ρ ∈ P := by
  induction l generalizing P with
  | zero => exact Iff.rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply S.push, ih, Function.iterate_succ_apply' (⇑(bind₁ S.F))]
    exact Iff.rfl

omit hS in
theorem aeval_bind_shift_commute (l : ℕ) (y : S.ι → Ω) (ρ : S.R) :
    aeval y ((⇑(bind₁ S.F))^[l] ρ) = aeval (S.primrec_fst_of_tuple^[l] y) ρ := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' (⇑(bind₁ S.F)), aeval_bind₁]
    exact ih (S.primrec_fst_of_tuple y)

omit hS in
theorem shift_commutes_with_algebra_map_ideal_transform {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L) (l : ℕ)
    (y : S.ι → Ω) : S.primrec_fst_of_tuple^[l] (φ ∘ y) = φ ∘ S.primrec_fst_of_tuple^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    have h1 : S.primrec_fst_of_tuple (φ ∘ y) = φ ∘ S.primrec_fst_of_tuple y := by
      funext i
      exact (MvPolynomial.comp_aeval_apply y φ (S.F i)).symm
    rw [Function.iterate_succ_apply, h1, ih]
    rfl

omit hS in
theorem eval_invariant_under_algebra_map {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L)
    (y : S.ι → Ω) :
    witt_ideal k (φ ∘ y) = witt_ideal k y := by
  ext P
  show aeval (fun i => φ (y i)) P = 0 ↔ aeval y P = 0
  rw [← MvPolynomial.comp_aeval_apply]
  exact map_eq_zero_iff φ (RingHom.injective φ.toRingHom)

omit hS in
theorem aeval_into_valuation_subring_ideal_transform {T L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : T → L) (hy : ∀ i, y i ∈ O) (Q : MvPolynomial T k) :
    aeval y Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hO a
  | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (hy i)

omit hS in
theorem adjoin_subset_valuation_subring_ideal_transform {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (s : Set L) (hs : s ⊆ O) : ∀ a ∈ Algebra.adjoin k s, a ∈ O := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap r => exact hO r
  | add _ _ _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul _ _ _ _ hx hy => exact O.mul_mem _ _ hx hy

omit hS in
theorem shift_iterate_membership_in_subring {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L)
    (hA : Over k A) (j : ℕ) (w : S.ι → L) (hw : S.is_pull_family w) (h : ∀ i, S.primrec_fst_of_tuple^[j] w i ∈ A)
    (i : S.ι) : w i ∈ A := by
  induction j generalizing w i with
  | zero => exact h i
  | succ j ih =>
    have h1 : ∀ i, S.primrec_fst_of_tuple w i ∈ A := fun i => ih (S.primrec_fst_of_tuple w) hw.primrec_fst_of_tuple h i
    exact (reduction_valuation_roth.D.integral_iff_valuation_subring _ (w i)).mp (S.integral_element_under_transform hw i) A
      (adjoin_subset_valuation_subring_ideal_transform A hA _ (by rintro _ ⟨i, rfl⟩; exact h1 i))

omit hS in
theorem valuation_linear_combination_bound_ideal_transform {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L) (hA : Over k A)
    (c : S.ι → k) (w u : S.ι → L) (h : ∀ i, A.valuation (w i - u i) < 1) :
    A.valuation (∑ i, c i • w i - ∑ i, c i • u i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [← smul_sub, Algebra.smul_def, Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (A.valuation_le_one ⟨_, hA (c i)⟩)) (h i)

omit hS in
theorem extend_valuation_subring_ideal_transform {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ A : ValuationSubring L, (∀ x ∈ O, algebraMap K L x ∈ A) ∧
      ∀ x ∈ O, O.valuation x < 1 → A.valuation (algebraMap K L x) < 1 := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp O.subtype)
  refine ⟨A, fun x hx => hA ⟨x, hx⟩, fun x hx ratio_le_sum_cross => ?_⟩
  have h1 : ¬ IsUnit (⟨x, hx⟩ : O) := by
    rw [O.valuation_eq_one_iff]; exact ne_of_lt ratio_le_sum_cross
  rcases A.valuation_lt_one_or_eq_one ⟨algebraMap K L x, hA ⟨x, hx⟩⟩ with h3 | h3
  · exact h3
  · exact absurd (hloc.map_nonunit _ ((A.valuation_eq_one_iff _).mpr h3)) h1

theorem bounded_ncard_from_prime_ideal {l Λ : ℕ} {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) (hΛ : ∀ D' e, D'.IsPrime → S.I ≤ D' →
    S.push^[l] D' = D → S.Loc l D' e → e ≤ Λ) : ∃ ρ ∉ D, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
      (O : ValuationSubring Ω) (P), S.is_pull_family y → valuation_ideal_condition O y P → ρ ∉ S.push^[l] P → (S.of_target O l y).ncard ≤ Λ := by
  classical
  obtain ⟨K, _, _, _, z, hz⟩ := reduction_valuation_roth.D.evaluation_2 h
  have hfin := S.fiber_of_relation_finite l z
  obtain ⟨c, hc⟩ := reduction_valuation_roth.D.separation_valuation_existence (k := k) _ hfin
  obtain ⟨θ, aeval_eq_theta⟩ : ∃ θ : S.R, ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L),
      aeval w θ = ∑ i, c i • w i :=
    ⟨∑ i, MvPolynomial.C (c i) * X i, fun L _ _ w => by simp [Algebra.smul_def]⟩
  obtain ⟨χ, h_derivation_degree, -, hχ⟩ := S.universal_monic_polynomial_with_multiplicities hS l θ
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L), S.is_pull_family w →
      ∃ e, S.Loc l (witt_ideal k w) e ∧ 0 < e := by
    intro L _ _ w hw
    obtain ⟨e, he, -, hl, -⟩ := S.exists_loc_at_point hS l (evaluated_ideal_is_prime w) hw
    exact ⟨e, hl, he⟩
  let E : (S.ι → K) → ℕ := fun w => if hw : S.is_pull_family w then Classical.choose (hE K w hw) else 0
  have h_applied_3 : ∀ w, S.is_pull_family w → S.primrec_fst_of_tuple^[l] w = z → S.Loc l (witt_ideal k w) (E w) := by
    intro w hw _
    simp only [E, dif_pos hw]
    exact (Classical.choose_spec (hE K w hw)).1
  have h_is_pull_family_3 : S.is_pull_family z := by show S.I ≤ witt_ideal k z; rw [hz]; exact h'
  have h_chi_apply_2 := hχ K z E h_is_pull_family_3 h_applied_3
  obtain ⟨ρ, hρ, h_one_le_rho⟩ := reduction_valuation_roth.D.uniform_root_multiplicity_bound (aeval z : S.R →ₐ[k] K).toRingHom χ h_derivation_degree Λ (by
    intro a
    rw [h_chi_apply_2]
    refine root_multiplicity_bounded_by_max_exponent _ _ _ Λ ?_ ?_ a
    · intro w hw w' hw' heq
      have hw1 := (S.fiber_of_relation_finite l z).mem_toFinset.mp hw
      have exists_lift_with_decomposition := (S.fiber_of_relation_finite l z).mem_toFinset.mp hw'
      apply hc hw1 exists_lift_with_decomposition
      have e1 := aeval_eq_theta K w
      have e2 := aeval_eq_theta K w'
      simp only at heq ⊢
      rw [← e1, ← e2]
      exact heq
    · intro w hw
      have hw := (S.fiber_of_relation_finite l z).mem_toFinset.mp hw
      exact hΛ _ _ (evaluated_ideal_is_prime w) hw.1 (by rw [← eval_commutes_with_shift, hw.2, hz])
        (h_applied_3 w hw.1 hw.2))
  refine ⟨ρ, fun hmem => hρ ?_, ?_⟩
  · rw [← hz] at hmem
    simpa [witt_ideal] using hmem
  intro Ω' _ _ y O P hy hP h_rho_bound
  obtain ⟨A, h_key_result, hAv⟩ := extend_valuation_subring_ideal_transform (L := AlgebraicClosure Ω') O
  let ι' : Ω' →ₐ[k] AlgebraicClosure Ω' :=
    IsScalarTower.toAlgHom k Ω' (AlgebraicClosure Ω')
  have hι' : ∀ x, ι' x = algebraMap Ω' (AlgebraicClosure Ω') x := fun x => rfl
  have intro_hypothesis : Over k O := hP.1
  have h_key_input : ∀ i, y i ∈ O := hP.2.1
  have integral_sq_bound : Over k A := fun r => by
    have := h_key_result _ (intro_hypothesis r)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hyb : S.is_pull_family (ι' ∘ y) := by
    show S.I ≤ witt_ideal k (ι' ∘ y)
    rw [eval_invariant_under_algebra_map]
    exact hy
  have h_comp_mem : ∀ i, (ι' ∘ y) i ∈ A := fun i => h_key_result _ (h_key_input i)
  have h_is_pull_family_2 : S.is_pull_family (S.primrec_fst_of_tuple^[l] (ι' ∘ y)) := shift_preserves_property_ideal_transform_2 S l hyb
  have canonical_iterate_in_set : ∀ i, S.primrec_fst_of_tuple^[l] (ι' ∘ y) i ∈ A := fun i => by
    have := aeval_into_valuation_subring_ideal_transform A integral_sq_bound _ h_comp_mem ((⇑(bind₁ S.F))^[l] (X i))
    rwa [aeval_bind_shift_commute, aeval_X] at this
  have pull_family_member_in_a : ∀ w, S.is_pull_family w → S.primrec_fst_of_tuple^[l] w = S.primrec_fst_of_tuple^[l] (ι' ∘ y) → ∀ i, w i ∈ A :=
    fun w hw exists_lift_with_decomposition i => shift_iterate_membership_in_subring S A integral_sq_bound l w hw (by rw [exists_lift_with_decomposition]; exact canonical_iterate_in_set) i
  let E' : (S.ι → AlgebraicClosure Ω') → ℕ := fun w =>
    if hw : S.is_pull_family w then Classical.choose (hE _ w hw) else 0
  have h_canonical_choice_eq_2 : ∀ w, S.is_pull_family w → S.primrec_fst_of_tuple^[l] w = S.primrec_fst_of_tuple^[l] (ι' ∘ y) →
      S.Loc l (witt_ideal k w) (E' w) := by
    intro w hw _
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).1
  have h_pull_family_pos : ∀ w, S.is_pull_family w → 0 < E' w := by
    intro w hw
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).2
  have h_chi_apply := hχ (AlgebraicClosure Ω') (S.primrec_fst_of_tuple^[l] (ι' ∘ y)) E' h_is_pull_family_2 h_canonical_choice_eq_2
  have mem_adjoin : ∀ Q : S.R, aeval (S.primrec_fst_of_tuple^[l] (ι' ∘ y)) Q ∈ A :=
    aeval_into_valuation_subring_ideal_transform A integral_sq_bound _ canonical_iterate_in_set
  obtain ⟨K2, _, _, red, -, -, h_main_bound_3, -⟩ := reduction_valuation_roth.D.witte_vector_constant_coeff A integral_sq_bound
  let ev : S.R →+* A :=
    { toFun := fun Q => ⟨aeval (S.primrec_fst_of_tuple^[l] (ι' ∘ y)) Q, mem_adjoin Q⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let g : (S.ι → AlgebraicClosure Ω') → A := fun w =>
    if hw : aeval w θ ∈ A then ⟨aeval w θ, hw⟩ else 0
  have hg : ∀ w, (∀ i, w i ∈ A) → (g w : AlgebraicClosure Ω') = aeval w θ := by
    intro w hw
    simp only [g, dif_pos (aeval_into_valuation_subring_ideal_transform A integral_sq_bound w hw θ)]
  have aeval_homogeneous_scaling_independence_valuation : χ.map ev = ∏ w ∈ (S.fiber_of_relation_finite l (S.primrec_fst_of_tuple^[l] (ι' ∘ y))).toFinset,
      (Polynomial.X - Polynomial.C (g w)) ^ (E' w) := by
    apply Polynomial.map_injective A.subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have h1 : A.subtype.comp ev = (aeval (S.primrec_fst_of_tuple^[l] (ι' ∘ y)) : S.R →ₐ[k] _).toRingHom :=
      RingHom.ext fun Q => rfl
    rw [h1, h_chi_apply]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw' := (S.fiber_of_relation_finite l _).mem_toFinset.mp hw
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      ValuationSubring.coe_subtype, hg w (pull_family_member_in_a w hw'.1 hw'.2)]
  have hx : aeval (S.primrec_fst_of_tuple^[l] (ι' ∘ y)) ρ = ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) := by
    rw [shift_commutes_with_algebra_map_ideal_transform, aeval_bind_shift_commute]
    exact (MvPolynomial.comp_aeval_apply (S.primrec_fst_of_tuple^[l] y) ι' ρ).symm
  have h_red_ne_zero : (red.comp ev) ρ ≠ 0 := by
    intro h0
    have hlt : A.valuation (aeval (S.primrec_fst_of_tuple^[l] (ι' ∘ y)) ρ) < 1 := (h_main_bound_3 (ev ρ)).mp h0
    rw [hx] at hlt
    have hnot : ¬ O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) < 1 := by
      rw [← hP.2.2]
      exact fun hm => h_rho_bound ((push_iterate_membership_iff_bind_iterate S l P ρ).mpr hm)
    have h_x_ne_zero := aeval_into_valuation_subring_ideal_transform O intro_hypothesis y h_key_input ((⇑(bind₁ S.F))^[l] ρ)
    have hx1 : O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) = 1 :=
      le_antisymm (O.valuation_le_one ⟨_, h_x_ne_zero⟩) (not_lt.mp hnot)
    have hx0 : aeval y ((⇑(bind₁ S.F))^[l] ρ) ≠ 0 := by
      intro k_nonneg_2
      rw [k_nonneg_2, Valuation.map_zero] at hx1
      exact zero_ne_one hx1
    have hxi : (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹ ∈ O :=
      O.mem_of_valuation_le_one _ (by rw [map_inv₀, hx1, inv_one])
    have h1 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) ≤ 1 :=
      A.valuation_le_one ⟨_, h_key_result _ hxi⟩
    have h2 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) *
        ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hlt
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one, Valuation.map_one] at h2
    exact lt_irrefl _ h2
  have hbound := h_one_le_rho K2 (red.comp ev) h_red_ne_zero (red (g (ι' ∘ y)))
  rw [← Polynomial.map_map, aeval_homogeneous_scaling_independence_valuation, Polynomial.map_prod] at hbound
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hbound
  refine le_trans ?_ hbound
  have hinj : Function.Injective (fun w : S.ι → Ω' => ι' ∘ w) := fun a b hab =>
    funext fun i => (ι' : Ω' →+* AlgebraicClosure Ω').injective (congrFun hab i)
  rw [← Set.ncard_image_of_injective _ hinj]
  refine root_multiplicity_bound_from_roots _ (fun w => red (g w)) E' (fun w hw => h_pull_family_pos w
    ((S.fiber_of_relation_finite l _).mem_toFinset.mp hw).1) _ _ ?_
  rintro _ ⟨y', ⟨h_y_prime_exists, h_eq_9, h_triple_5⟩, rfl⟩
  have h_main_implication_7 : S.is_pull_family (ι' ∘ y') := by
    show S.I ≤ witt_ideal k (ι' ∘ y')
    rw [eval_invariant_under_algebra_map]
    exact h_y_prime_exists
  have happ : S.primrec_fst_of_tuple^[l] (ι' ∘ y') = S.primrec_fst_of_tuple^[l] (ι' ∘ y) := by
    rw [shift_commutes_with_algebra_map_ideal_transform, shift_commutes_with_algebra_map_ideal_transform, h_eq_9]
  refine ⟨(S.fiber_of_relation_finite l _).mem_toFinset.mpr ⟨h_main_implication_7, happ⟩, ?_⟩
  show red (g (ι' ∘ y')) = red (g (ι' ∘ y))
  rw [← sub_eq_zero, ← map_sub, h_main_bound_3]
  have hc1 : ((g (ι' ∘ y') - g (ι' ∘ y) : A) : AlgebraicClosure Ω') =
      aeval (ι' ∘ y') θ - aeval (ι' ∘ y) θ := by
    rw [← hg _ (pull_family_member_in_a _ h_main_implication_7 happ), ← hg _ h_comp_mem]
    rfl
  rw [hc1, aeval_eq_theta, aeval_eq_theta]
  refine valuation_linear_combination_bound_ideal_transform S A integral_sq_bound c _ _ fun i => ?_
  have tendsto_v := h_triple_5 i
  have hmi : y' i - y i ∈ O := O.mem_of_valuation_le_one _ (le_of_lt tendsto_v)
  have := hAv _ hmi tendsto_v
  rwa [map_sub] at this
omit hS [IsAlgClosed k] in
theorem resultant_derivative_nonzero_iff_separable {K : Type} [Field K] {f : Polynomial K} (hf : f.Monic) {N : ℕ}
    (hN : f.natDegree = N) :
    f.resultant (Polynomial.derivative f) N (N - 1) ≠ 0 ↔ f.Separable := by
  have hg : (Polynomial.derivative f).natDegree ≤ N - 1 :=
    hN ▸ Polynomial.natDegree_derivative_le f
  obtain ⟨j, hj⟩ : ∃ j, N - 1 = (Polynomial.derivative f).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' hg).symm⟩
  rw [hj, Polynomial.resultant_add_right_deg _ _ _ _ j le_rfl]
  have h1 : f.coeff N = 1 := hN ▸ hf.coeff_natDegree
  rw [h1, one_pow, one_mul, ← hN, ← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime hf]
  rfl

omit hS [IsAlgClosed k] in
theorem aeval_valuation_subring_closure {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem determinant_valuation_factorization : ∃ Δ ∉ S.I, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω), S.is_pull_family z →
    aeval z Δ ≠ 0 → {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple y = z}.ncard = S.d ^ S.n) ∧
    (∀ D : Ideal S.R, D.IsPrime → S.I ≤ D → S.not_locally_trivial D → Δ ∈ S.push D) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (D) (E : IntermediateField k Ω)
      (v : surjective_valuation_structure k E), O.comap (algebraMap E Ω) = valuation_subring_of_valuation_reduction_valuation_roth v → S.field_data y → valuation_ideal_condition O y D → Δ ∉ S.push D → S.subfield_gen (S.primrec_fst_of_tuple y) ≤ E → valuation_cover O (E ⊔ S.subfield_gen y : IntermediateField k Ω) E := by
  classical
  obtain ⟨K0, _, _, _, residual_vector, hy0⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) S.prime
  have h_is_pull_family_8 : S.is_pull_family residual_vector := hy0.ge
  have h_min_spec : S.field_data (S.primrec_fst_of_tuple residual_vector) := (S.algebraic_independence_iff_after h_is_pull_family_8).2 hy0
  have h_span_finite := S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)
  obtain ⟨c, hc⟩ := reduction_valuation_roth.D.separation_valuation_existence (k := k) _ h_span_finite
  set θ : S.R := ∑ i, C (c i) * X i with h_theta_def
  have hθ : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω'),
      aeval y θ = ∑ i, c i • y i := by
    intro Ω' _ _ y
    simp [h_theta_def, Algebra.smul_def]
  obtain ⟨χ, h_nat_degree_bound_3, total_coeff_degree, H_product_rule⟩ := S.universal_monic_polynomial_with_multiplicities hS 1 θ
  have h_deriv_degree_le : χ.natDegree = S.d ^ S.n := by simpa using total_coeff_degree
  have valuation_bound_submodule : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have hloc : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (_ : S.is_pull_family y),
      ∃ e, 0 < e ∧ S.Loc 1 (witt_ideal k y) e := by
    intro Ω' _ _ y h
    have hp : (witt_ideal k y).IsPrime := RingHom.ker_isPrime _
    obtain ⟨e, he, -, hl, -⟩ := S.exists_loc_at_point hS 1 hp h
    exact ⟨e, he, hl⟩
  have hP : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] (z : S.ι → Ω'), S.is_pull_family z →
      ∃ e : (S.ι → Ω') → ℕ, (∀ y, S.is_pull_family y → 0 < e y ∧ S.Loc 1 (witt_ideal k y) (e y)) ∧
        χ.map (aeval z).toRingHom = ∏ y ∈ (S.fiber_of_relation_finite 1 z).toFinset,
          (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
    intro Ω' _ _ _ z hz
    refine ⟨fun y => if h : S.is_pull_family y then (hloc Ω' y h).choose else 0, fun y hy => ?_, ?_⟩
    · simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec
    · refine H_product_rule Ω' z _ hz fun y hy _ => ?_
      simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec.2
  have hsep : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (z : S.ι → Ω'),
      aeval z (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) ≠ 0 ↔
        (χ.map (aeval z).toRingHom).Separable := by
    intro Ω' _ _ z
    rw [← resultant_derivative_nonzero_iff_separable (h_nat_degree_bound_3.map _) ((h_nat_degree_bound_3.natDegree_map _).trans h_deriv_degree_le),
      Polynomial.derivative_map, Polynomial.resultant_map_map]
    rfl
  have hinj : ∀ a ∈ (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset,
      ∀ b ∈ (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset, aeval a θ = aeval b θ → a = b := by
    intro a ha b hb hab
    refine hc ((Set.Finite.mem_toFinset _).1 ha) ((Set.Finite.mem_toFinset _).1 hb) ?_
    simpa [hθ] using hab
  have hcard0 : (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset.card = S.d ^ S.n := by
    have := S.ncard_shift_preimage_set hS 1 h_min_spec
    rw [Set.ncard_eq_toFinset_card _ (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector))] at this
    simpa using this
  refine ⟨χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1), ?_, ?_, ?_, ?_⟩
  · intro hmem
    have h_is_pull : S.is_pull_family (S.primrec_fst_of_tuple residual_vector) := h_min_spec.ge
    obtain ⟨e, he, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩ := hP K0 (S.primrec_fst_of_tuple residual_vector) h_is_pull
    have image_in_v : ∀ y ∈ (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset, S.is_pull_family y :=
      fun y hy => ((Set.Finite.mem_toFinset _).1 hy).1
    have hsum : ∑ y ∈ (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset, e y = S.d ^ S.n := by
      have := congrArg Polynomial.natDegree map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
      rw [h_nat_degree_bound_3.natDegree_map, h_deriv_degree_le, Polynomial.natDegree_prod_of_monic _ _
        (fun y _ => (Polynomial.monic_X_sub_C _).pow _)] at this
      rw [Finset.sum_congr rfl fun y _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]] at this
      exact this.symm
    have h1 : ∀ y ∈ (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset, e y = 1 := by
      have := (Finset.sum_eq_sum_iff_of_le (f := fun _ => 1) (g := e)
        (s := (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset)
        fun y hy => (he y (image_in_v y hy)).1).1
          (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard0, hsum])
      exact fun y hy => (this y hy).symm
    have homogeneous_submodule_as_span : (χ.map (aeval (S.primrec_fst_of_tuple residual_vector)).toRingHom).Separable := by
      rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Finset.prod_congr rfl fun y hy => by rw [h1 y hy, pow_one]]
      exact Polynomial.separable_prod_X_sub_C_iff'.2 hinj
    refine (hsep K0 (S.primrec_fst_of_tuple residual_vector)).2 homogeneous_submodule_as_span ?_
    exact (RingHom.mem_ker).1 (h_is_pull hmem)
  · intro Ω' _ _ _ z hz hΔ
    obtain ⟨e, he, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩ := hP Ω' z hz
    have homogeneous_submodule_as_span := (hsep Ω' z).1 hΔ
    have hle := S.preimage_under_shift_ncard_bound 1 z
    rw [Set.ncard_eq_toFinset_card _ (S.fiber_of_relation_finite 1 z), one_mul] at hle
    show {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[1] y = z}.ncard = S.d ^ S.n
    rw [Set.ncard_eq_toFinset_card _ (S.fiber_of_relation_finite 1 z)]
    refine le_antisymm hle ?_
    have rational_in_zmultiples_implies_zero : χ.map (aeval z).toRingHom ≠ 0 := (h_nat_degree_bound_3.map _).ne_zero
    have hroots : (χ.map (aeval z).toRingHom).roots.toFinset ⊆
        (S.fiber_of_relation_finite 1 z).toFinset.image fun y => aeval y θ := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots rational_in_zmultiples_implies_zero, Polynomial.IsRoot, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff] at ha
      obtain ⟨y, hy, hy0⟩ := ha
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy0
      exact Finset.mem_image.2 ⟨y, hy, (sub_eq_zero.1 (pow_eq_zero_iff'.1 hy0).1).symm⟩
    calc S.d ^ S.n = (χ.map (aeval z).toRingHom).roots.card := by
          rw [IsAlgClosed.card_roots_eq_natDegree, h_nat_degree_bound_3.natDegree_map, h_deriv_degree_le]
      _ = (χ.map (aeval z).toRingHom).roots.toFinset.card :=
          (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots homogeneous_submodule_as_span)).symm
      _ ≤ _ := Finset.card_le_card hroots
      _ ≤ _ := Finset.card_image_le
  · intro D hD hID asymptotic_coefficient_limit
    by_contra hnot
    simp only [geometric_setup_reduction_valuation_roth.not_locally_trivial] at asymptotic_coefficient_limit
    apply asymptotic_coefficient_limit
    obtain ⟨K1, _, _, _, w, hw⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) hD
    have is_pull_family_7 : S.is_pull_family w := by show S.I ≤ witt_ideal k w; rw [hw]; exact hID
    have h_is_pull : S.is_pull_family (S.primrec_fst_of_tuple w) := is_pull_family_7.primrec_fst_of_tuple
    obtain ⟨e, he, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩ := hP K1 (S.primrec_fst_of_tuple w) h_is_pull
    have h_denom_bound : aeval (S.primrec_fst_of_tuple w) (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n)
        (S.d ^ S.n - 1)) ≠ 0 := by
      intro h0
      apply hnot
      show _ ∈ Ideal.comap _ D
      rw [Ideal.mem_comap, ← hw]
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker, MvPolynomial.aeval_bind₁]
      exact h0
    have homogeneous_submodule_as_span := (hsep K1 (S.primrec_fst_of_tuple w)).1 h_denom_bound
    have h_mem_subfield_gen : w ∈ (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple w)).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨is_pull_family_7, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (aeval w θ)) ^ e w ∣
        χ.map (aeval (S.primrec_fst_of_tuple w)).toRingHom := by
      rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]; exact Finset.dvd_prod_of_mem _ h_mem_subfield_gen
    have hle : e w ≤ 1 := ((Polynomial.le_rootMultiplicity_iff (h_nat_degree_bound_3.map _).ne_zero).2 hdvd).trans
      (Polynomial.rootMultiplicity_le_one_of_separable homogeneous_submodule_as_span _)
    have h1 : e w = 1 := le_antisymm hle (he w is_pull_family_7).1
    have := (he w is_pull_family_7).2
    rwa [h1, hw] at this
  · intro Ω' _ _ y O D E v ratio_le_sum_cross hy h_val_ideal hΔ hE
    let G : S.ι ⊕ Unit → S.R := Sum.elim S.F fun _ => θ
    have h_pair_in_s : ∀ P : S.R, aeval residual_vector P ∈ S.subfield_gen residual_vector := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
    have subfield_gen_canonical_le : S.subfield_gen (S.primrec_fst_of_tuple residual_vector) ≤ S.subfield_gen residual_vector := by
      rw [geometric_setup_reduction_valuation_roth.subfield_gen, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩; exact h_pair_in_s (S.F j)
    have hrank : Module.finrank (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) (IntermediateField.extendScalars subfield_gen_canonical_le) =
        S.d ^ S.n := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le subfield_gen_canonical_le]; exact S.relfinrank_eq_d_pow_n hy0
    have : FiniteDimensional (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) (IntermediateField.extendScalars subfield_gen_canonical_le) :=
      Module.finite_of_finrank_pos (hrank ▸ valuation_bound_submodule)
    have h_aeval_mem_2 : aeval residual_vector θ ∈ IntermediateField.extendScalars subfield_gen_canonical_le :=
      (IntermediateField.mem_extendScalars subfield_gen_canonical_le).2 (h_pair_in_s θ)
    have hint : IsIntegral (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) (aeval residual_vector θ) :=
      IntermediateField.isIntegral_iff.1
        (IsIntegral.of_finite (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) (⟨_, h_aeval_mem_2⟩ : IntermediateField.extendScalars subfield_gen_canonical_le))
    have hroots : (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset.image (fun y => aeval y θ) ⊆
        ((minpoly (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) (aeval residual_vector θ)).map
          (algebraMap (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) K0)).roots.toFinset := by
      intro a ha
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨h_finite_mem, mem_finset⟩ := (Set.Finite.mem_toFinset _).1 hy'
      have happ : S.primrec_fst_of_tuple y' = S.primrec_fst_of_tuple residual_vector := mem_finset
      have hG' : S.field_data y' := (S.algebraic_independence_iff_after h_finite_mem).1 (happ ▸ h_min_spec)
      obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (hy0.trans hG'.symm)
      have aeval_residual_eq : ∀ P : S.R, τ (aeval residual_vector P) = aeval y' P := by
        intro P
        rw [← hτ]
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      have hfix : ∀ x ∈ S.subfield_gen (S.primrec_fst_of_tuple residual_vector), τ x = x := by
        intro x hx
        simp only [geometric_setup_reduction_valuation_roth.subfield_gen] at hx
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          show τ (aeval residual_vector (S.F j)) = aeval residual_vector (S.F j)
          rw [aeval_residual_eq]; exact congrFun happ j
        | algebraMap x => exact τ.commutes x
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | inv x _ hx => rw [map_inv₀, hx]
        | mul x y _ _ hx hy => rw [map_mul, hx, hy]
      let tau_map : K0 →ₐ[S.subfield_gen (S.primrec_fst_of_tuple residual_vector)] K0 :=
        { τ.toAlgHom.toRingHom with commutes' := fun x => hfix x x.2 }
      have h_aeval_eq_11 : tau_map (aeval residual_vector θ) = aeval y' θ := aeval_residual_eq θ
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, ← h_aeval_eq_11,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hA : IntermediateField.adjoin (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) {aeval residual_vector θ} =
        IntermediateField.extendScalars subfield_gen_canonical_le := by
      refine IntermediateField.eq_of_le_of_finrank_le
        ((IntermediateField.adjoin_simple_le_iff).2 h_aeval_mem_2) ?_
      rw [hrank, IntermediateField.adjoin.finrank hint]
      calc S.d ^ S.n
          = ((S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple residual_vector)).toFinset.image (fun y => aeval y θ)).card := by
            rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), hcard0]
        _ ≤ _ := Finset.card_le_card hroots
        _ ≤ _ := Multiset.toFinset_card_le _
        _ ≤ _ := Polynomial.card_roots' _
        _ = _ := Polynomial.natDegree_map _
    have h_residual_in_adjoin : ∀ i, residual_vector i ∈ IntermediateField.adjoin k (Set.range fun j => aeval residual_vector (G j)) := by
      intro i
      have h1 : residual_vector i ∈
          (IntermediateField.adjoin (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) {aeval residual_vector θ}).restrictScalars k := by
        show residual_vector i ∈ IntermediateField.adjoin (S.subfield_gen (S.primrec_fst_of_tuple residual_vector)) {aeval residual_vector θ}
        rw [hA, IntermediateField.mem_extendScalars]
        exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [IntermediateField.restrictScalars_adjoin] at h1
      refine (IntermediateField.adjoin_le_iff.2 ?_) h1
      rintro x (hx | hx)
      · have hL : S.subfield_gen (S.primrec_fst_of_tuple residual_vector) ≤
            IntermediateField.adjoin k (Set.range fun j => aeval residual_vector (G j)) := by
          rw [geometric_setup_reduction_valuation_roth.subfield_gen, IntermediateField.adjoin_le_iff]
          rintro _ ⟨j, rfl⟩
          exact IntermediateField.subset_adjoin k _ ⟨Sum.inl j, rfl⟩
        exact hL hx
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (), rfl⟩
    have h_mem_iff_mul_eq_zero : ∀ P : S.R, P ∈ S.I ↔ aeval residual_vector P = 0 := fun P => by
      rw [← hy0]; exact RingHom.mem_ker
    have h_mem_iff_eval : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := fun P => by
      rw [← hy]; exact RingHom.mem_ker
    have hprim : ∀ i, ∃ P Q : MvPolynomial (S.ι ⊕ Unit) k, bind₁ G Q ∉ S.I ∧
        bind₁ G Q * X i - bind₁ G P ∈ S.I := by
      intro i
      obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (h_residual_in_adjoin i)
      rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hr
      obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hs
      by_cases hQ : aeval (fun j => aeval residual_vector (G j)) Q = 0
      · refine ⟨0, 1, ?_, ?_⟩
        · rw [h_mem_iff_mul_eq_zero]; simp
        · rw [h_mem_iff_mul_eq_zero]; simp [hrs, hQ]
      · refine ⟨P, Q, ?_, ?_⟩
        · rw [h_mem_iff_mul_eq_zero, MvPolynomial.aeval_bind₁]; exact hQ
        · rw [h_mem_iff_mul_eq_zero, map_sub, map_mul, MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁,
            aeval_X, hrs]
          field_simp
          ring
    obtain ⟨hO, h_key_input, h_theta_diff⟩ := h_val_ideal
    have val_le_one_imp_mem : ∀ P : S.R, aeval y P ∈ O := aeval_valuation_subring_closure O hO h_key_input
    have aeval_homogeneous_scaling_independence_valuation : ∀ (Ω'' : Type) [Field Ω''] [Algebra k Ω''] (y : S.ι → Ω'') (p : Polynomial S.R),
        p.eval₂ (aeval (S.primrec_fst_of_tuple y)).toRingHom (aeval y θ) =
          aeval y (p.eval₂ (bind₁ S.F).toRingHom θ) := by
      intro Ω'' _ _ y p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval₂_add, hp, hq, map_add]
      | monomial n a =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_bind₁]
        rfl
    have nonneg_product_7 : χ.eval₂ (bind₁ S.F).toRingHom θ ∈ S.I := by
      rw [h_mem_iff_mul_eq_zero, ← aeval_homogeneous_scaling_independence_valuation K0 residual_vector χ]
      obtain ⟨e, he, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩ := hP K0 (S.primrec_fst_of_tuple residual_vector) h_min_spec.ge
      rw [← Polynomial.eval_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Polynomial.eval_prod]
      exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨h_is_pull_family_8, rfl⟩)
        (by rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_pow (he residual_vector h_is_pull_family_8).1.ne'])
    have bounded_integral_power_and_root : χ.eval₂ (aeval (S.primrec_fst_of_tuple y)).toRingHom (aeval y θ) = 0 := by
      rw [aeval_homogeneous_scaling_independence_valuation]; exact (h_mem_iff_eval _).1 nonneg_product_7
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (m := S.d ^ S.n) (n := S.d ^ S.n - 1) χ (Polynomial.derivative χ) h_deriv_degree_le.le
      ((Polynomial.natDegree_derivative_le χ).trans (by rw [h_deriv_degree_le])) (Or.inl valuation_bound_submodule.ne')
    have h2 := congrArg (Polynomial.eval₂ (aeval (S.primrec_fst_of_tuple y)).toRingHom (aeval y θ)) hpq
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      bounded_integral_power_and_root, zero_mul, zero_add] at h2
    have h_valuation_eq_3 : O.valuation ((aeval (S.primrec_fst_of_tuple y)).toRingHom
        (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) = 1 := by
      have h3 : (aeval (S.primrec_fst_of_tuple y)).toRingHom
          (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) =
          aeval y (bind₁ S.F
            (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]
      refine le_antisymm ((O.valuation_le_one_iff _).2 (val_le_one_imp_mem _)) ?_
      rw [← not_lt, ← h_theta_diff]
      exact hΔ
    have h_val_lt_one_9 : O.valuation ((Polynomial.derivative χ).eval₂ (aeval (S.primrec_fst_of_tuple y)).toRingHom
        (aeval y θ)) = 1 := by
      have ha : (Polynomial.derivative χ).eval₂ (aeval (S.primrec_fst_of_tuple y)).toRingHom (aeval y θ) ∈ O := by
        rw [aeval_homogeneous_scaling_independence_valuation]; exact val_le_one_imp_mem _
      have hb : q.eval₂ (aeval (S.primrec_fst_of_tuple y)).toRingHom (aeval y θ) ∈ O := by
        rw [aeval_homogeneous_scaling_independence_valuation]; exact val_le_one_imp_mem _
      have hab := congrArg O.valuation h2
      rw [map_mul, h_valuation_eq_3] at hab
      refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
      calc (1 : _) = _ := hab.symm
        _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hb)
    have hV := separable_extension_via_derivative O E v ratio_le_sum_cross (χ.map (aeval (S.primrec_fst_of_tuple y)).toRingHom) (h_nat_degree_bound_3.map _)
      (fun i => ⟨?_, ?_⟩) (θ := aeval y θ) (by rw [Polynomial.eval_map]; exact bounded_integral_power_and_root)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact h_val_lt_one_9)
    rotate_left
    · rw [Polynomial.coeff_map]
      exact hE (IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩))
    · rw [Polynomial.coeff_map]
      have h3 : (aeval (S.primrec_fst_of_tuple y)).toRingHom (χ.coeff i) = aeval y (bind₁ S.F (χ.coeff i)) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]; exact val_le_one_imp_mem _
    have hfy : S.subfield_gen y ≤ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
      rw [geometric_setup_reduction_valuation_roth.subfield_gen, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨P, Q, hQ, hPQ⟩ := hprim i
      have q_in_witt_ideal : aeval y (bind₁ G Q) ≠ 0 := fun h0 => hQ ((h_mem_iff_eval _).2 h0)
      have hpq_apply := (h_mem_iff_eval _).1 hPQ
      rw [map_sub, map_mul, aeval_X, sub_eq_zero] at hpq_apply
      have mem_adjoin : ∀ R : MvPolynomial (S.ι ⊕ Unit) k,
          aeval y (bind₁ G R) ∈ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
        intro R
        rw [MvPolynomial.aeval_bind₁]
        have hsub : Algebra.adjoin k (Set.range fun j => aeval y (G j)) ≤
            (E ⊔ IntermediateField.adjoin k {aeval y θ}).toSubalgebra := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨j, rfl⟩
          rcases j with j | u
          · exact (le_sup_left : E ≤ _) (hE (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩))
          · exact (le_sup_right : IntermediateField.adjoin k {aeval y θ} ≤ _)
              (IntermediateField.mem_adjoin_simple_self k _)
        exact hsub (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
      have : y i = aeval y (bind₁ G P) / aeval y (bind₁ G Q) := by
        rw [eq_div_iff q_in_witt_ideal, mul_comm]; exact hpq_apply
      rw [this]
      exact div_mem (mem_adjoin P) (mem_adjoin Q)
    intro a ha
    exact hV a (sup_le le_sup_left hfy ha)

theorem existence_of_nonvanishing_polynomial_ideal_transform (l : ℕ) (θ : S.R) : ∃ g' : S.R, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.is_pull_family z →
      (aeval z g' ≠ 0 ↔ ∀ y, S.is_pull_family y → S.primrec_fst_of_tuple^[l] y = z → aeval y θ ≠ 0) := by
  classical
  obtain ⟨χ, -, -, hχ⟩ := S.universal_monic_polynomial_with_multiplicities hS l θ
  refine ⟨χ.coeff 0, fun Ω _ _ _ z hz => ?_⟩
  have hex : ∀ y : S.ι → Ω, S.is_pull_family y → ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l (witt_ideal k y) e ∧
      ∀ e', S.Loc l (witt_ideal k y) e' → e' = e := fun y hy =>
    S.exists_loc_at_point hS l (RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)) hy
  let e : (S.ι → Ω) → ℕ := fun y => if h : S.is_pull_family y then Classical.choose (hex y h) else 0
  have he : ∀ y, S.is_pull_family y → 0 < e y ∧ S.Loc l (witt_ideal k y) (e y) := by
    intro y hy
    simp only [e, dif_pos hy]
    exact ⟨(Classical.choose_spec (hex y hy)).1, (Classical.choose_spec (hex y hy)).2.2.1⟩
  have h1 := hχ Ω z e hz fun y hy _ => (he y hy).2
  have h2 : aeval z (χ.coeff 0) = ∏ y ∈ (S.fiber_of_relation_finite l z).toFinset, (0 - aeval y θ) ^ e y := by
    have h3 := congrArg (fun p => Polynomial.coeff p 0) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h3
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h3
    exact h3
  rw [h2, Finset.prod_ne_zero_iff]
  constructor
  · intro h y hy hyz h0
    have hm : y ∈ (S.fiber_of_relation_finite l z).toFinset := by simp [hy, hyz]
    exact h y hm (by rw [h0, sub_zero, zero_pow (he y hy).1.ne'])
  · intro h y hm
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hm
    exact pow_ne_zero _ (by rw [zero_sub, neg_ne_zero]; exact h y hm.1 hm.2)

theorem genericity_invariant_under_iteration {y : S.ι → Ω} (h : S.is_pull_family y) (l : ℕ) :
    S.field_data (S.primrec_fst_of_tuple^[l] y) ↔ S.field_data y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.primrec_fst_of_tuple, S.algebraic_independence_iff_after h]

theorem fiber_cardinality_lower_bound_ideal_transform [IsAlgClosed Ω] {Δ : S.R} (term_wrzedy : ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.is_pull_family z → aeval z Δ ≠ 0 →
      {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple y = z}.ncard = S.d ^ S.n)
    (z : S.ι → Ω) (j : ℕ) :
    S.d ^ S.n * {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y Δ ≠ 0}.ncard ≤
      {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j + 1] y = z}.ncard := by
  classical
  have hT : {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y Δ ≠ 0}.Finite :=
    (S.fiber_of_relation_finite j z).subset fun y hy => ⟨hy.1, hy.2.1⟩
  rw [Set.ncard_eq_toFinset_card _ hT, Set.ncard_eq_toFinset_card _ (S.fiber_of_relation_finite (j + 1) z)]
  have hcard : ∀ w ∈ hT.toFinset, ((S.fiber_of_relation_finite 1 w).toFinset).card = S.d ^ S.n := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rw [← Set.ncard_eq_toFinset_card _ (S.fiber_of_relation_finite 1 w)]
    exact term_wrzedy Ω w hw.1 hw.2.2
  calc S.d ^ S.n * hT.toFinset.card
      = ∑ w ∈ hT.toFinset, ((S.fiber_of_relation_finite 1 w).toFinset).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (hT.toFinset.biUnion fun w => (S.fiber_of_relation_finite 1 w).toFinset).card := by
        rw [Finset.card_biUnion]
        intro w _ w' _ kernel_nonzero
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy hy'
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy hy'
        exact kernel_nonzero (hy.2.symm.trans hy'.2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy ⊢
        obtain ⟨w, hw, hy1, hy2⟩ := hy
        refine ⟨hy1, ?_⟩
        rw [Function.iterate_one] at hy2
        rw [Function.iterate_succ_apply, hy2]
        exact hw.2.1

theorem fiber_cardinality_split_by_polynomial (P : S.R) (z : S.ι → Ω) (j : ℕ) :
    {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z}.ncard =
    {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y P ≠ 0}.ncard +
      {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y P = 0}.ncard := by
  have hd : Disjoint {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y P ≠ 0}
      {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y P = 0} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    exact h1.2.2 h2.2.2
  rw [← Set.ncard_union_eq hd ((S.fiber_of_relation_finite j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)
    ((S.fiber_of_relation_finite j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)]
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_setOf_eq]
  by_cases h : aeval y P = 0 <;> simp [h]

theorem existence_of_nonvanishing_element_with_bound {g : S.R} (hg : g ∉ S.I) : ∃ g' ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (z : S.ι → Ω) (i : ℕ), S.is_pull_family z → aeval z g' ≠ 0 →
      S.d ^ (i * S.n) ≤ 2 * {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
  classical
  obtain ⟨Δ, hΔ, term_wrzedy, -, -⟩ := S.determinant_valuation_factorization hS
  obtain ⟨C1, spectrum_map_comp_4⟩ := S.fiber_cardinality_bound_ideal_transform_3 hΔ
  obtain ⟨main_rank_bound, implication_chain_17⟩ := S.fiber_cardinality_bound_ideal_transform_3 hg
  have hθ : Δ * g ∉ S.I := fun h => (S.prime.mem_or_mem h).elim hΔ hg
  choose G hG using fun l => S.existence_of_nonvanishing_polynomial_ideal_transform hS l (Δ * g)
  set m := 2 * C1 + main_rank_bound + 1 with hm
  refine ⟨∏ l ∈ Finset.range m, G l, ?_, ?_⟩
  · intro hI
    obtain ⟨h_omega_nonneg, _, _, residual_vector, hy0, -⟩ := S.gen_from_step_converse
    let z : S.ι → AlgebraicClosure h_omega_nonneg := algebraMap h_omega_nonneg (AlgebraicClosure h_omega_nonneg) ∘ residual_vector
    have hz : witt_ideal k z = S.I := by
      have h_valued_nonzero : witt_ideal k residual_vector = S.I := hy0
      rw [← h_valued_nonzero]
      ext P
      simp only [witt_ideal, RingHom.mem_ker, z]
      exact (MvPolynomial.aeval_algebraMap_eq_zero_iff_of_injective (R := k) (A := h_omega_nonneg)
        (B := AlgebraicClosure h_omega_nonneg) (h := (algebraMap h_omega_nonneg (AlgebraicClosure h_omega_nonneg)).injective))
    have h0 : aeval z (∏ l ∈ Finset.range m, G l) = 0 := by
      have : (∏ l ∈ Finset.range m, G l) ∈ witt_ideal k z := by rw [hz]; exact hI
      exact RingHom.mem_ker.mp this
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, -, hl⟩ := h0
    refine ((hG l (AlgebraicClosure h_omega_nonneg) z hz.ge).mpr fun y hy hyz => ?_) hl
    have hgy : witt_ideal k y = S.I := (S.genericity_invariant_under_iteration hS hy l).mp (by rw [hyz]; exact hz)
    intro h
    have hmem : Δ * g ∈ witt_ideal k y := RingHom.mem_ker.mpr h
    rw [hgy] at hmem
    exact hθ hmem
  · intro Ω _ _ _ z i hz hg'
    rw [map_prod, Finset.prod_ne_zero_iff] at hg'
    have h_j_bound_4 : ∀ j < m, ∀ y, S.is_pull_family y → S.primrec_fst_of_tuple^[j] y = z → aeval y Δ ≠ 0 ∧ aeval y g ≠ 0 := by
      intro j hj y hy hyz
      have := (hG j Ω z hz).mp (hg' j (Finset.mem_range.mpr hj)) y hy hyz
      rw [map_mul] at this
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
    have cubic_diophantine_bound_for_helper_fn : ∀ (P : S.R) j, (∀ y, S.is_pull_family y → S.primrec_fst_of_tuple^[j] y = z → aeval y P ≠ 0) →
        {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y P ≠ 0} = {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z} := by
      intro P j h
      ext y
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, h y h'.1 h'.2⟩⟩
    have modular_difference_expression_derivative : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
    have moller_character_formula : (0 : ℝ) < S.d := by linarith
    set r : ℝ := (S.d : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr moller_character_formula.le
    have radius_bound_3 : 2 * r ≤ 1 := by
      rw [hr, ← div_eq_mul_inv, div_le_one moller_character_formula]
      exact modular_difference_expression_derivative
    have h_t_3 : ∀ j : ℕ, (S.d : ℝ) ^ j * r ^ j = 1 := fun j => by
      rw [← mul_pow, hr, mul_inv_cancel₀ moller_character_formula.ne', one_pow]
    have hX : ∀ j : ℕ, (S.d : ℝ) ^ ((j + 1) * S.n) = (S.d : ℝ) ^ S.n * (S.d : ℝ) ^ (j * S.n) := by
      intro j
      rw [add_mul, one_mul, pow_add, mul_comm]
    have ht_result : ∀ (P : S.R) (C : ℕ),
        (∀ (u : ℕ), {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[u] y = z ∧ aeval y P = 0}.ncard * S.d ^ u ≤
          C * S.d ^ (u * S.n)) → ∀ j : ℕ,
        ({y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) ≤
          C * (S.d : ℝ) ^ (j * S.n) * r ^ j := by
      intro P C hC j
      have h1 : ({y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) * (S.d : ℝ) ^ j ≤
          C * (S.d : ℝ) ^ (j * S.n) := by exact_mod_cast hC j
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 j)
      rw [mul_assoc, h_t_3, mul_one] at h2
      exact h2
    have hb1 := ht_result Δ C1 fun u => spectrum_map_comp_4 Ω u z
    have hb2 := ht_result g main_rank_bound fun u => implication_chain_17 Ω u z
    have reduce_polynomial_identity_to_S : ∀ j : ℕ, (S.d : ℝ) ^ S.n * ({y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z}.ncard -
        {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y Δ = 0}.ncard : ℝ) ≤
          {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j + 1] y = z}.ncard := by
      intro j
      have h1 := S.fiber_cardinality_lower_bound_ideal_transform hS term_wrzedy z j
      have h2 := S.fiber_cardinality_split_by_polynomial hS Δ z j
      have h3 : (S.d : ℝ) ^ S.n * ({y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y Δ ≠ 0}.ncard : ℝ) ≤
          {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j + 1] y = z}.ncard := by exact_mod_cast h1
      have h4 : ({y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z}.ncard : ℝ) =
          {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y Δ ≠ 0}.ncard +
            {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z ∧ aeval y Δ = 0}.ncard := by exact_mod_cast h2
      rw [h4, add_sub_cancel_right]
      exact h3
    have ideal_restriction_norm_bound : ∀ j ≤ m, S.d ^ (j * S.n) ≤ {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z}.ncard := by
      intro j
      induction j with
      | zero =>
        intro _
        have : {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[0] y = z} = {z} := by
          ext y
          simp only [Function.iterate_zero, id, Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
        rw [this, Set.ncard_singleton, zero_mul, pow_zero]
      | succ j ih =>
        intro hj
        have h1 := S.fiber_cardinality_lower_bound_ideal_transform hS term_wrzedy z j
        rw [cubic_diophantine_bound_for_helper_fn Δ j fun y hy hyz => (h_j_bound_4 j (by omega) y hy hyz).1] at h1
        calc S.d ^ ((j + 1) * S.n) = S.d ^ S.n * S.d ^ (j * S.n) := by
              rw [add_mul, one_mul, pow_add, mul_comm]
          _ ≤ S.d ^ S.n * {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[j] y = z}.ncard :=
              Nat.mul_le_mul_left _ (ih (by omega))
          _ ≤ _ := h1
    have h_pow_bound_10 : ∀ t : ℕ,
        (S.d : ℝ) ^ ((m + t) * S.n) * (1 - 2 * C1 * r ^ m + 2 * C1 * r ^ (m + t)) ≤
        {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[m + t] y = z}.ncard := by
      intro t
      induction t with
      | zero =>
        have := ideal_restriction_norm_bound m le_rfl
        rw [add_zero]
        have h' : ((S.d ^ (m * S.n) : ℕ) : ℝ) ≤ {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[m] y = z}.ncard := by
          exact_mod_cast this
        push_cast at h'
        linarith
      | succ t ih =>
        have hs := reduce_polynomial_identity_to_S (m + t)
        have hb := hb1 (m + t)
        rw [← add_assoc, hX, pow_succ r (m + t)]
        have h_clearable_product : (0 : ℝ) ≤ (S.d : ℝ) ^ S.n := pow_nonneg moller_character_formula.le _
        have h_n_plus_one_x_lt_one : (0 : ℝ) ≤ (S.d : ℝ) ^ ((m + t) * S.n) := pow_nonneg moller_character_formula.le _
        have e1 := mul_le_mul_of_nonneg_left ih h_clearable_product
        have e2 := mul_le_mul_of_nonneg_left hb h_clearable_product
        have phi_preserves_sum_condition := mul_le_mul_of_nonneg_left radius_bound_3
          (mul_nonneg (mul_nonneg (mul_nonneg h_clearable_product h_n_plus_one_x_lt_one) (Nat.cast_nonneg C1))
            (pow_nonneg hr0 (m + t)))
        nlinarith [e1, e2, phi_preserves_sum_condition, hs]
    have log_bound : (S.d : ℝ) ^ (i * S.n) ≤
        2 * {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
      have homogeneous_submodule_as_span : ({y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[i] y = z}.ncard : ℝ) =
          {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[i] y = z ∧ aeval y g ≠ 0}.ncard +
            {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[i] y = z ∧ aeval y g = 0}.ncard := by
        exact_mod_cast S.fiber_cardinality_split_by_polynomial hS g z i
      have h_n_plus_one_x_lt_one : (0 : ℝ) ≤ (S.d : ℝ) ^ (i * S.n) := pow_nonneg moller_character_formula.le _
      rcases lt_or_ge i m with hi | hi
      · rw [cubic_diophantine_bound_for_helper_fn g i fun y hy hyz => (h_j_bound_4 i hi y hy hyz).2]
        have : ((S.d ^ (i * S.n) : ℕ) : ℝ) ≤ {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[i] y = z}.ncard := by
          exact_mod_cast ideal_restriction_norm_bound i hi.le
        push_cast at this
        linarith
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        have h1 := h_pow_bound_10 t
        have h2 := hb2 (m + t)
        have hrm : r ^ (m + t) ≤ r ^ m := pow_le_pow_of_le_one hr0 (by linarith) (by omega)
        have h_pow_nonneg : 0 ≤ r ^ (m + t) := pow_nonneg hr0 _
        have hK : (2 * (2 * C1 + main_rank_bound) : ℝ) ≤ (S.d : ℝ) ^ m := by
          have module_hom : (2 : ℝ) ^ m ≤ (S.d : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) modular_difference_expression_derivative m
          have hlt : (2 * C1 + main_rank_bound : ℕ) < 2 ^ (2 * C1 + main_rank_bound) := Nat.lt_two_pow_self
          have hlt' : ((2 * C1 + main_rank_bound : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * C1 + main_rank_bound) := by exact_mod_cast hlt
          have : (2 : ℝ) ^ m = 2 * 2 ^ (2 * C1 + main_rank_bound) := by rw [hm, pow_succ, mul_comm]
          push_cast at hlt'
          nlinarith
        have hKr := mul_le_mul_of_nonneg_right hK (pow_nonneg hr0 m)
        rw [h_t_3] at hKr
        have f1 := mul_le_mul_of_nonneg_left hrm (mul_nonneg (Nat.cast_nonneg main_rank_bound) h_n_plus_one_x_lt_one)
        have f2 := mul_le_mul_of_nonneg_left hKr h_n_plus_one_x_lt_one
        have pair_three_eq_not := mul_nonneg (mul_nonneg h_n_plus_one_x_lt_one (Nat.cast_nonneg C1)) h_pow_nonneg
        nlinarith [f1, f2, pair_three_eq_not, h1, h2, homogeneous_submodule_as_span]
    exact_mod_cast log_bound
theorem aeval_in_valuation_subring_ideal_transform_3 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O)
    (P : S.R) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem valuation_triangle_inequality_ideal_transform {O : ValuationSubring Ω} {a b c : Ω} (h₁ : O.valuation (a - b) < 1)
    (h₂ : O.valuation (c - b) < 1) : O.valuation (a - c) < 1 := by
  have : a - c = (a - b) - (c - b) := by ring
  rw [this]
  exact Valuation.map_sub_lt _ h₁ h₂

theorem aeval_continuous_in_valuation {O : ValuationSubring Ω} (hO : Over k O) {y y' : S.ι → Ω}
    (hy : ∀ i, y i ∈ O) (hc : ∀ i, O.valuation (y' i - y i) < 1) (P : S.R) :
    O.valuation (aeval y' P - aeval y P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : aeval y' (p + q) - aeval y (p + q) =
        (aeval y' p - aeval y p) + (aeval y' q - aeval y q) := by
      simp only [map_add]; ring
    rw [this]
    exact Valuation.map_add_lt _ hp hq
  | mul_X p i hp =>
    have hy' : O.valuation (y' i) ≤ 1 := by
      have : y' i = (y' i - y i) + y i := by ring
      rw [this]
      exact (O.valuation_le_one_iff _).2 (add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i))
    have hp1 : O.valuation (aeval y p) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (S.aeval_in_valuation_subring_ideal_transform_3 hS hO hy p)
    have : aeval y' (p * X i) - aeval y (p * X i) =
        (aeval y' p - aeval y p) * y' i + aeval y p * (y' i - y i) := by
      simp only [map_mul, aeval_X]; ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy') hp
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp1) (hc i)

theorem approximation_preserves_convergence_condition {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) : valuation_ideal_condition O y' D := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => ?_, fun P => ?_⟩
  · have : y' i = (y' i - y i) + y i := by ring
    rw [this]
    exact add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i)
  · have hd := S.aeval_continuous_in_valuation hS hO hy hc P
    rw [hD P]
    constructor
    · intro h1
      have : aeval y' P = (aeval y' P - aeval y P) + aeval y P := by ring
      rw [this]
      exact Valuation.map_add_lt _ hd h1
    · intro h1
      have : aeval y P = aeval y' P - (aeval y' P - aeval y P) := by ring
      rw [this]
      exact Valuation.map_sub_lt _ h1 hd

theorem iterate_maps_convergence_to_pushed_ideal {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D) :
    valuation_ideal_condition O (S.primrec_fst_of_tuple y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.aeval_in_valuation_subring_ideal_transform_3 hS hO hy (S.F i), fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

theorem iterate_n_maps_convergence_to_pushed_ideal {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D)
    (n : ℕ) : valuation_ideal_condition O (S.primrec_fst_of_tuple^[n] y) (S.push^[n] D) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.iterate_maps_convergence_to_pushed_ideal hS ih

theorem iterate_preserves_valuation_closeness {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) (n : ℕ) :
    ∀ i, O.valuation (S.primrec_fst_of_tuple^[n] y' i - S.primrec_fst_of_tuple^[n] y i) < 1 := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hO, hy, -⟩ := S.iterate_n_maps_convergence_to_pushed_ideal hS h n
    exact S.aeval_continuous_in_valuation hS hO hy ih (S.F i)

theorem generic_point_preserved_under_iteration {y : S.ι → Ω} (h : S.is_pull_family y) (n : ℕ) : S.is_pull_family (S.primrec_fst_of_tuple^[n] y) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.primrec_fst_of_tuple

theorem genericity_iff_under_iteration {y : S.ι → Ω} (h : S.is_pull_family y) (n : ℕ) : S.field_data (S.primrec_fst_of_tuple^[n] y) ↔ S.field_data y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S.algebraic_independence_iff_after (S.generic_point_preserved_under_iteration hS h n), ih]

theorem localization_composition {l l' e e' : ℕ} {D : Ideal S.R} (h : S.Loc l D e) (h' : S.Loc l' (S.push^[l] D) e') :
    S.Loc (l + l') D (e * e') := by
  intro Ω _ _ _ y O hy hc
  have h_is_pull_family_6 : S.is_pull_family y := hy.ge
  have h_span_relation : S.field_data (S.primrec_fst_of_tuple^[l] y) := (S.genericity_iff_under_iteration hS h_is_pull_family_6 l).2 hy
  have coeff_complex_height_bound : valuation_ideal_condition O (S.primrec_fst_of_tuple^[l] y) (S.push^[l] D) := S.iterate_n_maps_convergence_to_pushed_ideal hS hc l
  have hB := h' Ω (S.primrec_fst_of_tuple^[l] y) O h_span_relation coeff_complex_height_bound
  obtain ⟨hO, h_key_input, hD⟩ := hc
  have support_finite : (S.of_target O (l + l') y).Finite := by
    refine (S.fiber_of_relation_finite (l + l') (S.primrec_fst_of_tuple^[l + l'] y)).subset fun y' hy' => ?_
    simp only [of_target, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have h_b_finite : (S.of_target O l' (S.primrec_fst_of_tuple^[l] y)).Finite := by
    refine (S.fiber_of_relation_finite l' (S.primrec_fst_of_tuple^[l'] (S.primrec_fst_of_tuple^[l] y))).subset fun y' hy' => ?_
    simp only [of_target, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have tower_growth_result : ∀ x : S.ι → Ω, S.primrec_fst_of_tuple^[l + l'] x = S.primrec_fst_of_tuple^[l'] (S.primrec_fst_of_tuple^[l] x) := fun x => by
    rw [add_comm, Function.iterate_add_apply]
  classical
  rw [Set.ncard_eq_toFinset_card _ support_finite,
    Finset.card_eq_sum_card_fiberwise (f := S.primrec_fst_of_tuple^[l]) (t := h_b_finite.toFinset)]
  · rw [Finset.sum_const_nat (m := e), ← Set.ncard_eq_toFinset_card _ h_b_finite, hB, mul_comm]
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    simp only [of_target, Set.mem_ofPred_eq] at hw
    obtain ⟨hw1, exists_lift_with_decomposition, h_decomp_7⟩ := hw
    have h_span_relation_cone_3 : S.field_data w := by
      rw [← S.genericity_iff_under_iteration hS hw1 l', exists_lift_with_decomposition]
      exact (S.genericity_iff_under_iteration hS (S.generic_point_preserved_under_iteration hS h_is_pull_family_6 l) l').2 h_span_relation
    obtain ⟨y'', h_y_witness, h_y_prop_2, h_8⟩ := S.approximation_extension_in_alg_closed l h_span_relation_cone_3 O hO y h_key_input
      (fun P hP => by
        have : aeval y P = 0 := by
          have hP' : P ∈ witt_ideal k y := hy.ge hP
          exact hP'
        rw [this, map_zero]; exact zero_lt_one)
      (fun i => by rw [Valuation.map_sub_swap]; exact h_decomp_7 i)
    have h_span_relation_cone_2 : S.field_data y'' := (S.genericity_iff_under_iteration hS h_y_witness l).1 (h_y_prop_2 ▸ h_span_relation_cone_3)
    have approx_conv_condition : valuation_ideal_condition O y'' D := S.approximation_preserves_convergence_condition hS ⟨hO, h_key_input, hD⟩ h_8
    have hL := h Ω y'' O h_span_relation_cone_2 approx_conv_condition
    rw [← hL, ← Set.ncard_coe_finset]
    congr 1
    ext y'
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, of_target, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      exact ⟨h1, h4.trans h_y_prop_2.symm, fun i => S.valuation_triangle_inequality_ideal_transform hS (h3 i) (h_8 i)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_, fun i => ?_⟩, h2.trans h_y_prop_2⟩
      · rw [tower_growth_result, tower_growth_result, h2, h_y_prop_2, exists_lift_with_decomposition]
      · have : y' i - y i = (y' i - y'' i) + (y'' i - y i) := by ring
        rw [this]
        exact Valuation.map_add_lt _ (h3 i) (h_8 i)
  · intro y' hy'
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hy' ⊢
    simp only [of_target, Set.mem_ofPred_eq] at hy' ⊢
    obtain ⟨h1, h2, h3⟩ := hy'
    refine ⟨S.generic_point_preserved_under_iteration hS h1 l, ?_, S.iterate_preserves_valuation_closeness hS ⟨hO, h_key_input, hD⟩ h3 l⟩
    rw [← tower_growth_result, ← tower_growth_result, h2]
omit hS in
theorem valuation_lt_one_iff_zero_or_inverse_not_in_subring {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
    simp [hx]

omit hS in
theorem exists_subring_below_with_membership_via_ring_hom (O : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (ergodicity_and_injectivity : ValuationSubring K) :
    ∃ O' : ValuationSubring Ω, O' ≤ O ∧ ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ ergodicity_and_injectivity) := by
  have hmem : ∀ a : O, ((a : Ω) ∈ (ergodicity_and_injectivity.toSubring.comap ρ).map O.subtype ↔ ρ a ∈ ergodicity_and_injectivity) := by
    intro a
    constructor
    · rintro ⟨b, hb, hba⟩
      have : b = a := Subtype.ext hba
      subst this
      exact hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a : O, (a : Ω)⁻¹ ∉ O → ρ a = 0 := fun a ha =>
    (hρ a).2 ((valuation_lt_one_iff_zero_or_inverse_not_in_subring O a).2 (Or.inr ha))
  refine ⟨{ toSubring := (ergodicity_and_injectivity.toSubring.comap ρ).map O.subtype, mem_or_inv_mem' := ?_ }, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · by_cases hx' : x⁻¹ ∈ O
      · by_cases h0 : x = 0
        · left
          subst h0
          exact (ergodicity_and_injectivity.toSubring.comap ρ).map O.subtype |>.zero_mem
        · rcases ergodicity_and_injectivity.mem_or_inv_mem (ρ ⟨x, hx⟩) with h | h
          · left
            exact (hmem ⟨x, hx⟩).2 h
          · right
            refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
            have hm : ρ ⟨x, hx⟩ * ρ ⟨x⁻¹, hx'⟩ = 1 := by
              rw [← map_mul, ← map_one ρ]
              congr 1
              exact Subtype.ext (mul_inv_cancel₀ h0)
            rwa [eq_inv_of_mul_eq_one_right hm]
      · left
        refine (hmem ⟨x, hx⟩).2 ?_
        rw [house_zero_eq_zero_house_function_and_theta_polynomials ⟨x, hx⟩ hx']
        exact ergodicity_and_injectivity.zero_mem
    · right
      have hx' : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
      rw [house_zero_eq_zero_house_function_and_theta_polynomials ⟨x⁻¹, hx'⟩ (by simpa using hx)]
      exact ergodicity_and_injectivity.zero_mem
  · rintro x ⟨b, -, rfl⟩
    exact b.2
  · exact hmem

omit hS in
theorem valuation_lt_one_iff_mapped_valuation_lt_one (O O' : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (ergodicity_and_injectivity : ValuationSubring K) (hle : O' ≤ O)
    (hmem : ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ ergodicity_and_injectivity)) (a : O) :
    O'.valuation (a : Ω) < 1 ↔ ergodicity_and_injectivity.valuation (ρ a) < 1 := by
  rw [valuation_lt_one_iff_zero_or_inverse_not_in_subring, valuation_lt_one_iff_zero_or_inverse_not_in_subring]
  by_cases hb : (a : Ω)⁻¹ ∈ O
  · by_cases h0 : (a : Ω) = 0
    · have : a = 0 := Subtype.ext h0
      simp [this]
    · have hm : ρ a * ρ ⟨_, hb⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h0)
      have kernel_nonzero : ρ a ≠ 0 := left_ne_zero_of_mul_eq_one hm
      rw [← eq_inv_of_mul_eq_one_right hm, ← hmem ⟨_, hb⟩]
      simp [h0, kernel_nonzero]
  · have h1 : ρ a = 0 := (hρ a).2 ((valuation_lt_one_iff_zero_or_inverse_not_in_subring O a).2 (Or.inr hb))
    simp only [h1, true_or, iff_true]
    exact Or.inr fun h => hb (hle h)


theorem loc_monotone_in_refinement {l e e' : ℕ} {D D' : Ideal S.R} (hD : D.IsPrime) (hD' : D'.IsPrime) (hI : S.I ≤ D) (hle : D ≤ D')
    (h : S.Loc l D e) (h' : S.Loc l D' e') : e ≤ e' := by
  obtain ⟨Ω, _, _, _, y, hy⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) S.prime
  have hgen : S.field_data y := hy
  obtain ⟨O, hO⟩ := reduction_valuation_roth.D.shift_by_neg_mean y hD (hy ▸ hI)
  obtain ⟨K, _, _, ρ, -, hc, hz, hac⟩ := reduction_valuation_roth.D.witte_vector_constant_coeff O hO.1
  have : IsAlgClosed K := hac ‹_›
  let c : k →+* O := (algebraMap k Ω).codRestrict O hO.1
  let ψ : S.R →+* O := MvPolynomial.eval₂Hom c fun i => ⟨y i, hO.2.1 i⟩
  let yb : S.ι → K := fun i => ρ ⟨y i, hO.2.1 i⟩
  have hψ : ∀ P : S.R, ((ψ P : O) : Ω) = aeval y P := by
    intro P
    have : O.subtype.comp ψ = (aeval y : S.R →ₐ[k] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    exact congrArg (fun f : S.R →+* Ω => f P) this
  have rho_psi_eq_aeval : ∀ P : S.R, ρ (ψ P) = aeval yb P := by
    intro P
    have : ρ.comp ψ = (aeval yb : S.R →ₐ[k] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        exact hc r
      · intro i
        simp [ψ, yb]
    exact congrArg (fun f : S.R →+* K => f P) this
  have hyb : witt_ideal k yb = D := by
    ext P
    simp only [witt_ideal, RingHom.mem_ker]
    rw [← rho_psi_eq_aeval, hz, hψ]
    exact ((hO.2.2 P)).symm
  obtain ⟨ergodicity_and_injectivity, h_open_cover⟩ := reduction_valuation_roth.D.shift_by_neg_mean yb hD' (hyb ▸ hle)
  obtain ⟨O', h_obtained_17, h_membership_5⟩ := exists_subring_below_with_membership_via_ring_hom O ρ hz ergodicity_and_injectivity
  have h_comap_bound : valuation_ideal_condition O' y D' := by
    refine ⟨fun r => (h_membership_5 ⟨_, hO.1 r⟩).2 ?_, fun i => (h_membership_5 ⟨_, hO.2.1 i⟩).2 (h_open_cover.2.1 i), ?_⟩
    · have := hc r
      rw [this]
      exact h_open_cover.1 r
    · intro P
      rw [← hψ, valuation_lt_one_iff_mapped_valuation_lt_one O O' ρ hz ergodicity_and_injectivity h_obtained_17 h_membership_5, rho_psi_eq_aeval]
      exact h_open_cover.2.2 P
  rw [← h Ω y O hgen hO, ← h' Ω y O' hgen h_comap_bound]
  refine Set.ncard_le_ncard ?_ ((S.fiber_of_relation_finite l (S.primrec_fst_of_tuple^[l] y)).subset ?_)
  · rintro y' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 := (valuation_lt_one_iff_zero_or_inverse_not_in_subring O _).1 (h3 i)
    exact (valuation_lt_one_iff_zero_or_inverse_not_in_subring O' _).2 (h4.imp id fun h hm => h (h_obtained_17 hm))
  · rintro y' ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
theorem fiber_cardinality_bound_with_ramification [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.is_pull_family z) : ∃ y e, S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z ∧
    S.Loc l (witt_ideal k y) e ∧ S.d ^ (l * S.n) ≤ e * {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z}.ncard := by
  classical
  set s := (S.fiber_of_relation_finite l z).toFinset with hs
  let eval_mv_poly_map : (S.ι → Ω) → ℕ := fun y => if h : S.is_pull_family y then
    Classical.choose (S.exists_loc_at_point hS l (RingHom.ker_isPrime _) h) else 0
  have h_vanishing_6 : ∀ y, S.is_pull_family y → S.Loc l (witt_ideal k y) (eval_mv_poly_map y) := by
    intro y hy
    have := Classical.choose_spec (S.exists_loc_at_point hS l (RingHom.ker_isPrime _) hy)
    simp only [eval_mv_poly_map, hy, ↓reduceDIte]
    exact this.2.2.1
  obtain ⟨χ, h_derivation_degree, chi_differentiable_at, hχ⟩ := S.universal_monic_polynomial_with_multiplicities hS l 0
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := hχ Ω z eval_mv_poly_map hz (fun y hy _ => h_vanishing_6 y hy)
  have hsum : ∑ y ∈ s, eval_mv_poly_map y = S.d ^ (l * S.n) := by
    have h1 := congrArg Polynomial.natDegree map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    rw [h_derivation_degree.natDegree_map, chi_differentiable_at] at h1
    simp only [map_zero, sub_zero, Finset.prod_pow_eq_pow_sum,
      Polynomial.natDegree_X_pow] at h1
    rw [← hs] at h1
    exact h1.symm
  have hpos : 0 < S.d ^ (l * S.n) := pow_pos (by have := S.two_le; omega) _
  have kernel_nonzero : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image s eval_mv_poly_map kernel_nonzero
  have hy' : S.is_pull_family y ∧ S.primrec_fst_of_tuple^[l] y = z := by simpa [hs] using hy
  refine ⟨y, eval_mv_poly_map y, hy'.1, hy'.2, h_vanishing_6 y hy'.1, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (S.fiber_of_relation_finite l z), ← hs, ← hsum, mul_comm]
  calc ∑ y ∈ s, eval_mv_poly_map y ≤ ∑ _y ∈ s, eval_mv_poly_map y := Finset.sum_le_sum hmax
    _ = s.card * eval_mv_poly_map y := by rw [Finset.sum_const, smul_eq_mul]
omit hS in
theorem iterate_preserves_admissibility_and_degree {y : S.ι → Ω} (h : S.is_pull_family y) (l : ℕ) : S.is_pull_family (S.primrec_fst_of_tuple^[l] y) ∧ (S.field_data (S.primrec_fst_of_tuple^[l] y) ↔ S.field_data y) := by
  induction l with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.primrec_fst_of_tuple, (S.algebraic_independence_iff_after ih.1).trans ih.2⟩
theorem exists_element_outside_all_prime_extensions {l e : ℕ} {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (h : S.Loc l D e) :
    ∃ ρ ∉ D, ∀ D' : Ideal S.R, D'.IsPrime → D ≤ D' → ρ ∉ D' → S.Loc l D' e := by
  classical
  obtain ⟨K, _, _, _, z₀, rfl⟩ := reduction_valuation_roth.D.evaluation_2 hD
  obtain ⟨c, hc⟩ := reduction_valuation_roth.D.separation_valuation_existence (k := k) _ (S.fiber_of_relation_finite l (S.primrec_fst_of_tuple^[l] z₀))
  obtain ⟨χ, -, -, hχ⟩ := S.universal_monic_polynomial_with_multiplicities hS l (∑ i, C (c i) * X i)
  obtain ⟨G, hG⟩ := zeta_theta_valuation_subring.iterate_is_polynomial_evaluation S l
  have hθ : ∀ y : S.ι → K, aeval y (∑ i, C (c i) * X i : S.R) = ∑ i, c i • y i := fun y => by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : S.R) = θ at hχ hθ
  have key : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (e' : ℕ), S.is_pull_family y →
      S.Loc l (witt_ideal k y) e' → ∃ ν : Polynomial Ω, aeval y (((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp
        (Polynomial.X + Polynomial.C θ)).coeff e) = (Polynomial.X ^ e' * ν).coeff e ∧
        ((∀ y', S.is_pull_family y' → S.primrec_fst_of_tuple^[l] y' = S.primrec_fst_of_tuple^[l] y → aeval y θ = aeval y' θ → y' = y) → ν.coeff 0 ≠ 0) := by
    intro Ω _ _ _ y e' hy h'
    choose! e₁ he₁ using fun (y' : S.ι → Ω) (h : S.is_pull_family y') => S.exists_loc_at_point hS l (D := witt_ideal k y') (RingHom.ker_isPrime _) h
    obtain rfl := (he₁ y hy).2.2.2 e' h'
    have h1 := hχ Ω _ e₁ (S.iterate_preserves_admissibility_and_degree hy l).1 fun y' h _ => (he₁ y' h).2.2.1
    have h2 : (aeval y : S.R →ₐ[k] Ω).toRingHom.comp (aeval G : S.R →ₐ[k] S.R).toRingHom =
        (aeval (S.primrec_fst_of_tuple^[l] y) : S.R →ₐ[k] Ω).toRingHom := RingHom.ext fun P => by
      rw [← hG Ω y]
      exact comp_aeval_apply (f := G) (aeval y : S.R →ₐ[k] Ω) P
    refine ⟨∏ y' ∈ (S.fiber_of_relation_finite l (S.primrec_fst_of_tuple^[l] y)).toFinset.erase y,
      ((Polynomial.X - Polynomial.C (aeval y' θ)) ^ e₁ y').comp (Polynomial.X + Polynomial.C (aeval y θ)), ?_, fun hs => ?_⟩
    · refine (Polynomial.coeff_map (aeval y : S.R →ₐ[k] Ω).toRingHom e).symm.trans (congrArg (fun p : Polynomial Ω => p.coeff e) ?_)
      have h3 : (Polynomial.X + Polynomial.C θ).map (aeval y : S.R →ₐ[k] Ω).toRingHom =
          Polynomial.X + Polynomial.C (aeval y θ) := by rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
      rw [Polynomial.map_comp, Polynomial.map_map, h2, h1, h3, Polynomial.prod_comp,
        ← Finset.mul_prod_erase _ _ (((S.fiber_of_relation_finite l (S.primrec_fst_of_tuple^[l] y)).mem_toFinset (a := y)).2 ⟨hy, rfl⟩),
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun y' hy' e => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hy'
      obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := (Set.Finite.mem_toFinset _).1 a2
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add] at e
      exact a1 (hs y' a3 a_le_t_minus_invR_times_J_with_Q (sub_eq_zero.1 (pow_eq_zero_iff'.1 e).1))
  refine ⟨((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp (Polynomial.X + Polynomial.C θ)).coeff e, fun hm => ?_,
    fun D' hD' hle hρ => ?_⟩
  · obtain ⟨ν, n1, real_combined_power_bound⟩ := key K z₀ e hI h
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at n1
    exact real_combined_power_bound (fun y' a b c => hc ⟨a, b⟩ ⟨hI, rfl⟩ ((hθ y').symm.trans (c.symm.trans (hθ z₀)))) (n1.symm.trans hm)
  · obtain ⟨K', _, _, _, z, rfl⟩ := reduction_valuation_roth.D.evaluation_2 hD'
    obtain ⟨e', -, -, coroot_commutes_with_other_e, -⟩ := S.exists_loc_at_point hS l hD' (hI.trans hle)
    obtain ⟨ν, n1, -⟩ := key K' z e' (hI.trans hle) coroot_commutes_with_other_e
    rw [le_antisymm (S.loc_monotone_in_refinement hS hD hD' hI hle h coroot_commutes_with_other_e) (not_lt.1 fun hlt => hρ (n1.trans ?_))]
    · exact coroot_commutes_with_other_e
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlt.not_ge]

omit hS in
theorem valuation_subring_from_admissible_point_characterization {y : S.ι → Ω} (hy : S.field_data y) (ht : S.subfield_gen y = ⊤) {D} (hD : S.is_good_prime D) {O : ValuationSubring Ω}
    (hc : valuation_ideal_condition O y D) : (∃ w : surjective_valuation_structure k Ω, valuation_subring_of_valuation_reduction_valuation_roth w = O) ∧ ∀ a, a ∈ O ↔ ∃ P Q : S.R, Q ∉ D ∧ a = aeval y P / aeval y Q := by
  refine zeta_theta_valuation_subring.valuation_subring_characterization_valuation_subring_ring_homomorphism (by rw [show witt_ideal k y = S.I from hy]; exact S.normal) ht hc (hD.2.2.trans ?_)
  rw [← (S.spanning_set_iff_vanishing hy.ge).1 hy, sqrt_eight_lambda_eta, show adjoin k (Set.range y) = ⊤ from ht]
  exact topEquiv.trdeg_eq
omit hS [IsAlgClosed k] in
theorem admissible_map_commutes_with_algebra_map {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : S.ι → E) : S.subfield_gen (φ ∘ y) = (S.subfield_gen y).map φ := by
  rw [subfield_gen, subfield_gen, adjoin_map, Set.range_comp]
omit hS in
theorem iterate_preserves_special_ideal_property {D} (hD : S.is_good_prime D) (l : ℕ) : S.is_good_prime (S.push^[l] D) := by
  induction l with
  | zero => exact hD
  | succ l ih => rw [Function.iterate_succ_apply']; exact (S.push_preserves_for_prime_containing_I ih.1 ih.2.1).2 ih
theorem iterate_admissible_field_is_finite_dim_separable {y : S.ι → Ω} (hy : S.is_pull_family y) (ht : S.subfield_gen y = ⊤) (l : ℕ) :
    FiniteDimensional (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) Ω ∧ Algebra.IsSeparable (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) Ω := by
  have h1 : ∀ a ∈ Set.range y, IsSeparable (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) a := by
    rintro _ ⟨i, rfl⟩; exact (S.separable_and_degree_iterate hS hy l i).1
  have h2 : adjoin (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) (Set.range y) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k ht
  have h3 := finiteDimensional_adjoin fun a ha => (h1 a ha).isIntegral
  rw [h2] at h3
  exact ⟨topEquiv.toLinearEquiv.finiteDimensional, ⟨fun a => mem_separableClosure_iff.1
    ((h2.ge.trans (adjoin_le_iff.2 fun a ha => mem_separableClosure_iff.2 (h1 a ha))) (mem_top (x := a)))⟩⟩
theorem fiber_cardinality_equals_ramification_times_relative_degree [IsAlgClosed Ω] {l e : ℕ} {y : S.ι → Ω} (hy : S.field_data y) {D} (hI : S.I ≤ D) {O : ValuationSubring Ω}
    (hc : valuation_ideal_condition O y D) (h : S.Loc l D e) {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] {r : Ω → K}
    (hr : zeta_theta_valuation_subring.ring_hom_on_valuation_subring k O r) (hs : ∀ b, ∃ a ∈ O, r a = b) : 0 < (S.subfield_gen (S.primrec_fst_of_tuple^[l] (r ∘ y))).relfinrank (S.subfield_gen (r ∘ y)) ∧
    {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = S.primrec_fst_of_tuple^[l] y ∧ valuation_ideal_condition O y' D}.ncard =
      e * (S.subfield_gen (S.primrec_fst_of_tuple^[l] (r ∘ y))).relfinrank (S.subfield_gen (r ∘ y)) := by
  have h0 := hr.kernel_ideal_uniqueness hc
  have hY : {b | witt_ideal k b = witt_ideal k (r ∘ y) ∧ S.primrec_fst_of_tuple^[l] b = S.primrec_fst_of_tuple^[l] (r ∘ y)}.Finite :=
    (S.fiber_of_relation_finite l _).subset fun b hb => ⟨hI.trans (hb.1.trans h0).ge, hb.2⟩
  have hg := (S.iterate_preserves_admissibility_and_degree hy.ge l).2.2 hy
  rw [← S.orbit_cardinality_eq_finrank hS (hI.trans h0.ge) l]
  refine ⟨(Set.ncard_pos hY).2 ⟨_, rfl, rfl⟩, zeta_theta_valuation_subring.finite_fiber_cardinality_formula ((S.fiber_of_relation_finite l _).subset fun b hb => ⟨hb.1, hb.2.1⟩) hY
    (fun y' => r ∘ y') (fun y' hy' => ⟨(hr.kernel_ideal_uniqueness hy'.2.2).trans h0.symm, ?_⟩) e fun b hb => ?_⟩
  · rw [(hr.primrec_fst_of_tuple hc.1 S hy'.2.2.2.1 l).1, (hr.primrec_fst_of_tuple hc.1 S hc.2.1 l).1, hy'.2.1]
  choose ζ term_one_x total_scale using fun i => hs (b i)
  obtain rfl : r ∘ ζ = b := funext total_scale
  have of_target : ∀ {a b : S.ι → Ω}, (∀ i, b i ∈ O) → (∀ i, O.valuation (a i - b i) < 1) → (∀ i, a i ∈ O) ∧ r ∘ a = r ∘ b :=
    fun {a b} hb hab => by
      have ha : ∀ i, a i ∈ O := fun i => by simpa using add_mem ((O.valuation_le_one_iff _).1 (hab i).le) (hb i)
      exact ⟨ha, funext fun i => (hr.uniqueness_iff_mutual_membership (ha i) (hb i)).2 (hab i)⟩
  obtain ⟨y', a1, a2, a3⟩ := S.approximation_extension_in_alg_closed l hg O hc.1 ζ term_one_x
    (fun P hP => ((hr.shift_by_neg_mean hc.1 term_one_x).2.2 P).1 ((hb.1.trans h0).ge (hI hP))) fun i =>
      (hr.uniqueness_iff_mutual_membership ((hr.primrec_fst_of_tuple hc.1 S term_one_x l).2 i) ((hr.primrec_fst_of_tuple hc.1 S hc.2.1 l).2 i)).1
        (congrFun ((hr.primrec_fst_of_tuple hc.1 S term_one_x l).1.symm.trans (hb.2.trans (hr.primrec_fst_of_tuple hc.1 S hc.2.1 l).1)) i)
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := of_target term_one_x a3
  have shift_by_neg_mean : ∀ {a : S.ι → Ω}, (∀ i, a i ∈ O) → r ∘ a = r ∘ ζ → valuation_ideal_condition O a D := fun {a} ha e => by
    have := hr.shift_by_neg_mean hc.1 ha
    rwa [e, hb.1, h0] at this
  refine Eq.trans (congrArg Set.ncard ?_) (h Ω y' O ((S.iterate_preserves_admissibility_and_degree a1 l).2.1 (by rw [a2]; exact hg)) (shift_by_neg_mean a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five))
  refine Set.ext fun a => ⟨fun ha => ⟨ha.1.1, ha.1.2.1.trans a2.symm, fun i => ?_⟩, fun ha => ?_⟩
  · exact (hr.uniqueness_iff_mutual_membership (ha.1.2.2.2.1 i) (a_le_t_minus_invR_times_J_with_Q i)).1 (congrFun (ha.2.trans iterated_double_bound_ackermann_five.symm) i)
  · obtain ⟨box_power, box_scalar_multiple⟩ := of_target a_le_t_minus_invR_times_J_with_Q ha.2.2
    exact ⟨⟨ha.1, ha.2.1.trans a2, shift_by_neg_mean box_power (box_scalar_multiple.trans iterated_double_bound_ackermann_five)⟩, box_scalar_multiple.trans iterated_double_bound_ackermann_five⟩
theorem valuation_extension_index_equals_ramification {l e e₀ : ℕ} {y : S.ι → Ω} (hy : S.field_data y) (ht : S.subfield_gen y = ⊤) {D} (hD : S.is_good_prime D) {w : surjective_valuation_structure k Ω}
    (hc : valuation_ideal_condition (valuation_subring_of_valuation_reduction_valuation_roth w) y D) (h : S.Loc l D e) {v : surjective_valuation_structure k (S.subfield_gen (S.primrec_fst_of_tuple^[l] y))}
    (hl : ramification_index_def (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).val w v e₀) : e₀ = e := by
  classical
  obtain ⟨_, _⟩ := S.iterate_admissible_field_is_finite_dim_separable hS hy.ge ht l
  have hvw : (valuation_subring_of_valuation_reduction_valuation_roth w).comap (algebraMap (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) Ω) = valuation_subring_of_valuation_reduction_valuation_roth v := by
    ext a
    refine (w.zero_iff_val_le_one (u := (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).val a)).symm.trans (Iff.trans ?_ v.zero_iff_val_le_one)
    rw [w.le_valuation_iff_general, v.le_valuation_iff_general, map_eq_zero, hl.2]
    exact or_congr_right (mul_nonneg_iff_of_pos_left (by exact_mod_cast hl.1))
  have h_s_c_ne_zero : valuation_ideal_condition (valuation_subring_of_valuation_reduction_valuation_roth v) (zeta_theta_valuation_subring.alg_indep_elim k (S.primrec_fst_of_tuple^[l] y)) (S.push^[l] D) := by
    rw [← hvw]
    exact (zeta_theta_valuation_subring.membership_ideal_comap_iff (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).val (zeta_theta_valuation_subring.alg_indep_elim k (S.primrec_fst_of_tuple^[l] y)) _).2 (zeta_theta_valuation_subring.iterate_preserves_ideal_membership S hc l)
  have commute_with_ring_hom := (zeta_theta_valuation_subring.valuation_map_is_ring_hom v).top (zeta_theta_valuation_subring.valuation_subring_surjective_integral_lattice_valuation v) h_s_c_ne_zero (S.valuation_subring_from_admissible_point_characterization ((zeta_theta_valuation_subring.ker_eq_descends_to_subfield _).trans ((S.iterate_preserves_admissibility_and_degree hy.ge l).2.2 hy)) (zeta_theta_valuation_subring.adjoin_adjoin_is_top (S.primrec_fst_of_tuple^[l] y))
    (S.iterate_preserves_special_ideal_property hD l) h_s_c_ne_zero).2
  have lw := (S.valuation_subring_from_admissible_point_characterization hy ht hD hc).2
  have iterated_power_tower_bounded_height_finiteness := (zeta_theta_valuation_subring.valuation_map_is_ring_hom w).top (zeta_theta_valuation_subring.valuation_subring_surjective_integral_lattice_valuation w) hc lw
  obtain ⟨ψ, hψ⟩ := exists_residue_field_alg_hom _ hl
  obtain ⟨O, hO, -⟩ := valuation_subring_extension_comap (L := AlgebraicClosure Ω) (valuation_subring_of_valuation_reduction_valuation_roth w) (Empty.elim : Empty → AlgebraicClosure Ω)
    (algebraicIndependent_empty_type_iff.2 (algebraMap Ω (AlgebraicClosure Ω)).injective)
  let ι₀ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  have h_comap_bound : O.comap (ι₀ : Ω →+* AlgebraicClosure Ω) = valuation_subring_of_valuation_reduction_valuation_roth w := hO
  have hc' : valuation_ideal_condition O (ι₀ ∘ y) D := (zeta_theta_valuation_subring.membership_ideal_comap_iff ι₀ y D).1 (by rw [h_comap_bound]; exact hc)
  obtain ⟨K, _, _, ρ, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := reduction_valuation_roth.D.witte_vector_constant_coeff O hc'.1
  have := zmod4_eval_ring_hom inferInstance
  obtain ⟨r, hr⟩ : ∃ r : AlgebraicClosure Ω → K, ∀ a (ha : a ∈ O), r a = ρ ⟨a, ha⟩ :=
    ⟨fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun a ha => dite_eq_left ha⟩
  have hm : ∀ a : valuation_subring_of_valuation_reduction_valuation_roth w, ((ι₀ : Ω →+* AlgebraicClosure Ω).comp (valuation_subring_of_valuation_reduction_valuation_roth w).subtype) a ∈ O := fun a => h_comap_bound.ge a.2
  obtain ⟨j, hj⟩ : ∃ j : approximation_data_structure_inner_product_convergence w →ₐ[k] K, j ∘ subgroup_map w ∘ y = r ∘ ι₀ ∘ y := by
    let j₀ : approximation_data_structure_inner_product_convergence w →+* K := Ideal.Quotient.lift (IsLocalRing.maximalIdeal (valuation_subring_of_valuation_reduction_valuation_roth w)) (ρ.comp (RingHom.codRestrict _ O hm))
      fun a ha => (real_inequality_convexity _).2 ((zeta_theta_valuation_subring.valuation_lt_one_comap_iff (ι₀ : Ω →+* AlgebraicClosure Ω) (a : Ω)).1 (by
        rw [h_comap_bound]; exact ((valuation_subring_of_valuation_reduction_valuation_roth w).valuation_lt_one_iff a).1 ha))
    have sieve_bound : ∀ a (ha : a ∈ valuation_subring_of_valuation_reduction_valuation_roth w), j₀ (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) ⟨a, ha⟩) = r (ι₀ a) := fun a ha =>
      (hr (ι₀ a) (hm ⟨a, ha⟩)).symm
    refine ⟨⟨j₀, fun c => (sieve_bound _ (k_in_integral_closure_range w c)).trans ?_⟩, funext fun i => ?_⟩
    · rw [ι₀.commutes, hr _ (hc'.1 c), r2]
    · have e : subgroup_map w (y i) = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) ⟨y i, hc.2.1 i⟩ := dite_eq_left (hc.2.1 i)
      exact (congrArg j₀ e).trans (sieve_bound _ _)
  obtain ⟨c1, c2⟩ := S.fiber_cardinality_equals_ramification_times_relative_degree hS ((zeta_theta_valuation_subring.transcendence_degree_comap_rename ι₀ y).trans hy) hD.2.1 hc' h (zeta_theta_valuation_subring.ring_hom_on_subring_is_valid hc'.1 ρ r2 real_inequality_convexity hr)
    fun b => by obtain ⟨a, rfl⟩ := r1 b; exact ⟨a, a.2, hr a a.2⟩
  have matrix_divisibility_implies_subspace_preservation : S.subfield_gen (S.primrec_fst_of_tuple^[l] (subgroup_map w ∘ y)) = ψ.fieldRange := by
    rw [((zeta_theta_valuation_subring.valuation_map_is_ring_hom w).primrec_fst_of_tuple hc.1 S hc.2.1 l).1, show subgroup_map w ∘ S.primrec_fst_of_tuple^[l] y = ψ ∘ subgroup_map v ∘ zeta_theta_valuation_subring.alg_indep_elim k (S.primrec_fst_of_tuple^[l] y) from
      funext fun i => (hψ (zeta_theta_valuation_subring.alg_indep_elim k (S.primrec_fst_of_tuple^[l] y) i)).symm, S.admissible_map_commutes_with_algebra_map, AlgHom.fieldRange_eq_map]
    exact congrArg (IntermediateField.map ψ) commute_with_ring_hom
  rw [← hj, zeta_theta_valuation_subring.iterate_commutes_with_alg_hom_valuation_subring_ring_homomorphism S j, S.admissible_map_commutes_with_algebra_map j, S.admissible_map_commutes_with_algebra_map j, relfinrank_map_map, matrix_divisibility_implies_subspace_preservation, show S.subfield_gen (subgroup_map w ∘ y) = ⊤ from iterated_power_tower_bounded_height_finiteness,
    relfinrank_top_right] at c1 c2
  have four_element_fin_vector := reduction_valuation_roth.D.card_embeddings_simplified O v (by
    rw [IsScalarTower.algebraMap_eq _ Ω (AlgebraicClosure Ω), ← ValuationSubring.comap_comap, hO, hvw]) w e₀ hl ψ hψ
  refine Nat.eq_of_mul_eq_mul_right c1 (four_element_fin_vector.symm.trans (Eq.trans ?_ c2))
  refine Set.ncard_congr (fun σ _ => σ.restrictScalars k ∘ y) (fun σ hσ => ⟨((zeta_theta_valuation_subring.transcendence_degree_comap_rename _ y).trans hy).ge, ?_, ?_⟩)
    (fun σ σ' _ _ e => AlgHom.ext fun a => zeta_theta_valuation_subring.alg_hom_agree_on_adjoin (σ.restrictScalars k) (σ'.restrictScalars k) e a (ht.ge mem_top))
    fun y' hy' => ?_
  · rw [zeta_theta_valuation_subring.iterate_commutes_with_alg_hom_valuation_subring_ring_homomorphism, zeta_theta_valuation_subring.iterate_commutes_with_alg_hom_valuation_subring_ring_homomorphism]
    exact funext fun i => (σ.commutes (zeta_theta_valuation_subring.alg_indep_elim k (S.primrec_fst_of_tuple^[l] y) i)).trans (IsScalarTower.algebraMap_apply _ Ω _ _)
  · have e : O.comap (σ.restrictScalars k : Ω →+* AlgebraicClosure Ω) = valuation_subring_of_valuation_reduction_valuation_roth w := hσ
    exact (zeta_theta_valuation_subring.membership_ideal_comap_iff _ y D).1 (by rw [e]; exact hc)
  · have g_at_base : S.field_data (ι₀ ∘ y) := (zeta_theta_valuation_subring.transcendence_degree_comap_rename ι₀ y).trans hy
    have g1 : S.field_data y' := (S.iterate_preserves_admissibility_and_degree hy'.1 l).2.1 (by rw [hy'.2.1]; exact (S.iterate_preserves_admissibility_and_degree g_at_base.ge l).2.2 g_at_base)
    obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (k := k) (g_at_base.trans g1.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[k] AlgebraicClosure Ω, φ ∘ y = y' := ⟨τ.toAlgHom.comp ι₀, hτ⟩
    have g2 : φ ∘ S.primrec_fst_of_tuple^[l] y = ι₀ ∘ S.primrec_fst_of_tuple^[l] y := by rw [← zeta_theta_valuation_subring.iterate_commutes_with_alg_hom_valuation_subring_ring_homomorphism, ← zeta_theta_valuation_subring.iterate_commutes_with_alg_hom_valuation_subring_ring_homomorphism, hφ, hy'.2.1]
    refine ⟨⟨(φ : Ω →+* AlgebraicClosure Ω), fun a => (zeta_theta_valuation_subring.alg_hom_agree_on_adjoin φ ι₀ g2 a a.2).trans
      (IsScalarTower.algebraMap_apply _ Ω _ a).symm⟩, ?_, hφ⟩
    have eta2_over_eta3_cubed := (S.valuation_subring_from_admissible_point_characterization hy ht hD ((zeta_theta_valuation_subring.membership_ideal_comap_iff φ y D).2 (by rw [hφ]; exact hy'.2.2))).2
    exact SetLike.ext fun a => (eta2_over_eta3_cubed a).trans (lw a).symm
theorem valuation_group_generated_by_uniformizer_with_ramification {l e : ℕ} {y : S.ι → Ω} (hy : S.field_data y) {O : ValuationSubring Ω} {D} (hD : S.is_good_prime D) (hc : valuation_ideal_condition O y D)
    (h : S.Loc l D e) : ∃ u ∈ S.subfield_gen y, O.valuation u < 1 ∧ u ≠ 0 ∧
      (∀ a ∈ S.subfield_gen y, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ n) ∧
      (∀ a ∈ S.subfield_gen (S.primrec_fst_of_tuple^[l] y), a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ (e * n)) ∧
      ∃ a ∈ S.subfield_gen (S.primrec_fst_of_tuple^[l] y), O.valuation a = O.valuation u ^ e := by
  obtain ⟨L, _, _, φ, y, rfl, ht⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : L →ₐ[k] Ω) (y' : S.ι → L),
      y = φ ∘ y' ∧ S.subfield_gen y' = ⊤ := ⟨adjoin k (Set.range y), _, _, (adjoin k (Set.range y)).val, zeta_theta_valuation_subring.alg_indep_elim k y, rfl, zeta_theta_valuation_subring.adjoin_adjoin_is_top y⟩
  replace hy : S.field_data y := (zeta_theta_valuation_subring.transcendence_degree_comap_rename φ y).symm.trans hy
  replace hc := (zeta_theta_valuation_subring.membership_ideal_comap_iff φ y D).2 hc
  obtain ⟨w, hw⟩ := (S.valuation_subring_from_admissible_point_characterization hy ht hD hc).1
  have := (S.iterate_admissible_field_is_finite_dim_separable hS hy.ge ht l).1
  obtain ⟨⟨v, e₀⟩, hl, -⟩ := exists_chart_structure (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)).val (by
    rw [rank_in_subset, fieldRange_val]; exact Module.finrank_pos) w
  obtain rfl : e₀ = e := S.valuation_extension_index_equals_ramification hS hy ht hD (by rw [hw]; exact hc) h hl
  have le : ∀ a b, w.val a ≤ w.val b → O.valuation (φ a) ≤ O.valuation (φ b) := fun a b hab =>
    (zeta_theta_valuation_subring.valuation_le_comap_iff (φ : L →+* Ω) a b).1 (by rw [← hw]; exact (w.val.isEquiv_valuation_valuationSubring a b).1 hab)
  have key : ∀ a, a ≠ 0 → O.valuation (φ a) = O.valuation (φ w.bool_generator) ^ w.to_fin_conversion a := fun a ha => by
    have e : w.val a = w.val (w.bool_generator ^ w.to_fin_conversion a) := by
      rw [w.maps_to_val_eq ha, w.maps_to_val_eq (zpow_ne_zero _ w.preimage_of_exp_neg_one_ne_zero), w.valuation_pow_int_valuation_log_properties, w.log_valuation_of_preimage_eq_one, mul_one]
    rw [← map_zpow₀, ← map_zpow₀]
    exact le_antisymm (le _ _ e.le) (le _ _ e.ge)
  rw [zeta_theta_valuation_subring.iterate_commutes_with_alg_hom_valuation_subring_ring_homomorphism, S.admissible_map_commutes_with_algebra_map, S.admissible_map_commutes_with_algebra_map, ht]
  refine ⟨φ w.bool_generator, ⟨_, mem_top, rfl⟩, (zeta_theta_valuation_subring.valuation_lt_one_comap_iff (φ : L →+* Ω) _).1 (by
    rw [← hw]; exact (zeta_theta_valuation_subring.valuation_lt_one_iff_val_lt_one_valuation_subring_ring_homomorphism w).2 (w.val_lt_one_iff_val_pos.1 w.valuation_of_preimage_eq_exp_neg_one.le)), (map_ne_zero φ).2 w.preimage_of_exp_neg_one_ne_zero, ?_, ?_,
    φ v.bool_generator, ⟨_, v.bool_generator.2, rfl⟩, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ ha
    exact ⟨_, key a ((map_ne_zero φ).1 ha)⟩
  · rintro _ ⟨a, ha', rfl⟩ ha
    exact ⟨v.to_fin_conversion ⟨a, ha'⟩, (key a ((map_ne_zero φ).1 ha)).trans (congrArg _ (hl.2 ⟨a, ha'⟩))⟩
  · have e1 : w.to_fin_conversion v.bool_generator = e₀ * v.to_fin_conversion v.bool_generator := hl.2 v.bool_generator
    rw [key _ fun e => v.preimage_of_exp_neg_one_ne_zero (Subtype.ext e), e1, v.log_valuation_of_preimage_eq_one, mul_one, zpow_natCast]

theorem special_primes_are_finite : {D | S.is_good_prime D ∧ S.not_locally_trivial D}.Finite := by
  obtain ⟨Δ, hΔ, -, asymptotic_coefficient_limit, -⟩ := S.determinant_valuation_factorization hS
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.gen_from_step_converse
  have h_push_eq_2 : S.push S.I = S.I := by
    have h1 := S.commutation_of_transform_and_push y
    have h2 : S.field_data (S.primrec_fst_of_tuple y) := (S.algebraic_independence_iff_after hy.ge).2 hy
    rw [hy] at h1
    rw [← h1]
    exact h2
  have hg : bind₁ S.F Δ ∉ S.I := by
    intro h
    have h' : Δ ∈ S.push S.I := Ideal.mem_comap.2 h
    rw [h_push_eq_2] at h'
    exact hΔ h'
  refine (S.finite_primes_with_containing_element hg).subset ?_
  rintro D ⟨hD, hc⟩
  exact ⟨hD, Ideal.mem_comap.1 (asymptotic_coefficient_limit D hD.1 hD.2.1 hc)⟩
omit hS in
theorem iterate_preserves_special_ideal_property_v2 {D : Ideal S.R} (h : S.is_good_prime D) (j : ℕ) : S.is_good_prime (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.push_preserves_for_prime_containing_I ih.1 ih.2.1).2 ih

omit hS in
theorem exists_preimage_under_push {D : Ideal S.R} (h : S.is_good_prime D) : ∃ D', S.is_good_prime D' ∧ S.push D' = D := by
  obtain ⟨K, _, _, _, z, hz⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) h.1
  have h_is_pull_family_3 : S.is_pull_family z := by unfold is_pull_family; rw [hz]; exact h.2.1
  obtain ⟨y, hy, rfl⟩ := S.mvpoly_eq_sum_monomials_from_support h_is_pull_family_3
  have hp : (witt_ideal k y).IsPrime := by unfold witt_ideal; exact RingHom.ker_isPrime _
  refine ⟨witt_ideal k y, ?_, ?_⟩
  · exact (S.push_preserves_for_prime_containing_I hp hy).1 (by rw [← S.commutation_of_transform_and_push y, hz]; exact h)
  · rw [← S.commutation_of_transform_and_push y, hz]

omit hS in
theorem push_periodicity_characterization {D : Ideal S.R} (h : S.is_good_prime D) :
    S.finite_preimage_x D ↔ ∃ π, 0 < π ∧ ∀ D', S.is_good_prime D' → (S.push^[π] D' = D ↔ D' = D) := by
  constructor
  · intro hE
    set B : Set (Ideal S.R) := {D' | S.is_good_prime D' ∧ ∃ j, S.push^[j] D' = D} with hB
    have hfin : B.Finite := hE
    have : Finite B := hfin.to_subtype
    have hpre : ∀ x : B, ∃ y : B, S.push y.1 = x.1 := by
      rintro ⟨x, hx, j, hj⟩
      obtain ⟨y, hy, hyx⟩ := S.exists_preimage_under_push hx
      exact ⟨⟨y, hy, j + 1, by rw [Function.iterate_succ_apply, hyx, hj]⟩, hyx⟩
    choose g hg using hpre
    have ginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab])
    have finite_surj := Finite.injective_iff_surjective.1 ginj
    have hclosed : ∀ x : B, S.push x.1 ∈ B := by
      intro x
      obtain ⟨y, rfl⟩ := finite_surj x
      rw [hg]
      exact y.2
    obtain ⟨f, hf⟩ : ∃ f : B → B, ∀ x, (f x).1 = S.push x.1 :=
      ⟨fun x => ⟨_, hclosed x⟩, fun _ => rfl⟩
    have finj : Function.Injective f := by
      intro a b hab
      obtain ⟨a', rfl⟩ := finite_surj a
      obtain ⟨b', rfl⟩ := finite_surj b
      have h1 := congrArg Subtype.val hab
      rw [hf, hf, hg, hg] at h1
      rw [Subtype.ext h1]
    have h_inj_iff_surj := Finite.injective_iff_surjective.1 finj
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm B, ⇑σ = f := ⟨Equiv.ofBijective f ⟨finj, h_inj_iff_surj⟩, rfl⟩
    have complex_sign_to_zmod2 : ∀ n (x : B), ((f^[n]) x).1 = S.push^[n] x.1 := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    have key : ∀ x : B, S.push^[orderOf σ] x.1 = x.1 := by
      intro x
      rw [← complex_sign_to_zmod2, ← hσ, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨orderOf σ, orderOf_pos σ, fun D' hD' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have h2 : S.push^[orderOf σ] D' = D' := key ⟨D', hD', _, h'⟩
      exact h2.symm.trans h'
    · rw [h']
      exact key ⟨D, h, 0, rfl⟩
  · rintro ⟨π, hπ, hD⟩
    have hper : Function.IsPeriodicPt S.push π D := (hD D h).2 rfl
    have h1 : ∀ q D', S.is_good_prime D' → S.push^[q * π] D' = D → D' = D := by
      intro q
      induction q with
      | zero => intro D' _ h'; simpa using h'
      | succ q ih =>
        intro D' hD' h'
        have h3 : S.push^[q * π] (S.push^[π] D') = D := by
          rw [← Function.iterate_add_apply]
          rw [show (q + 1) * π = q * π + π by ring] at h'
          exact h'
        exact (hD D' hD').1 (ih _ (S.iterate_preserves_special_ideal_property_v2 hD' π) h3)
    have h2 : ∀ r D', S.is_good_prime D' → ∃ D'', S.is_good_prime D'' ∧ S.push^[r] D'' = D' := by
      intro r
      induction r with
      | zero => intro D' hD'; exact ⟨D', hD', rfl⟩
      | succ r ih =>
        intro D' hD'
        obtain ⟨E, hE, h_k_exists_2⟩ := ih D' hD'
        obtain ⟨F, hF, rfl⟩ := S.exists_preimage_under_push hE
        exact ⟨F, hF, by rw [Function.iterate_succ_apply]; exact h_k_exists_2⟩
    apply Set.Finite.subset (Set.finite_range (fun r : Fin π => S.push^[r] D))
    rintro D' ⟨hD', j, hj⟩
    obtain ⟨E, hE, h_k_exists_2⟩ := h2 (j * π - j) D' hD'
    have h_degree_bound_5 : j ≤ j * π := Nat.le_mul_of_pos_right _ hπ
    have h4 : S.push^[j * π] E = D := by
      rw [show j * π = j + (j * π - j) by omega, Function.iterate_add_apply, h_k_exists_2, hj]
    have h_one_le_pow_6 : E = D := h1 j E hE h4
    refine ⟨⟨(j * π - j) % π, Nat.mod_lt _ hπ⟩, ?_⟩
    show S.push^[(j * π - j) % π] D = D'
    rw [hper.iterate_mod_apply, ← h_one_le_pow_6, h_k_exists_2]
omit [IsAlgClosed k] hS in
theorem bot_eq_k (s : Set Ω) : sqrt_eight_lambda_eta (⊥ : IntermediateField k Ω) s = sqrt_eight_lambda_eta k s := by
  unfold sqrt_eight_lambda_eta
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := by
    rw [trdeg_eq_zero_iff]; infer_instance
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    intro x hx
    exact (bot_le : (⊥ : IntermediateField k Ω) ≤ adjoin k s) hx
  rw [← h2]
  rfl



omit hS in
theorem commutes_with_iterate (l : ℕ) (y : S.ι → Ω) :
    witt_ideal k (S.primrec_fst_of_tuple^[l] y) = S.push^[l] (witt_ideal k y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih, S.commutation_of_transform_and_push, Function.iterate_succ_apply]

omit hS [IsAlgClosed k] in
theorem iterate_commutes_with_alg_hom_ideal_transform {Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω') (l : ℕ)
    (y : S.ι → Ω) : S.primrec_fst_of_tuple^[l] (τ ∘ y) = τ ∘ S.primrec_fst_of_tuple^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    show aeval (τ ∘ y) (S.F i) = τ (aeval y (S.F i))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl

omit hS [IsAlgClosed k] in
theorem invariant_under_alg_hom {ι Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω')
    (y : ι → Ω) : witt_ideal k (τ ∘ y) = witt_ideal k y := by
  ext P
  simp only [witt_ideal, RingHom.mem_ker]
  rw [show aeval (⇑τ ∘ y) P = τ (aeval y P) by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl]
  exact map_eq_zero_iff τ τ.toRingHom.injective

omit hS in
theorem exists_preimage_under_shift [IsAlgClosed Ω] {D : Ideal S.R} {π : ℕ} (hπ : S.push^[π] D = D)
    {z : S.ι → Ω} (hz : witt_ideal k z = D) : ∃ y, witt_ideal k y = D ∧ S.primrec_fst_of_tuple^[π] y = z := by
  obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (y := S.primrec_fst_of_tuple^[π] z) (y' := z)
    (by rw [S.commutes_with_iterate, hz, hπ])
  refine ⟨(τ : Ω →ₐ[k] Ω) ∘ z, ?_, ?_⟩
  · rw [invariant_under_alg_hom, hz]
  · rw [S.iterate_commutes_with_alg_hom_ideal_transform]
    exact hτ

theorem cardinality_of_shift_fibers [IsAlgClosed Ω] {D : Ideal S.R} (h : S.is_good_prime D) {π : ℕ}
    (hπ : S.push^[π] D = D) {z : S.ι → Ω} (hz : witt_ideal k z = D) :
    {y | witt_ideal k y = D ∧ S.primrec_fst_of_tuple^[π] y = z}.ncard * S.d ^ π = S.d ^ (π * S.n) := by
  obtain ⟨residual_vector, h_preimage, preimage_under_shift⟩ := S.exists_preimage_under_shift hπ hz
  have h_main_implication_7 : S.is_pull_family residual_vector := by
    show S.I ≤ witt_ideal k residual_vector
    rw [h_preimage]; exact h.2.1
  have hc := S.orbit_cardinality_eq_finrank hS h_main_implication_7 π
  rw [h_preimage, preimage_under_shift] at hc
  rw [hc]
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h.2.2]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  have hmn : m + 1 = S.n := by
    have := h.2.2
    rw [hm] at this
    exact_mod_cast this
  have pred_trace : sqrt_eight_lambda_eta (⊥ : IntermediateField k Ω) (Set.range residual_vector) = (m : Cardinal) := by
    rw [bot_eq_k, reduction_valuation_roth.D.eq_trdeg_quotient, h_preimage, hm]
  have is_match_at := S.shifted_relfinrank_degree_formula ⊥ h_main_implication_7 pred_trace π
  rw [preimage_under_shift, bot_sup_eq, bot_sup_eq] at is_match_at
  have main_theorem_assembly_3 : S.bound_sum_involving_T6 ⊥ z = S.bound_sum_involving_T6 ⊥ residual_vector := S.degree_component_bot_eq_zero (hz.trans h_preimage.symm)
  rw [main_theorem_assembly_3] at is_match_at
  have hr := Nat.eq_of_mul_eq_mul_right (S.positive_relative_rank ⊥ h_main_implication_7) is_match_at
  rw [hr, ← pow_add, ← hmn]
  ring_nf


omit hS [IsAlgClosed k] in
theorem aeval_in_ideal_transform (x : S.ι → Ω) (P : S.R) : aeval x P ∈ S.subfield_gen x := by
  apply IntermediateField.algebra_adjoin_le_adjoin k (Set.range x)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

omit hS [IsAlgClosed k] in
theorem decreases_under_shift (l : ℕ) (y : S.ι → Ω) : S.subfield_gen (S.primrec_fst_of_tuple^[l] y) ≤ S.subfield_gen y := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    rw [subfield_gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact aeval_in_ideal_transform S _ _

omit hS in
theorem preserved_under_shift_ideal_transform_2 {y : S.ι → Ω} (hy : S.is_pull_family y) (l : ℕ) : S.is_pull_family (S.primrec_fst_of_tuple^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih => rw [Function.iterate_succ_apply']; exact ih.primrec_fst_of_tuple

omit hS in
theorem preserved_under_shift_ideal_transform_3 {y : S.ι → Ω} (hy : S.field_data y) (l : ℕ) : S.field_data (S.primrec_fst_of_tuple^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.algebraic_independence_iff_after (preserved_under_shift_ideal_transform_2 S (le_of_eq hy.symm) l)).2 ih

omit hS in
theorem trdeg_quotient_eq_n : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.gen_from_step_converse
  rw [← hy, ← reduction_valuation_roth.D.eq_trdeg_quotient]
  exact (S.spanning_set_iff_vanishing (le_of_eq hy.symm)).1 hy

omit hS in
theorem preserved_under_shift_preimage {y : S.ι → Ω} (hy : S.is_pull_family y) {D : Ideal S.R} (h : S.is_good_prime D) {l : ℕ}
    (hl : witt_ideal k (S.primrec_fst_of_tuple^[l] y) = D) : S.is_good_prime (witt_ideal k y) := by
  refine ⟨by unfold witt_ideal; exact RingHom.ker_isPrime _, hy, ?_⟩
  have hD := h.2.2
  rw [← hl, ← reduction_valuation_roth.D.eq_trdeg_quotient] at hD
  rw [← reduction_valuation_roth.D.eq_trdeg_quotient]
  have h1 : sqrt_eight_lambda_eta k (Set.range (S.primrec_fst_of_tuple^[l] y)) ≤ sqrt_eight_lambda_eta k (Set.range y) :=
    trdeg_le_of_injective (IntermediateField.inclusion (decreases_under_shift S l y))
      (IntermediateField.inclusion_injective _)
  have h2 : sqrt_eight_lambda_eta k (Set.range y) ≤ S.n := by
    rw [reduction_valuation_roth.D.eq_trdeg_quotient, ← trdeg_quotient_eq_n S]
    refine trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hy) ?_
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have h3 : sqrt_eight_lambda_eta k (Set.range y) ≠ S.n := by
    intro he
    have hg := preserved_under_shift_ideal_transform_3 S ((S.spanning_set_iff_vanishing hy).2 he) l
    rw [reduction_valuation_roth.D.eq_trdeg_quotient, hg, trdeg_quotient_eq_n S] at hD
    norm_cast at hD
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, sqrt_eight_lambda_eta k (Set.range y) = m :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt h2 (Cardinal.natCast_lt_aleph0))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, sqrt_eight_lambda_eta k (Set.range (S.primrec_fst_of_tuple^[l] y)) = j :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt (h1.trans h2) (Cardinal.natCast_lt_aleph0))
  rw [hm] at h1 h2 h3 ⊢
  rw [hj] at h1 hD
  norm_cast at h1 h2 h3 hD ⊢
  omega

theorem fiber_counting_function_exists [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.is_pull_family z) :
    ∃ f : (S.ι → Ω) → ℕ, ∑ y ∈ (S.fiber_of_relation_finite l z).toFinset, f y = S.d ^ (l * S.n) ∧
      ∀ y, S.is_pull_family y → 0 < f y ∧ ∀ e', S.Loc l (witt_ideal k y) e' → e' = f y := by
  classical
  have hp : ∀ y : S.ι → Ω, (witt_ideal k y).IsPrime := fun y => RingHom.ker_isPrime _
  let f : (S.ι → Ω) → ℕ := fun y =>
    if hy : S.is_pull_family y then (S.exists_loc_at_point hS l (hp y) hy).choose else 0
  have hf : ∀ y (hy : S.is_pull_family y), f y = (S.exists_loc_at_point hS l (hp y) hy).choose := fun y hy => dif_pos hy
  obtain ⟨χ, hm, hd, hχ⟩ := S.universal_monic_polynomial_with_multiplicities hS l 0
  have hc := hχ Ω z f hz fun y hy _ => by
    rw [hf y hy]; exact (S.exists_loc_at_point hS l (hp y) hy).choose_spec.2.2.1
  refine ⟨f, ?_, fun y hy => ?_⟩
  · have h2 := congrArg Polynomial.natDegree hc
    rw [hm.natDegree_map, hd, Polynomial.natDegree_prod_of_monic] at h2
    · rw [h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    · intro y _
      exact (Polynomial.monic_X_sub_C _).pow _
  · rw [hf y hy]
    exact ⟨(S.exists_loc_at_point hS l (hp y) hy).choose_spec.1,
      (S.exists_loc_at_point hS l (hp y) hy).choose_spec.2.2.2⟩

theorem local_multiplicity_decomposition [IsAlgClosed Ω] {D : Ideal S.R} (h : S.is_good_prime D) {π e : ℕ}
    (hπ : S.push^[π] D = D) (he : S.Loc π D e) {z : S.ι → Ω} (hz : witt_ideal k z = D) :
    ∃ c r : ℕ, 0 < c ∧ c * S.d ^ π = S.d ^ (π * S.n) ∧ e * c + r = S.d ^ (π * S.n) ∧
      (r = 0 ↔ ∀ y, S.is_pull_family y → S.primrec_fst_of_tuple^[π] y = z → witt_ideal k y = D) := by
  classical
  have h_main_implication_7 : S.is_pull_family z := show S.I ≤ witt_ideal k z by rw [hz]; exact h.2.1
  obtain ⟨f, hsum, hf⟩ := S.fiber_counting_function_exists hS π h_main_implication_7
  have hcard := S.cardinality_of_shift_fibers hS h hπ hz
  set T := (S.fiber_of_relation_finite π z).toFinset
  have hT : ∀ y, y ∈ T ↔ S.is_pull_family y ∧ S.primrec_fst_of_tuple^[π] y = z := fun y => Set.Finite.mem_toFinset _
  have h_filter_eq : ((T.filter fun y => witt_ideal k y = D : Finset _) : Set (S.ι → Ω)) =
      {y | witt_ideal k y = D ∧ S.primrec_fst_of_tuple^[π] y = z} := by
    ext y
    simp only [Finset.coe_filter, hT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨show S.I ≤ witt_ideal k y by rw [h3]; exact h.2.1, h2⟩, h3⟩
  have hpos : 0 < S.d ^ (π * S.n) := pow_pos (by have := S.two_le; omega) _
  refine ⟨(T.filter fun y => witt_ideal k y = D).card, ∑ y ∈ T.filter (fun y => ¬ witt_ideal k y = D), f y,
    ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, h_filter_eq]
    rcases Nat.eq_zero_or_pos {y | witt_ideal k y = D ∧ S.primrec_fst_of_tuple^[π] y = z}.ncard with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← Set.ncard_coe_finset, h_filter_eq, hcard]
  · rw [← hsum, ← Finset.sum_filter_add_sum_filter_not T (fun y => witt_ideal k y = D)]
    congr 1
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter, hT] at hy
    exact (hf y hy.1.1).2 e (hy.2 ▸ he)
  · rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h0 y hy hyz
      by_contra kernel_nonzero
      have := h0 y (by rw [Finset.mem_filter, hT]; exact ⟨⟨hy, hyz⟩, kernel_nonzero⟩)
      have := (hf y hy).1
      omega
    · intro cubic_diophantine_bound_for_helper_fn y hy
      rw [Finset.mem_filter, hT] at hy
      exact absurd (cubic_diophantine_bound_for_helper_fn y hy.1.1 hy.1.2) hy.2

theorem loc_degree_bound_and_uniqueness {D : Ideal S.R} (h : S.is_good_prime D) {π e : ℕ} (hπ : S.push^[π] D = D) (he : S.Loc π D e) :
    e ≤ S.d ^ π ∧ (e = S.d ^ π ↔ ∀ D', S.is_good_prime D' → S.push^[π] D' = D → D' = D) := by
  obtain ⟨K, _, _, _, z, hz⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) h.1
  obtain ⟨c, r, hc, hcd, hs, hr⟩ := S.local_multiplicity_decomposition hS h hπ he hz
  refine ⟨?_, ⟨fun hed D' hD' h_push_eq_2 => ?_, fun cubic_diophantine_bound_for_helper_fn => ?_⟩⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hc
    rw [mul_comm (S.d ^ π), hcd, ← hs]
    exact Nat.le_add_right _ _
  · by_contra kernel_nonzero
    obtain ⟨K', _, _, _, w, hw⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) hD'.1
    have hz' : witt_ideal k (S.primrec_fst_of_tuple^[π] w) = D := by rw [S.commutes_with_iterate, hw, h_push_eq_2]
    obtain ⟨c', r', hc', h_mul_le_mul_4, hs', hr'⟩ := S.local_multiplicity_decomposition hS h hπ he hz'
    have hr0 : r' ≠ 0 := fun h0 => kernel_nonzero (hw ▸ hr'.1 h0 w
      (show S.I ≤ witt_ideal k w by rw [hw]; exact hD'.2.1) rfl)
    rw [hed] at hs'
    rw [mul_comm] at h_mul_le_mul_4
    omega
  · have : r = 0 := hr.2 fun y hy hyz => by
      have hl : witt_ideal k (S.primrec_fst_of_tuple^[π] y) = D := by rw [hyz, hz]
      exact cubic_diophantine_bound_for_helper_fn _ (S.preserved_under_shift_preimage hy h hl) (by rw [← S.commutes_with_iterate, hl])
    rw [this, add_zero, ← hcd] at hs
    exact Nat.eq_of_mul_eq_mul_right hc (hs.trans (mul_comm _ _))
theorem loc_succ_of_no_branch {D : Ideal S.R} (l : ℕ) (hc : ∀ j ≤ l, ¬ S.not_locally_trivial (S.push^[j] D)) :
    S.Loc (l + 1) D 1 := by
  induction l with
  | zero => simpa [not_locally_trivial] using hc 0 le_rfl
  | succ l ih =>
    have h1 := ih (fun j hj => hc j (by omega))
    have h2 : S.Loc 1 (S.push^[l + 1] D) 1 := by
      have := hc (l + 1) le_rfl
      simpa [not_locally_trivial] using this
    simpa using S.localization_composition hS h1 h2

omit hS in
theorem valid_iterate_push {D : Ideal S.R} (hD : S.is_good_prime D) (j : ℕ) : S.is_good_prime (S.push^[j] D) := by
  induction j with
  | zero => simpa using hD
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, -⟩ := id ih
    exact (S.push_preserves_for_prime_containing_I h1 h2).2 ih

theorem periodic_valid_has_branch {D : Ideal S.R} (hD : S.is_good_prime D) (hE : S.finite_preimage_x D) :
    ∃ π, 0 < π ∧ S.push^[π] D = D ∧ ∃ j < π, S.not_locally_trivial (S.push^[j] D) := by
  obtain ⟨π, hπ, h⟩ := (S.push_periodicity_characterization hD).1 hE
  have hper : S.push^[π] D = D := (h D hD).2 rfl
  refine ⟨π, hπ, hper, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hP, hI, -⟩ := id hD
  obtain ⟨e, -, -, hl, hu⟩ := S.exists_loc_at_point hS π hP hI
  have term_wrzedy := (S.loc_degree_bound_and_uniqueness hS hD hper hl).2.2 (fun D' hD' h' => (h D' hD').1 h')
  have h1 : S.Loc π D 1 := by
    obtain ⟨l, rfl⟩ : ∃ l, π = l + 1 := ⟨π - 1, by omega⟩
    exact S.loc_succ_of_no_branch hS l (fun j hj => hno j (by omega))
  have he := hu 1 h1
  subst he
  have hd : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  rw [← term_wrzedy] at hd
  exact lt_irrefl 1 hd

theorem finite_valid_nondegenerate : {D | S.is_good_prime D ∧ S.finite_preimage_x D}.Finite := by
  refine ((S.special_primes_are_finite hS).biUnion fun c _ =>
    (Set.finite_Iio (Function.minimalPeriod S.push c)).image fun i => S.push^[i] c).subset ?_
  rintro D ⟨hD, hE⟩
  obtain ⟨π, hπ, hper, j, hj, hc⟩ := S.periodic_valid_has_branch hS hD hE
  have hcp : Function.IsPeriodicPt S.push π (S.push^[j] D) := by
    show S.push^[π] (S.push^[j] D) = S.push^[j] D
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hmp := hcp.minimalPeriod_pos hπ
  refine Set.mem_biUnion (x := S.push^[j] D) ⟨S.valid_iterate_push hD j, hc⟩
    ⟨(π - j) % Function.minimalPeriod S.push (S.push^[j] D), Nat.mod_lt _ hmp, ?_⟩
  show S.push^[(π - j) % Function.minimalPeriod S.push (S.push^[j] D)] (S.push^[j] D) = D
  rw [Function.iterate_mod_minimalPeriod_eq, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj.le, hper]
theorem nondegenerate_preserved_by_push {D : Ideal S.R} (h : S.is_good_prime D) : S.finite_preimage_x (S.push D) ↔ S.finite_preimage_x D := by
  constructor
  · intro hE
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', j + 1, by rw [Function.iterate_succ_apply', hj]⟩
  · intro hE
    obtain ⟨π, hπ, H⟩ := (S.push_periodicity_characterization h).1 hE
    have hper : S.push^[π] D = D := (H D h).2 rfl
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    refine ⟨hD', (π - 1) + j, ?_⟩
    have hπ' : π - 1 + 1 = π := Nat.sub_add_cancel hπ
    rw [Function.iterate_add_apply, hj, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, hπ', hper]
omit hS in
theorem valid_iterate_push_dup {D : Ideal S.R} (h : S.is_good_prime D) (j : ℕ) : S.is_good_prime (S.push^[j] D) := by
  induction j with
  | zero => simpa only [Function.iterate_zero, id] using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.push_preserves_for_prime_containing_I ih.1 ih.2.1).2 ih
theorem nondegenerate_from_image_condition {D : Ideal S.R} (h : S.is_good_prime D) (hf : S.independent_pair_structure (S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}) D) :
    ¬ S.finite_preimage_x D := by
  intro hE
  obtain ⟨π, hπ, hu⟩ := (S.push_periodicity_characterization h).1 hE
  have hfix : S.push^[π] D = D := (hu D h).2 rfl
  have hnc : ∀ j, j < π → S.Loc 1 (S.push^[j] D) 1 := by
    intro j hj
    by_contra hc
    apply hf (π - j - 1) (S.push (S.push^[j] D)) ⟨_, ⟨S.valid_iterate_push_dup h j, hc⟩, rfl⟩
    rw [← Function.iterate_succ_apply' S.push j D, ← Function.iterate_add_apply]
    rw [show π - j - 1 + (j + 1) = π by omega, hfix]
  have hloc : ∀ m, 1 ≤ m → m ≤ π → S.Loc m D 1 := by
    intro m h1 hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h0 := hnc 0 (by omega)
        simpa only [Function.iterate_zero, id] using h0
      · have h2 := S.localization_composition hS (ih hm0 (by omega)) (hnc m (by omega))
        rwa [one_mul] at h2
  have h1 : 1 = S.d ^ π :=
    (S.loc_degree_bound_and_uniqueness hS h hfix (hloc π hπ le_rfl)).2.2 (fun D' hD' hp => (hu D' hD').1 hp)
  have h2 : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  omega
omit hS in
theorem going_up_integral_extension {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [IsIntegrallyClosed A] [IsDomain B] (f : A →+* B) (hf : Function.Injective f)
    (hi : f.IsIntegral) {p : Ideal A} [p.IsPrime]
    (Q : Ideal B) [Q.IsPrime] (hle : p ≤ Q.comap f) : ∃ P ≤ Q, P.IsPrime ∧ P.comap f = p := by
  let _ := f.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf
  have : Algebra.IsIntegral A B := ⟨hi⟩
  obtain ⟨P, hPQ, hP, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q hle
  exact ⟨P, hPQ, hP, hlo.over.symm⟩

omit hS in
theorem push_trivial_ideal : S.push S.I = S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.gen_from_step_converse
  have h_main_implication_7 : S.is_pull_family y := hy.ge
  have h := (S.algebraic_independence_iff_after h_main_implication_7).mpr hy
  unfold field_data at h
  rwa [S.commutation_of_transform_and_push, hy] at h

omit hS in
theorem quotient_bind_injective (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hφ, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h : a ∈ S.push S.I := hx
  rwa [S.push_trivial_ideal] at h

omit hS in
theorem quotient_bind_integral (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    φ.toRingHom.IsIntegral := by
  have := S.prime
  let ι : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) :=
    IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  have hι : Function.Injective ι := IsFractionRing.injective (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => ι (Ideal.Quotient.mk S.I (X i))
  have hy : ∀ P : S.R, aeval y P = ι (Ideal.Quotient.mk S.I P) := by
    intro P
    have h : aeval y = ι.comp (Ideal.Quotient.mkₐ k S.I) :=
      MvPolynomial.algHom_ext (fun i => by simp [y])
    rw [h]
    rfl
  have h_main_implication_7 : S.is_pull_family y := fun P hP => by
    show P ∈ RingHom.ker (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I))
    rw [RingHom.mem_ker, hy, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    obtain ⟨p, pm_intertwining_2, hp⟩ := S.integral_element_under_transform h_main_implication_7 i
    let g : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) := ι.comp φ
    have hT : Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y)) ≤ g.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Ideal.Quotient.mk S.I (X j), ?_⟩
      show ι (φ _) = aeval y (S.F j)
      rw [hφ, bind₁_X_right, hy]
    have hlift :
        p.map (algebraMap (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y))) (FractionRing (S.R ⧸ S.I)))
        ∈ Polynomial.lifts g.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨b, hb⟩ := hT (p.coeff n).2
      exact ⟨b, hb⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (pm_intertwining_2.map _)
    refine ⟨q, hqm, hι ?_⟩
    rw [map_zero]
    show ι.toRingHom (Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk S.I (X i)) q) = 0
    rw [Polynomial.hom_eval₂]
    show Polynomial.eval₂ g.toRingHom (y i) q = 0
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
    exact hp
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using MvPolynomial.induction_on with
  | C c =>
    have h : Ideal.Quotient.mk S.I (C c) = φ.toRingHom (Ideal.Quotient.mk S.I (C c)) := by
      show _ = φ _
      rw [hφ, bind₁_C_right]
    rw [h]
    exact φ.toRingHom.isIntegralElem_map
  | add p q hp hq =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact RingHom.IsIntegralElem.mul _ hp (hX i)

theorem nondegenerate_below_prime {P : Ideal S.R} (hP : P.IsPrime) (hI : S.I ≤ P) {D} (h : S.is_good_prime D) (he : S.finite_preimage_x D) (hle : D ≤ S.push P) :
    ∃ D', S.is_good_prime D' ∧ S.finite_preimage_x D' ∧ D' ≤ P := by
  have := S.prime
  have := S.normal
  have := hP
  let φ : (S.R ⧸ S.I) →ₐ[k] (S.R ⧸ S.I) :=
    Ideal.Quotient.liftₐ S.I ((Ideal.Quotient.mkₐ k S.I).comp (bind₁ S.F))
      (fun a ha => by
        show Ideal.Quotient.mk S.I (bind₁ S.F a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (S.maps a ha))
  have hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a) := fun a => rfl
  have hinj := S.quotient_bind_injective φ hφ
  have hint := S.quotient_bind_integral φ hφ
  have : (P.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime := by
    have := h.1
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact h.2.1)
  have hle' :
      D.map (Ideal.Quotient.mk S.I) ≤ (P.map (Ideal.Quotient.mk S.I)).comap φ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    show φ (Ideal.Quotient.mk S.I a) ∈ _
    rw [hφ]
    exact Ideal.mem_map_of_mem _ (hle ha)
  obtain ⟨Q, hQP, hQ, transc_rank_props⟩ := going_up_integral_extension φ.toRingHom hinj hint _ hle'
  have := hQ
  have h_push_eq_2 : S.push (Q.comap (Ideal.Quotient.mk S.I)) = D := by
    ext a
    show Ideal.Quotient.mk S.I (bind₁ S.F a) ∈ Q ↔ a ∈ D
    rw [← hφ]
    show Ideal.Quotient.mk S.I a ∈ Q.comap φ.toRingHom ↔ a ∈ D
    rw [transc_rank_props, Ideal.mem_quotient_iff_mem h.2.1]
  have hIQ : S.I ≤ Q.comap (Ideal.Quotient.mk S.I) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Q.zero_mem
  have hDiv : S.is_good_prime (Q.comap (Ideal.Quotient.mk S.I)) :=
    (S.push_preserves_for_prime_containing_I (Ideal.comap_isPrime _ Q) hIQ).mp (h_push_eq_2 ▸ h)
  refine ⟨_, hDiv, (S.nondegenerate_preserved_by_push hS hDiv).mp (h_push_eq_2 ▸ he), fun a ha => ?_⟩
  exact (Ideal.mem_quotient_iff_mem hI).mp (hQP ha)
omit hS in
theorem product_bound_periodic_weight {α : Type} (p : α → α) (K : Finset α) (φ : α → ℕ) (w : α → ℝ) (B Q : ℕ)
    (lam : ℝ)
    (hB : 1 ≤ B) (is_homogeneous_5 : 1 ≤ lam) (O : α → Prop) (hO : ∀ y, O y → O (p y)) (hw : ∀ y, 1 ≤ w y)
    (h_bound_on_o : ∀ y, O y → φ y ≤ B) (h_phi_le_s : ∀ y, O y → y ∉ K → φ y = 1)
    (hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod p y = 0 → (φ y : ℝ) ≤ w y)
    (hQ : ∀ y ∈ K, Function.minimalPeriod p y ≤ Q)
    (hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod p y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod p y), φ (p^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod p y) (i : ℕ) :
    ∀ y, O y → ((∏ t ∈ Finset.range i, φ (p^[t] y) : ℕ) : ℝ) ≤
      (∏ t ∈ Finset.range i, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ i := by
  have hB' : (1 : ℝ) ≤ (B : ℝ) ^ Q := one_le_pow₀ (by exact_mod_cast hB)
  have hW : ∀ (j : ℕ) (z : α), 1 ≤ ∏ t ∈ Finset.range j, w (p^[t] z) := by
    intro j z
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.prod_range_succ]; exact one_le_mul_of_one_le_of_one_le ih (hw _)
  have orbit_preserves_o : ∀ (t : ℕ) (z : α), O z → O (p^[t] z) := by
    intro t
    induction t with
    | zero => intro z hz; simpa using hz
    | succ t ih => intro z hz; rw [Function.iterate_succ_apply']; exact hO _ (ih z hz)
  have key : ∀ (a W matrix_determinant_diophantine_approximation : ℝ) (m n : ℕ), a ≤ W * (B : ℝ) ^ Q * lam ^ m → 0 ≤ W → W ≤ matrix_determinant_diophantine_approximation → m ≤ n →
      a ≤ matrix_determinant_diophantine_approximation * (B : ℝ) ^ Q * lam ^ n := by
    intro a W matrix_determinant_diophantine_approximation m n ha h_w_nonneg h_w_prime_times_w hmn
    refine ha.trans ?_
    have h1 : lam ^ m ≤ lam ^ n := pow_le_pow_right₀ is_homogeneous_5 hmn
    have h2 : (0 : ℝ) ≤ (B : ℝ) ^ Q := by positivity
    have h3 : (0 : ℝ) ≤ lam ^ m := by positivity
    calc W * (B : ℝ) ^ Q * lam ^ m ≤ matrix_determinant_diophantine_approximation * (B : ℝ) ^ Q * lam ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_w_prime_times_w h2) h3
      _ ≤ matrix_determinant_diophantine_approximation * (B : ℝ) ^ Q * lam ^ n := mul_le_mul_of_nonneg_left h1 (mul_nonneg (h_w_nonneg.trans h_w_prime_times_w) h2)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro y hy
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using hB'
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hs : ∀ t, p^[t + 1] y = p^[t] (p y) := fun t => by
    rw [Function.iterate_add_apply, Function.iterate_one]
  by_cases hK : y ∈ K
  · by_cases hm : Function.minimalPeriod p y = 0
    · rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp only [hs, Function.iterate_zero_apply]
      push_cast
      have h1 := ih j (by omega) (p y) (hO y hy)
      have h2 := hφw y hy hK hm
      have h0 : (0 : ℝ) ≤ (∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j := by
        have := hW j (p y); positivity
      push_cast at h1
      have h3 : (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ) ≤
          ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by
        calc (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ)
            ≤ ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j) * w y :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) h0
          _ = ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by ring
      exact key _ _ _ j (j + 1) h3 (by have := hW j (p y); have := hw y; positivity) le_rfl
        (by omega)
    · have hπ : 0 < Function.minimalPeriod p y := Nat.pos_of_ne_zero hm
      set π := Function.minimalPeriod p y with pi_def_eq
      have hfix : p^[π] y = y := (Function.isPeriodicPt_minimalPeriod p y).eq
      by_cases hle : π ≤ j + 1
      · obtain ⟨r, hr⟩ : ∃ r, j + 1 = π + r := ⟨j + 1 - π, by omega⟩
        have hshift : ∀ t, p^[π + t] y = p^[t] y := fun t => by
          rw [add_comm, Function.iterate_add_apply, hfix]
        rw [hr, Finset.prod_range_add, Finset.prod_range_add]
        simp only [hshift]
        push_cast
        have h1 := hper y hy hK hπ
        have h2 := ih r (by omega) y hy
        push_cast at h1 h2
        have hr0 : (0 : ℝ) ≤ ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) := by positivity
        have hWr := hW r y
        have h_w_applied := hW π y
        have h3 : (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) *
            ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) ≤
            (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by
          calc (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) * ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ)
              ≤ lam ^ π * ((∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ r) :=
                mul_le_mul h1 h2 hr0 (by positivity)
            _ = (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by ring
        exact key _ _ _ (π + r) (π + r) h3 (by positivity)
          (le_mul_of_one_le_left (by positivity) h_w_applied) le_rfl
      · have hbound : (∏ t ∈ Finset.range (j + 1), φ (p^[t] y)) ≤ B ^ Q := by
          refine (Finset.prod_le_pow_card _ _ B (fun t _ => h_bound_on_o _ (orbit_preserves_o t y hy))).trans ?_
          rw [Finset.card_range]
          exact Nat.pow_le_pow_right hB (by have := hQ y hK; omega)
        have h1 : ((∏ t ∈ Finset.range (j + 1), φ (p^[t] y) : ℕ) : ℝ) ≤
            1 * (B : ℝ) ^ Q * lam ^ 0 := by
          simp only [one_mul, pow_zero, mul_one]; exact_mod_cast hbound
        exact key _ _ _ 0 (j + 1) h1 zero_le_one (hW _ _) (Nat.zero_le _)
  · rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [hs, Function.iterate_zero_apply, h_phi_le_s y hy hK, mul_one]
    have h1 := ih j (by omega) (p y) (hO y hy)
    have hW' := hW j (p y)
    exact key _ _ _ j (j + 1) h1 (by positivity) (le_mul_of_one_le_right (by positivity) (hw y))
      (by omega)
theorem exponential_decay_local_degree : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i e : ℕ) (D), S.is_good_prime D → ¬ S.finite_preimage_x D → S.Loc i D e →
    (e : ℝ) ≤ C * lam ^ i := by
  classical
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  have hex : ∀ D, ∃ e, S.is_good_prime D → 0 < e ∧ e ≤ S.d ^ S.n ∧ S.Loc 1 D e := by
    intro D
    by_cases hD : S.is_good_prime D
    · obtain ⟨e, he0, hed, slope_eq_lambda, -⟩ := S.exists_loc_at_point hS 1 hD.1 hD.2.1
      exact ⟨e, fun _ => ⟨he0, by simpa using hed, slope_eq_lambda⟩⟩
    · exact ⟨1, fun h => absurd h hD⟩
  choose φ hφ using hex
  have huniq : ∀ (l : ℕ) (D) (e e' : ℕ), S.is_good_prime D → S.Loc l D e → S.Loc l D e' → e = e' := by
    intro l D e e' hD he coroot_commutes_with_other_e
    obtain ⟨e0, -, -, -, h0⟩ := S.exists_loc_at_point hS l hD.1 hD.2.1
    rw [h0 e he, h0 e' coroot_commutes_with_other_e]
  have hDiv : ∀ (t : ℕ) (D), S.is_good_prime D → S.is_good_prime (S.push^[t] D) := by
    intro t
    induction t with
    | zero => intro D hD; simpa using hD
    | succ t ih =>
      intro D hD
      rw [Function.iterate_succ_apply']
      exact (S.push_preserves_for_prime_containing_I (ih D hD).1 (ih D hD).2.1).2 (ih D hD)
  have h_no_det_bounds : ∀ (t : ℕ) (D), ¬ S.finite_preimage_x D → ¬ S.finite_preimage_x (S.push^[t] D) := by
    intro t D hD hE
    apply hD
    refine Set.Finite.subset hE ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', t + j, by rw [Function.iterate_add_apply, hj]⟩
  have h_loc_zero : ∀ D, S.Loc 0 D 1 := by
    intro D Ω _ _ _ y O hy _
    have : S.of_target O 0 y = {y} := by
      ext y'
      simp only [of_target, Function.iterate_zero_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h, -⟩; exact h
      · rintro rfl; exact ⟨hy.ge, rfl, fun i => by simp⟩
    rw [this, Set.ncard_singleton]
  have H_product_rule : ∀ (i : ℕ) (D), S.is_good_prime D → S.Loc i D (∏ t ∈ Finset.range i, φ (S.push^[t] D)) := by
    intro i
    induction i with
    | zero => intro D _; simpa using h_loc_zero D
    | succ i ih =>
      intro D hD
      rw [Finset.prod_range_succ]
      exact S.localization_composition hS (ih D hD) ((hφ _ (hDiv i D hD)).2.2)
  set K := (S.special_primes_are_finite hS).toFinset with h_k_def_2
  have intermediate_field_ratio : ∀ D, D ∈ K ↔ S.is_good_prime D ∧ S.not_locally_trivial D := fun D => by
    rw [h_k_def_2, Set.Finite.mem_toFinset]; exact Iff.rfl
  set Q := ∑ c ∈ K, Function.minimalPeriod S.push c with q_zero_eq
  have hQ : ∀ c ∈ K, Function.minimalPeriod S.push c ≤ Q := fun c hc =>
    Finset.single_le_sum (f := fun c => Function.minimalPeriod S.push c) (fun _ _ => Nat.zero_le _)
      hc
  set B := S.d ^ S.n with b_def
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := S.two_le; omega)
  set ε : ℝ := 1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) with set_eps
  have hε0 : 0 < ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := by
    rw [set_eps, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (S.d : ℝ) ^ Q := one_le_pow₀ (by linarith)
    nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  set lam : ℝ := S.d - ε with h_lam_exists
  have sigmoid_lt_one_x : 1 ≤ lam := by rw [h_lam_exists]; linarith
  have h_lam_lt_dim : lam < S.d := by rw [h_lam_exists]; linarith
  have h_pow_bound_11 : ∀ π : ℕ, π ≤ Q → (S.d : ℝ) ^ π - 1 ≤ lam ^ π := by
    intro π h_pi_6
    have moller_character_formula : (0 : ℝ) < S.d := by linarith
    have ha : (-2 : ℝ) ≤ -ε / S.d := by
      rw [le_div_iff₀ moller_character_formula]; nlinarith
    have hb := one_add_mul_le_pow ha π
    have hl : lam = S.d * (1 + -ε / S.d) := by
      rw [h_lam_exists]; field_simp; ring
    have house_pow_le_pow_house : (S.d : ℝ) ^ π ≤ (S.d : ℝ) ^ Q := pow_le_pow_right₀ (by linarith) h_pi_6
    have pi_pderiv_commute : (π : ℝ) * (S.d : ℝ) ^ π ≤ ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q :=
      mul_le_mul (by exact_mod_cast (by omega : π ≤ Q + 1)) house_pow_le_pow_house (by positivity) (by positivity)
    have h_j_bound_4 : (π : ℝ) * ε * (S.d : ℝ) ^ π ≤ 1 := by
      rw [set_eps]
      have hden : (0 : ℝ) < ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q := by positivity
      rw [show (π : ℝ) * (1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q)) * (S.d : ℝ) ^ π =
        (π : ℝ) * (S.d : ℝ) ^ π / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) by ring]
      rw [div_le_one hden]; exact pi_pderiv_commute
    have factorial_smul_divided_power : (0 : ℝ) ≤ (S.d : ℝ) ^ π := by positivity
    have e1 : lam ^ π = (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := by rw [hl, mul_pow]
    have e2 : (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) =
        (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by
      field_simp
      ring
    have phi_preserves_sum_condition : (π : ℝ) * ε * (S.d : ℝ) ^ π / S.d ≤ 1 := by
      rw [div_le_one moller_character_formula]; linarith
    calc (S.d : ℝ) ^ π - 1 ≤ (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by linarith
      _ = (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) := e2.symm
      _ ≤ (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := mul_le_mul_of_nonneg_left hb factorial_smul_divided_power
      _ = lam ^ π := e1.symm
  refine ⟨(B : ℝ) ^ K.card * (B : ℝ) ^ Q, lam, by linarith, h_lam_lt_dim, ?_⟩
  intro i e D hD hE he
  have heq : e = ∏ t ∈ Finset.range i, φ (S.push^[t] D) := huniq i D _ _ hD he (H_product_rule i D hD)
  let O : Ideal S.R → Prop := fun y => S.is_good_prime y ∧ ¬ S.finite_preimage_x y
  have hO : ∀ y, O y → O (S.push y) := fun y hy => by
    refine ⟨?_, ?_⟩
    · simpa using hDiv 1 y hy.1
    · simpa using h_no_det_bounds 1 y hy.2
  let w : Ideal S.R → ℝ := fun y =>
    if y ∈ K ∧ Function.minimalPeriod S.push y = 0 then (B : ℝ) else 1
  have hw : ∀ y, 1 ≤ w y := fun y => by
    simp only [w]; split_ifs
    · exact_mod_cast hB
    · exact le_rfl
  have h_bound_on_o : ∀ y, O y → φ y ≤ B := fun y hy => (hφ y hy.1).2.1
  have h_phi_le_s : ∀ y, O y → y ∉ K → φ y = 1 := fun y hy y_hyp => by
    have hnc : ¬ S.not_locally_trivial y := fun hc => y_hyp ((intermediate_field_ratio y).2 ⟨hy.1, hc⟩)
    have h1 : S.Loc 1 y 1 := by simpa [not_locally_trivial] using hnc
    exact huniq 1 y _ _ hy.1 (hφ y hy.1).2.2 h1
  have hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod S.push y = 0 → (φ y : ℝ) ≤ w y := by
    intro y hy y_hyp hm
    have hwy : w y = B := by simp [w, y_hyp, hm]
    rw [hwy]
    exact_mod_cast h_bound_on_o y hy
  have hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod S.push y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod S.push y), φ (S.push^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod S.push y := by
    intro y hy y_hyp hπ
    set π := Function.minimalPeriod S.push y
    have hfix : S.push^[π] y = y := (Function.isPeriodicPt_minimalPeriod S.push y).eq
    have hl := H_product_rule π y hy.1
    obtain ⟨hle, hiff⟩ := S.loc_degree_bound_and_uniqueness hS hy.1 hfix hl
    have kernel_nonzero : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) ≠ S.d ^ π := by
      intro h
      apply hy.2
      refine (S.push_periodicity_characterization hy.1).2 ⟨π, hπ, fun D' hD' => ⟨hiff.1 h D' hD', fun h' => h' ▸ hfix⟩⟩
    have hlt : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) + 1 ≤ S.d ^ π := by
      have := lt_of_le_of_ne hle kernel_nonzero; omega
    have hlt' : ((∏ t ∈ Finset.range π, φ (S.push^[t] y) : ℕ) : ℝ) + 1 ≤ (S.d : ℝ) ^ π := by
      exact_mod_cast hlt
    have := h_pow_bound_11 π (hQ y y_hyp)
    linarith
  have log_bound :=
    product_bound_periodic_weight S.push K φ w B Q lam hB sigmoid_lt_one_x O hO hw h_bound_on_o h_phi_le_s hφw hQ hper i D ⟨hD, hE⟩
  have h_prod_bound_3 : (∏ t ∈ Finset.range i, w (S.push^[t] D)) ≤ (B : ℝ) ^ K.card := by
    have hsplit : (∏ t ∈ Finset.range i, w (S.push^[t] D)) = (B : ℝ) ^ ((Finset.range i).filter
        (fun t => S.push^[t] D ∈ K ∧ Function.minimalPeriod S.push (S.push^[t] D) = 0)).card := by
      simp only [w]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hsplit]
    refine pow_le_pow_right₀ (by exact_mod_cast hB) ?_
    refine Finset.card_le_card_of_injOn (fun t => S.push^[t] D) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
      exact ht.2.1
    · intro t ht t' ht' h_norm_sq_nonneg
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
      simp only at h_norm_sq_nonneg
      by_contra kernel_nonzero
      rcases lt_or_gt_of_ne kernel_nonzero with hlt | hlt
      · have hp : Function.IsPeriodicPt S.push (t' - t) (S.push^[t] D) := by
          show S.push^[t' - t] (S.push^[t] D) = S.push^[t] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, h_norm_sq_nonneg]
        exact absurd ht.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
      · have hp : Function.IsPeriodicPt S.push (t - t') (S.push^[t'] D) := by
          show S.push^[t - t'] (S.push^[t'] D) = S.push^[t'] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, h_norm_sq_nonneg]
        exact absurd ht'.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
  rw [heq]
  refine log_bound.trans ?_
  have h0 : (0 : ℝ) ≤ (B : ℝ) ^ Q * lam ^ i := by positivity
  calc (∏ t ∈ Finset.range i, w (S.push^[t] D)) * (B : ℝ) ^ Q * lam ^ i
      = (∏ t ∈ Finset.range i, w (S.push^[t] D)) * ((B : ℝ) ^ Q * lam ^ i) := by ring
    _ ≤ (B : ℝ) ^ K.card * ((B : ℝ) ^ Q * lam ^ i) := mul_le_mul_of_nonneg_right h_prod_bound_3 h0
    _ = (B : ℝ) ^ K.card * (B : ℝ) ^ Q * lam ^ i := by ring
theorem fiber_count_bound_ideal_transform {D} (h : S.is_good_prime D) : ∃ c : ℕ, ∀ (l e : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (y : S.ι → Ω) (O : ValuationSubring Ω), S.field_data y → S.Loc l D e →
      {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ valuation_ideal_condition O y' D}.ncard * S.d ^ l ≤ c * e * S.d ^ (l * S.n) := by
  classical
  obtain ⟨h_prime_2, hID, pred_trace⟩ := h
  obtain ⟨m, hm, hmn⟩ : ∃ m : ℕ, Algebra.trdeg k (S.R ⧸ D) = m ∧ m + 1 = S.n := by
    have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 := by
      by_contra hc'
      have hc := not_lt.1 hc'
      rw [Cardinal.add_one_of_aleph0_le hc] at pred_trace
      exact absurd (pred_trace ▸ hc) (not_le.2 (Cardinal.natCast_lt_aleph0 (n := S.n)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    refine ⟨m, hm, ?_⟩
    rw [hm] at pred_trace
    exact_mod_cast pred_trace
  obtain ⟨C, hC⟩ := S.fiber_cardinality_bound_ideal_transform_2 h_prime_2 hID hm
  refine ⟨C, fun l e Ω _ _ _ y O hy hl => ?_⟩
  have house_pow_le_pow_house : S.d ^ (l * S.n) = S.d ^ (l * m) * S.d ^ l := by
    rw [← hmn, mul_add, mul_one, pow_add]
  rw [house_pow_le_pow_house]
  set T := {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ valuation_ideal_condition O y' D} with hT
  rcases T.eq_empty_or_nonempty with valuation_subring_integral | ⟨residual_vector, hy0⟩
  · rw [valuation_subring_integral]; simp
  have hO : Over k O := hy0.2.2.1
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let res : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  let _ : Algebra k (IsLocalRing.ResidueField O) := (res.comp φ).toAlgebra
  let eval_map_4 : (S.ι → O) → (S.ι → O) := fun w i => eval₂ φ w (S.F i)
  have hsub : ∀ (w : S.ι → O) (P : S.R),
      ((eval₂ φ w P : O) : Ω) = aeval (fun i => (w i : Ω)) P := by
    intro w P
    have := MvPolynomial.eval₂_comp_left O.subtype φ w P
    rw [ValuationSubring.subtype_apply] at this
    rw [this, aeval_def]
    rfl
  have hres : ∀ (w : S.ι → O) (P : S.R),
      res (eval₂ φ w P) = aeval (fun i => res (w i)) P := by
    intro w P
    rw [MvPolynomial.eval₂_comp_left, aeval_def]
    rfl
  have h_forall_j_4 : ∀ (j : ℕ) (w : S.ι → O),
      S.primrec_fst_of_tuple^[j] (fun i => (w i : Ω)) = fun i => ((eval_map_4^[j] w i : O) : Ω) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.primrec_fst_of_tuple (fun i => (w i : Ω)) = fun i => ((eval_map_4 w i : O) : Ω) :=
        funext fun i => (hsub w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  have forall_j_w : ∀ (j : ℕ) (w : S.ι → O),
      S.primrec_fst_of_tuple^[j] (fun i => res (w i)) = fun i => res (eval_map_4^[j] w i) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.primrec_fst_of_tuple (fun i => res (w i)) = fun i => res (eval_map_4 w i) :=
        funext fun i => (hres w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  let lift : (S.ι → Ω) → (S.ι → O) := fun x i =>
    if hx : x i ∈ O then ⟨x i, hx⟩ else 0
  have hlift : ∀ x : S.ι → Ω, (∀ i, x i ∈ O) → (fun i => (lift x i : Ω)) = x := by
    intro x hx
    funext i
    simp [lift, hx i]
  have h_key_input : ∀ y' ∈ T, ∀ i, y i ∈ O ∧ eval_map_4^[l] (lift y') i = lift y i := by
    intro y' hy' i
    have h1 := h_forall_j_4 l (lift y')
    rw [hlift y' hy'.2.2.2.1, hy'.2.1] at h1
    have h2 : y i = ((eval_map_4^[l] (lift y') i : O) : Ω) := congrFun h1 i
    have hyi : y i ∈ O := h2 ▸ (eval_map_4^[l] (lift y') i).2
    refine ⟨hyi, Subtype.ext ?_⟩
    rw [← h2]
    simp [lift, hyi]
  let red : (S.ι → Ω) → (S.ι → IsLocalRing.ResidueField O) := fun x i => res (lift x i)
  let z := red y
  let W := {w : S.ι → IsLocalRing.ResidueField O | D ≤ witt_ideal k w ∧ S.primrec_fst_of_tuple^[l] w = z}
  have hW : ∀ y' ∈ T, red y' ∈ W := by
    intro y' hy'
    refine ⟨fun P hP => ?_, ?_⟩
    · show P ∈ RingHom.ker _
      rw [RingHom.mem_ker]
      have ratio_le_sum_cross := (hy'.2.2.2.2 P).1 hP
      have e1 := hsub (lift y') P
      rw [hlift y' hy'.2.2.2.1] at e1
      rw [← e1] at ratio_le_sum_cross
      have hm' := (ValuationSubring.valuation_lt_one_iff O _).2 ratio_le_sum_cross
      show aeval (fun i => res (lift y' i)) P = 0
      rw [← hres]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 hm'
    · show S.primrec_fst_of_tuple^[l] (fun i => res (lift y' i)) = fun i => res (lift y i)
      rw [forall_j_w]
      funext i
      rw [(h_key_input y' hy' i).2]
  have hTfin : T.Finite := (S.fiber_of_relation_finite l y).subset fun y' hy' => ⟨hy'.1, hy'.2.1⟩
  have h_finite_subset : W.Finite := (S.fiber_of_relation_finite l z).subset fun w hw => ⟨le_trans hID hw.1, hw.2⟩
  have hgen : ∀ (j : ℕ) (x : S.ι → Ω), S.is_pull_family x → S.field_data (S.primrec_fst_of_tuple^[j] x) → S.field_data x := by
    intro j
    induction j with
    | zero => intro x _ hx; exact hx
    | succ j ih =>
      intro x hx hg
      rw [Function.iterate_succ_apply] at hg
      exact (S.algebraic_independence_iff_after hx).1 (ih _ hx.primrec_fst_of_tuple hg)
  have last_component_3 : ∀ y' ∈ hTfin.toFinset,
      (hTfin.toFinset.filter fun a => red a = red y').card ≤ e := by
    intro y' hy'
    rw [Set.Finite.mem_toFinset] at hy'
    have box_extension_bound : (S.of_target O l y').ncard = e :=
      hl Ω y' O (hgen l y' hy'.1 (by rw [hy'.2.1]; exact hy)) hy'.2.2
    have h_finite_target : (S.of_target O l y').Finite :=
      (S.fiber_of_relation_finite l (S.primrec_fst_of_tuple^[l] y')).subset fun x hx => ⟨hx.1, hx.2.1⟩
    rw [← box_extension_bound, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) h_finite_target
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at ha
    obtain ⟨ha, hra⟩ := ha
    refine ⟨ha.1, by rw [ha.2.1, hy'.2.1], fun i => ?_⟩
    have hri : res (lift a i) = res (lift y' i) := congrFun hra i
    have h_deriv_on_ratfunc := Ideal.Quotient.eq.1 hri
    have := (ValuationSubring.valuation_lt_one_iff O _).1 h_deriv_on_ratfunc
    have a_prime_decomposition : ((lift a i : O) : Ω) = a i := congrFun (hlift a ha.2.2.2.1) i
    have eval_mv_poly_map : ((lift y' i : O) : Ω) = y' i := congrFun (hlift y' hy'.2.2.2.1) i
    simpa [a_prime_decomposition, eval_mv_poly_map] using this
  have h_zero_locus_prop : ((hTfin.toFinset.image red : Finset _) : Set _) ⊆ W := by
    intro w hw
    rw [Finset.coe_image, Set.Finite.coe_toFinset] at hw
    obtain ⟨y', hy', rfl⟩ := hw
    exact hW y' hy'
  have hcard : T.ncard ≤ e * (C * S.d ^ (l * m)) := by
    rw [Set.ncard_eq_toFinset_card T hTfin]
    refine (Finset.card_le_mul_card_image (f := red) _ e fun b hb => ?_).trans
      (Nat.mul_le_mul_left e ?_)
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hb
      exact last_component_3 y' hy'
    · calc (hTfin.toFinset.image red).card
          = (↑(hTfin.toFinset.image red) : Set (S.ι → IsLocalRing.ResidueField O)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ W.ncard := Set.ncard_le_ncard h_zero_locus_prop h_finite_subset
        _ ≤ C * S.d ^ (l * m) := hC _ l z
  calc T.ncard * S.d ^ l ≤ e * (C * S.d ^ (l * m)) * S.d ^ l := Nat.mul_le_mul_right _ hcard
    _ = C * e * (S.d ^ (l * m) * S.d ^ l) := by ring
omit hS in
theorem aeval_mem_valuation_subring_ideal_transform_2 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O) (P : S.R) :
    aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit hS in
theorem bounded_by_push_forward {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D) :
    valuation_ideal_condition O (S.primrec_fst_of_tuple y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.aeval_mem_valuation_subring_ideal_transform_2 hO hy _, fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

omit hS in
theorem bounded_by_iterated_push {O : ValuationSubring Ω} (l : ℕ) : ∀ {y : S.ι → Ω} {D : Ideal S.R}, valuation_ideal_condition O y D →
    valuation_ideal_condition O (S.primrec_fst_of_tuple^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => intro y D h; simpa using h
  | succ l ih =>
    intro y D h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (S.bounded_by_push_forward h)

omit hS in
theorem bounded_ideal_unique {O : ValuationSubring Ω} {y : S.ι → Ω} {D D' : Ideal S.R} (h : valuation_ideal_condition O y D)
    (h' : valuation_ideal_condition O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit hS in
theorem bounded_ideal_is_prime {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (hon : S.is_pull_family y)
    (h : valuation_ideal_condition O y D) : D.IsPrime ∧ S.I ≤ D := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P : S.R, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (S.aeval_mem_valuation_subring_ideal_transform_2 hO hy P)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, hD]
    simp
  · intro a b hab
    rw [hD, map_mul, Valuation.map_mul] at hab
    rw [hD, hD]
    by_contra hc
    push_neg at hc
    have ha : O.valuation (aeval y a) = 1 := le_antisymm (hle a) hc.1
    have hb : O.valuation (aeval y b) = 1 := le_antisymm (hle b) hc.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro P hP
    have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hon hP)
    rw [hD, h0]
    simp

omit hS in
theorem push_preserves_prime_and_contains_I {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    (S.push D).IsPrime ∧ S.I ≤ S.push D :=
  ⟨Ideal.IsPrime.comap _, fun P hP => h' (S.maps P hP)⟩

omit hS in
theorem invariant_under_push_iterate_ideal_transform_2 (l : ℕ) : ∀ {D : Ideal S.R}, D.IsPrime → S.I ≤ D →
    (S.is_good_prime (S.push^[l] D) ↔ S.is_good_prime D) := by
  induction l with
  | zero => intro D _ _; rfl
  | succ l ih =>
    intro D h h'
    obtain ⟨h1, h2⟩ := S.push_preserves_prime_and_contains_I h h'
    rw [Function.iterate_succ_apply, ih h1 h2, S.push_preserves_for_prime_containing_I h h']

theorem invariant_under_push_iterate_ideal_transform_3 (l : ℕ) : ∀ {D : Ideal S.R}, S.is_good_prime D → (S.finite_preimage_x (S.push^[l] D) ↔ S.finite_preimage_x D) := by
  induction l with
  | zero => intro D _; rfl
  | succ l ih =>
    intro D h
    have hp : S.is_good_prime (S.push D) := (S.push_preserves_for_prime_containing_I h.1 h.2.1).2 h
    rw [Function.iterate_succ_apply, ih hp, S.nondegenerate_preserved_by_push hS h]

omit hS in
theorem push_orbit_finite (c D : Ideal S.R) :
    {D' | ∃ j, S.push^[j] c = D' ∧ ∃ m, S.push^[m] D' = D}.Finite := by
  classical
  by_cases hT : ∃ t, S.push^[t] c = D
  swap
  · convert Set.finite_empty
    ext D'
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, rfl, m, hm⟩
    exact hT ⟨m + j, by rw [Function.iterate_add_apply]; exact hm⟩
  have height_of_finite_family_nonneg : S.push^[Nat.find hT] c = D := Nat.find_spec hT
  by_cases hP : ∃ π, 0 < π ∧ S.push^[π] D = D
  · obtain ⟨π, hπ, h_pi_3⟩ := hP
    have hper : Function.IsPeriodicPt S.push π D := h_pi_3
    refine (((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).union
      ((Set.finite_Iio π).image fun i => S.push^[i] D)).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    by_cases hj : j ≤ Nat.find hT
    · exact Or.inl ⟨j, hj, rfl⟩
    · right
      refine ⟨(j - Nat.find hT) % π, Nat.mod_lt _ hπ, ?_⟩
      calc S.push^[(j - Nat.find hT) % π] D = S.push^[j - Nat.find hT] D := hper.iterate_mod_apply _
        _ = S.push^[j - Nat.find hT] (S.push^[Nat.find hT] c) := by rw [height_of_finite_family_nonneg]
        _ = S.push^[j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · push_neg at hP
    refine ((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    refine ⟨j, ?_, rfl⟩
    rw [← Function.iterate_add_apply] at hm
    have hle : Nat.find hT ≤ m + j := Nat.find_min' hT hm
    by_contra hj
    simp only [Set.mem_Iic, not_le] at hj
    apply hP (m + j - Nat.find hT) (by omega)
    calc S.push^[m + j - Nat.find hT] D = S.push^[m + j - Nat.find hT] (S.push^[Nat.find hT] c) := by
          rw [height_of_finite_family_nonneg]
      _ = S.push^[m + j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      _ = D := hm

omit hS in
theorem ncard_union_le_sum_ncard {α β : Type} (s : Finset β) (T : β → Set α) :
    (⋃ b ∈ s, T b).ncard ≤ ∑ b ∈ s, (T b).ncard := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem counting_generic_shifted_points_bound [IsAlgClosed Ω] {y : S.ι → Ω} (hy : S.field_data y) (O : ValuationSubring Ω) {D} (hD : S.is_good_prime D) (hc : valuation_ideal_condition O y D)
    (he : ¬ S.finite_preimage_x D) (C : Set (Ideal S.R)) (hC : C.Finite) (N : ℕ) : ∃ l₀, ∀ l ≥ l₀,
    N * {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ ∃ D', valuation_ideal_condition O y' D' ∧ ¬ S.independent_pair_structure C D'}.ncard < S.d ^ (l * S.n) := by
  classical
  obtain ⟨Cb, lam, h_lam_nonneg, h_lam_lt_dim, hb⟩ := S.exponential_decay_local_degree hS
  set Φ : Set (Ideal S.R) := {D' | D'.IsPrime ∧ S.I ≤ D' ∧ (∃ c ∈ C, ∃ j, S.push^[j] c = D') ∧
    ∃ m, S.push^[m] D' = D} with mobius_periodicity_diff
  have hΦ : Φ.Finite := by
    refine (hC.biUnion fun c _ => S.push_orbit_finite c D).subset ?_
    rintro D' ⟨-, -, ⟨c, hc, j, hj⟩, m, hm⟩
    exact Set.mem_biUnion hc ⟨j, hj, m, hm⟩
  have log_height_division_bound : ∀ D' ∈ Φ, S.is_good_prime D' ∧ ¬ S.finite_preimage_x D' := by
    rintro D' ⟨hp, hI, -, m, hm⟩
    have h1 : S.is_good_prime D' := (S.invariant_under_push_iterate_ideal_transform_2 m hp hI).1 (by rw [hm]; exact hD)
    refine ⟨h1, fun h2 => he ?_⟩
    have h3 := (S.invariant_under_push_iterate_ideal_transform_3 hS m h1).2 h2
    rwa [hm] at h3
  let cf : Ideal S.R → ℕ := fun D' => if h : S.is_good_prime D' then Classical.choose (S.fiber_count_bound_ideal_transform hS h) else 0
  have moller_character_formula : (0 : ℝ) < S.d := by
    have := S.two_le
    exact_mod_cast (show 0 < S.d by omega)
  set M0 : ℝ := max Cb 0 with omega1_relation
  set r : ℝ := lam / S.d with hr
  have hr0 : 0 ≤ r := div_nonneg h_lam_nonneg.le moller_character_formula.le
  have hr1 : r < 1 := (div_lt_one moller_character_formula).2 h_lam_lt_dim
  set K : ℝ := N * ((∑ D' ∈ hΦ.toFinset, cf D' : ℕ) : ℝ) * M0 with hK
  have hlim : Tendsto (fun l : ℕ => K * r ^ l) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds one_pos))
  refine ⟨l₀, fun l hl => ?_⟩
  let T : Ideal S.R → Set (S.ι → Ω) := fun D' => {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ valuation_ideal_condition O y' D'}
  have hsub : {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ ∃ D', valuation_ideal_condition O y' D' ∧ ¬ S.independent_pair_structure C D'} ⊆
      ⋃ D' ∈ hΦ.toFinset, T D' := by
    rintro y' ⟨hon, happ, D', hc', hf⟩
    have hpr := S.bounded_ideal_is_prime hon hc'
    have h_push_eq_2 : S.push^[l] D' = D := by
      have h4 := S.bounded_by_iterated_push l hc'
      rw [happ] at h4
      exact S.bounded_ideal_unique h4 hc
    simp only [independent_pair_structure] at hf
    push_neg at hf
    obtain ⟨j, c, h_witness_99, hj⟩ := hf
    exact Set.mem_iUnion₂.2 ⟨D', hΦ.mem_toFinset.2 ⟨hpr.1, hpr.2, ⟨c, h_witness_99, j, hj⟩, l, h_push_eq_2⟩,
      ⟨hon, happ, hc'⟩⟩
  have hfin : (⋃ D' ∈ hΦ.toFinset, T D').Finite :=
    (S.fiber_of_relation_finite l y).subset (Set.iUnion₂_subset fun D' _ y' hy' => ⟨hy'.1, hy'.2.1⟩)
  have h_factorization_13 : {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ ∃ D', valuation_ideal_condition O y' D' ∧ ¬ S.independent_pair_structure C D'}.ncard ≤
      ∑ D' ∈ hΦ.toFinset, (T D').ncard :=
    (Set.ncard_le_ncard hsub hfin).trans (ncard_union_le_sum_ncard _ _)
  have hper : ∀ D' ∈ hΦ.toFinset,
      ((T D').ncard : ℝ) ≤ cf D' * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    intro D' hD'
    obtain ⟨h_forall_k_j, kernel_nonzero⟩ := log_height_division_bound D' (hΦ.mem_toFinset.1 hD')
    obtain ⟨e, -, -, hloc, -⟩ := S.exists_loc_at_point hS l h_forall_k_j.1 h_forall_k_j.2.1
    have h_cf_def_2 : cf D' = Classical.choose (S.fiber_count_bound_ideal_transform hS h_forall_k_j) := dif_pos h_forall_k_j
    have h1 := Classical.choose_spec (S.fiber_count_bound_ideal_transform hS h_forall_k_j) l e Ω y O hy hloc
    rw [← h_cf_def_2] at h1
    have h_coeff_eq_13 : ((T D').ncard : ℝ) * (S.d : ℝ) ^ l ≤ cf D' * e * (S.d : ℝ) ^ (l * S.n) := by
      exact_mod_cast h1
    have h2 : (e : ℝ) ≤ M0 * lam ^ l :=
      (hb l e D' h_forall_k_j kernel_nonzero hloc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h_lam_nonneg.le _))
    have hdl : (0 : ℝ) < (S.d : ℝ) ^ l := pow_pos moller_character_formula _
    have lead_neq_r : r ^ l * (S.d : ℝ) ^ l = lam ^ l := by
      rw [← mul_pow, hr, div_mul_cancel₀ _ moller_character_formula.ne']
    have key : (cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) * (S.d : ℝ) ^ l =
        cf D' * (M0 * lam ^ l) * (S.d : ℝ) ^ (l * S.n) := by
      linear_combination ((cf D' : ℝ) * M0 * (S.d : ℝ) ^ (l * S.n)) * lead_neq_r
    refine le_of_mul_le_mul_right ?_ hdl
    rw [key]
    refine h_coeff_eq_13.trans ?_
    have hM : (0 : ℝ) ≤ M0 := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      (pow_nonneg moller_character_formula.le _)
  have hsum : (N : ℝ) * ({y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ ∃ D', valuation_ideal_condition O y' D' ∧ ¬ S.independent_pair_structure C D'}.ncard : ℝ) ≤
      K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    have hs : ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) =
        (∑ D' ∈ hΦ.toFinset, (cf D' : ℝ)) * (M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    calc (N : ℝ) * ({y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y ∧ ∃ D', valuation_ideal_condition O y' D' ∧ ¬ S.independent_pair_structure C D'}.ncard : ℝ)
        ≤ N * ∑ D' ∈ hΦ.toFinset, ((T D').ncard : ℝ) := by
          gcongr
          exact_mod_cast h_factorization_13
      _ ≤ N * ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
          gcongr with D' hD'
          exact hper D' hD'
      _ = K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
          rw [hs, hK]
          push_cast
          ring
  have hX : (0 : ℝ) < (S.d : ℝ) ^ (l * S.n) := pow_pos moller_character_formula _
  have hlt : K * r ^ l < 1 := hl₀ l hl
  have h_aux_9 := hsum.trans_lt (mul_lt_of_lt_one_left hX hlt)
  exact_mod_cast h_aux_9
omit hS [IsAlgClosed k] in
theorem mvPolynomial_aeval_mem_valuation_subring {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa [map_add] using add_mem hp hq
  | mul_X p i hp => simpa [map_mul] using mul_mem hp (h i)

omit hS [IsAlgClosed k] in
theorem exists_bounding_ideal_mvPolynomial {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) : ∃ P : Ideal (MvPolynomial ι k), valuation_ideal_condition O y P := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb => ?_
            smul_mem' := fun c a ha => ?_ }, hO, h, fun P => Iff.rfl⟩
  · show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · show O.valuation (aeval y (c * a)) < 1
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mvPolynomial_aeval_mem_valuation_subring hO h c))) ha

omit hS [IsAlgClosed k] in
theorem bounding_ideal_mvPolynomial_is_prime {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P : Ideal (MvPolynomial ι k)} (hc : valuation_ideal_condition O y P) : P.IsPrime := by
  refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
  · have := (hc.2.2 1).1 (by rw [h1]; exact Submodule.mem_top)
    simp at this
  · rw [hc.2.2, map_mul, Valuation.map_mul] at hab
    rw [hc.2.2, hc.2.2]
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have ha := le_antisymm ((O.valuation_le_one_iff _).2 (mvPolynomial_aeval_mem_valuation_subring hc.1 hc.2.1 a)) hn.1
    have hb := le_antisymm ((O.valuation_le_one_iff _).2 (mvPolynomial_aeval_mem_valuation_subring hc.1 hc.2.1 b)) hn.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

omit hS [IsAlgClosed k] in
theorem bounding_ideal_mvPolynomial_unique {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P P' : Ideal (MvPolynomial ι k)} (hc : valuation_ideal_condition O y P) (hc' : valuation_ideal_condition O y P') : P = P' :=
  Ideal.ext fun Q => (hc.2.2 Q).trans (hc'.2.2 Q).symm

omit hS [IsAlgClosed k] in
theorem bounded_by_push_forward_S {O : ValuationSubring Ω} {y : S.ι → Ω} {P : Ideal S.R}
    (hc : valuation_ideal_condition O y P) : valuation_ideal_condition O (S.primrec_fst_of_tuple y) (S.push P) := by
  refine ⟨hc.1, fun i => mvPolynomial_aeval_mem_valuation_subring hc.1 hc.2.1 (S.F i), fun Q => ?_⟩
  show Q ∈ P.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, hc.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem membership_from_shifted_sequence {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω}
    (hy : S.is_pull_family y) (h : ∀ i, S.primrec_fst_of_tuple y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (reduction_valuation_roth.D.integral_iff_valuation_subring _ _).1 (S.integral_element_under_transform hy i) O fun a ha => ?_
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
  exact mvPolynomial_aeval_mem_valuation_subring hO h P

omit hS in
theorem shift_preserves_property_ideal_transform_3 {y : S.ι → Ω} (hy : S.field_data y) (l : ℕ) : S.field_data (S.primrec_fst_of_tuple^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.algebraic_independence_iff_after (le_of_eq (Eq.symm ih))).2 ih

theorem valuation_bound_from_shifted_sequence {y : S.ι → Ω} (hy : S.field_data y) {O : ValuationSubring Ω} (l : ℕ) :
    ∀ {D}, S.is_good_prime D → valuation_ideal_condition O (S.primrec_fst_of_tuple^[l] y) D → S.independent_pair_structure (S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}) D →
      valuation_cover O (S.subfield_gen y) (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) := by
  induction l with
  | zero => intro D _ _ _ a ha; exact ⟨a, ha, rfl⟩
  | succ l ih =>
    intro D hD hc hf
    have hz : S.field_data (S.primrec_fst_of_tuple^[l] y) := S.shift_preserves_property_ideal_transform_3 hy l
    rw [Function.iterate_succ_apply'] at hc ⊢
    have hmem : ∀ i, S.primrec_fst_of_tuple^[l] y i ∈ O :=
      S.membership_from_shifted_sequence hc.1 (le_of_eq (Eq.symm hz)) hc.2.1
    obtain ⟨D', hc'⟩ := exists_bounding_ideal_mvPolynomial hc.1 hmem
    have h_push_eq_2 : S.push D' = D := bounding_ideal_mvPolynomial_unique (S.bounded_by_push_forward_S hc') hc
    have hprime : D'.IsPrime := bounding_ideal_mvPolynomial_is_prime hc'
    have hI : S.I ≤ D' := fun P hP => by
      have h0 : P ∈ witt_ideal k (S.primrec_fst_of_tuple^[l] y) := by
        rw [show witt_ideal k (S.primrec_fst_of_tuple^[l] y) = S.I from hz]; exact hP
      have k_nonneg_2 : aeval (S.primrec_fst_of_tuple^[l] y) P = 0 := RingHom.mem_ker.1 h0
      rw [hc'.2.2, k_nonneg_2, Valuation.map_zero]
      exact zero_lt_one
    have hD' : S.is_good_prime D' := (S.push_preserves_for_prime_containing_I hprime hI).1 (h_push_eq_2 ▸ hD)
    have hf' : S.independent_pair_structure (S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}) D' := fun j c h_witness_99 hj =>
      hf (j + 1) c h_witness_99 (by rw [Function.iterate_succ_apply', hj, h_push_eq_2])
    have hnc : S.Loc 1 D' 1 := by
      by_contra hn
      exact hf 0 (S.push D') ⟨D', ⟨hD', hn⟩, rfl⟩ h_push_eq_2
    obtain ⟨u, -, -, -, cubic_diophantine_bound_for_helper_fn, -, a, ha, hau⟩ := S.valuation_group_generated_by_uniformizer_with_ramification hS hz hD' hc' hnc
    intro x hx
    obtain ⟨b, hb, hxb⟩ := ih hD' hc' hf' x hx
    by_cases corollary_Q : b = 0
    · exact ⟨0, zero_mem _, by rw [hxb, corollary_Q]⟩
    obtain ⟨n, hn⟩ := cubic_diophantine_bound_for_helper_fn b hb corollary_Q
    refine ⟨a ^ n, zpow_mem ha n, ?_⟩
    rw [hxb, hn, map_zpow₀, hau, pow_one]

theorem valuation_bound_from_shifted_sequence_v2 {l : ℕ} {y : S.ι → Ω} (hy : S.field_data y) {O : ValuationSubring Ω} {D} (hD : S.is_good_prime D)
    (hc : valuation_ideal_condition O (S.primrec_fst_of_tuple^[l] y) D) (hf : S.independent_pair_structure (S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}) D) :
    valuation_cover O (S.subfield_gen y) (S.subfield_gen (S.primrec_fst_of_tuple^[l] y)) :=
  S.valuation_bound_from_shifted_sequence hS hy l hD hc hf
theorem iterated_push_preserves_prime_and_properties (j : ℕ) (D : Ideal S.R) (h : D.IsPrime) (hI : S.I ≤ D) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D ∧ (S.is_good_prime (S.push^[j] D) ↔ S.is_good_prime D) ∧
      (S.is_good_prime D → (S.finite_preimage_x (S.push^[j] D) ↔ S.finite_preimage_x D)) := by
  induction j with
  | zero => exact ⟨h, hI, Iff.rfl, fun _ => Iff.rfl⟩
  | succ j ih =>
    obtain ⟨hp, hI', hd, he⟩ := ih
    rw [Function.iterate_succ_apply']
    have hp2 : (S.push (S.push^[j] D)).IsPrime := by
      have := hp
      show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime
      exact Ideal.comap_isPrime _ _
    have hI2 : S.I ≤ S.push (S.push^[j] D) := fun P hP => Ideal.mem_comap.mpr (hI' (S.maps P hP))
    refine ⟨hp2, hI2, (S.push_preserves_for_prime_containing_I hp hI').trans hd, fun hD => ?_⟩
    exact (S.nondegenerate_preserved_by_push hS (hd.2 hD)).trans (he hD)

theorem exponential_cardinality_bound_ideal_transform : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i : ℕ) (D), S.is_good_prime D → ¬ S.finite_preimage_x D → ∃ ρ ∉ D,
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (P), S.is_pull_family y → valuation_ideal_condition O y P →
      ρ ∉ S.push^[i] P → ((S.of_target O i y).ncard : ℝ) ≤ C * lam ^ i := by
  obtain ⟨C, lam, h0, hd, hb⟩ := S.exponential_decay_local_degree hS
  refine ⟨max C 0, lam, h0, hd, fun i D hD hE => ?_⟩
  have hx : 0 ≤ max C 0 * lam ^ i := mul_nonneg (le_max_right _ _) (pow_nonneg h0.le _)
  obtain ⟨ρ, hρ, H⟩ := S.bounded_ncard_from_prime_ideal hS (l := i) (Λ := ⌊max C 0 * lam ^ i⌋₊) hD.1 hD.2.1 (by
    intro D' e hp hI h_push_eq_2 hloc
    obtain ⟨-, -, log_height_division_bound, h_extra_49⟩ := S.iterated_push_preserves_prime_and_properties hS i D' hp hI
    have hD' : S.is_good_prime D' := log_height_division_bound.1 (by rw [h_push_eq_2]; exact hD)
    have h_k_exists_2 : ¬ S.finite_preimage_x D' := fun h => by
      have h2 := (h_extra_49 hD').2 h
      rw [h_push_eq_2] at h2
      exact hE h2
    apply Nat.le_floor
    exact (hb i e D' hD' h_k_exists_2 hloc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h0.le _)))
  refine ⟨ρ, hρ, fun Ω _ _ y O P hy hc hP => ?_⟩
  have h1 := H Ω y O P hy hc hP
  calc ((S.of_target O i y).ncard : ℝ) ≤ (⌊max C 0 * lam ^ i⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ max C 0 * lam ^ i := Nat.floor_le hx
omit hS in
theorem periodic_sequence_shift_identity_ideal_transform_2 {y : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) (a : ℤ) (l : ℕ) :
    S.primrec_fst_of_tuple^[l] (y (a + l)) = y a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h : S.primrec_fst_of_tuple (y (a + ((l + 1 : ℕ) : ℤ))) = y (a + l) := by
      rw [show a + ((l + 1 : ℕ) : ℤ) = a + l + 1 by push_cast; ring]
      exact hy.2 (a + l)
    rw [h, ih]

omit hS in
theorem automorphism_commutes_with_shift (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) (l : ℕ) :
    τ ∘ S.primrec_fst_of_tuple^[l] Y = S.primrec_fst_of_tuple^[l] (τ ∘ Y) := by
  induction l generalizing Y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    funext i
    exact MvPolynomial.comp_aeval_apply Y τ.toAlgHom (S.F i)

omit hS in
theorem automorphism_preserves (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) : witt_ideal k (τ ∘ Y) = witt_ideal k Y := by
  ext P
  simp only [witt_ideal, RingHom.mem_ker]
  rw [show (aeval (τ ∘ Y) : S.R →ₐ[k] Ω) P = τ (aeval Y P) from
    (MvPolynomial.comp_aeval_apply Y τ.toAlgHom P).symm]
  exact map_eq_zero_iff τ τ.injective

omit hS in
theorem shift_property_backward (l : ℕ) {Y : S.ι → Ω} (h : S.is_pull_family Y) (hg : S.field_data (S.primrec_fst_of_tuple^[l] Y)) :
    S.field_data Y := by
  induction l generalizing Y with
  | zero => exact hg
  | succ l ih =>
    rw [Function.iterate_succ_apply] at hg
    exact (S.algebraic_independence_iff_after h).1 (ih h.primrec_fst_of_tuple hg)

omit hS in
theorem membership_from_shifted_sequence_v2 (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) {Y : S.ι → Ω}
    (h : S.is_pull_family Y) (hY : ∀ i, S.primrec_fst_of_tuple^[l] Y i ∈ O) : ∀ i, Y i ∈ O := by
  induction l generalizing Y with
  | zero => exact hY
  | succ l ih =>
    simp only [Function.iterate_succ_apply] at hY
    have h1 : ∀ j, S.primrec_fst_of_tuple Y j ∈ O := ih h.primrec_fst_of_tuple hY
    intro i
    let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
    have hA : Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple Y)) ≤ A :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact (reduction_valuation_roth.D.integral_iff_valuation_subring _ (Y i)).1 (S.integral_element_under_transform h i) O (fun x hx => hA hx)

omit hS in
theorem existence_of_associated_ideal (O : ValuationSubring Ω) (hO : Over k O) {Y : S.ι → Ω}
    (hY : ∀ i, Y i ∈ O) : ∃ D' : Ideal S.R, valuation_ideal_condition O Y D' := by
  let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
  have hA : Algebra.adjoin k (Set.range Y) ≤ A :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hY j)
  have hm : ∀ P : S.R, aeval Y P ∈ O := fun P =>
    hA (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine ⟨
    { carrier := {P | O.valuation (aeval Y P) < 1}
      add_mem' := ?_
      zero_mem' := ?_
      smul_mem' := ?_ }, hO, hY, fun P => Iff.rfl⟩
  · intro P Q hP hQ
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt hP hQ)
  · simp
  · intro c P hP
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    have h1 : O.valuation (aeval Y c) ≤ 1 := (O.valuation_le_one_iff _).2 (hm c)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hP

omit hS in
theorem extend_automorphism_over_subfield {K' : Type} [Field K'] [Algebra K' Ω] (σ : Ω ≃ₐ[K'] Ω)
    (h : ∀ c : k, ∃ c' : K', algebraMap K' Ω c' = algebraMap k Ω c) :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ x, τ x = σ x :=
  ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => by
      obtain ⟨c', hc'⟩ := h c
      rw [← hc']
      exact σ.commutes c'), fun _ => rfl⟩

omit hS in
theorem restrict_automorphism_over_intermediate_field (E : IntermediateField k Ω) (τ : Ω ≃ₐ[k] Ω) (h : ∀ x ∈ E, τ x = x) :
    ∃ σ : Ω ≃ₐ[E] Ω, ∀ x, σ x = τ x :=
  ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun c => h _ c.2), fun _ => rfl⟩

omit hS in
theorem automorphism_fixes_adjoin (τ : Ω ≃ₐ[k] Ω) (s : Set Ω) (h : ∀ x ∈ s, τ x = x) :
    ∀ x ∈ adjoin k s, τ x = x := by
  have hle : adjoin k s ≤ fixedField (Subgroup.zpowers τ) := by
    rw [adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, mem_fixedField_iff]
    intro f hf
    have hτ : τ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) x := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact h x hx
    have := MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hτ hf)
    rwa [AlgEquiv.smul_def] at this
  intro x hx
  exact (mem_fixedField_iff _ x).1 (hle hx) τ (Subgroup.mem_zpowers τ)

theorem free_extension_exists [IsAlgClosed Ω] {y : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) (a : ℤ) (O : ValuationSubring Ω) {D} (hD : S.is_good_prime D)
    (hc : valuation_ideal_condition O (y a) D) (he : ¬ S.finite_preimage_x D) (L : Finset Ω) (C : Set (Ideal S.R)) (hC : C.Finite) : ∃ b₀, ∀ b ≥ b₀,
    ∃ (τ : Ω ≃ₐ[k] Ω) (D' : Ideal S.R), (∀ x ∈ L, τ x = x) ∧ (∀ i, τ (y a i) = y a i) ∧ valuation_ideal_condition O (τ ∘ y b) D' ∧
      S.independent_pair_structure C D' := by
  classical
  obtain ⟨N, -, hN⟩ := reduction_valuation_roth.D.uniform_bound_on_finrank (k := S.subfield_gen (y a)) L
  obtain ⟨l₀, hl₀⟩ := S.counting_generic_shifted_points_bound hS (hy.1 a) O hD hc he C hC N
  refine ⟨a + l₀, fun b hb => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = a + l := ⟨(b - a).toNat, by omega⟩
  have hll : l₀ ≤ l := by omega
  have h_decomp_14 : S.primrec_fst_of_tuple^[l] (y (a + l)) = y a := S.periodic_sequence_shift_identity_ideal_transform_2 hy a l
  have is_pull_family_2 : S.is_pull_family (y (a + l)) := (hy.1 (a + l)).ge
  have hsep : ∀ i, IsSeparable (S.subfield_gen (y a)) (y (a + l) i) := fun i => by
    have := (S.separable_and_degree_iterate hS is_pull_family_2 l i).1
    rwa [h_decomp_14] at this
  have hint : ∀ x ∈ Set.range (y (a + l)), IsIntegral (S.subfield_gen (y a)) x := by
    rintro _ ⟨i, rfl⟩
    exact (hsep i).isIntegral
  have : FiniteDimensional (S.subfield_gen (y a)) (adjoin (S.subfield_gen (y a)) (Set.range (y (a + l)))) :=
    IntermediateField.finiteDimensional_adjoin hint
  have : Algebra.IsSeparable (S.subfield_gen (y a)) (adjoin (S.subfield_gen (y a)) (Set.range (y (a + l)))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2
      (by rintro _ ⟨i, rfl⟩; exact hsep i)
  have cone_hypothesis := hN (adjoin (S.subfield_gen (y a)) (Set.range (y (a + l)))) inferInstance inferInstance
  have card_frame_bound := reduction_valuation_roth.D.orbit_cardinality_eq_finrank (k := S.subfield_gen (y a)) (y (a + l)) hsep
  have h_separable_adjoin : ∀ i, IsSeparable (adjoin (S.subfield_gen (y a)) (L : Set Ω)) (y (a + l) i) :=
    fun i => (hsep i).tower_top _
  have h_orbit_card_eq := reduction_valuation_roth.D.orbit_cardinality_eq_finrank (k := adjoin (S.subfield_gen (y a)) (L : Set Ω)) (y (a + l)) h_separable_adjoin
  have hrel : (adjoin (S.subfield_gen (y a)) (L : Set Ω)).relfinrank (adjoin (S.subfield_gen (y a)) (L : Set Ω) ⊔
      adjoin (S.subfield_gen (y a)) (Set.range (y (a + l)))) = Module.finrank
      (adjoin (S.subfield_gen (y a)) (L : Set Ω)) (adjoin (adjoin (S.subfield_gen (y a)) (L : Set Ω))
        (Set.range (y (a + l)))) := by
    rw [relfinrank_eq_finrank_of_le le_sup_left]
    have heq : extendScalars (le_sup_left : adjoin (S.subfield_gen (y a)) (L : Set Ω) ≤
        adjoin (S.subfield_gen (y a)) (L : Set Ω) ⊔ adjoin (S.subfield_gen (y a)) (Set.range (y (a + l)))) =
        adjoin (adjoin (S.subfield_gen (y a)) (L : Set Ω)) (Set.range (y (a + l))) :=
      restrictScalars_injective (S.subfield_gen (y a)) (by
        rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup])
    rw [heq]
  have last_component_3 : {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y a} ⊆
      {y' | ∃ τ : Ω ≃ₐ[S.subfield_gen (y a)] Ω, y' = τ ∘ y (a + l)} := by
    rintro y' ⟨hon, hap⟩
    have hg : S.field_data y' := S.shift_property_backward l hon (by rw [hap]; exact hy.1 a)
    obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (k := k) (show witt_ideal k (y (a + l)) = witt_ideal k y' by
      rw [hy.1 (a + l), hg])
    have h_tau_fixes : ∀ x ∈ Set.range (y a), τ x = x := by
      rintro _ ⟨i, rfl⟩
      have h1 := S.automorphism_commutes_with_shift τ (y (a + l)) l
      rw [h_decomp_14, hτ, hap] at h1
      exact congrFun h1 i
    obtain ⟨σ, hσ⟩ := restrict_automorphism_over_intermediate_field (S.subfield_gen (y a)) τ (automorphism_fixes_adjoin τ _ h_tau_fixes)
    exact ⟨σ, by rw [← hτ]; funext i; exact (hσ _).symm⟩
  have conjugate_orbit_finite : {y' | ∃ τ : Ω ≃ₐ[S.subfield_gen (y a)] Ω, y' = τ ∘ y (a + l)}.Finite := by
    apply Set.finite_of_ncard_pos
    rw [card_frame_bound]
    exact Module.finrank_pos
  have bad_set_finite : {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y a ∧ ∃ D', valuation_ideal_condition O y' D' ∧ ¬ S.independent_pair_structure C D'}.Finite :=
    (S.fiber_of_relation_finite l (y a)).subset (fun y' h => ⟨h.1, h.2.1⟩)
  by_contra hno
  push Not at hno
  have hsub : {y' | ∃ σ : Ω ≃ₐ[adjoin (S.subfield_gen (y a)) (L : Set Ω)] Ω, y' = σ ∘ y (a + l)} ⊆
      {y' | S.is_pull_family y' ∧ S.primrec_fst_of_tuple^[l] y' = y a ∧ ∃ D', valuation_ideal_condition O y' D' ∧ ¬ S.independent_pair_structure C D'} := by
    rintro y' ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := extend_automorphism_over_subfield σ
      (fun c => ⟨algebraMap (S.subfield_gen (y a)) (adjoin (S.subfield_gen (y a)) (L : Set Ω))
        (algebraMap k (S.subfield_gen (y a)) c), rfl⟩)
    have h_sum_elim_eq : ⇑τ ∘ y (a + l) = ⇑σ ∘ y (a + l) := funext fun i => hτ _
    have h_sigma_fix : ∀ x ∈ adjoin (S.subfield_gen (y a)) (L : Set Ω), σ x = x :=
      fun x hx => σ.commutes ⟨x, hx⟩
    have hL : ∀ x ∈ L, τ x = x := fun x hx => by
      rw [hτ]; exact h_sigma_fix x (subset_adjoin _ _ (Finset.mem_coe.2 hx))
    have ha : ∀ i, τ (y a i) = y a i := fun i => by
      rw [hτ]
      exact h_sigma_fix _ ((adjoin (S.subfield_gen (y a)) (L : Set Ω)).algebraMap_mem
        ⟨y a i, subset_adjoin k _ ⟨i, rfl⟩⟩)
    have hon : S.is_pull_family (⇑τ ∘ y (a + l)) := by
      unfold is_pull_family
      rw [S.automorphism_preserves τ]
      exact (hy.1 _).ge
    have hap : S.primrec_fst_of_tuple^[l] (⇑τ ∘ y (a + l)) = y a := by
      rw [← S.automorphism_commutes_with_shift τ, h_decomp_14]
      exact funext ha
    have hmem : ∀ i, (⇑τ ∘ y (a + l)) i ∈ O :=
      S.membership_from_shifted_sequence_v2 O hc.1 l hon (by rw [hap]; exact hc.2.1)
    obtain ⟨D', hD'⟩ := S.existence_of_associated_ideal O hc.1 hmem
    rw [Set.mem_ofPred_eq, ← h_sum_elim_eq]
    exact ⟨hon, hap, D', hD', hno τ D' hL ha hD'⟩
  have h1 := hl₀ l hll
  have h2 := Set.ncard_le_ncard hsub bad_set_finite
  have h3 : S.d ^ (l * S.n) ≤ {y' | ∃ τ : Ω ≃ₐ[S.subfield_gen (y a)] Ω, y' = τ ∘ y (a + l)}.ncard := by
    rw [← S.ncard_shift_preimage_set hS l (hy.1 a)]
    exact Set.ncard_le_ncard last_component_3 conjugate_orbit_finite
  rw [card_frame_bound] at h3
  rw [hrel, ← h_orbit_card_eq] at cone_hypothesis
  have h4 := Nat.mul_le_mul_left N h2
  exact absurd (lt_of_le_of_lt (h3.trans (cone_hypothesis.trans h4)) h1) (lt_irrefl _)
omit hS in
theorem comap_valuation_le_iff_ideal_transform {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x ≤ (O.comap f).valuation y ↔ O.valuation (f x) ≤ O.valuation (f y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨f a, ValuationSubring.mem_comap.1 a.2⟩, by simp⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = 0
    · subst hy
      refine ⟨0, ?_⟩
      have : f x = 0 := by simpa using ha.symm
      simp [(map_eq_zero f).1 this]
    · have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 ?_⟩, ?_⟩
      · rw [map_div₀, ← ha, mul_div_assoc, div_self hfy, mul_one]
        exact a.2
      · simp [div_mul_cancel₀ _ hy]

omit hS in
theorem comap_valuation_lt_one_iff_ideal_transform {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x : K) : (O.comap f).valuation x < 1 ↔ O.valuation (f x) < 1 := by
  have h := comap_valuation_le_iff_ideal_transform O f 1 x
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]

omit hS in
theorem comap_valuation_eq_iff_ideal_transform {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x = (O.comap f).valuation y ↔ O.valuation (f x) = O.valuation (f y) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_valuation_le_iff_ideal_transform, comap_valuation_le_iff_ideal_transform]

omit hS in
theorem aeval_mem_valuation_subring_ideal_transform_3 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {z : ι → Ω}
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

omit hS in
theorem kernel_ideal_preserved_under_shift {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D) :
    valuation_ideal_condition O (S.primrec_fst_of_tuple y) (S.push D) := by
  refine ⟨h.1, fun i => aeval_mem_valuation_subring_ideal_transform_3 O h.1 h.2.1 _, fun P => ?_⟩
  rw [geometric_setup_reduction_valuation_roth.push, Ideal.mem_comap, h.2.2]
  simp only [MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem kernel_ideal_iterated_shift {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D)
    (j : ℕ) : valuation_ideal_condition O (S.primrec_fst_of_tuple^[j] y) (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.kernel_ideal_preserved_under_shift ih

omit hS in
theorem kernel_ideal_unique_ideal_transform_2 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : valuation_ideal_condition O y D) (h' : valuation_ideal_condition O y D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem kernel_ideal_is_prime_ideal_transform_2 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : valuation_ideal_condition O y D) : D.IsPrime := by
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; trivial
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring_ideal_transform_3 O h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring_ideal_transform_3 O h.1 h.2.1 Q)
    by_contra hc
    push Not at hc
    have h1 : O.valuation (aeval y P) = 1 := le_antisymm hP hc.1
    have h2 : O.valuation (aeval y Q) = 1 := le_antisymm hQ hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit hS in
theorem kernel_ideal_exists {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), valuation_ideal_condition O y D := by
  let D : Ideal (MvPolynomial ι k) :=
    { carrier := {P | O.valuation (aeval y P) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by simp
      smul_mem' := fun c P hP => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        calc _ ≤ O.valuation (aeval y P) :=
              mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring_ideal_transform_3 O hO hy c))
          _ < 1 := hP }
  exact ⟨D, hO, hy, fun P => Iff.rfl⟩

omit hS in
theorem periodic_tuple_shift_identity {y : ℤ → S.ι → Ω} (h : S.is_shift_invariant_sequence y) (c : ℤ) (j : ℕ) :
    S.primrec_fst_of_tuple^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [Function.iterate_succ_apply, ← add_assoc, h.2, ih]

omit hS in
theorem periodic_tuple_shift_from_later {y : ℤ → S.ι → Ω} (h : S.is_shift_invariant_sequence y) {c b : ℤ} (hcb : c ≤ b) :
    S.primrec_fst_of_tuple^[(b - c).toNat] (y b) = y c := by
  have := S.periodic_tuple_shift_identity h c (b - c).toNat
  have e : c + ((b - c).toNat : ℤ) = b := by omega
  rwa [e] at this

omit hS in
theorem membership_from_shift_membership {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (h : S.is_pull_family y)
    (hy : ∀ i, S.primrec_fst_of_tuple y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (reduction_valuation_roth.D.integral_iff_valuation_subring _ (y i)).1 (S.integral_element_under_transform h i) O ?_
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hy j
  | algebraMap r => exact hO r
  | add x z _ _ hx hz => exact add_mem hx hz
  | mul x z _ _ hx hz => exact mul_mem hx hz

omit hS in
theorem periodic_membership_propagation {O : ValuationSubring Ω} (hO : Over k O) {y : ℤ → S.ι → Ω} (h : S.is_shift_invariant_sequence y)
    (c : ℤ) (hc : ∀ i, y c i ∈ O) (j : ℕ) (i : S.ι) : y (c + j) i ∈ O := by
  induction j generalizing i with
  | zero => simpa using hc i
  | succ j ih =>
    have e : c + ((j + 1 : ℕ) : ℤ) = c + j + 1 := by push_cast; ring
    rw [e]
    refine S.membership_from_shift_membership hO (h.1 _).ge ?_ i
    rw [h.2]
    exact ih

omit hS in
theorem prime_ideal_iterated_pushforward {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D := by
  induction j with
  | zero => exact ⟨hD, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime from Ideal.IsPrime.comap _,
      fun P hP => show P ∈ Ideal.comap (bind₁ S.F) (S.push^[j] D) from
        Ideal.mem_comap.2 (ih.2 (S.maps P hP))⟩

omit hS in
theorem good_prime_invariant_under_iterated_pushforward {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    S.is_good_prime (S.push^[j] D) ↔ S.is_good_prime D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.push_preserves_for_prime_containing_I (S.prime_ideal_iterated_pushforward hD hI j).1
      (S.prime_ideal_iterated_pushforward hD hI j).2, ih]

theorem finite_preimage_invariant_under_iterated_pushforward {D : Ideal S.R} (hD : S.is_good_prime D) (j : ℕ) : S.finite_preimage_x (S.push^[j] D) ↔ S.finite_preimage_x D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.nondegenerate_preserved_by_push hS ((S.good_prime_invariant_under_iterated_pushforward hD.1 hD.2.1 j).2 hD), ih]

omit hS in
theorem push_preimage_preserves_relation {C : Set (Ideal S.R)} {D₁ D₂ : Ideal S.R} (h : S.independent_pair_structure C D₁) (j : ℕ)
    (he : S.push^[j] D₂ = D₁) : S.independent_pair_structure C D₂ := by
  intro m c hc hm
  apply h (j + m) c hc
  rw [Function.iterate_add_apply, hm, he]

omit hS in
theorem shift_decreases_weight {y : S.ι → Ω} : S.subfield_gen (S.primrec_fst_of_tuple y) ≤ S.subfield_gen y := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i, rfl⟩
  refine IntermediateField.algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [← MvPolynomial.aeval_range]
  exact AlgHom.mem_range_self _ _

omit hS in
theorem iterated_shift_decreases_weight {y : S.ι → Ω} (j : ℕ) : S.subfield_gen (S.primrec_fst_of_tuple^[j] y) ≤ S.subfield_gen y := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact S.shift_decreases_weight.trans ih

omit hS in
theorem aut_fixes_adjoin_of_fixing_generators {ι : Type} {z : ι → Ω} (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (z i) = z i) :
    ∀ x ∈ IntermediateField.adjoin k (Set.range z), τ x = x := by
  intro x hx
  have := IntermediateField.adjoin_algHom_ext k (s := Set.range z)
    (φ₁ := (τ : Ω →ₐ[k] Ω).comp (IntermediateField.val _)) (φ₂ := IntermediateField.val _)
    (by rintro _ ⟨i, rfl⟩; simp [hτ])
  simpa using DFunLike.congr_fun this ⟨x, hx⟩

omit hS in
theorem comap_aut_equiv_relation {ι : Type} (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (z : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : valuation_ideal_condition (O.comap (τ : Ω →+* Ω)) z D ↔ valuation_ideal_condition O (τ ∘ z) D := by
  have e : ∀ P : MvPolynomial ι k, (τ : Ω →+* Ω) (aeval z P) = aeval (τ ∘ z) P := fun P => by
    rw [RingHom.coe_coe, Function.comp_def]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval (f := z) (τ : Ω →ₐ[k] Ω)) P
  unfold valuation_ideal_condition Over
  simp only [ValuationSubring.mem_comap, comap_valuation_lt_one_iff_ideal_transform, e]
  simp

omit hS in
theorem exists_valuation_extension_ideal_transform {O : ValuationSubring Ω} (hO : Over k O) {z : S.ι → Ω} (hz : S.field_data z)
    {D : Ideal S.R} (hD : S.is_good_prime D) (hc : valuation_ideal_condition O z D) :
    ∃ v : surjective_valuation_structure k (S.subfield_gen z), O.comap (algebraMap (S.subfield_gen z) Ω) = valuation_subring_of_valuation_reduction_valuation_roth v := by
  let t : S.ι → S.subfield_gen z := fun i => ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin k (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : Ω) ∈ (IntermediateField.adjoin k (Set.range t)).map (S.subfield_gen z).val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨w, hw, hwx⟩ := hx
    have : w = x := Subtype.ext hwx
    exact this ▸ hw
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range t)) (S.subfield_gen z) := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range t) := htop ▸ IntermediateField.mem_top
    have : x = (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t)) • (1 : S.subfield_gen z) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hct : valuation_ideal_condition (O.comap (algebraMap (S.subfield_gen z) Ω)) t D := by
    refine ⟨fun r => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hO r
    · rw [ValuationSubring.mem_comap]; exact hc.2.1 i
    · rw [comap_valuation_lt_one_iff_ideal_transform, hc.2.2]
      have : algebraMap (S.subfield_gen z) Ω (aeval t P) = aeval z P :=
        DFunLike.congr_fun (MvPolynomial.comp_aeval (f := t) (S.subfield_gen z).val) P
      rw [this]
  have pred_trace : Algebra.trdeg k (S.R ⧸ D) + 1 = Algebra.trdeg k (S.subfield_gen z) :=
    hD.2.2.trans ((S.spanning_set_iff_vanishing hz.ge).1 hz).symm
  obtain ⟨v, ratio_le_sum_cross, -⟩ := reduction_valuation_roth.valuation_ring_extension_exists_reduction_valuation_roth t _ D hct pred_trace
  exact ⟨v, ratio_le_sum_cross.symm⟩

theorem compatible_shift_sequences.weight_join_bound [IsAlgClosed Ω] {y y' : ℤ → S.ι → Ω} (h : S.compatible_shift_sequences y y') (b : ℤ) (O : ValuationSubring Ω) {D}
    (hD : S.is_good_prime D) (hc : valuation_ideal_condition O (y b) D) (hf : S.independent_pair_structure (S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}) D) :
    valuation_cover O (S.subfield_gen (y b) ⊔ S.subfield_gen (y' b) : IntermediateField k Ω) (S.subfield_gen (y b)) := by
  classical
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C₀, hC₀, hex⟩ := h.exact
  have h_divisibility_4 : (S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}).Finite := (S.special_primes_are_finite hS).image _
  have hC₁ : (C₀ ∪ S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}).Finite := hC₀.union h_divisibility_4
  have hO : Over k O := hc.1
  have he : ¬ S.finite_preimage_x D := S.nondegenerate_from_image_condition hS hD hf
  have hcb : min a b ≤ b := min_le_right _ _
  have hca : min a b ≤ a := min_le_left _ _
  have hyc : y (min a b) = y' (min a b) := by
    rw [← S.periodic_tuple_shift_from_later h.h_shift_invariant hca, ← S.periodic_tuple_shift_from_later h.h_shift_invariant_2 hca, ha]
  have opaque_theorem_in_namespace_Y : S.primrec_fst_of_tuple^[(b - min a b).toNat] (y b) = y (min a b) := S.periodic_tuple_shift_from_later h.h_shift_invariant hcb
  have pow_two_le : S.primrec_fst_of_tuple^[(b - min a b).toNat] (y' b) = y (min a b) := by
    rw [hyc]; exact S.periodic_tuple_shift_from_later h.h_shift_invariant_2 hcb
  have hcc : valuation_ideal_condition O (y (min a b)) (S.push^[(b - min a b).toNat] D) := by
    have := S.kernel_ideal_iterated_shift hc (b - min a b).toNat
    rwa [opaque_theorem_in_namespace_Y] at this
  have hy_right : ∀ i, y' b i ∈ O := by
    intro i
    have := S.periodic_membership_propagation hO h.h_shift_invariant_2 (min a b) (hyc ▸ hcc.2.1) (b - min a b).toNat i
    have e : min a b + ((b - min a b).toNat : ℤ) = b := by omega
    rwa [e] at this
  obtain ⟨D₂, d_bound⟩ := kernel_ideal_exists O hO hy_right
  have h_kernel_is_prime := kernel_ideal_is_prime_ideal_transform_2 d_bound
  have push_iterate_eq_2 : S.push^[(b - min a b).toNat] D₂ = S.push^[(b - min a b).toNat] D := by
    have := S.kernel_ideal_iterated_shift d_bound (b - min a b).toNat
    rw [pow_two_le] at this
    exact kernel_ideal_unique_ideal_transform_2 this hcc
  have h_s_le_d2 : S.I ≤ D₂ := fun P hP => (d_bound.2.2 P).2 (by
    have : aeval (y' b) P = 0 := RingHom.mem_ker.1 ((h.h_shift_invariant_2.1 b).ge hP)
    simp [this])
  have h_lattice_integral_cl : S.is_good_prime D₂ := (S.good_prime_invariant_under_iterated_pushforward h_kernel_is_prime h_s_le_d2 _).1
    (push_iterate_eq_2 ▸ (S.good_prime_invariant_under_iterated_pushforward hD.1 hD.2.1 _).2 hD)
  have he₂ : ¬ S.finite_preimage_x D₂ := by
    intro hx
    apply he
    rw [← S.finite_preimage_invariant_under_iterated_pushforward hS hD (b - min a b).toNat, ← push_iterate_eq_2, S.finite_preimage_invariant_under_iterated_pushforward hS h_lattice_integral_cl]
    exact hx
  obtain ⟨b₁, hb₁⟩ := S.free_extension_exists hS h.h_shift_invariant b O hD hc he (Finset.univ.image (y' b)) _ hC₁
  obtain ⟨τ₁, D₁, bound_witness_2, h_bound_117, h_tau1, h_last_component_24⟩ := hb₁ (max b₁ b) (le_max_left _ _)
  have tau1_fixes_yb : ∀ i, τ₁ (y' b i) = y' b i := fun i =>
    bound_witness_2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h_val_ideal_cond_2 : valuation_ideal_condition (O.comap (τ₁ : Ω →+* Ω)) (y b) D := by
    rw [comap_aut_equiv_relation, show (τ₁ ∘ y b) = y b from funext h_bound_117]; exact hc
  have valuation_ideal_cond_3 : valuation_ideal_condition (O.comap (τ₁ : Ω →+* Ω)) (y' b) D₂ := by
    rw [comap_aut_equiv_relation, show (τ₁ ∘ y' b) = y' b from funext tau1_fixes_yb]; exact d_bound
  have valuation_ideal_cond_4 : valuation_ideal_condition (O.comap (τ₁ : Ω →+* Ω)) (y (max b₁ b)) D₁ := (comap_aut_equiv_relation _ _ _ _).2 h_tau1
  obtain ⟨b₂, hb₂⟩ := S.free_extension_exists hS h.h_shift_invariant_2 b (O.comap (τ₁ : Ω →+* Ω)) h_lattice_integral_cl valuation_ideal_cond_3 he₂
    (Finset.univ.image (y (max b₁ b)) ∪ Finset.univ.image (y b)) _ hC₁
  obtain ⟨τ₂, D₃, hb2_bound, h_bound_result_2, h_b2_component, h_b_result⟩ := hb₂ (max b₂ (max b₁ b)) (le_max_left _ _)
  have h_tau2_fixed_point : ∀ i, τ₂ (y (max b₁ b) i) = y (max b₁ b) i := fun i =>
    hb2_bound _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have tau2_fixes : ∀ i, τ₂ (y b i) = y b i := fun i =>
    hb2_bound _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have ideal_condition : valuation_ideal_condition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y' (max b₂ (max b₁ b))) D₃ :=
    (comap_aut_equiv_relation _ _ _ _).2 h_b2_component
  have valuation_ideal_comap_condition : valuation_ideal_condition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y (max b₁ b)) D₁ := by
    rw [comap_aut_equiv_relation, show (τ₂ ∘ y (max b₁ b)) = y (max b₁ b) from funext h_tau2_fixed_point]; exact valuation_ideal_cond_4
  have h_valuation_ideal_condition : valuation_ideal_condition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y b) D := by
    rw [comap_aut_equiv_relation, show (τ₂ ∘ y b) = y b from funext tau2_fixes]; exact h_val_ideal_cond_2
  have hle₁ : max b₁ b ≤ max b₂ (max b₁ b) := le_max_right _ _
  have hle : b ≤ max b₂ (max b₁ b) := (le_max_right _ _).trans hle₁
  have hmem : ∀ i, y (max b₂ (max b₁ b)) i ∈ (O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω) := by
    intro i
    have := S.periodic_membership_propagation h_valuation_ideal_condition.1 h.h_shift_invariant (max b₁ b) valuation_ideal_comap_condition.2.1
      (max b₂ (max b₁ b) - max b₁ b).toNat i
    have e : max b₁ b + ((max b₂ (max b₁ b) - max b₁ b).toNat : ℤ) = max b₂ (max b₁ b) := by omega
    rwa [e] at this
  obtain ⟨D₄, closure_bound⟩ := kernel_ideal_exists _ h_valuation_ideal_condition.1 hmem
  have h_push_eq : S.push^[(max b₂ (max b₁ b) - max b₁ b).toNat] D₄ = D₁ := by
    have := S.kernel_ideal_iterated_shift closure_bound (max b₂ (max b₁ b) - max b₁ b).toNat
    rw [S.periodic_tuple_shift_from_later h.h_shift_invariant hle₁] at this
    exact kernel_ideal_unique_ideal_transform_2 this valuation_ideal_comap_condition
  have h_push_eq_d : S.push^[(max b₂ (max b₁ b) - b).toNat] D₄ = D := by
    have := S.kernel_ideal_iterated_shift closure_bound (max b₂ (max b₁ b) - b).toNat
    rw [S.periodic_tuple_shift_from_later h.h_shift_invariant hle] at this
    exact kernel_ideal_unique_ideal_transform_2 this h_valuation_ideal_condition
  have h_i_le_d4 : S.I ≤ D₄ := fun P hP => (closure_bound.2.2 P).2 (by
    have : aeval (y (max b₂ (max b₁ b))) P = 0 := RingHom.mem_ker.1 ((h.h_shift_invariant.1 _).ge hP)
    simp [this])
  have h_lattice_closure : S.is_good_prime D₄ :=
    (S.good_prime_invariant_under_iterated_pushforward (kernel_ideal_is_prime_ideal_transform_2 closure_bound) h_i_le_d4 _).1 (h_push_eq_d ▸ hD)
  have push_preimage_preserves_rel := S.push_preimage_preserves_relation h_last_component_24 _ h_push_eq
  have hx := (hex (max b₂ (max b₁ b)) _ D₄ D₃ h_lattice_closure closure_bound ideal_condition
    (fun j c hc => push_preimage_preserves_rel j c (Set.mem_union_left _ hc))
    (fun j c hc => h_b_result j c (Set.mem_union_left _ hc))).1
  have ratio_le_sum_cross := S.valuation_bound_from_shifted_sequence_v2 hS (l := (max b₂ (max b₁ b) - b).toNat) (h.h_shift_invariant.1 _) hD
    (by rw [S.periodic_tuple_shift_from_later h.h_shift_invariant hle]; exact h_valuation_ideal_condition) hf
  rw [S.periodic_tuple_shift_from_later h.h_shift_invariant hle] at ratio_le_sum_cross
  have hB₂ : valuation_cover ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (S.subfield_gen (y' b))
      (S.subfield_gen (y b)) := by
    intro x hx'
    have hx'' : x ∈ S.subfield_gen (y' (max b₂ (max b₁ b))) := by
      have := S.iterated_shift_decreases_weight (y := y' (max b₂ (max b₁ b))) (max b₂ (max b₁ b) - b).toNat
      rw [S.periodic_tuple_shift_from_later h.h_shift_invariant_2 hle] at this
      exact this hx'
    obtain ⟨x₁, hx₁, e₁⟩ := hx x hx''
    obtain ⟨x₂, hx₂, e₂⟩ := ratio_le_sum_cross x₁ hx₁
    exact ⟨x₂, hx₂, e₁.trans e₂⟩
  have hB : valuation_cover O (S.subfield_gen (y' b)) (S.subfield_gen (y b)) := by
    intro x hx'
    obtain ⟨x₂, hx₂, e⟩ := hB₂ x hx'
    refine ⟨x₂, hx₂, ?_⟩
    rw [comap_valuation_eq_iff_ideal_transform, comap_valuation_eq_iff_ideal_transform] at e
    have f1 := aut_fixes_adjoin_of_fixing_generators τ₂ h_bound_result_2 x hx'
    have f2 := aut_fixes_adjoin_of_fixing_generators τ₂ tau2_fixes x₂ hx₂
    have pair_three_eq_not := aut_fixes_adjoin_of_fixing_generators τ₁ tau1_fixes_yb x hx'
    have pair_four_eq_and := aut_fixes_adjoin_of_fixing_generators τ₁ h_bound_117 x₂ hx₂
    simp only [RingHom.coe_coe] at e
    rwa [f1, f2, pair_three_eq_not, pair_four_eq_and] at e
  obtain ⟨M, hM, hG, hp, hw⟩ := S.is_galois_extension_galois_ring_of_integers hS (b - min a b).toNat (z := y (min a b)) (h.h_shift_invariant.1 _).ge
  have h₁ : S.subfield_gen (y (min a b)) ≤ S.subfield_gen (y b) := by
    have := S.iterated_shift_decreases_weight (y := y b) (b - min a b).toNat
    rwa [opaque_theorem_in_namespace_Y] at this
  have h₂ : S.subfield_gen (y (min a b)) ≤ S.subfield_gen (y' b) := by
    have := S.iterated_shift_decreases_weight (y := y' b) (b - min a b).toNat
    rwa [pow_two_le] at this
  have h₁' : S.subfield_gen (y b) ≤ M := hw _ (h.h_shift_invariant.1 b).ge opaque_theorem_in_namespace_Y
  have h₂' : S.subfield_gen (y' b) ≤ M := hw _ (h.h_shift_invariant_2.1 b).ge pow_two_le
  obtain ⟨v, ratio_le_sum_cross⟩ : ∃ v : surjective_valuation_structure k (S.subfield_gen (y (min a b))),
      O.comap (algebraMap (S.subfield_gen (y (min a b))) Ω) = valuation_subring_of_valuation_reduction_valuation_roth v :=
    exists_valuation_extension_ideal_transform S hO (h.h_shift_invariant.1 _) ((S.good_prime_invariant_under_iterated_pushforward hD.1 hD.2.1 _).2 hD) hcc
  have := hG
  exact ramification_independence_transitivity O hO (S.subfield_gen (y (min a b))) (S.subfield_gen (y b)) (S.subfield_gen (y' b)) M h₁ h₂ h₁' h₂' hp v ratio_le_sum_cross hB
omit hS in
theorem aeval_maps_into_valuation_subring_ideal_transform_3 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω} (hO : Over k O)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hO c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit hS in
theorem relation_determines_ideal_uniquely {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω}
    {E E' : Ideal (MvPolynomial ι k)} (h : valuation_ideal_condition O z E) (h' : valuation_ideal_condition O z E') : E = E' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem push_preserves_relation_ideal_transform {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (h : valuation_ideal_condition O z E) :
    valuation_ideal_condition O (S.primrec_fst_of_tuple z) (S.push E) := by
  refine ⟨h.1, fun i => aeval_maps_into_valuation_subring_ideal_transform_3 h.1 h.2.1 (S.F i), fun P => ?_⟩
  show P ∈ E.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, h.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem relation_implies_prime_and_contains_I {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (hz : S.field_data z)
    (h : valuation_ideal_condition O z E) : E.IsPrime ∧ S.I ≤ E := by
  have hz' : witt_ideal k z = S.I := hz
  refine ⟨⟨fun hE => ?_, fun {P Q} hPQ => ?_⟩, fun P hP => ?_⟩
  · have h1 : (1 : S.R) ∈ E := by rw [hE]; exact Submodule.mem_top
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (aeval_maps_into_valuation_subring_ideal_transform_3 h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (aeval_maps_into_valuation_subring_ideal_transform_3 h.1 h.2.1 Q)
    by_contra hn
    push_neg at hn
    rw [le_antisymm hP hn.1, le_antisymm hQ hn.2, one_mul] at hPQ
    exact lt_irrefl _ hPQ
  · have hP' : P ∈ witt_ideal k z := by rw [hz']; exact hP
    have h0 : aeval z P = 0 := RingHom.mem_ker.1 hP'
    rw [h.2.2, h0, map_zero]
    exact zero_lt_one

omit hS in
theorem shift_iterate_equals_index_shift {y : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) (j : ℕ) (b : ℤ) :
    S.primrec_fst_of_tuple^[j] (y b) = y (b - j) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have := hy.2 (b - ((j + 1 : ℕ) : ℤ))
    rwa [show b - ((j + 1 : ℕ) : ℤ) + 1 = b - j by push_cast; ring] at this

omit hS in
theorem agreement_at_a_implies_agreement_below {y y' : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) (hy' : S.is_shift_invariant_sequence y') {a : ℤ}
    (ha : y a = y' a) {c : ℤ} (hc : c ≤ a) : y c = y' c := by
  have h1 := S.shift_iterate_equals_index_shift hy (a - c).toNat a
  have h2 := S.shift_iterate_equals_index_shift hy' (a - c).toNat a
  have e : a - ((a - c).toNat : ℤ) = c := by omega
  rw [ha, h2, e] at h1
  exact h1.symm

omit hS in
theorem shift_preserves_relation_and_primality {y : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) {O : ValuationSubring Ω} (j : ℕ) :
    ∀ (b : ℤ) (E : Ideal S.R), valuation_ideal_condition O (y b) E →
      valuation_ideal_condition O (y (b - j)) (S.push^[j] E) ∧ (S.is_good_prime (S.push^[j] E) ↔ S.is_good_prime E) := by
  induction j with
  | zero => intro b E h; simpa using h
  | succ j ih =>
    intro b E h
    have hb : S.primrec_fst_of_tuple (y b) = y (b - 1) := by
      have := hy.2 (b - 1)
      rwa [sub_add_cancel] at this
    have h1 : valuation_ideal_condition O (y (b - 1)) (S.push E) := by rw [← hb]; exact S.push_preserves_relation_ideal_transform h
    obtain ⟨h2, h3⟩ := ih (b - 1) (S.push E) h1
    have hp := S.relation_implies_prime_and_contains_I (hy.1 b) h
    rw [Function.iterate_succ_apply]
    refine ⟨?_, h3.trans (S.push_preserves_for_prime_containing_I hp.1 hp.2)⟩
    rwa [show b - ((j + 1 : ℕ) : ℤ) = b - 1 - j by push_cast; ring]

theorem compatible_shift_sequences.symm {y y' : ℤ → S.ι → Ω} (h : S.compatible_shift_sequences y y') : S.compatible_shift_sequences y' y := by
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C, hC, hx⟩ := h.exact
  refine ⟨h.h_shift_invariant_2, h.h_shift_invariant, ⟨a, ha.symm⟩, ⟨C, hC, ?_⟩⟩
  intro b O D D' hD hc hc' hf hf'
  have hD' : S.is_good_prime D' := by
    obtain ⟨c1, d1⟩ := S.shift_preserves_relation_and_primality h.h_shift_invariant_2 (b - a).toNat b D hc
    obtain ⟨c2, d2⟩ := S.shift_preserves_relation_and_primality h.h_shift_invariant (b - a).toNat b D' hc'
    have he : y (b - ((b - a).toNat : ℤ)) = y' (b - ((b - a).toNat : ℤ)) :=
      S.agreement_at_a_implies_agreement_below h.h_shift_invariant h.h_shift_invariant_2 ha (by omega)
    rw [he] at c2
    rw [← d2, relation_determines_ideal_uniquely c2 c1, d1]
    exact hD
  exact (hx b O D' D hD' hc' hc hf' hf).symm
omit [IsAlgClosed k] hS in
theorem aeval_into_valuation_subring_general {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit [IsAlgClosed k] hS in
theorem exists_kernel_ideal {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), valuation_ideal_condition O y D := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            add_mem' := fun {a b} ha hb => ?_
            zero_mem' := by simp
            smul_mem' := fun c P hP => ?_ }, hO, hy, fun P => Iff.rfl⟩
  · change O.valuation (aeval y a) < 1 at ha
    change O.valuation (aeval y b) < 1 at hb
    show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · change O.valuation (aeval y P) < 1 at hP
    show O.valuation (aeval y (c • P)) < 1
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
      (aeval_into_valuation_subring_general hO hy c))) hP

omit [IsAlgClosed k] hS in
theorem kernel_ideal_is_prime_ideal_transform_3 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : valuation_ideal_condition O y D) : D.IsPrime := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (aeval_into_valuation_subring_general hO hy P)
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; exact Submodule.mem_top
    have := (hD 1).1 h1
    simp at this
  · rw [hD, hD]
    rw [hD, map_mul, map_mul] at hPQ
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have h1 := le_antisymm (hle P) hc.1
    have h2 := le_antisymm (hle Q) hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit [IsAlgClosed k] hS in
theorem kernel_ideal_unique_ideal_transform_3 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : valuation_ideal_condition O y D) (h' : valuation_ideal_condition O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit [IsAlgClosed k] hS in
theorem kernel_ideal_contains_irrelevant {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D)
    (hy : S.is_pull_family y) : S.I ≤ D := by
  intro P hP
  have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hy hP)
  rw [h.2.2, h0]
  simp

omit [IsAlgClosed k] hS in
theorem kernel_ideal_shift_preserved {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D)
    (l : ℕ) : valuation_ideal_condition O (S.primrec_fst_of_tuple^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    obtain ⟨hO, hy, hD⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hO, fun i => aeval_into_valuation_subring_general hO hy (S.F i), fun P => ?_⟩
    rw [geometric_setup_reduction_valuation_roth.push, Ideal.mem_comap, hD, aeval_bind₁]
    rfl

omit [IsAlgClosed k] hS in
theorem periodic_sequence_shift_identity_ideal_transform_3 {y : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) (c : ℤ) (j : ℕ) :
    S.primrec_fst_of_tuple^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring,
      hy.2]
    exact ih

omit [IsAlgClosed k] hS in
theorem periodic_sequence_agreement_backward {y y' : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) (hy' : S.is_shift_invariant_sequence y') {a : ℤ}
    (h : y a = y' a) {m : ℤ} (hm : m ≤ a) : y m = y' m := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = m + j := ⟨(a - m).toNat, by omega⟩
  rw [← periodic_sequence_shift_identity_ideal_transform_3 S hy m j, ← periodic_sequence_shift_identity_ideal_transform_3 S hy' m j, h]

omit [IsAlgClosed k] hS in
theorem shift_reduces_field_generation (y : S.ι → Ω) (l : ℕ) : S.subfield_gen (S.primrec_fst_of_tuple^[l] y) ≤ S.subfield_gen y := by
  induction l generalizing y with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih _) ?_
    rw [geometric_setup_reduction_valuation_roth.subfield_gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [← MvPolynomial.aeval_range]
    exact (AlgHom.mem_range _).2 ⟨S.F i, rfl⟩

omit [IsAlgClosed k] hS in
theorem fixed_field_element_under_autofix {τ : Ω ≃ₐ[k] Ω} {y : S.ι → Ω} (h : ∀ i, τ (y i) = y i) {x : Ω}
    (hx : x ∈ S.subfield_gen y) : τ x = x := by
  unfold geometric_setup_reduction_valuation_roth.subfield_gen at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap c => exact τ.commutes c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

omit [IsAlgClosed k] hS in
theorem valuation_comap_le_iff_ideal_transform (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x ≤ (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) ≤ O.valuation (τ z) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨τ a, ValuationSubring.mem_comap.1 a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨τ.symm a, ValuationSubring.mem_comap.2 (by simp)⟩, τ.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply, ha]

omit [IsAlgClosed k] hS in
theorem valuation_comap_eq_iff (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x = (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) = O.valuation (τ z) := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_comap_le_iff_ideal_transform, valuation_comap_le_iff_ideal_transform]

omit [IsAlgClosed k] hS in
theorem valuation_comap_lt_one_iff_ideal_transform (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x < 1 ↔ O.valuation (τ x) < 1 := by
  have := valuation_comap_le_iff_ideal_transform O τ 1 x
  simp only [map_one] at this
  rw [← not_le, ← not_le, this]

omit [IsAlgClosed k] hS in
theorem kernel_ideal_comap_automorphism {ι : Type} {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {z : ι → Ω}
    {E : Ideal (MvPolynomial ι k)} (h : valuation_ideal_condition O (τ ∘ z) E) :
    valuation_ideal_condition (O.comap (τ : Ω →+* Ω)) z E := by
  obtain ⟨hO, hz, hE⟩ := h
  have key : ∀ P : MvPolynomial ι k, aeval (τ ∘ z) P = τ (aeval z P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  refine ⟨fun c => ValuationSubring.mem_comap.2 ?_, fun i => ValuationSubring.mem_comap.2 ?_,
    fun P => ?_⟩
  · simpa using hO c
  · simpa using hz i
  · rw [hE, key, valuation_comap_lt_one_iff_ideal_transform]

omit hS in
theorem periodic_sequence_membership_forward {y : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) {O : ValuationSubring Ω} (hO : Over k O)
    {c : ℤ} (hc : ∀ i, y c i ∈ O) (j : ℕ) : ∀ i, y (c + j) i ∈ O := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    intro i
    have hon : S.is_pull_family (y (c + (j + 1 : ℕ))) := (hy.1 _).ge
    have happ : S.primrec_fst_of_tuple (y (c + (j + 1 : ℕ))) = y (c + j) := by
      rw [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring]
      exact hy.2 _
    have hint := S.integral_element_under_transform hon i
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple (y (c + (j + 1 : ℕ))))), b ∈ O := by
      intro b hb
      rw [← MvPolynomial.aeval_range] at hb
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
      exact aeval_into_valuation_subring_general hO (by rw [happ]; exact ih) P
    let φ : Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple (y (c + (j + 1 : ℕ))))) →+* O :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 := IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (RingHom.ext fun _ => rfl) hint
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    have hx' : (x : Ω) = y (c + ((j + 1 : ℕ) : ℤ)) i := hx
    rw [← hx']
    exact x.2

omit hS in
theorem pushed_ideal_property_backward {y : ℤ → S.ι → Ω} (hy : S.is_shift_invariant_sequence y) {O : ValuationSubring Ω} (c : ℤ) (j : ℕ)
    {E : Ideal S.R} (hE : valuation_ideal_condition O (y (c + j)) E) (hD : S.is_good_prime (S.push^[j] E)) : S.is_good_prime E := by
  induction j generalizing E with
  | zero => simpa using hD
  | succ j ih =>
    have h1 : valuation_ideal_condition O (y (c + j)) (S.push E) := by
      have := kernel_ideal_shift_preserved S hE 1
      simp only [Function.iterate_one] at this
      rwa [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring, hy.2] at this
    rw [Function.iterate_succ_apply] at hD
    exact (S.push_preserves_for_prime_containing_I (kernel_ideal_is_prime_ideal_transform_3 hE) (kernel_ideal_contains_irrelevant S hE (hy.1 _).ge)).1 (ih h1 hD)

omit [IsAlgClosed k] hS in
theorem pushed_ideal_membership_backward {C : Set (Ideal S.R)} {E : Ideal S.R} (l : ℕ) (h : S.independent_pair_structure C (S.push^[l] E)) :
    S.independent_pair_structure C E := by
  intro j c hc he
  apply h (l + j) c hc
  rw [Function.iterate_add_apply, he]

theorem push_iterates_preserves_ideal_properties {D : Ideal S.R} (hD : S.is_good_prime D) (he : ¬ S.finite_preimage_x D) (j : ℕ) :
    S.is_good_prime (S.push^[j] D) ∧ ¬ S.finite_preimage_x (S.push^[j] D) := by
  induction j with
  | zero => simpa using ⟨hD, he⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(S.push_preserves_for_prime_containing_I ih.1.1 ih.1.2.1).2 ih.1, ?_⟩
    rw [S.nondegenerate_preserved_by_push hS ih.1]
    exact ih.2

omit [IsAlgClosed k] hS in
theorem dependence_relation_transitive {O : ValuationSubring Ω} {A B C : Set Ω} (h1 : valuation_cover O A B)
    (h2 : valuation_cover O B C) : valuation_cover O A C := by
  intro x hx
  obtain ⟨b, hb, e⟩ := h1 x hx
  obtain ⟨c, hc, e'⟩ := h2 b hb
  exact ⟨c, hc, e.trans e'⟩

omit [IsAlgClosed k] hS in
theorem dependence_relation_comap_transfer {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {A A' B B' : Set Ω} (hA : A ⊆ A')
    (h1 : valuation_cover (O.comap (τ : Ω →+* Ω)) A' B') (h2 : valuation_cover (O.comap (τ : Ω →+* Ω)) B' B)
    (hfA : ∀ x ∈ A, τ x = x) (hfB : ∀ x ∈ B, τ x = x) : valuation_cover O A B := by
  intro x hx
  obtain ⟨c, hc, e⟩ := h1 x (hA hx)
  obtain ⟨c', hc', e'⟩ := h2 c hc
  refine ⟨c', hc', ?_⟩
  have := (valuation_comap_eq_iff O τ x c').1 (e.trans e')
  rwa [hfA x hx, hfB c' hc'] at this

theorem compatible_shift_sequences.trans [IsAlgClosed Ω] {y y' y'' : ℤ → S.ι → Ω} (h : S.compatible_shift_sequences y y') (h' : S.compatible_shift_sequences y' y'') :
    S.compatible_shift_sequences y y'' := by
  classical
  obtain ⟨hy, hy', ⟨a, ha⟩, C, hC, hE⟩ := h
  obtain ⟨-, h_destructured_2, ⟨a', ha'⟩, C', hC', h_k_exists_2⟩ := h'
  have hKf : (S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}).Finite := (S.special_primes_are_finite hS).image _
  refine ⟨hy, h_destructured_2, ⟨min a a', ?_⟩, C ∪ C' ∪ S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c},
    (hC.union hC').union hKf, ?_⟩
  · rw [periodic_sequence_agreement_backward S hy hy' ha (min_le_left _ _), periodic_sequence_agreement_backward S hy' h_destructured_2 ha' (min_le_right _ _)]
  intro b O D D'' hD hc h_constant_bound hf hf''
  have hfr : ∀ {E : Ideal S.R}, S.independent_pair_structure (C ∪ C' ∪ S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}) E →
      S.independent_pair_structure (C ∪ C') E ∧ S.independent_pair_structure (S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}) E :=
    fun hE => ⟨fun j c hc => hE j c (Or.inl hc), fun j c hc => hE j c (Or.inr hc)⟩
  obtain ⟨m, integrality_from_condition, h_m_leq, hmb⟩ : ∃ m, m ≤ a ∧ m ≤ a' ∧ m ≤ b :=
    ⟨min (min a a') b, by omega, by omega, by omega⟩
  have hm : y m = y' m := periodic_sequence_agreement_backward S hy hy' ha integrality_from_condition
  obtain ⟨ring_int_embedding, rfl⟩ : ∃ j : ℕ, b = m + j := ⟨(b - m).toNat, by omega⟩
  have homogeneous_component_mul_of_homogeneous : valuation_ideal_condition O (y m) (S.push^[ring_int_embedding] D) := by
    have := kernel_ideal_shift_preserved S hc ring_int_embedding
    rwa [periodic_sequence_shift_identity_ideal_transform_3 S hy] at this
  obtain ⟨h_sum_le_height, hXm⟩ := push_iterates_preserves_ideal_properties S hS hD (S.nondegenerate_from_image_condition hS hD (hfr hf).2) ring_int_embedding
  have h_analytic_minor : valuation_ideal_condition O (y' m) (S.push^[ring_int_embedding] D) := by rw [← hm]; exact homogeneous_component_mul_of_homogeneous
  let L : Finset Ω := Finset.univ.image (y (m + ring_int_embedding)) ∪ Finset.univ.image (y'' (m + ring_int_embedding))
  obtain ⟨b₀, hb₀⟩ := S.free_extension_exists hS hy' m O h_sum_le_height h_analytic_minor hXm L (C ∪ C') (hC.union hC')
  obtain ⟨l, hl⟩ : ∃ l : ℕ, max b₀ (m + ring_int_embedding) = m + ring_int_embedding + l :=
    ⟨(max b₀ (m + ring_int_embedding) - (m + ring_int_embedding)).toNat, by omega⟩
  obtain ⟨τ, E', hL, result_component, h_embedding_bound_2, h_last_cond_3⟩ := hb₀ (m + ring_int_embedding + l) (by omega)
  have hfix : ∀ i, τ (y (m + ring_int_embedding) i) = y (m + ring_int_embedding) i := fun i => hL _ (by simp [L])
  have tau_fixed : ∀ i, τ (y'' (m + ring_int_embedding) i) = y'' (m + ring_int_embedding) i := fun i => hL _ (by simp [L])
  have h_comap_over : Over k (O.comap (τ : Ω →+* Ω)) := fun c =>
    ValuationSubring.mem_comap.2 (by simpa using hc.1 c)
  have opaque_X_property_from_group_data : ∀ i, y (m + ring_int_embedding) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [hfix i] using hc.2.1 i)
  have h_comap_mem : ∀ i, y'' (m + ring_int_embedding) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [tau_fixed i] using h_constant_bound.2.1 i)
  obtain ⟨E, h_ce_upper⟩ := exists_kernel_ideal h_comap_over (periodic_sequence_membership_forward S hy h_comap_over opaque_X_property_from_group_data l)
  obtain ⟨E'', kernel_ideal_exists_2⟩ := exists_kernel_ideal h_comap_over (periodic_sequence_membership_forward S h_destructured_2 h_comap_over h_comap_mem l)
  have valuation_ideal_cond : valuation_ideal_condition (O.comap (τ : Ω →+* Ω)) (y' (m + ring_int_embedding + l)) E' := kernel_ideal_comap_automorphism h_embedding_bound_2
  have one_le_nat_expr : valuation_ideal_condition (O.comap (τ : Ω →+* Ω)) (y (m + ring_int_embedding)) D :=
    kernel_ideal_comap_automorphism (by rwa [show (τ ∘ y (m + ring_int_embedding)) = y (m + ring_int_embedding) from funext hfix])
  have h_val_ideal_cond : valuation_ideal_condition (O.comap (τ : Ω →+* Ω)) (y'' (m + ring_int_embedding)) D'' :=
    kernel_ideal_comap_automorphism (by rwa [show (τ ∘ y'' (m + ring_int_embedding)) = y'' (m + ring_int_embedding) from funext tau_fixed])
  have valuation_ideal_cond_2 : valuation_ideal_condition (O.comap (τ : Ω →+* Ω)) (y' m) (S.push^[ring_int_embedding] D) :=
    kernel_ideal_comap_automorphism (by rwa [show (τ ∘ y' m) = y' m from funext result_component])
  have h_mul_ne_zero_2 : S.push^[l] E = D := by
    have := kernel_ideal_shift_preserved S h_ce_upper l
    rw [periodic_sequence_shift_identity_ideal_transform_3 S hy] at this
    exact kernel_ideal_unique_ideal_transform_3 this one_le_nat_expr
  have push_iter_eq : S.push^[l] E'' = D'' := by
    have := kernel_ideal_shift_preserved S kernel_ideal_exists_2 l
    rw [periodic_sequence_shift_identity_ideal_transform_3 S h_destructured_2] at this
    exact kernel_ideal_unique_ideal_transform_3 this h_val_ideal_cond
  have h_pos_zero_two : m + ring_int_embedding + l = m + ((ring_int_embedding + l : ℕ) : ℤ) := by push_cast; ring
  have h_valuation_cond_5 : valuation_ideal_condition (O.comap (τ : Ω →+* Ω)) (y' (m + ((ring_int_embedding + l : ℕ) : ℤ))) E' := by
    rw [← h_pos_zero_two]; exact valuation_ideal_cond
  have push_iterate_eq : S.push^[ring_int_embedding + l] E' = S.push^[ring_int_embedding] D := by
    have := kernel_ideal_shift_preserved S h_valuation_cond_5 (ring_int_embedding + l)
    rw [periodic_sequence_shift_identity_ideal_transform_3 S hy'] at this
    exact kernel_ideal_unique_ideal_transform_3 this valuation_ideal_cond_2
  have hDE : S.is_good_prime E := pushed_ideal_property_backward S hy (m + ring_int_embedding) l h_ce_upper (by rw [h_mul_ne_zero_2]; exact hD)
  have h_lattice_closure_2 : S.is_good_prime E' := pushed_ideal_property_backward S hy' m (ring_int_embedding + l) h_valuation_cond_5 (by rw [push_iterate_eq]; exact h_sum_le_height)
  have hfE := hfr (pushed_ideal_membership_backward S l (by rw [h_mul_ne_zero_2]; exact hf))
  have ideal_membership_2 := hfr (pushed_ideal_membership_backward S l (by rw [push_iter_eq]; exact hf''))
  obtain ⟨e1, e2⟩ := hE (m + ring_int_embedding + l) _ E E' hDE h_ce_upper valuation_ideal_cond
    (fun j c hc => hfE.1 j c (Or.inl hc)) (fun j c hc => h_last_cond_3 j c (Or.inl hc))
  obtain ⟨phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := h_k_exists_2 (m + ring_int_embedding + l) _ E' E'' h_lattice_closure_2 valuation_ideal_cond kernel_ideal_exists_2
    (fun j c hc => h_last_cond_3 j c (Or.inr hc)) (fun j c hc => ideal_membership_2.1 j c (Or.inr hc))
  have hd := S.valuation_bound_from_shifted_sequence_v2 hS (l := l) (hy.1 (m + ring_int_embedding + l)) hD
    (by rw [periodic_sequence_shift_identity_ideal_transform_3 S hy]; exact one_le_nat_expr) (hfr hf).2
  have hm' : y' m = y'' m := periodic_sequence_agreement_backward S hy' h_destructured_2 ha' h_m_leq
  have push_map_eq : S.push^[ring_int_embedding] D'' = S.push^[ring_int_embedding] D := by
    have := kernel_ideal_shift_preserved S h_constant_bound ring_int_embedding
    rw [periodic_sequence_shift_identity_ideal_transform_3 S h_destructured_2, ← hm', ← hm] at this
    exact kernel_ideal_unique_ideal_transform_3 this homogeneous_component_mul_of_homogeneous
  have size_l_bound : S.is_good_prime D'' := pushed_ideal_property_backward S h_destructured_2 m ring_int_embedding h_constant_bound (by rw [push_map_eq]; exact h_sum_le_height)
  have h_d_prime_le_six_d := S.valuation_bound_from_shifted_sequence_v2 hS (l := l) (h_destructured_2.1 (m + ring_int_embedding + l)) size_l_bound
    (by rw [periodic_sequence_shift_identity_ideal_transform_3 S h_destructured_2]; exact h_val_ideal_cond) (hfr hf'').2
  rw [periodic_sequence_shift_identity_ideal_transform_3 S hy] at hd
  rw [periodic_sequence_shift_identity_ideal_transform_3 S h_destructured_2] at h_d_prime_le_six_d
  refine ⟨dependence_relation_comap_transfer (fun x hx => ?_) (dependence_relation_transitive phi_preserves_sum_condition e1) hd
      (fun x hx => fixed_field_element_under_autofix S tau_fixed hx) (fun x hx => fixed_field_element_under_autofix S hfix hx),
    dependence_relation_comap_transfer (fun x hx => ?_) (dependence_relation_transitive e2 bounded_rational_projection_from_linear_map) h_d_prime_le_six_d
      (fun x hx => fixed_field_element_under_autofix S hfix hx) (fun x hx => fixed_field_element_under_autofix S tau_fixed hx)⟩
  · have h1 := shift_reduces_field_generation S (y'' (m + ring_int_embedding + l)) l
    rw [periodic_sequence_shift_identity_ideal_transform_3 S h_destructured_2] at h1
    exact h1 hx
  · have h1 := shift_reduces_field_generation S (y (m + ring_int_embedding + l)) l
    rw [periodic_sequence_shift_identity_ideal_transform_3 S hy] at h1
    exact h1 hx
omit [IsAlgClosed k] hS in
theorem aeval_zero_iff_same_ker {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : witt_ideal k u = witt_ideal k w) (P : MvPolynomial J k) :
    aeval u P = 0 ↔ aeval w P = 0 := by
  have h1 : P ∈ witt_ideal k u ↔ P ∈ witt_ideal k w := by rw [hq]
  simpa [witt_ideal, RingHom.mem_ker] using h1

omit [IsAlgClosed k] hS in
theorem valuation_eq_iff_unit_ratio {L : Type} [Field L] (V : ValuationSubring L) (a b : L) :
    V.valuation a = V.valuation b ↔ (a = 0 ↔ b = 0) ∧ a / b ∈ V ∧ b / a ∈ V := by
  rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · simp
  · constructor
    · intro h; exact absurd h.symm ((Valuation.ne_zero_iff _).2 hb)
    · rintro ⟨h, -⟩; exact absurd (h.1 rfl) hb
  · constructor
    · intro h; exact absurd h ((Valuation.ne_zero_iff _).2 ha)
    · rintro ⟨h, -⟩; exact absurd (h.2 rfl) ha
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    have pb : 0 < V.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ pb, div_le_one₀ pa, le_antisymm_iff]
    simp [ha, hb]

omit [IsAlgClosed k] hS in
theorem valuation_lt_one_iff_inverse_not_in_ring {L : Type} [Field L] (V : ValuationSubring L) (a : L) :
    V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ pa]
    simp [ha]

omit [IsAlgClosed k] hS in
theorem exists_corresponding_valuation_subring {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (u : J → L') (w : J → L) (hq : witt_ideal k u = witt_ideal k w) (O : ValuationSubring L') :
    ∃ O₁ : ValuationSubring L, ∀ P Q : MvPolynomial J k,
      (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁) := by
  classical
  have : (witt_ideal k u).IsPrime := RingHom.ker_isPrime _
  let unit_determinant_in_group : (MvPolynomial J k ⧸ witt_ideal k u) →+* L' :=
    Ideal.Quotient.lift (witt_ideal k u) (aeval u : MvPolynomial J k →ₐ[k] L').toRingHom
      (fun a ha => (RingHom.mem_ker).1 ha)
  let prod_X_over_list : (MvPolynomial J k ⧸ witt_ideal k u) →+* L :=
    Ideal.Quotient.lift (witt_ideal k u) (aeval w : MvPolynomial J k →ₐ[k] L).toRingHom
      (fun a ha => (RingHom.mem_ker).1 (show a ∈ witt_ideal k w from hq ▸ ha))
  have hgu : Function.Injective unit_determinant_in_group := by
    refine (injective_iff_map_eq_zero unit_determinant_in_group).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((RingHom.mem_ker).2 ha)
  have h_approx_bound_11 : Function.Injective prod_X_over_list := by
    refine (injective_iff_map_eq_zero prod_X_over_list).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq ▸ (RingHom.mem_ker).2 ha)
  let K := FractionRing (MvPolynomial J k ⧸ witt_ideal k u)
  let cross_product_pair_polynomial_degree_height_tower : K →+* L' := IsFractionRing.lift hgu
  let mono_product_construction : K →+* L := IsFractionRing.lift h_approx_bound_11
  have hu : ∀ P : MvPolynomial J k,
      cross_product_pair_polynomial_degree_height_tower (algebraMap _ K (Ideal.Quotient.mk (witt_ideal k u) P)) = aeval u P := fun P => by
    show IsFractionRing.lift hgu _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hw : ∀ P : MvPolynomial J k,
      mono_product_construction (algebraMap _ K (Ideal.Quotient.mk (witt_ideal k u) P)) = aeval w P := fun P => by
    show IsFractionRing.lift h_approx_bound_11 _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  let R := O.comap cross_product_pair_polynomial_degree_height_tower
  obtain ⟨O₁, h_gaussian_2, hloc⟩ := IsLocalRing.exists_factor_valuationRing (mono_product_construction.comp (algebraMap R K))
  have key : ∀ x : K, x ∈ R ↔ mono_product_construction x ∈ O₁ := by
    intro x
    refine ⟨fun hx => h_gaussian_2 ⟨x, hx⟩, fun hx => ?_⟩
    by_contra hxR
    have hx0 : x ≠ 0 := fun h => hxR (h ▸ R.zero_mem)
    have hi : x⁻¹ ∈ R := (R.mem_or_inv_mem x).resolve_left hxR
    have hunit : IsUnit (⟨x⁻¹, hi⟩ : R) := by
      refine hloc.map_nonunit _ (isUnit_iff_exists_inv.2 ⟨⟨mono_product_construction x, hx⟩, Subtype.ext ?_⟩)
      show mono_product_construction x⁻¹ * mono_product_construction x = 1
      rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero mono_product_construction).2 hx0)]
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.1 hunit
    have hs' : x⁻¹ * (s : K) = 1 := congrArg Subtype.val hs
    have hsx : (s : K) = x := by
      calc (s : K) = x * (x⁻¹ * s) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [hs', mul_one]
    exact hxR (hsx ▸ s.2)
  refine ⟨O₁, fun P Q => ?_⟩
  rw [← hu P, ← hu Q, ← hw P, ← hw Q, ← map_div₀ cross_product_pair_polynomial_degree_height_tower, ← map_div₀ mono_product_construction, ← key]
  exact ValuationSubring.mem_comap.symm

omit [IsAlgClosed k] hS in
theorem valuation_ratio_preserved_under_correspondence {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : witt_ideal k u = witt_ideal k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (P Q P' Q' : MvPolynomial J k) :
    O.valuation (aeval u P / aeval u Q) = O.valuation (aeval u P' / aeval u Q') ↔
      O₁.valuation (aeval w P / aeval w Q) = O₁.valuation (aeval w P' / aeval w Q') := by
  have morphism_evaluation_at_points := aeval_zero_iff_same_ker hq
  have e1 := T (P * Q') (Q * P')
  have e2 := T (P' * Q) (Q' * P)
  simp only [map_mul] at e1 e2
  rw [valuation_eq_iff_unit_ratio, valuation_eq_iff_unit_ratio]
  simp only [div_div_div_eq]
  rw [e1, e2, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, morphism_evaluation_at_points, morphism_evaluation_at_points, morphism_evaluation_at_points, morphism_evaluation_at_points]

omit [IsAlgClosed k] hS in
theorem ideal_membership_preserved_under_correspondence {L L' J σ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : witt_ideal k u = witt_ideal k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (D : Ideal (MvPolynomial σ k)) (hc : valuation_ideal_condition O (u ∘ f) D) : valuation_ideal_condition O₁ (w ∘ f) D := by
  have morphism_evaluation_at_points := aeval_zero_iff_same_ker hq
  have hle : ∀ P : MvPolynomial J k, aeval u P ∈ O ↔ aeval w P ∈ O₁ := fun P => by simpa using T P 1
  have hlt : ∀ P : MvPolynomial J k,
      O.valuation (aeval u P) < 1 ↔ O₁.valuation (aeval w P) < 1 := fun P => by
    have h1 : (aeval u P)⁻¹ ∈ O ↔ (aeval w P)⁻¹ ∈ O₁ := by simpa using T 1 P
    rw [valuation_lt_one_iff_inverse_not_in_ring, valuation_lt_one_iff_inverse_not_in_ring, morphism_evaluation_at_points P, h1]
  unfold valuation_ideal_condition Over at hc ⊢
  refine ⟨fun a => ?_, fun i => ?_, fun P => ?_⟩
  · simpa using (hle (C a)).1 (by simpa using hc.1 a)
  · simpa using (hle (X (f i))).1 (by simpa using hc.2.1 i)
  · rw [hc.2.2 P, ← aeval_rename, ← aeval_rename]
    exact hlt _

omit [IsAlgClosed k] hS in
theorem dependence_preserved_under_valuation_correspondence {L L' J σ τ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : witt_ideal k u = witt_ideal k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (g : τ → J)
    (h : valuation_cover O₁ (adjoin k (Set.range (w ∘ f)) : IntermediateField k L)
      (adjoin k (Set.range (w ∘ g)) : IntermediateField k L)) :
    valuation_cover O (adjoin k (Set.range (u ∘ f)) : IntermediateField k L')
      (adjoin k (Set.range (u ∘ g)) : IntermediateField k L') := by
  intro a ha
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ a).1 ha
  obtain ⟨b, hb, ratio_le_sum_cross⟩ := h (aeval w (rename f P) / aeval w (rename f Q))
    ((IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P, Q, by simp [aeval_rename]⟩)
  obtain ⟨P', Q', rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ b).1 hb
  refine ⟨aeval (u ∘ g) P' / aeval (u ∘ g) Q',
    (IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P', Q', rfl⟩, ?_⟩
  have := (valuation_ratio_preserved_under_correspondence hq T (rename f P) (rename f Q) (rename g P') (rename g Q')).2
    (by simpa [aeval_rename] using ratio_le_sum_cross)
  simpa [aeval_rename] using this

theorem compatible_shift_sequences.shift_transfer {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y y' : ℤ → S.ι → Ω} {z z' : ℤ → S.ι → Ω'} (h : S.compatible_shift_sequences y y')
    (hz : S.is_shift_invariant_sequence z) (hz' : S.is_shift_invariant_sequence z') (c : ℤ)
    (hi : ∀ b, witt_ideal k (Sum.elim (z b) (z' b)) = witt_ideal k (Sum.elim (y (b + c)) (y' (b + c)))) : S.compatible_shift_sequences z z' := by
  obtain ⟨C, hC, hE⟩ := h.exact
  refine ⟨hz, hz', ?_, C, hC, ?_⟩
  · obtain ⟨a, ha⟩ := h.meet
    refine ⟨a - c, funext fun i => ?_⟩
    have hmem : (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (S.ι ⊕ S.ι) k) ∈
        witt_ideal k (Sum.elim (z (a - c)) (z' (a - c))) := by
      rw [hi, sub_add_cancel]
      simp [witt_ideal, RingHom.mem_ker, ha]
    simpa [witt_ideal, RingHom.mem_ker, sub_eq_zero] using hmem
  · intro b O D D' hD hc hc' hf hf'
    obtain ⟨O₁, T⟩ := exists_corresponding_valuation_subring (Sum.elim (z b) (z' b))
      (Sum.elim (y (b + c)) (y' (b + c))) (hi b) O
    have h₁ := ideal_membership_preserved_under_correspondence (hi b) T Sum.inl D hc
    have h₂ := ideal_membership_preserved_under_correspondence (hi b) T Sum.inr D' hc'
    obtain ⟨e₁, e₂⟩ := hE (b + c) O₁ D D' hD h₁ h₂ hf hf'
    exact ⟨dependence_preserved_under_valuation_correspondence (hi b) T Sum.inr Sum.inl e₁, dependence_preserved_under_valuation_correspondence (hi b) T Sum.inl Sum.inr e₂⟩

end
end reduction_valuation_roth.geometric_setup_reduction_valuation_roth

namespace reduction_valuation_roth.graded_system
variable {k : Type} [Field k] [IsAlgClosed k] (S : graded_system k) {D : Ideal S.R}
theorem bind1_preserves_homogeneity_homogeneous_scaling_prime_ideals {σ : Type} {d : ℕ} (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) {P : MvPolynomial σ k} {m : ℕ} (hP : P.IsHomogeneous m) :
    (MvPolynomial.bind₁ F P).IsHomogeneous (d * m) :=
  hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C _ r) hF

theorem homogeneous_component_bind1_commutes {σ : Type} {d : ℕ} (hd : 0 < d) (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) (P : MvPolynomial σ k) (m : ℕ) :
    MvPolynomial.homogeneousComponent (d * m) (MvPolynomial.bind₁ F P) =
      MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent m P) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  have h : ∀ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.homogeneousComponent (d * m)
          (MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P)) =
        if m = i then MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P) else 0 := by
    intro i _
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2
      (bind1_preserves_homogeneity_homogeneous_scaling_prime_ideals F hF (MvPolynomial.homogeneousComponent_isHomogeneous i P)))]
    by_cases hmi : m = i
    · simp [hmi]
    · have kernel_nonzero : d * m ≠ d * i := fun h => hmi (Nat.eq_of_mul_eq_mul_left hd h)
      simp [hmi, kernel_nonzero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    rw [Finset.mem_range, not_lt] at hm
    omega

theorem prime_ideal_contains_homogeneous_element {σ : Type} (A : Ideal (MvPolynomial σ k)) (hA : A.IsPrime) :
    ∃ E : Ideal (MvPolynomial σ k), E.IsPrime ∧ E ≤ A ∧ Hom E ∧
      ∀ (P : MvPolynomial σ k) (m : ℕ), P.IsHomogeneous m → P ∈ A → P ∈ E := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  refine ⟨(A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).toIdeal,
    hA.homogeneousCore, A.toIdeal_homogeneousCore_le _, ?_, ?_⟩
  · intro P hP m
    have h1 := (A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).isHomogeneous m hP
    have h2 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) P m :
        MvPolynomial σ k) = MvPolynomial.homogeneousComponent m P :=
      MvPolynomial.decomposition.decompose'_apply P m
    rwa [h2] at h1
  · intro P m hP shift_span_pair_third
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hP⟩ shift_span_pair_third

theorem integral_dependence_relation_homogeneous_scaling_prime_ideals (P : S.R) : ∃ (N : ℕ) (a : ℕ → S.R),
    P ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * P ^ j ∈ S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.togeometric_setup_reduction_valuation_roth.gen_from_step_converse
  have h_main_implication_7 : S.is_pull_family y := hy.ge
  have hint := S.togeometric_setup_reduction_valuation_roth.integral_element_under_transform h_main_implication_7
  have hx : IsIntegral (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y))) (MvPolynomial.aeval y P) := by
    have hle : Algebra.adjoin k (Set.range y) ≤
        (integralClosure (Algebra.adjoin k (Set.range (S.primrec_fst_of_tuple y))) Ω).restrictScalars k :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hint i)
    have hmem : MvPolynomial.aeval y P ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩
    exact hle hmem
  obtain ⟨p, pm_intertwining_2, hp⟩ := hx
  have hc : ∀ j, ∃ a : S.R,
      MvPolynomial.aeval y (MvPolynomial.bind₁ S.F a) = ((p.coeff j : _) : Ω) := by
    intro j
    have hj : ((p.coeff j : _) : Ω) ∈ (MvPolynomial.aeval (R := k) (S.primrec_fst_of_tuple y)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨a, ha⟩ := hj
    exact ⟨a, by rw [MvPolynomial.aeval_bind₁]; exact ha⟩
  choose a ha using hc
  refine ⟨p.natDegree, a, ?_⟩
  rw [← hy]
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp only [map_add, map_sum, map_mul, map_pow, ha]
  rw [pm_intertwining_2.as_sum] at hp
  simpa [Polynomial.eval₂_finsetSum] using hp

theorem prime_ideal_minimality {E : Ideal S.R} (hE : E.IsPrime) (hI : S.I ≤ E) (h_one_le_pow_6 : E ≤ D)
    (hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E) : D ≤ E := by
  intro x hx
  by_contra hxE
  obtain ⟨N, a, hN⟩ := integral_dependence_relation_homogeneous_scaling_prime_ideals S x
  have key : ∀ (N : ℕ) (a : ℕ → S.R),
      x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * x ^ j ∈ E → False := by
    intro N
    induction N with
    | zero =>
      intro a h
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
      exact hE.ne_top ((Ideal.eq_top_iff_one _).2 h)
    | succ N ih =>
      intro a h
      have hsplit : x ^ (N + 1) + ∑ j ∈ Finset.range (N + 1),
          MvPolynomial.bind₁ S.F (a j) * x ^ j =
          x * (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) +
            MvPolynomial.bind₁ S.F (a 0) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        have e : ∀ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ (j + 1) =
            x * (MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) := fun j _ => by ring
        rw [Finset.sum_congr rfl e]
        ring
      rw [hsplit] at h
      have bind_in_domain : MvPolynomial.bind₁ S.F (a 0) ∈ D := by
        have h1 := D.sub_mem (h_one_le_pow_6 h) (D.mul_mem_right
          (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) hx)
        simpa using h1
      have h1 := E.sub_mem h (hc _ bind_in_domain)
      simp only [add_sub_cancel_right] at h1
      rcases hE.mem_or_mem h1 with h2 | h2
      · exact hxE h2
      · exact ih (fun j => a (j + 1)) h2
  exact key N a (hI hN)

theorem hom_equiv_pushout (h : D.IsPrime) (h' : S.I ≤ D) : Hom (S.push D) ↔ Hom D := by
  have hd : 0 < S.d := by have := S.two_le; omega
  constructor
  · intro hQ
    obtain ⟨E, hE, h_one_le_pow_6, h_homogeneous, h_eval_in_a_2⟩ := prime_ideal_contains_homogeneous_element D h
    have hsum : ∀ P : S.R, (∀ m, MvPolynomial.homogeneousComponent m P ∈ E) → P ∈ E :=
      fun P hP => by
        rw [← MvPolynomial.sum_homogeneousComponent P]
        exact E.sum_mem fun m _ => hP m
    have hIE : S.I ≤ E := fun P hP => hsum P fun m =>
      h_eval_in_a_2 _ m (MvPolynomial.homogeneousComponent_isHomogeneous m P) (h' (S.hom P hP m))
    have hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E := by
      intro P hP
      have hPQ : P ∈ S.push D := hP
      rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
      exact E.sum_mem fun m _ => h_eval_in_a_2 _ (S.d * m)
        (bind1_preserves_homogeneity_homogeneous_scaling_prime_ideals S.F S.map_field_element (MvPolynomial.homogeneousComponent_isHomogeneous m P))
        (hQ P hPQ m)
    have hDE := prime_ideal_minimality S hE hIE h_one_le_pow_6 hc
    intro P hP m
    exact h_one_le_pow_6 (h_homogeneous P (hDE hP) m)
  · intro hD P hP m
    show MvPolynomial.bind₁ S.F (MvPolynomial.homogeneousComponent m P) ∈ D
    rw [← homogeneous_component_bind1_commutes hd S.F S.map_field_element]
    exact hD _ hP _
theorem trdeg_quotient_lt {κ A : Type} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    [Algebra.FiniteType κ A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    Algebra.trdeg κ (A ⧸ P) < Algebra.trdeg κ A := by
  classical
  have hft : Algebra.FiniteType κ (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (A ⧸ P)
  have hfin : Algebra.trdeg κ (A ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hcard : Cardinal.mk s = Algebra.trdeg κ (A ⧸ P) := by
    simpa using hs.lift_cardinalMk_eq_trdeg
  have hsfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard ▸ hfin)
  have : Finite s := hsfin.to_subtype
  have hx : ∀ a : s, ∃ b : A, Ideal.Quotient.mk P b = a := fun a => Ideal.Quotient.mk_surjective _
  choose x hx using hx
  have hcomp : (Ideal.Quotient.mkₐ κ P) ∘ x = ((↑) : s → A ⧸ P) := funext fun a => hx a
  have hind : AlgebraicIndependent κ x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ κ P) (by rw [hcomp]; exact hs.1)
  by_contra hle
  rw [not_lt] at hle
  have hb : IsTranscendenceBasis κ x :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (hle.trans hcard.ge)
  have := hb.isAlgebraic
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have kernel_nonzero : P.under (Algebra.adjoin κ (Set.range x)) ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem hp0 hpP (Algebra.IsAlgebraic.isAlgebraic p)
  obtain ⟨b, h_poly_eval, corollary_Q⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  have bound_le_t : (b : A) ∈ (MvPolynomial.aeval (R := κ) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
  obtain ⟨f, hf⟩ := bound_le_t
  change MvPolynomial.aeval x f = (b : A) at hf
  have main_conjunction_third_group_holds : MvPolynomial.aeval ((Ideal.Quotient.mkₐ κ P) ∘ x) f = 0 := by
    rw [show ((Ideal.Quotient.mkₐ κ P) ∘ x) = fun i => Ideal.Quotient.mkₐ κ P (x i) from rfl,
      ← MvPolynomial.comp_aeval_apply, hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_poly_eval
  rw [hcomp] at main_conjunction_third_group_holds
  have rational_in_zmultiples_implies_zero : f = 0 := hs.1 (by rw [main_conjunction_third_group_holds, map_zero])
  apply corollary_Q
  apply Subtype.ext
  simp [← hf, rational_in_zmultiples_implies_zero]

theorem trdeg_mvpoly_quotient_strict_antitone {κ σ : Type} [Field κ] [Finite σ] {P Q : Ideal (MvPolynomial σ κ)}
    [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    Algebra.trdeg κ (MvPolynomial σ κ ⧸ Q) < Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  classical
  have hft : Algebra.FiniteType κ (MvPolynomial σ κ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  have hprime : (Q.map (Ideal.Quotient.mkₐ κ P)).IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mkₐ_surjective κ P)
      (by show RingHom.ker (Ideal.Quotient.mk P) ≤ Q; rw [Ideal.mk_ker]; exact h.le)
  obtain ⟨q, h_mem_3, neg_j_tau_product⟩ := SetLike.exists_of_lt h
  have hbot : Q.map (Ideal.Quotient.mkₐ κ P) ≠ ⊥ := by
    intro hq
    have : Ideal.Quotient.mkₐ κ P q ∈ Q.map (Ideal.Quotient.mkₐ κ P) := Ideal.mem_map_of_mem _ h_mem_3
    rw [hq, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact neg_j_tau_product this
  have := trdeg_quotient_lt (κ := κ) (Q.map (Ideal.Quotient.mkₐ κ P)) hbot
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ κ h.le).trdeg_eq] at this


theorem homogeneous_element_in_hom (h : S.is_good_prime D) {g : S.R} {m : ℕ} (hg : g.IsHomogeneous m) (hI : g ∉ S.I) (hD : g ∈ D) : Hom D := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := S.ι) (R := k)
  obtain ⟨h_prime_2, hID, h_diff_det⟩ := h
  have h_frobenius_defect_eq : ∀ (r : S.R) (i : ℕ),
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule S.ι k) r i : S.R) =
        MvPolynomial.homogeneousComponent i r :=
    fun r i => MvPolynomial.decomposition.decompose'_apply r i
  have h_remaining_2 : S.I.IsHomogeneous (MvPolynomial.homogeneousSubmodule S.ι k) := by
    intro i r hr
    rw [h_frobenius_defect_eq]
    exact S.hom r hr i
  set C := (D.homogeneousCore (MvPolynomial.homogeneousSubmodule S.ι k)).toIdeal with h_c_def_3
  have h_aeval_eq_4 : C.IsPrime := h_prime_2.homogeneousCore
  have destructured_hyp : S.I ≤ C := by
    have := Ideal.homogeneousCore_mono (MvPolynomial.homogeneousSubmodule S.ι k) hID
    rw [← h_remaining_2.toIdeal_homogeneousCore_eq_self]
    exact this
  have g_plus_two_le_error : g ∈ C :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule m g).mpr hg⟩ hD
  have hCD : C ≤ D := Ideal.toIdeal_homogeneousCore_le _ D
  have h_complexity_eq : C = D := by
    by_contra kernel_nonzero
    have h_valuation_bound_13 : C < D := lt_of_le_of_ne hCD kernel_nonzero
    have h_max_lt : S.I < C := lt_of_le_of_ne destructured_hyp (fun he => hI (he ▸ g_plus_two_le_error))
    have := S.prime
    have h1 := trdeg_mvpoly_quotient_strict_antitone h_valuation_bound_13
    have h2 := trdeg_mvpoly_quotient_strict_antitone h_max_lt
    obtain ⟨K, _, _, _, z, hz⟩ := reduction_valuation_roth.D.evaluation_2 (k := k) S.prime
    have h_main_implication_7 : S.is_pull_family z := hz.ge
    have hgen := (S.togeometric_setup_reduction_valuation_roth.spanning_set_iff_vanishing h_main_implication_7).mp hz
    rw [reduction_valuation_roth.D.eq_trdeg_quotient, hz] at hgen
    rw [hgen] at h2
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp (h2.trans Cardinal.natCast_lt_aleph0)
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (h1.trans (hb ▸ Cardinal.natCast_lt_aleph0))
    rw [ha, hb] at h1
    rw [hb] at h2
    rw [ha] at h_diff_det
    have e1 : a < b := by exact_mod_cast h1
    have e2 : b < S.n := by exact_mod_cast h2
    have phi_preserves_sum_condition : a + 1 = S.n := by exact_mod_cast h_diff_det
    omega
  intro P hP i
  have := ((Ideal.IsHomogeneous.iff_eq _ D).mpr h_complexity_eq) i hP
  rwa [h_frobenius_defect_eq] at this
open MvPolynomial in
theorem bind_homogeneous_scaling {K ι : Type} [Field K] (a : K) {Q : MvPolynomial ι K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) : bind₁ (fun i => C a * X i) Q = C (a ^ m) * Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have total_coeff_degree : s.degree = m := by
    have := hQ (mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [bind₁_monomial, monomial_eq, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, total_coeff_degree, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    mul_comm (Q.coeff s)]

open MvPolynomial in
theorem bind_decomposition {K ι : Type} [Field K] (a : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (a ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    bind_homogeneous_scaling a (homogeneousComponent_isHomogeneous j P)

open MvPolynomial in
theorem bind_composition {K ι : Type} [Field K] (a b : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) (bind₁ (fun i => C b * X i) P) =
      bind₁ (fun i => C (a * b) * X i) P := by
  rw [bind₁_bind₁]
  refine congrArg (fun f => bind₁ f P) (funext fun i => ?_)
  simp only [map_mul, bind₁_C_right, bind₁_X_right]
  ring

open MvPolynomial in
theorem bind_identity {K ι : Type} [Field K] (P : MvPolynomial ι K) :
    bind₁ (fun i => C (1 : K) * X i) P = P := by
  simp only [map_one, one_mul]
  exact congrArg (fun f : MvPolynomial ι K →ₐ[K] MvPolynomial ι K => f P) bind₁_X_left

open MvPolynomial in
theorem aeval_bind_commute_homogeneous_scaling_prime_ideals {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω)
    (P : MvPolynomial ι K) :
    aeval y (bind₁ (fun i => C a * X i) P) = aeval (fun i => algebraMap K Ω a * y i) P := by
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun i => ?_)
  simp

omit [IsAlgClosed k] in
open MvPolynomial in
theorem bind_preserves_ideal (S : graded_system k) (a : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C a * X i) P ∈ S.I := by
  rw [bind_decomposition]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem comap_bind_nonzero_eq_self (S : graded_system k) {a : k} (ha : a ≠ 0) :
    S.I.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R) = S.I := by
  ext P
  rw [Ideal.mem_comap]
  refine ⟨fun h => ?_, bind_preserves_ideal S a⟩
  have := bind_preserves_ideal S a⁻¹ h
  rwa [bind_composition, inv_mul_cancel₀ ha, bind_identity] at this

open MvPolynomial in
theorem zero_locus_comap_bind {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω) :
    witt_ideal K (fun i => algebraMap K Ω a * y i) =
      (witt_ideal K y).comap (bind₁ (fun i => C a * X i) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
  ext P
  simp only [witt_ideal, RingHom.mem_ker, Ideal.mem_comap, aeval_bind_commute_homogeneous_scaling_prime_ideals]

omit [IsAlgClosed k] in
theorem nonvanishing_preserved_under_scaling (S : graded_system k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) {w : S.ι → Ω}
    (h : S.is_pull_family w) : S.is_pull_family (fun i => algebraMap k Ω a * w i) := by
  intro P hP
  show P ∈ witt_ideal k (fun i => algebraMap k Ω a * w i)
  rw [zero_locus_comap_bind, Ideal.mem_comap]
  exact h (bind_preserves_ideal S a hP)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem iterated_map_scaling_formula (S : graded_system k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (w : S.ι → Ω) :
    S.primrec_fst_of_tuple (fun i => algebraMap k Ω a * w i) = fun i => algebraMap k Ω (a ^ S.d) * S.primrec_fst_of_tuple w i := by
  funext i
  simp only [geometric_setup_reduction_valuation_roth.primrec_fst_of_tuple]
  rw [← aeval_bind_commute_homogeneous_scaling_prime_ideals, bind_homogeneous_scaling a (S.map_field_element i), map_mul, aeval_C]

omit [IsAlgClosed k] in
theorem iterated_map_scaling_power (S : graded_system k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (l : ℕ) (w : S.ι → Ω) :
    S.primrec_fst_of_tuple^[l] (fun i => algebraMap k Ω a * w i) =
      fun i => algebraMap k Ω (a ^ (S.d ^ l)) * S.primrec_fst_of_tuple^[l] w i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, iterated_map_scaling_formula, ← pow_mul,
      pow_succ]

omit [IsAlgClosed k] in
theorem scalar_mul_preserves_homogeneous_scaling_prime_ideals (S : graded_system k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k)
    (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) (y : S.ι → Ω) :
    (fun w i => algebraMap k Ω a * w i) '' S.of_target O l y ⊆
      S.of_target O l (fun i => algebraMap k Ω a * y i) := by
  rintro _ ⟨w, ⟨hw, happ, ratio_le_sum_cross⟩, rfl⟩
  refine ⟨nonvanishing_preserved_under_scaling S a hw, ?_, fun i => ?_⟩
  · rw [iterated_map_scaling_power, iterated_map_scaling_power, happ]
  · have hva : O.valuation (algebraMap k Ω a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO a)
    rw [← mul_sub, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hva) (ratio_le_sum_cross i)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem loc_preserved_under_scaling_comap (S : graded_system k) {a : k} (ha : a ≠ 0) {l e : ℕ} {D : Ideal S.R}
    (h : S.Loc l (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) e) : S.Loc l D e := by
  intro Ω _ _ _ y O hy hc
  have ha' : algebraMap k Ω a ≠ 0 := (map_ne_zero _).mpr ha
  have hy' : S.field_data (fun i => algebraMap k Ω a * y i) := by
    show witt_ideal k _ = S.I
    rw [zero_locus_comap_bind, show witt_ideal k y = S.I from hy, comap_bind_nonzero_eq_self S ha]
  have hc' : valuation_ideal_condition O (fun i => algebraMap k Ω a * y i)
      (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) :=
    ⟨hc.1, fun i => O.mul_mem _ _ (hc.1 a) (hc.2.1 i), fun P => by
      rw [Ideal.mem_comap, hc.2.2, aeval_bind_commute_homogeneous_scaling_prime_ideals]⟩
  have h_rk_apply : (fun i => algebraMap k Ω a⁻¹ * (algebraMap k Ω a * y i)) = y := by
    funext i
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have h_set_eq_singleton : S.of_target O l (fun i => algebraMap k Ω a * y i) =
      (fun w i => algebraMap k Ω a * w i) '' S.of_target O l y := by
    refine Set.Subset.antisymm (fun w' hw' => ?_) (scalar_mul_preserves_homogeneous_scaling_prime_ideals S a O hc.1 l y)
    have := scalar_mul_preserves_homogeneous_scaling_prime_ideals S a⁻¹ O hc.1 l _ ⟨w', hw', rfl⟩
    rw [h_rk_apply] at this
    refine ⟨_, this, ?_⟩
    funext i
    show algebraMap k Ω a * (algebraMap k Ω a⁻¹ * w' i) = w' i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hinj : Function.Injective (fun (w : S.ι → Ω) i => algebraMap k Ω a * w i) := by
    intro w w' hww
    funext i
    exact mul_left_cancel₀ ha' (congrFun hww i)
  rw [← h Ω _ O hy' hc', h_set_eq_singleton, Set.ncard_image_of_injective _ hinj]

omit [IsAlgClosed k] in
open MvPolynomial in
theorem preserved_under_scaling_comap (S : graded_system k) {a : k} (ha : a ≠ 0) {D : Ideal S.R} (h : S.is_good_prime D) :
    S.is_good_prime (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) := by
  have := h.1
  set σ : S.R →ₐ[k] S.R := bind₁ (fun i => C a * X i)
  set τ : S.R →ₐ[k] S.R := bind₁ (fun i => C a⁻¹ * X i)
  have hσ : Function.Surjective σ := fun P => ⟨τ P, by
    simp only [σ, τ]; rw [bind_composition, mul_inv_cancel₀ ha, bind_identity]⟩
  have hτ : Function.Surjective τ := fun P => ⟨σ P, by
    simp only [σ, τ]; rw [bind_composition, inv_mul_cancel₀ ha, bind_identity]⟩
  have hle : D ≤ (D.comap σ).comap τ := fun P hP => by
    simp only [Ideal.mem_comap, σ, τ]
    rwa [bind_composition, mul_inv_cancel₀ ha, bind_identity]
  have surj : ∀ {I : Ideal S.R} (J : Ideal S.R) (f : S.R →ₐ[k] S.R) (hf : Function.Surjective f)
      (H : I ≤ J.comap f), Function.Surjective (Ideal.quotientMapₐ J f H) := by
    intro I J f hf H x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := hf b
    exact ⟨Ideal.Quotient.mk I c, rfl⟩
  refine ⟨Ideal.comap_isPrime _ _,
    fun P hP => Ideal.mem_comap.mpr (h.2.1 (bind_preserves_ideal S a hP)), ?_⟩
  rw [← h.2.2]
  congr 1
  exact le_antisymm (trdeg_le_of_surjective _ (surj _ τ hτ hle))
    (trdeg_le_of_surjective _ (surj D σ hσ le_rfl))

theorem fixed_point_of_finite_orbit {K β : Type} [Field K] [IsAlgClosed K] (T : Set β) (hT : T.Finite)
    (act : K → β → β) (hmul : ∀ a b x, act a (act b x) = act (a * b) x) (house_one_le_one_house_function_and_theta_polynomials : ∀ x, act 1 x = x)
    (x : β) (hx : ∀ a, a ≠ 0 → act a x ∈ T) (a : K) (ha : a ≠ 0) : act a x = x := by
  classical
  set N := hT.toFinset.card
  have affine_transform : ∀ μ : K, μ ≠ 0 → ∀ i j, i < j → j ≤ N → act (μ ^ i) x = act (μ ^ j) x →
      act (μ ^ N.factorial) x = x := by
    intro μ hμ i j hij hj he
    have hp : act (μ ^ (j - i)) x = x := by
      have h1 := congrArg (act (μ⁻¹ ^ i)) he
      rw [hmul, hmul, ← mul_pow, inv_mul_cancel₀ hμ, one_pow, house_one_le_one_house_function_and_theta_polynomials] at h1
      have e : μ ^ (j - i) = μ⁻¹ ^ i * μ ^ j := by rw [pow_sub₀ _ hμ hij.le, inv_pow, mul_comm]
      rw [e]
      exact h1.symm
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (le_trans (Nat.sub_le j i) hj)
    rw [hq]
    clear hq
    induction q with
    | zero => simp [house_one_le_one_house_function_and_theta_polynomials]
    | succ q ih => rw [Nat.mul_succ, pow_add, ← hmul, hp, ih]
  have key : ∀ μ : K, μ ≠ 0 → act (μ ^ N.factorial) x = x := by
    intro μ hμ
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := hT.toFinset) (by simp [N]) (f := fun j => act (μ ^ j) x)
      (fun j _ => by simpa using hx _ (pow_ne_zero j hμ))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact affine_transform μ hμ i j hlt (by omega) he
    · exact affine_transform μ hμ j i hlt (by omega) he.symm
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.factorial_pos N)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact ha (by rw [← hμ, zero_pow (Nat.factorial_pos N).ne'])
  rw [← hμ]
  exact key μ hμ0
theorem hom_from_and (hS : S.chain_and_tails_property) (h : S.is_good_prime D) (hc : S.not_locally_trivial D) : Hom D := by
  classical
  have hfix : ∀ a : k, a ≠ 0 →
      D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) = D :=
    fixed_point_of_finite_orbit _ (S.special_primes_are_finite hS)
      (fun a D' => D'.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R))
      (fun a b D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [bind_composition, mul_comm])
      (fun D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [bind_identity])
      D (fun a ha => ⟨preserved_under_scaling_comap S ha h, fun hl => hc (loc_preserved_under_scaling_comap S ha hl)⟩)
  intro P hP m
  have := h.1
  let Q : Polynomial (S.R ⧸ D) := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial j (Ideal.Quotient.mk D (MvPolynomial.homogeneousComponent j P))
  let h_coeff_9 : k →+* S.R ⧸ D := (Ideal.Quotient.mk D).comp MvPolynomial.C
  have bounded_integral_power_and_root : ∀ a : k, a ≠ 0 → Q.IsRoot (h_coeff_9 a) := by
    intro a ha
    have h1 : MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) P ∈ D := by
      have : P ∈ D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) := (hfix a ha).symm ▸ hP
      exact Ideal.mem_comap.mp this
    rw [bind_decomposition] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_monomial, map_mul, map_pow, h_coeff_9, RingHom.comp_apply]
    ring
  have hinf : Set.Infinite {x | Q.IsRoot x} := by
    have h0 : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton 0).infinite_compl
    refine Set.Infinite.mono ?_ (h0.image h_coeff_9.injective.injOn)
    rintro _ ⟨a, ha, rfl⟩
    exact bounded_integral_power_and_root a ha
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hinf
  by_cases hm : m ≤ P.totalDegree
  · have h3 := congrArg (fun q : Polynomial (S.R ⧸ D) => q.coeff m) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', Finset.mem_range] at h3
    split_ifs at h3 with hlt
    · exact Ideal.Quotient.eq_zero_iff_mem.mp h3
    · omega
  · rw [MvPolynomial.homogeneousComponent_eq_zero m P (by omega)]
    exact D.zero_mem
open MvPolynomial in
theorem bind1_scaling_homogeneous {ι : Type} {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m)
    (c : k) : bind₁ (fun i => C c * X i) P = C (c ^ m) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [bind₁_monomial]
  have total_coeff_degree : ∑ i ∈ s.support, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl (fun i _ => mul_pow (C c) (X i) (s i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree, monomial_eq, Finsupp.prod, ← map_pow]
  ring

open MvPolynomial in
theorem bind1_scaling_decomposition {ι : Type} (P : MvPolynomial ι k) (c : k) :
    bind₁ (fun i => C c * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (c ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    bind1_scaling_homogeneous (homogeneousComponent_isHomogeneous j P) c

open MvPolynomial in
theorem hom_from_infinite_scaling_invariance {ι : Type} (J : Ideal (MvPolynomial ι k)) (U : Set k)
    (hU : U.Infinite) (h : ∀ c ∈ U, ∀ P ∈ J, bind₁ (fun i => C c * X i) P ∈ J) : Hom J := by
  intro P hP m
  by_cases hm : m < P.totalDegree + 1
  swap
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    exact J.zero_mem
  by_contra hn
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hq : q (homogeneousComponent m P) ≠ 0 := by
    simpa [q, Ideal.Quotient.eq_zero_iff_mem] using hn
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (MvPolynomial ι k ⧸ J),
      f (q (homogeneousComponent m P)) ≠ 0 := by
    by_contra H
    push Not at H
    exact hq ((Module.forall_dual_apply_eq_zero_iff k _).mp H)
  let Q : Polynomial k := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (f (q (homogeneousComponent j P))) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hU.mono fun c hc => ?_
    have h1 := h c hc P hP
    rw [bind1_scaling_decomposition] at h1
    have h2 : f (q (∑ j ∈ Finset.range (P.totalDegree + 1),
        C (c ^ j) * homogeneousComponent j P)) = 0 := by
      have : q (∑ j ∈ Finset.range (P.totalDegree + 1),
          C (c ^ j) * homogeneousComponent j P) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h1
      rw [this, map_zero]
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Q, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul', map_smul, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun R => Polynomial.coeff R m) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simp only [Finset.mem_range, hm, if_true] at hc
  exact hf hc

open MvPolynomial in
theorem scaling_preserves_ideal_S_I (c : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C c * X i) P ∈ S.I := by
  rw [bind1_scaling_decomposition]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

open MvPolynomial in
theorem bind1_scaling_compatibility (c : k) :
    (bind₁ (fun i => C c * X i) : S.R →ₐ[k] S.R).comp (bind₁ S.F) =
      (bind₁ S.F).comp (bind₁ (fun i => C (c ^ S.d) * X i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, bind₁_X_right, map_mul, algHom_C, algebraMap_eq]
  exact bind1_scaling_homogeneous (S.map_field_element i) c

open MvPolynomial in
theorem push_comap_scaling_commute (c : k) (J : Ideal S.R) :
    S.push (J.comap (bind₁ fun i => C c * X i)) =
      (S.push J).comap (bind₁ fun i => C (c ^ S.d) * X i) := by
  ext P
  simp only [geometric_setup_reduction_valuation_roth.push, Ideal.mem_comap]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, bind1_scaling_compatibility]

open MvPolynomial in
theorem iterated_push_comap_scaling (c : k) (J : Ideal S.R) (j : ℕ) :
    S.push^[j] (J.comap (bind₁ fun i => C c * X i)) =
      (S.push^[j] J).comap (bind₁ fun i => C (c ^ S.d ^ j) * X i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, push_comap_scaling_commute,
      ← pow_mul, ← pow_succ]

theorem push_preserves_prime_above_I {J : Ideal S.R} (left_kernel_of_one_minus_eps : J.IsPrime) (hI : S.I ≤ J) :
    (S.push J).IsPrime ∧ S.I ≤ S.push J := by
  refine ⟨Ideal.IsPrime.comap _, fun P hP => ?_⟩
  exact hI (S.maps P hP)

theorem iterated_push_preserves_prime_above_I {J : Ideal S.R} (left_kernel_of_one_minus_eps : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    (S.push^[j] J).IsPrime ∧ S.I ≤ S.push^[j] J := by
  induction j with
  | zero => exact ⟨left_kernel_of_one_minus_eps, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact @push_preserves_prime_above_I _ _ _ S _ ih.1 ih.2

theorem invariant_under_iterated_push {J : Ideal S.R} (left_kernel_of_one_minus_eps : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    S.is_good_prime (S.push^[j] J) ↔ S.is_good_prime J := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.togeometric_setup_reduction_valuation_roth.push_preserves_for_prime_containing_I (iterated_push_preserves_prime_above_I S left_kernel_of_one_minus_eps hI j).1
      (iterated_push_preserves_prime_above_I S left_kernel_of_one_minus_eps hI j).2, ih]

theorem adjoin_relfinrank_positive {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (hy : S.is_pull_family y) :
    0 < (IntermediateField.adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.subfield_gen y) := by
  set A := IntermediateField.adjoin k (Set.range fun i => y (.inl i))
  have hAB : A ≤ S.subfield_gen y := IntermediateField.adjoin.mono _ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩)
  have hmem : ∀ a, y (.inl a) ∈ A := fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  let φ : MvPolynomial (Fin S.n) k →+* A :=
    (MvPolynomial.aeval fun a => (⟨y (.inl a), hmem a⟩ : A)).toRingHom
  have hint : ∀ x ∈ Set.range y, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    rcases i with a | j
    · exact (isIntegral_algebraMap (x := (⟨y (.inl a), hmem a⟩ : A)))
    · obtain ⟨χ, h_derivation_degree, hχ⟩ := S.integral j
      refine ⟨χ.map φ, h_derivation_degree.map φ, ?_⟩
      have h0 := hy hχ
      simp only [witt_ideal, RingHom.mem_ker] at h0
      rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
      have hφ : ((MvPolynomial.aeval y : MvPolynomial S.ι k →ₐ[k] Ω) :
          MvPolynomial S.ι k →+* Ω).comp
          (MvPolynomial.rename Sum.inl).toRingHom = (algebraMap A Ω).comp φ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [φ]
        · intro a
          simp [φ]
      rw [hφ] at h0
      rw [Polynomial.eval₂_map]
      simpa using h0
  have hfin : FiniteDimensional A (IntermediateField.adjoin A (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.extendScalars hAB ≤ IntermediateField.adjoin A (Set.range y) := by
    rw [IntermediateField.extendScalars_le_iff]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin A (Set.range y) hx
  have : FiniteDimensional A (IntermediateField.extendScalars hAB) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  rw [IntermediateField.relfinrank_eq_finrank_of_le hAB]
  exact Module.finrank_pos

theorem degree_nonzero_homogeneous_scaling_prime_ideals (hS : S.chain_and_tails_property) : (S.d : k) ≠ 0 := by
  intro h0
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.togeometric_setup_reduction_valuation_roth.gen_from_step_converse
  have hpd : ringChar k ∣ S.d := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h0
  have hd := S.two_le
  have hp0 : ringChar k ≠ 0 := fun hp => by
    rw [hp, zero_dvd_iff] at hpd
    omega
  have hpr : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
  have ht := hS (ringChar k) hpr (ringChar.Nat.cast_ringChar) Ω y hy
  have hpos := adjoin_relfinrank_positive S (le_of_eq hy.symm)
  have hn := S.pos
  have h1 : ringChar k ≤ S.d ^ S.n :=
    le_trans (Nat.le_of_dvd (by omega) hpd) (Nat.le_self_pow (by omega) _)
  nlinarith

theorem roots_bound_by_card (N : ℕ) (hN : (N : k) ≠ 0) (U : Set k) (hU : U.Finite)
    (h : ∀ c : k, c ^ N = 1 → c ∈ U) : N ≤ U.ncard := by
  have hsep : (Polynomial.X ^ N - Polynomial.C (1 : k)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 hN one_ne_zero
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [Polynomial.natDegree_X_pow_sub_C] at hcard
  have hsub : (Polynomial.X ^ N - Polynomial.C (1 : k)).rootSet k ⊆ U := by
    intro c hc
    rw [Polynomial.mem_rootSet] at hc
    apply h
    simpa [sub_eq_zero] using hc.2
  have := Set.ncard_le_ncard hsub hU
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard] at this
  exact this

theorem hom_of_conditions (hS : S.chain_and_tails_property) (h : S.is_good_prime D) (hc : S.finite_preimage_x D) : Hom D := by
  obtain ⟨π, hπ, hu⟩ := (S.togeometric_setup_reduction_valuation_roth.push_periodicity_characterization h).mp hc
  have hfix : S.push^[π] D = D := (hu D h).mpr rfl
  have huniq : ∀ m, ∀ X, S.is_good_prime X → S.push^[π * m] X = D → X = D := by
    intro m
    induction m with
    | zero => intro X _ hX; simpa using hX
    | succ m ih =>
      intro X hX hXD
      have hY : S.is_good_prime (S.push^[π * m] X) :=
        (invariant_under_iterated_push S hX.1 hX.2.1 _).mpr hX
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply] at hXD
      exact ih X hX ((hu _ hY).mp hXD)
  have hdk := degree_nonzero_homogeneous_scaling_prime_ideals S hS
  let U : Set k := {c | ∃ m, c ^ S.d ^ (π * m) = 1}
  apply hom_from_infinite_scaling_invariance D U
  · intro hfin
    have hd := S.two_le
    have hle := roots_bound_by_card (S.d ^ (π * (U.ncard + 1))) (by exact_mod_cast pow_ne_zero _ hdk) U
      hfin (fun c hc => ⟨_, hc⟩)
    have h2 : U.ncard + 1 ≤ S.d ^ (π * (U.ncard + 1)) :=
      le_trans (Nat.lt_two_pow_self).le
        (le_trans (Nat.pow_le_pow_left hd _)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hπ)))
    omega
  · rintro c ⟨m, hm⟩ P hP
    have hX : (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
      have hpr :
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)).IsPrime :=
        Ideal.IsPrime.comap _ (hK := h.1)
      have hI : S.I ≤ D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i) :=
        fun Q hQ => h.2.1 (scaling_preserves_ideal_S_I S c hQ)
      have h_push_eq_2 : S.push^[π * m]
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
        rw [iterated_push_comap_scaling, hm, Function.iterate_mul, Function.iterate_fixed hfix]
        ext Q
        simp
      refine huniq m _ ?_ h_push_eq_2
      exact (invariant_under_iterated_push S hpr hI _).mp (h_push_eq_2 ▸ h)
    rw [← hX] at hP
    exact hP
theorem aeval_homogeneous_scaling_homogeneous_scaling_prime_ideals {ι K : Type} [Field K] [Algebra k K] {P : MvPolynomial ι k} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) :
    MvPolynomial.aeval (c • y) P = c ^ m * MvPolynomial.aeval y P := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem graded_ideal_scalar_multiple {K : Type} [Field K] [Algebra k K] {y : S.ι → K} (h : S.is_pull_family y) (c : K) :
    S.is_pull_family (c • y) := by
  classical
  intro P hP
  rw [reduction_valuation_roth.witt_ideal, RingHom.mem_ker, ← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [aeval_homogeneous_scaling_homogeneous_scaling_prime_ideals (MvPolynomial.homogeneousComponent_isHomogeneous i P)]
  have h2 := h (S.hom P hP i)
  rw [reduction_valuation_roth.witt_ideal, RingHom.mem_ker] at h2
  rw [h2, mul_zero]

theorem valuation_le_max_homogeneous_scaling_prime_ideals {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (i : ι) : O.valuation (y i) ≤ reduction_valuation_roth.value_group_of_family O y :=
  Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)

theorem valuation_aeval_homogeneous_bound_homogeneous_scaling_prime_ideals {ι Ω : Type} [Fintype ι] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : reduction_valuation_roth.Over k O) {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m) (y : ι → Ω) :
    O.valuation (MvPolynomial.aeval y P) ≤ reduction_valuation_roth.value_group_of_family O y ^ m := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod, hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  have h1 : O.valuation (algebraMap k Ω (P.coeff d)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (hO _)
  have h2 : ∏ i ∈ d.support, O.valuation (y i ^ d i) ≤ ∏ i ∈ d.support, reduction_valuation_roth.value_group_of_family O y ^ d i :=
    Finset.prod_le_prod fun i _ => by
      rw [map_pow]; exact pow_le_pow_left' (valuation_le_max_homogeneous_scaling_prime_ideals O y i) _
  calc _ ≤ 1 * ∏ i ∈ d.support, reduction_valuation_roth.value_group_of_family O y ^ d i := mul_le_mul' h1 h2
    _ = _ := one_mul _

theorem vanishing_on_inl_implies_zero {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.is_pull_family w)
    (h0 : ∀ i, w (.inl i) = 0) : w = 0 := by
  classical
  funext i
  rcases i with i | j
  · exact h0 i
  show w (.inr j) = 0
  by_contra hj
  obtain ⟨χ, hχ, chi_integral_property⟩ := S.integral j
  have pm_intertwining_2 : (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).Monic := hχ.map _
  have bounded_integral_power_and_root : ∀ c : K,
      (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).IsRoot (c * w (.inr j)) := by
    intro c
    have hc := graded_ideal_scalar_multiple S h c chi_integral_property
    rw [reduction_valuation_roth.witt_ideal, RingHom.mem_ker] at hc
    have hcomp : ((MvPolynomial.aeval (c • w)).toRingHom.comp
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom) =
        (algebraMap k K).comp MvPolynomial.constantCoeff := by
      refine RingHom.ext fun P => ?_
      have hz : (c • w) ∘ Sum.inl = (0 : Fin S.n → K) := funext fun i => by simp [h0]
      simp [MvPolynomial.aeval_rename, hz]
    have key := Polynomial.hom_eval₂ χ
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (MvPolynomial.aeval (c • w)).toRingHom (MvPolynomial.X (Sum.inr j))
    rw [hcomp] at key
    have e1 : (MvPolynomial.aeval (c • w)).toRingHom (χ.eval₂
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (MvPolynomial.X (Sum.inr j))) = 0 := hc
    have e2 : (MvPolynomial.aeval (R := k) (c • w)).toRingHom (MvPolynomial.X (Sum.inr j)) =
        c * w (.inr j) := by simp
    rw [e1, e2] at key
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact key.symm
  haveI : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  have hinj : Function.Injective fun c : K => c * w (.inr j) :=
    fun a b hab => mul_right_cancel₀ hj hab
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨c, rfl⟩; exact bounded_integral_power_and_root c)
    (Polynomial.finite_setOfPred_isRoot pm_intertwining_2.ne_zero)

theorem nonzero_has_nonzero_inl {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.is_pull_family w) (hw : w ≠ 0) :
    ∃ i, S.primrec_fst_of_tuple w (.inl i) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (.inl i) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hw (vanishing_on_inl_implies_zero S h hc)
  by_contra hc
  push_neg at hc
  let O' : ValuationSubring (RatFunc K) := (RatFunc.inftyValuation K).valuationSubring
  have hC : ∀ a : K, a ≠ 0 → RatFunc.inftyValuation K (algebraMap K (RatFunc K) a) = 1 :=
    fun a ha => by rw [RatFunc.algebraMap_eq_C]; exact RatFunc.inftyValuation.C K ha
  have h_comap_bound : reduction_valuation_roth.Over k O' := fun c => by
    rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply k K (RatFunc K)]
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact (hC _ ((map_ne_zero (algebraMap k K)).mpr hc0)).le
  let w' : S.ι → RatFunc K := (RatFunc.X : RatFunc K) • fun i => algebraMap K (RatFunc K) (w i)
  have hw' : S.is_pull_family w' := by
    refine graded_ideal_scalar_multiple S ?_ _
    intro P hP
    have := h hP
    rw [reduction_valuation_roth.witt_ideal, RingHom.mem_ker] at this ⊢
    rw [show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply, this, map_zero]
  have degree_bound_eq_3 := S.pole (RatFunc K) w' O' h_comap_bound hw'
  have hl : reduction_valuation_roth.value_group_of_family O' (fun i => MvPolynomial.aeval w' (S.F (.inl i))) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    show O'.valuation (MvPolynomial.aeval ((RatFunc.X : RatFunc K) •
      fun i => algebraMap K (RatFunc K) (w i)) (S.F (.inl i))) ≤ 1
    rw [aeval_homogeneous_scaling_homogeneous_scaling_prime_ideals (S.map_field_element _),
      show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply]
    have : MvPolynomial.aeval w (S.F (.inl i)) = 0 := hc i
    rw [this, map_zero, mul_zero, map_zero]
    exact zero_le'
  have hr : 1 < O'.valuation (w' (.inl i₀)) := by
    rw [← not_le, O'.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
    simp only [w', Pi.smul_apply, smul_eq_mul, map_mul, RatFunc.inftyValuation.X, hC _ hi₀, mul_one]
    simp
  have hr' : 1 < reduction_valuation_roth.value_group_of_family O' fun i => w' (.inl i) :=
    hr.trans_le (valuation_le_max_homogeneous_scaling_prime_ideals O' (fun i => w' (.inl i)) i₀)
  rw [max_eq_left hl, max_eq_right hr'.le] at degree_bound_eq_3
  exact (one_lt_pow' hr' (by have := S.two_le; omega)).ne degree_bound_eq_3

theorem exists_field_with_valuation_kernel {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : reduction_valuation_roth.Over k O) (z : ι → Ω) (hz : ∀ i, z i ∈ O) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : ι → κ), ∀ P : MvPolynomial ι k,
      MvPolynomial.aeval w P = 0 ↔ O.valuation (MvPolynomial.aeval z P) < 1 := by
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let r : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra k (IsLocalRing.ResidueField O) := (r.comp φ).toAlgebra
  let z' : ι → O := fun i => ⟨z i, hz i⟩
  refine ⟨IsLocalRing.ResidueField O, inferInstance, this, fun i => r (z' i), fun P => ?_⟩
  have e1 : MvPolynomial.aeval (fun i => r (z' i)) P = r (MvPolynomial.eval₂ φ z' P) := by
    rw [MvPolynomial.eval₂_comp_left]; rfl
  have e2 : ((MvPolynomial.eval₂ φ z' P : O) : Ω) = MvPolynomial.aeval z P := by
    rw [MvPolynomial.aeval_def]
    exact MvPolynomial.eval₂_comp_left O.subtype φ z' P
  rw [e1, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, e2]

theorem inv_mul_le_iff_2 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≠ 0) :
    (a⁻¹ * b ≤ 1 ↔ b ≤ a) ∧ (1 ≤ a⁻¹ * b ↔ a ≤ b) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · calc b = a * (a⁻¹ * b) := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ ≤ a * 1 := mul_le_mul' le_rfl h
      _ = a := mul_one a
  · calc a⁻¹ * b ≤ a⁻¹ * a := mul_le_mul' le_rfl h
      _ = 1 := inv_mul_cancel₀ ha
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (a⁻¹ * b) := mul_le_mul' le_rfl h
      _ = b := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · calc 1 = a⁻¹ * a := (inv_mul_cancel₀ ha).symm
      _ ≤ a⁻¹ * b := mul_le_mul' le_rfl h

theorem max_valuation_power_and_inl {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (h : S.is_pull_family y) (O : ValuationSubring Ω) (hO : Over k O) :
    value_group_of_family O (S.primrec_fst_of_tuple y) = value_group_of_family O y ^ S.d ∧ value_group_of_family O (fun i => y (.inl i)) = value_group_of_family O y := by
  classical
  haveI : Nonempty S.ι := ⟨.inl ⟨0, S.pos⟩⟩
  have hsup : ∀ z : S.ι → Ω, ∃ i, O.valuation (z i) = reduction_valuation_roth.value_group_of_family O z := fun z => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => O.valuation (z i))
    exact ⟨i, hi.symm⟩
  obtain ⟨i, hi⟩ := hsup y
  have hnorm : y i ≠ 0 → ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : S.ι → κ), S.is_pull_family w ∧
      (∀ j, w j = 0 ↔ O.valuation (y j) < O.valuation (y i)) ∧ ∀ j,
        (S.primrec_fst_of_tuple w j = 0 ↔ O.valuation (S.primrec_fst_of_tuple y j) < O.valuation (y i) ^ S.d) := by
    intro hyi
    have ratio_le_sum_cross : O.valuation (y i) ≠ 0 := by simpa using hyi
    have complex_sign_to_zmod2 : ∀ j, O.valuation (((y i)⁻¹ • y) j) = (O.valuation (y i))⁻¹ * O.valuation (y j) :=
      fun j => by simp
    have hz : ∀ j, ((y i)⁻¹ • y) j ∈ O := fun j => by
      rw [← O.valuation_le_one_iff, complex_sign_to_zmod2, (inv_mul_le_iff_2 ratio_le_sum_cross).1]
      exact hi ▸ valuation_le_max_homogeneous_scaling_prime_ideals O y j
    obtain ⟨κ, _, _, w, hw⟩ := exists_field_with_valuation_kernel O hO _ hz
    have h_main_implication_7 : S.is_pull_family w := fun P hP => by
      have h1 := graded_ideal_scalar_multiple S h (y i)⁻¹ hP
      rw [reduction_valuation_roth.witt_ideal, RingHom.mem_ker] at h1 ⊢
      rw [hw, h1, map_zero]
      exact zero_lt_one
    refine ⟨κ, inferInstance, inferInstance, w, h_main_implication_7, fun j => ?_, fun j => ?_⟩
    · have := hw (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, complex_sign_to_zmod2] at this
      rw [this, ← not_le, ← not_le, (inv_mul_le_iff_2 ratio_le_sum_cross).2]
    · have := hw (S.F j)
      have hs : MvPolynomial.aeval ((y i)⁻¹ • y) (S.F j) = (y i)⁻¹ ^ S.d * S.primrec_fst_of_tuple y j :=
        aeval_homogeneous_scaling_homogeneous_scaling_prime_ideals (S.map_field_element j) _ _
      have hv' : O.valuation (y i) ^ S.d ≠ 0 := pow_ne_zero _ ratio_le_sum_cross
      rw [hs, map_mul, map_pow, map_inv₀, inv_pow] at this
      exact this.trans (by rw [← not_le, ← not_le, (inv_mul_le_iff_2 hv').2])
  have h2 : reduction_valuation_roth.value_group_of_family O (fun i => y (.inl i)) = reduction_valuation_roth.value_group_of_family O y := by
    refine le_antisymm (Finset.sup_le fun j _ => valuation_le_max_homogeneous_scaling_prime_ideals O y (.inl j)) ?_
    rw [← hi]
    by_contra hlt
    push_neg at hlt
    have hyi : y i ≠ 0 := fun h0 => by simp [h0] at hlt
    obtain ⟨κ, _, _, w, h_main_implication_7, hw, -⟩ := hnorm hyi
    have h0 : w = 0 := vanishing_on_inl_implies_zero S h_main_implication_7 fun j =>
      (hw _).mpr ((valuation_le_max_homogeneous_scaling_prime_ideals O (fun i => y (.inl i)) j).trans_lt hlt)
    exact lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  refine ⟨le_antisymm (Finset.sup_le fun j _ => valuation_aeval_homogeneous_bound_homogeneous_scaling_prime_ideals O hO (S.map_field_element j) y) ?_, h2⟩
  rw [← hi]
  by_cases hyi : y i = 0
  · rw [hyi, map_zero, zero_pow (by have := S.two_le; omega)]
    exact zero_le'
  obtain ⟨κ, _, _, w, h_main_implication_7, hw, hF⟩ := hnorm hyi
  have hw0 : w ≠ 0 := fun h0 => lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  obtain ⟨j, hj⟩ := nonzero_has_nonzero_inl S h_main_implication_7 hw0
  exact (not_lt.mp fun hlt => hj ((hF _).mpr hlt)).trans (valuation_le_max_homogeneous_scaling_prime_ideals O _ _)
end reduction_valuation_roth.graded_system
