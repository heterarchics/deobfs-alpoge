import Proofs.inertia_subgroup_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.quotient_eval_jacobian_determinant
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

abbrev m_theorem (k : Type) [Field k] [Algebra k Ω] (t : ι → Ω) : Subalgebra k Ω := Algebra.adjoin k (Set.range t)
abbrev span_fg_finite_dimensional (k : Type) [Field k] [Algebra k Ω] (t : ι → Ω) : IntermediateField k Ω := adjoin k (Set.range t)

theorem comap_valuation_le_iff_valuation_subring_ring_homomorphism {K : Type} [Field K] (f : K →+* Ω) (O : ValuationSubring Ω) (a b : K) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨f c, ValuationSubring.mem_comap.1 c.2⟩, by rw [← hc, map_mul]⟩
  · rintro ⟨d, hd⟩
    by_cases hb : b = 0
    · subst hb
      have ha : a = 0 := by
        rw [map_zero, mul_zero] at hd
        exact (map_eq_zero f).1 hd.symm
      exact ⟨0, by rw [ha, mul_zero]⟩
    · refine ⟨⟨a / b, ValuationSubring.mem_comap.2 ?_⟩, div_mul_cancel₀ a hb⟩
      have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
      rw [map_div₀, ← hd, mul_div_cancel_right₀ _ hfb]
      exact d.2
theorem comap_valuation_lt_one_iff_valuation_adjoin_integrality_automorphism {K : Type} [Field K] (f : K →+* Ω) (O : ValuationSubring Ω) (a : K) :
    (O.comap f).valuation a < 1 ↔ O.valuation (f a) < 1 := by
  have h := comap_valuation_le_iff_valuation_subring_ring_homomorphism f O 1 a
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]
theorem exists_lies_over_height_one {K : Type} [Field K] (f : K →+* Ω) (O : ValuationSubring K) :
    ∃ O' : ValuationSubring Ω, O'.comap f = O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map f).exists_le_valuationSubring
  refine ⟨B, le_antisymm (fun x hx => ?_) (fun x hx => hle ⟨x, hx, rfl⟩)⟩
  rw [ValuationSubring.mem_comap] at hx
  by_contra h_x_ne_zero
  have hx0 : x ≠ 0 := by rintro rfl; exact h_x_ne_zero O.zero_mem
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_x_ne_zero
  let a : (O.toLocalSubring.map f).toSubring := ⟨f x⁻¹, x⁻¹, hinv, rfl⟩
  have hu : IsUnit (Subring.inclusion hle a) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hx⟩, Subtype.ext
      (show f x⁻¹ * f x = 1 by rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
  obtain ⟨⟨b, y, hy, rfl⟩, hb⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit a hu)
  have hyx : y = x := by
    have h1 : f x⁻¹ * f y = 1 := congrArg Subtype.val hb
    rw [← map_mul, ← map_one f] at h1
    exact ((inv_mul_eq_one₀ hx0).mp (f.injective h1)).symm
  exact h_x_ne_zero (hyx ▸ hy)
theorem fixes_adjoin_pointwise {t : ι → Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (t i) = t i) {a : Ω} (ha : a ∈ span_fg_finite_dimensional k t) : τ a = a := by
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | algebraMap x => exact τ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
theorem automorphism_commutes_aeval (τ : Ω ≃ₐ[k] Ω) (y : ι → Ω) (P : MvPolynomial ι k) : τ (aeval y P) = aeval (τ ∘ y) P :=
  comp_aeval_apply y (τ : Ω →ₐ[k] Ω) P
theorem integral_element_in_valuation_ring_mv {O : ValuationSubring Ω} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) {b : Ω}
    (hb : IsIntegral (m_theorem k t) b) : b ∈ O := by
  have hle : m_theorem k t ≤ { O.toSubring with algebraMap_mem' := hO } :=
    Algebra.adjoin_le (Set.range_subset_iff.2 ht)
  have : IsIntegrallyClosedIn O.toSubring Ω :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := O) Ω).mp inferInstance
  exact (Subring.integralClosure_subring_le_iff (S := m_theorem k t)).2 (fun x hx => hle hx) hb
theorem transitivity_of_integral_over_adjoin {ι' : Type} {t : ι → Ω} {y : ι' → Ω} (h : ∀ j, IsIntegral (m_theorem k t) (y j)) {b : Ω}
    (hb : IsIntegral (m_theorem k y) b) : IsIntegral (m_theorem k t) b := by
  have hle : m_theorem k y ≤ (integralClosure (m_theorem k t) Ω).restrictScalars k := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    exact (mem_integralClosure_iff _ _).2 (h j)
  let φ : m_theorem k y →+* integralClosure (m_theorem k t) Ω :=
    { toFun := fun z => ⟨z, hle z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hpb⟩ := hb
  have hS : IsIntegral (integralClosure (m_theorem k t) Ω) b := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpb
  exact isIntegral_trans b hS
theorem aeval_is_integral_valuation_adjoin_integrality_automorphism (y : ι → Ω) (P : MvPolynomial ι k) : IsIntegral (m_theorem k y) (aeval y P) := by
  have hP : aeval y P ∈ m_theorem k y := by
    rw [m_theorem, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact isIntegral_algebraMap (x := (⟨aeval y P, hP⟩ : m_theorem k y))
theorem is_algebraic_transitivity_valuation_adjoin_integrality_automorphism {ι' : Type} {t : ι → Ω} {y : ι' → Ω} (h : ∀ j, IsIntegral (m_theorem k t) (y j))
    (hy : Algebra.IsAlgebraic (span_fg_finite_dimensional k y) Ω) : Algebra.IsAlgebraic (span_fg_finite_dimensional k t) Ω := by
  have specialization_transfer_preservation_polynomial_evaluation_and_n : ∀ j, IsAlgebraic (span_fg_finite_dimensional k t) (y j) := fun j =>
    (h j).isAlgebraic.tower_top_of_subalgebra_le (algebra_adjoin_le_adjoin k (Set.range t))
  have hle : (span_fg_finite_dimensional k y).toSubalgebra ≤
      ((algebraicClosure (span_fg_finite_dimensional k t) Ω).restrictScalars k).toSubalgebra := by
    rw [toSubalgebra_le_toSubalgebra, adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact mem_algebraicClosure_iff.mpr (specialization_transfer_preservation_polynomial_evaluation_and_n j)
  have : Algebra.IsAlgebraic (algebraicClosure (span_fg_finite_dimensional k t) Ω) Ω :=
    ⟨fun x => (hy.isAlgebraic x).tower_top_of_subalgebra_le hle⟩
  exact Algebra.IsAlgebraic.trans (span_fg_finite_dimensional k t) (algebraicClosure (span_fg_finite_dimensional k t) Ω) Ω
theorem integrally_closed_adjoin_of_independent {t : ι → Ω} (h : AlgebraicIndependent k t) : IsIntegrallyClosed (m_theorem k t) :=
  haveI : UniqueFactorizationMonoid (m_theorem k t) :=
    h.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  UniqueFactorizationMonoid.instIsIntegrallyClosed
theorem aeval_in_valuation_subring_valuation_adjoin_integrality_automorphism {O : ValuationSubring Ω} {y : ι → Ω} (hO : Over k O) (hy : ∀ i, y i ∈ O)
    (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hO c
  | add P Q hP hQ => simpa using O.add_mem _ _ hP hQ
  | mul_X P i hP => simpa using O.mul_mem _ _ hP (hy i)
theorem prime_ideal_from_valuation_subring_valuation_adjoin_integrality_automorphism {O : ValuationSubring Ω} {y : ι → Ω} {D : Ideal (MvPolynomial ι k)} (h : valuation_ideal_condition O y D) :
    D.IsPrime ∧ witt_ideal k y ≤ D := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨Ideal.isPrime_iff.mpr ⟨(Ideal.ne_top_iff_one D).mpr ?_, ?_⟩, ?_⟩
  · rw [hD]
    simp
  · intro P Q hPQ
    rw [hD, map_mul, map_mul] at hPQ
    rw [hD, hD]
    by_contra kernel_nonzero
    rw [not_or, not_lt, not_lt] at kernel_nonzero
    have hP := le_antisymm (O.valuation_le_one ⟨_, aeval_in_valuation_subring_valuation_adjoin_integrality_automorphism hO hy P⟩) kernel_nonzero.1
    have hQ := le_antisymm (O.valuation_le_one ⟨_, aeval_in_valuation_subring_valuation_adjoin_integrality_automorphism hO hy Q⟩) kernel_nonzero.2
    rw [hP, hQ, one_mul] at hPQ
    exact lt_irrefl _ hPQ
  · intro P hP
    rw [hD]
    have : aeval y P = 0 := RingHom.mem_ker.mp hP
    simp [this]
theorem prime_ideal_is_kernel_of_alg_closed {D : Ideal (MvPolynomial ι k)} (hD : D.IsPrime) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (φ : MvPolynomial ι k →+* K), RingHom.ker φ = D := by
  let A := MvPolynomial ι k ⧸ D
  refine ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance,
    ((algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).comp
      (algebraMap A (FractionRing A))).comp (Ideal.Quotient.mk D), ?_⟩
  rw [RingHom.ker_comp_of_injective, Ideal.mk_ker]
  exact (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective.comp
    (IsFractionRing.injective A (FractionRing A))

theorem exists_valuation_subring_from_prime_ideal (y : ι → Ω) {D : Ideal (MvPolynomial ι k)} (hD : D.IsPrime) (h : witt_ideal k y ≤ D) :
    ∃ O : ValuationSubring Ω, valuation_ideal_condition O y D := by
  obtain ⟨K, _, _, φ, hφ⟩ := prime_ideal_is_kernel_of_alg_closed hD
  have hmem : ∀ P : MvPolynomial ι k, aeval y P ∈ m_theorem k y := fun P => by
    change aeval y P ∈ Algebra.adjoin k (Set.range y)
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  let f : MvPolynomial ι k →ₐ[k] m_theorem k y := (aeval y).codRestrict (m_theorem k y) hmem
  have hf : Function.Surjective f := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin k (Set.range y) := ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha'
    obtain ⟨P, rfl⟩ := ha'
    exact ⟨P, rfl⟩
  have existence_of_differentiable_determinant_function : ∀ P ∈ RingHom.ker f, φ P = 0 := fun P hP => by
    rw [← RingHom.mem_ker, hφ]
    refine h ?_
    change P ∈ RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)
    rw [RingHom.mem_ker] at hP ⊢
    exact congrArg Subtype.val hP
  let ξ : (m_theorem k y).toSubring →+* K :=
    (Ideal.Quotient.lift (RingHom.ker f) φ existence_of_differentiable_determinant_function).comp
      ((Ideal.quotientKerAlgEquivOfSurjective hf).symm : m_theorem k y →+* MvPolynomial ι k ⧸ RingHom.ker f)
  have hξ : ∀ P : MvPolynomial ι k, ξ ⟨aeval y P, hmem P⟩ = φ P := fun P => by
    change Ideal.Quotient.lift (RingHom.ker f) φ existence_of_differentiable_determinant_function
      ((Ideal.quotientKerAlgEquivOfSurjective hf).symm (f P)) = φ P
    rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.lift_mk]
  obtain ⟨O, hR, index_map_x, neg_varpi_le_xi, hO⟩ := reduction_valuation_roth.valuation_subring_extension_alg_closed (m_theorem k y).toSubring ξ
  refine ⟨O, fun c => hR (Subalgebra.algebraMap_mem (m_theorem k y) c),
    fun i => hR (Algebra.subset_adjoin ⟨i, rfl⟩), fun P => ?_⟩
  rw [← hφ, RingHom.mem_ker, ← hξ P, ← neg_varpi_le_xi ⟨aeval y P, hmem P⟩]
  exact hO ⟨aeval y P, hR (hmem P)⟩
theorem kernel_of_quotient_eval_eq_prime {D : Ideal (MvPolynomial ι k)} [D.IsPrime] (L : Type) [Field L]
    [Algebra k L] [Algebra (MvPolynomial ι k ⧸ D) L] [IsScalarTower k (MvPolynomial ι k ⧸ D) L]
    (hinj : Function.Injective (algebraMap (MvPolynomial ι k ⧸ D) L)) :
    witt_ideal k (fun i => algebraMap (MvPolynomial ι k ⧸ D) L (Ideal.Quotient.mk D (X i))) = D := by
  have key : (aeval (fun i => algebraMap (MvPolynomial ι k ⧸ D) L (Ideal.Quotient.mk D (X i))) :
      MvPolynomial ι k →ₐ[k] L) = (IsScalarTower.toAlgHom k (MvPolynomial ι k ⧸ D) L).comp
        (Ideal.Quotient.mkₐ k D) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  ext P
  simp only [witt_ideal, RingHom.mem_ker, key, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [← map_zero (algebraMap (MvPolynomial ι k ⧸ D) L), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem bounded_point_existence {D : Ideal (MvPolynomial ι k)} (hD : D.IsPrime) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (_ : IsAlgClosed K) (z : ι → K), witt_ideal k z = D := by
  let A := MvPolynomial ι k ⧸ D
  let K := AlgebraicClosure (FractionRing A)
  refine ⟨K, inferInstance, inferInstance, inferInstance, _, kernel_of_quotient_eval_eq_prime K ?_⟩
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) K]
  exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A (FractionRing A))

section closed
variable [IsAlgClosed Ω]
omit [IsAlgClosed Ω] in
theorem adjoin_iso_preserves_family {y y' : ι → Ω} (h : witt_ideal k y = witt_ideal k y') :
    ∃ σ : m_theorem k y ≃ₐ[k] m_theorem k y', ∀ i, (σ ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Ω) = y' i := by
  have key : ∀ z : ι → Ω, ∃ e : (MvPolynomial ι k ⧸ witt_ideal k z) ≃ₐ[k] m_theorem k z,
      ∀ P, (e (Ideal.Quotient.mk _ P) : Ω) = aeval z P := fun z => by
    let f : MvPolynomial ι k →ₐ[k] m_theorem k z := aeval fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hf : ∀ P, (f P : Ω) = aeval z P := fun P => by
      rw [← Subalgebra.coe_val, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      rfl
    have hsurj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ (aeval (R := k) z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact hx
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hx'
      exact ⟨P, Subtype.ext (hf P)⟩
    have existence_of_differentiable_determinant_function : witt_ideal k z = RingHom.ker f := by
      ext P
      rw [witt_ideal, RingHom.mem_ker, RingHom.mem_ker, ← hf, ZeroMemClass.coe_eq_zero]
    refine ⟨(Ideal.quotientEquivAlgOfEq k existence_of_differentiable_determinant_function).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj),
      fun P => ?_⟩
    rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk, hf]
  obtain ⟨e, he⟩ := key y
  obtain ⟨e', coroot_commutes_with_other_e⟩ := key y'
  refine ⟨e.symm.trans ((Ideal.quotientEquivAlgOfEq k h).trans e'), fun i => ?_⟩
  have hi : (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : m_theorem k y) = e (Ideal.Quotient.mk _ (X i)) :=
    Subtype.ext (by rw [he, aeval_X])
  rw [hi, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, coroot_commutes_with_other_e, aeval_X]

omit [IsAlgClosed Ω] in
theorem adjoin_algebraic_of_subalgebra_algebraic {y : ι → Ω} (hy : Algebra.IsAlgebraic (span_fg_finite_dimensional k y) Ω) :
    Algebra.IsAlgebraic (m_theorem k y) Ω := by
  open IntermediateField.algebraAdjoinAdjoin in
  exact Algebra.IsAlgebraic.trans (m_theorem k y) (span_fg_finite_dimensional k y) Ω

theorem automorphism_extending_family_map {y y' : ι → Ω} (h : witt_ideal k y = witt_ideal k y') (hy : Algebra.IsAlgebraic (span_fg_finite_dimensional k y) Ω)
    (hy' : Algebra.IsAlgebraic (span_fg_finite_dimensional k y') Ω) : ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ y = y' := by
  obtain ⟨σ, hσ⟩ := adjoin_iso_preserves_family h
  have : IsAlgClosure (m_theorem k y) Ω := ⟨inferInstance, adjoin_algebraic_of_subalgebra_algebraic hy⟩
  have : IsAlgClosure (m_theorem k y') Ω := ⟨inferInstance, adjoin_algebraic_of_subalgebra_algebraic hy'⟩
  let τ₀ := IsAlgClosure.equivOfEquiv Ω Ω σ.toRingEquiv
  have h_tau0_nonneg : ∀ s : m_theorem k y, τ₀ s = σ s := fun s =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω σ.toRingEquiv s
  refine ⟨AlgEquiv.ofRingEquiv (f := τ₀) fun c => ?_, funext fun i => ?_⟩
  · have := h_tau0_nonneg (algebraMap k (m_theorem k y) c)
    rw [σ.commutes] at this
    exact this
  · exact (h_tau0_nonneg _).trans (hσ i)
theorem conjugate_root_extension (E : IntermediateField k Ω) (hE : Algebra.IsAlgebraic E Ω) {a b : Ω}
    (h : Polynomial.aeval b (minpoly E a) = 0) : ∃ τ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, τ x = x) ∧ τ a = b := by
  have : IsAlgClosure E Ω := ⟨inferInstance, hE⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (hE.isAlgebraic a) h
  exact ⟨σ.restrictScalars k, fun x hx => σ.commutes ⟨x, hx⟩, hσ⟩
omit [IsAlgClosed Ω] in
theorem is_integral_mono_subalgebra_valuation_adjoin_integrality_automorphism {A B : Subalgebra k Ω} (hle : A ≤ B) {x : Ω} (h : IsIntegral A x) :
    IsIntegral B x := by
  let : Algebra A B := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower A B Ω := .of_algebraMap_eq fun _ ↦ rfl
  exact h.tower_top

omit [IsAlgClosed Ω] in
theorem integral_equiv_via_adjoin {t : ι → Ω} {R : Subalgebra k Ω} (h₁ : ∀ i, t i ∈ R)
    (h₂ : ∀ b ∈ R, IsIntegral (m_theorem k t) b) {x : Ω} : IsIntegral R x ↔ IsIntegral (m_theorem k t) x := by
  have hle : m_theorem k t ≤ R := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h₁ i)
  have hR : m_theorem k ((↑) : R → Ω) = R := by
    simp only [m_theorem, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq, Algebra.adjoin_eq]
  refine ⟨fun hx ↦ transitivity_of_integral_over_adjoin (y := ((↑) : R → Ω)) (fun j ↦ h₂ j j.2) ?_,
    is_integral_mono_subalgebra_valuation_adjoin_integrality_automorphism hle⟩
  rw [hR]
  exact hx

omit [IsAlgClosed Ω] in
theorem residue_eq_iff_valuation_lt_one_valuation_adjoin_integrality_automorphism (O : ValuationSubring Ω) (x y : O) :
    IsLocalRing.residue O x = IsLocalRing.residue O y ↔ O.valuation ((x : Ω) - y) < 1 := by
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).trans (ValuationSubring.valuation_lt_one_iff O _)

theorem approximate_automorphism_in_valuation_group {t : ι → Ω} (ht : Algebra.IsAlgebraic (span_fg_finite_dimensional k t) Ω) {O : ValuationSubring Ω} (hO : Over k O)
    (t_in_o : ∀ i, t i ∈ O) (R : Subalgebra k Ω) (hR : IsIntegrallyClosed R) (h₁ : ∀ i, t i ∈ R)
    (h₂ : ∀ b ∈ R, IsIntegral (m_theorem k t) b) (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (t i) = t i)
    (h : ∀ b ∈ R, O.valuation (τ b - b) < 1) : ∃ τ' ∈ inertia_subgroup_reduction_valuation_roth k O t, ∀ b ∈ R, τ' b = τ b := by
  let R' : Subring Ω := R.toSubring
  have : IsIntegrallyClosed R' := hR
  have hle : m_theorem k t ≤ R := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h₁ i)
  have : Algebra.IsAlgebraic R' Ω := ⟨fun x ↦
    (IntermediateField.isAlgebraic_adjoin_iff.mp (ht.isAlgebraic x)).tower_top_of_subalgebra_le hle⟩
  have hint : ∀ b : Ω, IsIntegral R' b ↔ IsIntegral (m_theorem k t) b := fun b ↦ integral_equiv_via_adjoin h₁ h₂
  have hmem : ∀ a : integralClosure R' Ω, (a : Ω) ∈ O := fun a ↦ integral_element_in_valuation_ring_mv hO t_in_o ((hint a).1 a.2)
  have tau_maps_into_o : ∀ a : integralClosure R' Ω, τ (a : Ω) ∈ O :=
    fun a ↦ integral_element_in_valuation_ring_mv hO t_in_o (integral_preserved_by_fixing_aut hτ ((hint a).1 a.2))
  let ξ : integralClosure R' Ω →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    { toFun := fun a ↦ ⟨a, hmem a⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl }
  let index_map_x : integralClosure R' Ω →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    { toFun := fun a ↦ ⟨τ (a : Ω), tau_maps_into_o a⟩, map_one' := Subtype.ext (map_one τ),
      map_mul' := fun a b ↦ Subtype.ext (map_mul τ (a : Ω) b), map_zero' := Subtype.ext (map_zero τ),
      map_add' := fun a b ↦ Subtype.ext (map_add τ (a : Ω) b) }
  obtain ⟨σ, hσ⟩ := reduction_valuation_roth.conj R' ξ index_map_x fun a ↦ by
    refine (residue_eq_iff_valuation_lt_one_valuation_adjoin_integrality_automorphism O ⟨(a : Ω), hmem (algebraMap R' _ a)⟩ ⟨τ a, tau_maps_into_o (algebraMap R' _ a)⟩).2 ?_
    rw [Valuation.map_sub_swap]
    exact h a a.2
  have hfix : ∀ b ∈ R, σ.symm b = b := fun b hb ↦ σ.symm.commutes (⟨b, hb⟩ : R')
  let h_alg_equiv : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv)
    fun c ↦ σ.commutes (⟨algebraMap k Ω c, R.algebraMap_mem c⟩ : R')
  refine ⟨h_alg_equiv.symm.trans τ, inertia_subgroup_mem_iff.2 ⟨fun i ↦ ?_, fun b hb ↦ ?_⟩, fun b hb ↦ ?_⟩
  · show τ (σ.symm (t i)) = t i
    rw [hfix _ (h₁ i), hτ i]
  · have hb' : IsIntegral R' b := (hint b).2 hb
    have ha : IsIntegral R' (σ.symm b) := hb'.map (σ.symm : Ω →ₐ[R'] Ω)
    have := hσ ⟨σ.symm b, ha⟩ ⟨b, hb'⟩ (σ.apply_symm_apply b).symm
    exact (residue_eq_iff_valuation_lt_one_valuation_adjoin_integrality_automorphism O ⟨τ (σ.symm b), tau_maps_into_o ⟨σ.symm b, ha⟩⟩ ⟨b, hmem ⟨b, hb'⟩⟩).1 this
  · show τ (σ.symm b) = τ b
    rw [hfix b hb]
theorem valuation_subring_equivalence_via_prime {t : ι → Ω} (ht : Algebra.IsAlgebraic (span_fg_finite_dimensional k t) Ω) (hn : IsIntegrallyClosed (m_theorem k t))
    {O O' : ValuationSubring Ω} {D : Ideal (MvPolynomial ι k)} (h : valuation_ideal_condition O t D) (h' : valuation_ideal_condition O' t D) :
    ∃ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) ∧
      ∀ b, IsIntegral (m_theorem k t) b → (O'.valuation b < 1 ↔ O.valuation (τ b) < 1) := by
  classical
  let F : IntermediateField (span_fg_finite_dimensional k t) Ω := perfectClosure (span_fg_finite_dimensional k t) Ω
  have := ht
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := span_fg_finite_dimensional k t) _
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : Normal F Ω := IsAlgClosure.normal F Ω
  have : IsGalois F Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let res : (Ω ≃ₐ[F] Ω) → (Ω ≃ₐ[k] Ω) := fun g => (g.restrictScalars (span_fg_finite_dimensional k t)).restrictScalars k
  have hfix : ∀ (g : Ω ≃ₐ[F] Ω) i, res g (t i) = t i := fun g i =>
    (g.restrictScalars (span_fg_finite_dimensional k t)).commutes ⟨t i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let B := integralClosure (m_theorem k t) Ω
  have hstab : ∀ (g : Ω ≃ₐ[F] Ω) (b : Ω), b ∈ B → g b ∈ B := fun g b hb =>
    reduction_valuation_roth.integral_preserved_by_fixing_aut (hfix g) hb
  let act : MulSemiringAction (Ω ≃ₐ[F] Ω) B :=
    { smul := fun g b => ⟨g b, hstab g b b.2⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun g => Subtype.ext (map_zero g)
      smul_add := fun g _ _ => Subtype.ext (map_add g _ _)
      smul_one := fun g => Subtype.ext (map_one g)
      smul_mul := fun g _ _ => Subtype.ext (map_mul g _ _) }
  let := act
  let : MulAction (Ω ≃ₐ[F] Ω) B := act.toDistribMulAction.toMulAction
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) B := continuousSMul_iff_stabilizer_isOpen.mpr fun b => by
    convert stabilizer_isOpen_of_isIntegral (K := F) (b : Ω) using 2
    ext g
    simp only [MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  let A := FixedPoints.subring B (Ω ≃ₐ[F] Ω)
  have : Algebra.IsInvariant A B (Ω ≃ₐ[F] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have key : ∀ O : ValuationSubring Ω, valuation_ideal_condition O t D →
      ∃ P : Ideal B, P.IsPrime ∧ ∀ b : B, b ∈ P ↔ O.valuation (b : Ω) < 1 := by
    intro O hc
    let φ : B →+* O :=
      { toFun := fun b => ⟨b, integral_element_in_valuation_ring_mv hc.1 hc.2.1 b.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact ⟨(IsLocalRing.maximalIdeal O).comap φ, Ideal.comap_isPrime _ _,
      fun b => O.valuation_lt_one_iff (φ b)⟩
  obtain ⟨P, hP, p_eq_maximal_ideal⟩ := key O h
  obtain ⟨Q, hQ, h_witness_exists⟩ := key O' h'
  have hR : ∀ x ∈ m_theorem k t, (O.valuation x < 1 ↔ O'.valuation x < 1) := by
    intro x hx
    have hx' : x ∈ (aeval t : MvPolynomial ι k →ₐ[k] Ω).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact hx
    obtain ⟨p, rfl⟩ := hx'
    exact (h.2.2 p).symm.trans (h'.2.2 p)
  have house_pow_le_pow_house : ∀ b : B, (∀ g : Ω ≃ₐ[F] Ω, g • b = b) → ∃ m, 0 < m ∧ (b : Ω) ^ m ∈ m_theorem k t := by
    intro b hb
    have hbot : (b : Ω) ∈ (⊥ : IntermediateField F Ω) := by
      rw [← InfiniteGalois.fixedField_bot]
      rintro ⟨g, -⟩
      exact congrArg Subtype.val (hb g)
    obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hbot
    have hF : (b : Ω) ∈ F := hf ▸ f.2
    obtain ⟨n, c, hc⟩ := (mem_perfectClosure_iff).mp hF
    refine ⟨ringExpChar (span_fg_finite_dimensional k t) ^ n, pow_pos (expChar_pos (span_fg_finite_dimensional k t) _) n, ?_⟩
    have hint : IsIntegral (m_theorem k t) ((b : Ω) ^ ringExpChar (span_fg_finite_dimensional k t) ^ n) := b.2.pow _
    rw [← hc] at hint ⊢
    open IntermediateField.algebraAdjoinAdjoin in
    have hc' : IsIntegral (m_theorem k t) c :=
      isIntegral_algebraMap_iff.mp hint
    open IntermediateField.algebraAdjoinAdjoin in
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hc'
    exact r.2
  have hPQ : Q.under A = P.under A := by
    ext a
    obtain ⟨m, hm, main_result_assembled_ultrametric_germ_davenport⟩ := house_pow_le_pow_house a.1 a.2
    change (a : B) ∈ Q ↔ (a : B) ∈ P
    rw [← hQ.pow_mem_iff_mem m hm, ← hP.pow_mem_iff_mem m hm, h_witness_exists, p_eq_maximal_ideal]
    exact (hR _ main_result_assembled_ultrametric_germ_davenport).symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := Ω ≃ₐ[F] Ω) Q P hPQ
  refine ⟨res g, hfix g, fun b hb => ?_⟩
  have h_bounded_height_3n : b ∈ B := hb
  rw [show O'.valuation b < 1 ↔ (⟨b, h_bounded_height_3n⟩ : B) ∈ Q from (h_witness_exists ⟨b, h_bounded_height_3n⟩).symm,
    ← Ideal.smul_mem_pointwise_smul_iff (a := g), ← hg, p_eq_maximal_ideal]
  rfl
end closed

section sys
variable [IsAlgClosed k] {S : geometric_setup_reduction_valuation_roth k} {y : S.ι → Ω}
theorem implies_valuation_adjoin_integrality_automorphism (h : S.span_relation_weighted_sum_generators y) : S.is_pull_family y := le_of_eq h.symm
theorem invariant_under_automorphism (h : S.is_pull_family y) (τ : Ω ≃ₐ[k] Ω) : S.is_pull_family (τ ∘ y) := by
  intro P hP
  have h0 : aeval y P = 0 := RingHom.mem_ker.mp (h hP)
  show aeval (τ ∘ y) P = 0
  rw [← automorphism_commutes_aeval, h0, map_zero]
theorem iterate_commutes_with_automorphism (τ : Ω ≃ₐ[k] Ω) (y : S.ι → Ω) (l : ℕ) : S.ack_le_add_iter^[l] (τ ∘ y) = τ ∘ S.ack_le_add_iter^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    have h : S.ack_le_add_iter (τ ∘ y) = τ ∘ S.ack_le_add_iter y := funext fun i => (automorphism_commutes_aeval τ y (S.F i)).symm
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h, ih]
theorem preserved_by_one_step (h : S.is_pull_family y) : S.is_pull_family (S.ack_le_add_iter y) := by
  intro P hP
  have h1 : aeval y (bind₁ S.F P) = 0 := h (S.maps P hP)
  change aeval (S.ack_le_add_iter y) P = 0
  rw [← h1, aeval_bind₁]
  rfl
theorem preserved_by_iterates (h : S.is_pull_family y) (l : ℕ) : S.is_pull_family (S.ack_le_add_iter^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact preserved_by_one_step ih
omit [IsAlgClosed k] in
theorem alg_indep_iff_condition (h : S.is_pull_family y) : S.span_relation_weighted_sum_generators y ↔ AlgebraicIndependent k (S.frame_point_map y) := by
  have existence_special_eigenvector : ∀ P : MvPolynomial (Fin S.n) k, aeval y (rename Sum.inl P) = aeval (S.frame_point_map y) P := fun P => by
    rw [aeval_rename]; rfl
  rw [algebraicIndependent_iff]
  constructor
  · intro hg P hP
    refine S.indep P ?_
    rw [← hg]
    exact RingHom.mem_ker.2 ((existence_special_eigenvector P).trans hP)
  · intro hi
    have := S.prime
    let φ : S.R ⧸ S.I →+* Ω :=
      Ideal.Quotient.lift S.I (aeval y : S.R →ₐ[k] Ω).toRingHom fun a ha => RingHom.mem_ker.1 (h ha)
    let g : MvPolynomial (Fin S.n) k →+* S.R ⧸ S.I :=
      (Ideal.Quotient.mk S.I).comp (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
    let _ : Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := g.toAlgebra
    have hX : ∀ j, IsIntegral (MvPolynomial (Fin S.n) k) (Ideal.Quotient.mk S.I (X j)) := by
      rintro (i | j)
      · refine ⟨Polynomial.X - Polynomial.C (X i), Polynomial.monic_X_sub_C _, ?_⟩
        simp [RingHom.algebraMap_toAlgebra, g]
      · obtain ⟨χ, h_nat_degree_bound_2, hχ⟩ := S.integral j
        refine ⟨χ, h_nat_degree_bound_2, ?_⟩
        have e := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
          (Ideal.Quotient.mk S.I) (X (.inr j))
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hχ] at e
        exact e.symm
    have : Algebra.IsIntegral (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := by
      constructor
      intro b
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
      induction Q using MvPolynomial.induction_on with
      | C c =>
        have : Ideal.Quotient.mk S.I (C c) = algebraMap (MvPolynomial (Fin S.n) k) _ (C c) := by
          simp [RingHom.algebraMap_toAlgebra, g]
        rw [this]
        exact isIntegral_algebraMap
      | add p q hp hq => rw [map_add]; exact hp.add hq
      | mul_X p j hp => rw [map_mul]; exact hp.mul (hX j)
    have existence_of_differentiable_determinant_function : Ideal.under (MvPolynomial (Fin S.n) k) (RingHom.ker φ) = ⊥ := by
      refine eq_bot_iff.2 fun P hP => (Ideal.mem_bot).2 (hi P ?_)
      rw [← existence_special_eigenvector]
      exact hP
    have hbot := Ideal.eq_bot_of_under_eq_bot existence_of_differentiable_determinant_function
    refine le_antisymm (fun Q hQ => ?_) h
    have hQ' : Ideal.Quotient.mk S.I Q ∈ RingHom.ker φ := RingHom.mem_ker.2 (RingHom.mem_ker.1 hQ)
    rwa [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hQ'
omit [IsAlgClosed k] in
theorem integral_over_adjoin_image (h : S.is_pull_family y) (j : S.ι) : IsIntegral (m_theorem k (S.frame_point_map y)) (y j) := by
  rcases j with i | j
  · exact isIntegral_algebraMap (x := (⟨y (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : m_theorem k (S.frame_point_map y)))
  · obtain ⟨χ, h_nat_degree_bound_2, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →+* m_theorem k (S.frame_point_map y) :=
      ((aeval (S.frame_point_map y)).codRestrict (m_theorem k (S.frame_point_map y)) fun p => by
        change _ ∈ Algebra.adjoin k (Set.range (S.frame_point_map y))
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩).toRingHom
    refine ⟨χ.map φ, h_nat_degree_bound_2.map φ, ?_⟩
    have hφ : (algebraMap (m_theorem k (S.frame_point_map y)) Ω).comp φ = (aeval y : S.R →ₐ[k] Ω).toRingHom.comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom :=
      RingHom.ext fun p => by
        change aeval (S.frame_point_map y) p = aeval y (rename Sum.inl p)
        rw [aeval_rename]; rfl
    have e := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j))
    have e0 : (aeval y : S.R →ₐ[k] Ω).toRingHom
        (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (.inr j))) = 0 :=
      RingHom.mem_ker.1 (h hχ)
    rw [e0] at e
    rw [Polynomial.eval₂_map, hφ]
    simpa using e.symm
omit [IsAlgClosed k] in
theorem integral_over_adjoin_finite_image (h : S.is_pull_family y) (i : Fin S.n) :
    IsIntegral (m_theorem k (S.frame_point_map (S.ack_le_add_iter y))) (y (.inl i)) := by
  by_contra hb
  obtain ⟨V, hV, le_valuation_subring⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure (m_theorem k (S.frame_point_map (S.ack_le_add_iter y))) Ω).toSubring) (x := y (.inl i)) hb
  have hmem : ∀ a ∈ m_theorem k (S.frame_point_map (S.ack_le_add_iter y)), a ∈ V := fun a ha =>
    hV (isIntegral_algebraMap (x := (⟨a, ha⟩ : m_theorem k (S.frame_point_map (S.ack_le_add_iter y)))))
  have hp := S.pole Ω y V (fun c => hmem _ (Subalgebra.algebraMap_mem _ c)) h
  have hl : value_group_of_family V (fun j => aeval y (S.F (.inl j))) ≤ 1 :=
    Finset.sup_le fun j _ => (V.valuation_le_one_iff _).2 (hmem _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have hr : 1 < value_group_of_family V (fun j => y (.inl j)) :=
    lt_of_lt_of_le (lt_of_not_ge fun h' => le_valuation_subring ((V.valuation_le_one_iff _).1 h'))
      (Finset.le_sup (f := fun j => V.valuation (y (.inl j))) (Finset.mem_univ i))
  rw [max_eq_left hl, max_eq_right hr.le] at hp
  exact (one_lt_pow₀ hr (by have := S.two_le; omega)).ne hp
omit [IsAlgClosed k] in
theorem alg_indep_transfer_between_families {n : ℕ} {x u : Fin n → Ω} (hu : ∀ i, IsAlgebraic (m_theorem k x) (u i))
    (hx : ∀ i, IsAlgebraic (m_theorem k u) (x i)) : AlgebraicIndependent k x ↔ AlgebraicIndependent k u := by
  have key : ∀ {a b : Fin n → Ω}, (∀ i, IsAlgebraic (m_theorem k a) (b i)) → (∀ i, IsAlgebraic (m_theorem k b) (a i)) →
      AlgebraicIndependent k a → AlgebraicIndependent k b := by
    intro a b hb ha hai
    let M := AlgebraicIndependent.matroid k Ω
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ {c e : Fin n → Ω}, (∀ i, IsAlgebraic (m_theorem k c) (e i)) → Set.range e ⊆ M.closure (Set.range c) := by
      rintro c e hce _ ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hce i)
    have hrk : M.eRk (Set.range a) = M.eRk (Set.range b) := by
      rw [← M.eRk_closure_eq (Set.range a), ← M.eRk_closure_eq (Set.range b),
        (M.closure_subset_closure_of_subset_closure (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ha)).antisymm
          (M.closure_subset_closure_of_subset_closure (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hb))]
    have hia : M.Indep (Set.range a) := AlgebraicIndependent.matroid_indep_iff.2
      ((algebraicIndependent_subtype_range hai.injective).2 hai)
    have h_remainder_6 : M.eRk (Set.range a) = n := by
      rw [hia.eRk_eq_encard, hai.injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hfin : (Set.range b).Finite := Set.finite_range b
    have hle : (Set.range b).encard ≤ n := by
      rw [← hfin.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq]
      simpa using Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := b))
    have h_remainder_21 : M.eRk (Set.range b) = (Set.range b).encard :=
      le_antisymm (M.eRk_le_encard _) (hle.trans (hrk ▸ h_remainder_6).ge)
    have hinj : Function.Injective b := by
      have hcard : Nat.card (Fin n) ≤ Nat.card (Set.range b) := by
        rw [Nat.card_coe_set_eq, ← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq, ← h_remainder_21, ← hrk, h_remainder_6]
        simp
      have := (Set.rangeFactorization_surjective (f := b)).bijective_of_nat_card_le hcard
      intro i j hij
      exact this.1 (Subtype.ext hij)
    exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1
      ((Matroid.indep_iff_eRk_eq_encard_of_finite hfin).2 h_remainder_21))
  exact ⟨key hu hx, key hx hu⟩
theorem condition_preserved_under_transform (h : S.is_pull_family y) : S.span_relation_weighted_sum_generators (S.ack_le_add_iter y) ↔ S.span_relation_weighted_sum_generators y := by
  have h1 : S.is_pull_family (S.ack_le_add_iter y) := preserved_by_iterates h 1
  rw [alg_indep_iff_condition h1, alg_indep_iff_condition h]
  refine (alg_indep_transfer_between_families (fun i => ?_) (fun i => ?_)).symm
  · exact (transitivity_of_integral_over_adjoin (integral_over_adjoin_image h) (aeval_is_integral_valuation_adjoin_integrality_automorphism y (S.F (.inl i)))).isAlgebraic
  · exact (integral_over_adjoin_finite_image h i).isAlgebraic
theorem condition_preserved_under_iterated_transform (h : S.is_pull_family y) (l : ℕ) : S.span_relation_weighted_sum_generators (S.ack_le_add_iter^[l] y) ↔ S.span_relation_weighted_sum_generators y := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', condition_preserved_under_transform (preserved_by_iterates h l), ih]
theorem kernel_of_transform_eq_push (y : S.ι → Ω) : witt_ideal k (S.ack_le_add_iter y) = S.push (witt_ideal k y) := by
  ext P
  simp only [witt_ideal, geometric_setup_reduction_valuation_roth.push, Ideal.mem_comap, RingHom.mem_ker, aeval_bind₁]
  exact Iff.rfl

theorem kernel_of_iterated_transform_eq_iterated_push (y : S.ι → Ω) (l : ℕ) : witt_ideal k (S.ack_le_add_iter^[l] y) = S.push^[l] (witt_ideal k y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, kernel_of_transform_eq_push]
theorem iterated_transform_in_adjoin (y : S.ι → Ω) (l : ℕ) (i) : S.ack_le_add_iter^[l] y i ∈ m_theorem k y := by
  induction l generalizing i with
  | zero => exact Algebra.subset_adjoin ⟨i, rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have hle : m_theorem k (S.ack_le_add_iter^[l] y) ≤ m_theorem k y := Algebra.adjoin_le (Set.range_subset_iff.2 ih)
    refine hle ?_
    show S.ack_le_add_iter (S.ack_le_add_iter^[l] y) i ∈ Algebra.adjoin k (Set.range (S.ack_le_add_iter^[l] y))
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
omit [IsAlgClosed k] in
theorem integral_criterion_via_valuation_subrings_valuation_adjoin_integrality_automorphism (A : Subalgebra k Ω) {x : Ω}
    (hx : ∀ V : ValuationSubring Ω, (A : Set Ω) ⊆ V → x ∈ V) : IsIntegral A x := by
  have h1 : x ∈ (⨅ V : {V : ValuationSubring Ω // (A : Set Ω) ⊆ V.toSubring}, V.1.toSubring) :=
    Subring.mem_iInf.mpr fun V => hx V.1 V.2
  rw [iInf_valuationSubring_superset] at h1
  have h2 : Subring.closure (A : Set Ω) = A.toSubring := Subring.closure_eq A.toSubring
  rw [h2] at h1
  exact h1

omit [IsAlgClosed k] in
theorem integral_over_adjoin_transform (h : S.is_pull_family y) (i : S.ι) : IsIntegral (m_theorem k (S.ack_le_add_iter y)) (y i) := by
  apply integral_criterion_via_valuation_subrings_valuation_adjoin_integrality_automorphism
  intro V hV
  have hO : Over k V := fun c => hV (Subalgebra.algebraMap_mem _ c)
  have happ : ∀ j, S.ack_le_add_iter y j ∈ V := fun j => hV (Algebra.subset_adjoin ⟨j, rfl⟩)
  have degree_bound_eq_3 := S.pole Ω y V hO h
  have hl : max 1 (value_group_of_family V fun j => aeval y (S.F (.inl j))) = 1 := by
    refine max_eq_left (Finset.sup_le fun j _ => ?_)
    exact (V.valuation_le_one_iff _).mpr (happ (.inl j))
  rw [hl] at degree_bound_eq_3
  have hm : max 1 (value_group_of_family V fun j => y (.inl j)) ≤ 1 := by
    by_contra hc
    have h1 : 1 < max 1 (value_group_of_family V fun j => y (.inl j)) := lt_of_not_ge hc
    have := one_lt_pow' h1 (by have := S.two_le; omega : S.d ≠ 0)
    rw [← degree_bound_eq_3] at this
    exact lt_irrefl _ this
  have hinl : ∀ j, y (.inl j) ∈ V := fun j =>
    (V.valuation_le_one_iff _).mp ((Finset.le_sup (f := fun j => V.valuation (y (.inl j)))
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans hm))
  rcases i with j | j
  · exact hinl j
  · obtain ⟨χ, hχ, chi_integral_property⟩ := S.integral j
    refine integral_element_in_valuation_ring_mv (t := fun j => y (.inl j)) hO hinl ?_
    let φ : MvPolynomial (Fin S.n) k →+* m_theorem k (fun j => y (.inl j)) :=
      (aeval fun m => (⟨y (.inl m), Algebra.subset_adjoin ⟨m, rfl⟩⟩ : m_theorem k (fun j => y (.inl j)))).toRingHom
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := h chi_integral_property
    rw [show ∀ P, aeval y P = (aeval y).toRingHom P from fun _ => rfl, Polynomial.hom_eval₂] at h0
    rw [Polynomial.eval₂_map]
    convert h0 using 2
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun m => ?_) <;> simp [φ]
    · simp

theorem integral_over_iterated_adjoin_transform (h : S.is_pull_family y) (l : ℕ) (i) : IsIntegral (m_theorem k (S.ack_le_add_iter^[l] y)) (y i) := by
  induction l with
  | zero => exact isIntegral_algebraMap (R := m_theorem k y) (x := ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
  | succ l ih =>
    refine transitivity_of_integral_over_adjoin (y := S.ack_le_add_iter^[l] y) (fun j => ?_) ih
    rw [Function.iterate_succ_apply']
    exact integral_over_adjoin_transform (preserved_by_iterates h l) j
theorem valuation_subring_comap_bind {κ ι' Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] {O : ValuationSubring Φ}
    {t : ι' → Φ} {E : Ideal (MvPolynomial ι' κ)} (h : valuation_ideal_condition O t E) (F : ι' → MvPolynomial ι' κ) :
    valuation_ideal_condition O (fun i => aeval t (F i)) (E.comap (bind₁ F)) := by
  refine ⟨h.1, fun i => integral_element_in_valuation_ring_mv h.1 h.2.1 (aeval_is_integral_valuation_adjoin_integrality_automorphism t (F i)), fun P => ?_⟩
  rw [Ideal.mem_comap, h.2.2, aeval_bind₁]

theorem trdeg_eq_for_algebraic_extension {κ A : Type} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    (T : Subalgebra κ A) [Algebra.IsAlgebraic T A] : Algebra.trdeg κ T = Algebra.trdeg κ A := by
  rw [← trdeg_add_eq κ T (A := A), trdeg_eq_zero (R := T) (A := A), add_zero]

theorem trdeg_quotient_eq_adjoin_valuation_adjoin_integrality_automorphism {κ ι' Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] (t : ι' → Φ) :
    Algebra.trdeg κ (MvPolynomial ι' κ ⧸ witt_ideal κ t) = Algebra.trdeg κ (m_theorem κ t) :=
  ((Ideal.quotientKerEquivRange (aeval t : MvPolynomial ι' κ →ₐ[κ] Φ)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval κ t).symm)).trdeg_eq

theorem trdeg_eq_under_integral_inclusion {κ ι' Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] {t u : ι' → Φ}
    (hu : m_theorem κ u ≤ m_theorem κ t) (ht : ∀ i, IsIntegral (m_theorem κ u) (t i)) :
    Algebra.trdeg κ (m_theorem κ u) = Algebra.trdeg κ (m_theorem κ t) := by
  set U := m_theorem κ t
  set T : Subalgebra κ U := (m_theorem κ u).comap U.val
  have hint : ∀ x ∈ U, IsIntegral (m_theorem κ u) x := by
    have hle : U ≤ (integralClosure (m_theorem κ u) Φ).restrictScalars κ :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ht i)
    exact fun x hx => hle hx
  let f : T →ₐ[κ] m_theorem κ u := (U.val.comp T.val).codRestrict (m_theorem κ u) fun x => x.2
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun x => ⟨⟨⟨x, hu x.2⟩, x.2⟩, rfl⟩⟩
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val hab
    exact this
  have : Algebra.IsAlgebraic T U := ⟨fun x =>
    (hint x x.2).isAlgebraic.of_ringHom_of_comp_eq (f : T →+* m_theorem κ u) U.val hf.2 Subtype.val_injective
      (by ext; rfl)⟩
  rw [← (AlgEquiv.ofBijective f hf).trdeg_eq]
  exact trdeg_eq_for_algebraic_extension T

theorem iterate_preserves_ideal_membership {O : ValuationSubring Ω} {D : Ideal S.R} (h : valuation_ideal_condition O y D) (hD : S.is_good_prime D) (l : ℕ) :
    valuation_ideal_condition O (S.ack_le_add_iter^[l] y) (S.push^[l] D) ∧ S.is_good_prime (S.push^[l] D) := by
  refine ⟨?_, ?_⟩
  · induction l with
    | zero => exact h
    | succ l ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact valuation_subring_comap_bind ih S.F
  · obtain ⟨K, _, _, _, z, hz⟩ := bounded_point_existence hD.1
    subst hz
    have hz : S.is_pull_family z := hD.2.1
    rw [← kernel_of_iterated_transform_eq_iterated_push]
    refine ⟨RingHom.ker_isPrime _, preserved_by_iterates hz l, ?_⟩
    have e : Algebra.trdeg k (S.R ⧸ witt_ideal k (S.ack_le_add_iter^[l] z)) = _ := trdeg_quotient_eq_adjoin_valuation_adjoin_integrality_automorphism _
    have e' : Algebra.trdeg k (S.R ⧸ witt_ideal k z) = _ := trdeg_quotient_eq_adjoin_valuation_adjoin_integrality_automorphism _
    rw [e, ← hD.2.2, e', trdeg_eq_under_integral_inclusion (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact iterated_transform_in_adjoin z l i))
      (integral_over_iterated_adjoin_transform hz l)]
theorem integral_closure_is_integrally_closed_valuation_adjoin_integrality_automorphism (h : S.span_relation_weighted_sum_generators y) : IsIntegrallyClosed (m_theorem k y) := by
  have existence_of_differentiable_determinant_function : S.I = RingHom.ker (aeval y : S.R →ₐ[k] Ω).rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict]; exact h.symm
  let e : (S.R ⧸ S.I) ≃+* (aeval y : S.R →ₐ[k] Ω).range :=
    (Ideal.quotEquivOfEq existence_of_differentiable_determinant_function).trans
      (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective (aeval y))).toRingEquiv
  have := S.normal
  have : IsIntegrallyClosed (aeval y : S.R →ₐ[k] Ω).range := IsIntegrallyClosed.of_equiv e
  show IsIntegrallyClosed (Algebra.adjoin k (Set.range y))
  rw [Algebra.adjoin_range_eq_range_aeval]
  infer_instance
theorem algebraic_independence_under_hypothesis (h : S.span_relation_weighted_sum_generators y) : AlgebraicIndependent k (S.frame_point_map y) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply S.indep P
  rw [← h]
  change aeval y (rename Sum.inl P) = 0
  rw [aeval_rename]
  exact hP
theorem integral_element_under_hypothesis (h : S.is_pull_family y) (j) : IsIntegral (m_theorem k (S.frame_point_map y)) (y j) := by
  rcases j with i | j
  · exact isIntegral_algebraMap (R := m_theorem k (S.frame_point_map y)) (x := ⟨S.frame_point_map y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
  · obtain ⟨χ, hm, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →ₐ[k] m_theorem k (S.frame_point_map y) :=
      aeval fun i => ⟨S.frame_point_map y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := h hχ
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
    rw [Polynomial.eval₂_map]
    convert h0 using 2
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · simp [φ]
      · simp [φ, geometric_setup_reduction_valuation_roth.frame_point_map]
    · simp
theorem valuation_power_growth_under_iteration (h : S.is_pull_family y) {O : ValuationSubring Ω} (hO : Over k O) (l : ℕ) :
    max 1 (value_group_of_family O (S.frame_point_map (S.ack_le_add_iter^[l] y))) = max 1 (value_group_of_family O (S.frame_point_map y)) ^ S.d ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
    exact S.pole Ω (S.ack_le_add_iter^[l] y) O hO (preserved_by_iterates h l)
theorem existence_algebraic_closure_solution (S : geometric_setup_reduction_valuation_roth k) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (y : S.ι → Ω),
    S.span_relation_weighted_sum_generators y ∧ Algebra.IsAlgebraic (S.subfield_gen y) Ω := by
  have := S.prime
  let A := S.R ⧸ S.I
  let L := FractionRing A
  let f : A →ₐ[k] AlgebraicClosure L := IsScalarTower.toAlgHom k A (AlgebraicClosure L)
  have hf : Function.Injective f := by
    show Function.Injective (algebraMap A (AlgebraicClosure L))
    rw [IsScalarTower.algebraMap_eq A L (AlgebraicClosure L)]
    exact (algebraMap L (AlgebraicClosure L)).injective.comp (IsFractionRing.injective A L)
  let y : S.ι → AlgebraicClosure L := fun i => f (Ideal.Quotient.mk S.I (X i))
  have hy : aeval y = f.comp (Ideal.Quotient.mkₐ k S.I) := by
    ext i
    rw [aeval_X]
    rfl
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, y, ?_, ?_⟩
  · ext P
    simp only [witt_ideal, RingHom.mem_ker]
    rw [hy, AlgHom.comp_apply, ← map_zero f, hf.eq_iff, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
  · have hA : ∀ x : A, algebraMap A (AlgebraicClosure L) x ∈ S.subfield_gen y := by
      intro x
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      have : algebraMap A (AlgebraicClosure L) (Ideal.Quotient.mk S.I P) = aeval y P := by
        rw [hy]; rfl
      rw [this, geometric_setup_reduction_valuation_roth.subfield_gen, IntermediateField.mem_adjoin_range_iff]
      exact ⟨P, 1, by simp⟩
    have hL : ∀ a : L, algebraMap L (AlgebraicClosure L) a ∈ S.subfield_gen y := by
      intro a
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) a
      change algebraMap L _ (IsLocalization.mk' L x s) ∈ _
      rw [IsFractionRing.mk'_eq_div, map_div₀, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
      exact div_mem (hA x) (hA s)
    let _ : Algebra L (S.subfield_gen y) := ((algebraMap L (AlgebraicClosure L)).codRestrict (S.subfield_gen y) hL).toAlgebra
    have : IsScalarTower L (S.subfield_gen y) (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.IsAlgebraic.extendScalars (R := L) (RingHom.injective _)
theorem polynomial_root_transfer_valuation_adjoin_integrality_automorphism {K : Type} [Field K] [Algebra k K] (S : geometric_setup_reduction_valuation_roth k) {z : S.ι → K} (hz : S.is_pull_family z)
    (j : Fin S.M) {χ : Polynomial (MvPolynomial (Fin S.n) k)}
    (hχ : χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ S.I) :
    (χ.map (aeval (S.frame_point_map z)).toRingHom).IsRoot (z (.inr j)) := by
  have h0 := RingHom.mem_ker.mp (hz hχ)
  have hcomp : (aeval z : S.R →ₐ[k] K).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom =
      (aeval (S.frame_point_map z)).toRingHom := RingHom.ext fun p => by
    simp [aeval_rename]; rfl
  have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom
    (aeval z : S.R →ₐ[k] K).toRingHom (X (Sum.inr j))
  have h2 : (aeval z : S.R →ₐ[k] K).toRingHom (X (Sum.inr j)) = z (.inr j) := aeval_X _ _
  rw [hcomp, h2] at h1
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← h1]
  exact h0

theorem bounded_fiber_cardinality (S : geometric_setup_reduction_valuation_roth k) : ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] (w : Fin S.n → K),
    {z | S.is_pull_family z ∧ S.frame_point_map z = w}.Finite ∧ {z | S.is_pull_family z ∧ S.frame_point_map z = w}.ncard ≤ C := by
  classical
  choose χ h_nat_degree_bound_2 hχ using S.integral
  refine ⟨∏ j, (χ j).natDegree, fun K _ _ w => ?_⟩
  let p : Fin S.M → Polynomial K := fun j => (χ j).map (aeval w).toRingHom
  let T : Finset (Fin S.M → K) := Fintype.piFinset fun j => (p j).roots.toFinset
  have hsub : {z | S.is_pull_family z ∧ S.frame_point_map z = w} ⊆ (fun g => Sum.elim w g) '' (T : Set (Fin S.M → K)) := by
    rintro z ⟨hz, rfl⟩
    refine ⟨fun j => z (.inr j), ?_, ?_⟩
    · simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Multiset.mem_toFinset]
      intro j
      exact (Polynomial.mem_roots ((h_nat_degree_bound_2 j).map _).ne_zero).2 (polynomial_root_transfer_valuation_adjoin_integrality_automorphism S hz j (hχ j))
    · funext i
      cases i <;> rfl
  have hfin : ((fun g => Sum.elim w g) '' (T : Set (Fin S.M → K))).Finite := (Finset.finite_toSet _).image _
  refine ⟨hfin.subset hsub, ?_⟩
  calc {z | S.is_pull_family z ∧ S.frame_point_map z = w}.ncard
      ≤ ((fun g => Sum.elim w g) '' (T : Set (Fin S.M → K))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (T : Set (Fin S.M → K)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = ∏ j, (p j).roots.toFinset.card := by rw [Set.ncard_coe_finset, Fintype.card_piFinset]
    _ ≤ ∏ j, (χ j).natDegree := Finset.prod_le_prod fun j _ =>
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (Polynomial.natDegree_map_le ..)
theorem bounded_minpoly_degree (h : S.is_pull_family y) : ∃ a₀ : ℕ, ∀ b ∈ S.subfield_gen y, (minpoly (span_fg_finite_dimensional k (S.frame_point_map y)) b).natDegree ≤ a₀ := by
  let L : IntermediateField (span_fg_finite_dimensional k (S.frame_point_map y)) Ω := IntermediateField.adjoin (span_fg_finite_dimensional k (S.frame_point_map y)) (Set.range y)
  have hint : ∀ j, IsIntegral (span_fg_finite_dimensional k (S.frame_point_map y)) (y j) := fun j =>
    IsIntegral.map_of_comp_eq
      (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range (S.frame_point_map y)))).toRingHom
      (RingHom.id Ω) rfl (integral_element_under_hypothesis h j)
  have : FiniteDimensional (span_fg_finite_dimensional k (S.frame_point_map y)) L :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  refine ⟨Module.finrank (span_fg_finite_dimensional k (S.frame_point_map y)) L, fun b hb => ?_⟩
  have hle : S.subfield_gen y ≤ L.restrictScalars k := by
    rw [geometric_setup_reduction_valuation_roth.subfield_gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin (span_fg_finite_dimensional k (S.frame_point_map y)) _ ⟨j, rfl⟩
  have : Module.Free (span_fg_finite_dimensional k (S.frame_point_map y)) L := Module.Free.of_divisionRing _ _
  have total_coeff_degree := minpoly.natDegree_le (A := span_fg_finite_dimensional k (S.frame_point_map y)) (⟨b, hle hb⟩ : L)
  rwa [IntermediateField.minpoly_eq] at total_coeff_degree
omit [IsAlgClosed k] in
theorem adjoin_range_is_top_valuation_adjoin_integrality_automorphism (y : ι → Ω) :
    adjoin k (Set.range fun i => (⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩ : span_fg_finite_dimensional k y)) = ⊤ := by
  apply IntermediateField.map_injective (span_fg_finite_dimensional k y).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem transcendence_degree_equals_n (h : S.span_relation_weighted_sum_generators y) : Algebra.trdeg k (S.subfield_gen y) = S.n := by
  let t : S.ι → S.subfield_gen y := fun i => ⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let x : Fin S.n → S.subfield_gen y := fun i => t (.inl i)
  have hind : AlgebraicIndependent k x := AlgebraicIndependent.of_comp (S.subfield_gen y).val (algebraic_independence_under_hypothesis h)
  have hx : ∀ i, IsAlgebraic (adjoin k (Set.range x)) (t i) := by
    rintro (i | j)
    · exact isAlgebraic_algebraMap (⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range x))
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := by
        rw [geometric_setup_reduction_valuation_roth.span_relation_weighted_sum_generators] at h
        rw [← h] at hχ
        exact hχ
      let φ : MvPolynomial (Fin S.n) k →ₐ[k] adjoin k (Set.range x) :=
        aeval fun i => ⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩
      refine IsIntegral.isAlgebraic ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
      apply (algebraMap (S.subfield_gen y) Ω).injective
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, map_zero, ← h0, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
      congr 1
      · apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, x, t]
      · simp [t]
  have halg : Algebra.IsAlgebraic (adjoin k (Set.range x)) (S.subfield_gen y) := by
    refine ⟨fun b => ?_⟩
    have hb : b ∈ adjoin k (Set.range t) := (adjoin_range_is_top_valuation_adjoin_integrality_automorphism (k := k) y).symm ▸ trivial
    have hle : adjoin k (Set.range t) ≤
        (algebraicClosure (adjoin k (Set.range x)) (S.subfield_gen y)).restrictScalars k := by
      rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.2 (hx i)
    exact mem_algebraicClosure_iff.1 (hle hb)
  rw [← Cardinal.mk_fin S.n]
  exact ((hind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 halg)).cardinalMk_eq_trdeg).symm

theorem valuation_comap_factorization (h : S.span_relation_weighted_sum_generators y) {O : ValuationSubring Ω} {D : Ideal S.R} (hD : S.is_good_prime D) (hc : valuation_ideal_condition O y D) :
    ∃ v : surjective_valuation_structure k (S.subfield_gen y), O.comap (algebraMap (S.subfield_gen y) Ω) = valuation_subring_of_valuation_reduction_valuation_roth v := by
  let t : S.ι → S.subfield_gen y := fun i => ⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have : FiniteDimensional (adjoin k (Set.range t)) (S.subfield_gen y) := by
    have key : adjoin k (Set.range t) = ⊤ := adjoin_range_is_top_valuation_adjoin_integrality_automorphism y
    generalize adjoin k (Set.range t) = F at key ⊢
    subst key
    have := Module.Free.of_divisionRing (⊤ : IntermediateField k (S.subfield_gen y)) (S.subfield_gen y)
    exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top
  obtain ⟨hO, h_key_input, hD'⟩ := hc
  have hc' : valuation_ideal_condition (O.comap (algebraMap (S.subfield_gen y) Ω)) t D := by
    refine ⟨fun c => hO c, fun i => h_key_input i, fun P => ?_⟩
    rw [hD' P, comap_valuation_lt_one_iff_valuation_adjoin_integrality_automorphism]
    have : algebraMap (S.subfield_gen y) Ω (aeval t P) = aeval y P := by
      change (S.subfield_gen y).val (aeval t P) = _
      rw [MvPolynomial.comp_aeval_apply]
      rfl
    rw [this]
  obtain ⟨v, fatou_component, -⟩ := valuation_ring_extension_exists_reduction_valuation_roth t _ D hc' (by rw [transcendence_degree_equals_n h]; exact hD.2.2)
  exact ⟨v, fatou_component.symm⟩
theorem algebraic_preservation_under_injective_hom {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] (f : K →ₐ[F] L) (s : Set K) {x : K} :
    IsAlgebraic (Algebra.adjoin F (f '' s)) (f x) ↔ IsAlgebraic (Algebra.adjoin F s) x := by
  let e : Algebra.adjoin F s ≃ₐ[F] Algebra.adjoin F (f '' s) :=
    (Subalgebra.equivMapOfInjective _ f f.toRingHom.injective).trans
      (Subalgebra.equivOfEq _ _ (AlgHom.map_adjoin f s))
  exact isAlgebraic_ringHom_iff_of_comp_eq e (f : K →+* L) f.toRingHom.injective (by ext; rfl)

theorem integral_preservation_under_hom {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] (f : K →ₐ[F] L) (s : Set K) {x : K} (hx : IsIntegral (Algebra.adjoin F s) x) :
    IsIntegral (Algebra.adjoin F (f '' s)) (f x) := by
  let e : Algebra.adjoin F s ≃ₐ[F] Algebra.adjoin F (f '' s) :=
    (Subalgebra.equivMapOfInjective _ f f.toRingHom.injective).trans
      (Subalgebra.equivOfEq _ _ (AlgHom.map_adjoin f s))
  exact IsIntegral.map_of_comp_eq (e : Algebra.adjoin F s →+* Algebra.adjoin F (f '' s)) (f : K →+* L)
    (by ext; rfl) hx

theorem valuation_unit_integral_product (h : S.span_relation_weighted_sum_generators y) {O : ValuationSubring Ω} {D : Ideal S.R} (hD : S.is_good_prime D) (hc : valuation_ideal_condition O y D) {b : Ω}
    (hb : b ∈ O) (hb' : IsAlgebraic (S.subfield_gen y) b) :
    ∃ s, O.valuation s = 1 ∧ IsIntegral (m_theorem k y) s ∧ IsIntegral (m_theorem k y) (s * b) := by
  set K : IntermediateField k Ω := IntermediateField.adjoin k (insert b (Set.range y)) with hK
  have y_hyp : ∀ i, y i ∈ K := fun i =>
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have h_derivative_bound_2 : b ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  let t : S.ι → K := fun i => ⟨y i, y_hyp i⟩
  let b₀ : K := ⟨b, h_derivative_bound_2⟩
  let f : K →ₐ[k] Ω := K.val
  have hft : f '' Set.range t = Set.range y := by
    rw [← Set.range_comp]; rfl
  have hb₀ : IsAlgebraic (Algebra.adjoin k (Set.range t)) b₀ := by
    rw [← algebraic_preservation_under_injective_hom f, hft]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 hb'
  have htop : IntermediateField.adjoin k (insert b₀ (Set.range t)) = ⊤ := by
    apply IntermediateField.map_injective f
    rw [IntermediateField.adjoin_map, Set.image_insert_eq, hft, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have hfin : FiniteDimensional (IntermediateField.adjoin k (Set.range t)) K := by
    have h1 := IntermediateField.adjoin.finiteDimensional
      (IntermediateField.isAlgebraic_adjoin_iff.2 hb₀).isIntegral
    have h2 : (IntermediateField.adjoin k (Set.range t))⟮b₀⟯ = ⊤ := by
      apply IntermediateField.restrictScalars_injective k
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.union_singleton, htop]
    rw [h2] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have pred_trace : Algebra.trdeg k K = S.n := by
    let p : Fin S.n → K := fun i => t (.inl i)
    have hp : AlgebraicIndependent k p := AlgebraicIndependent.of_comp f (algebraic_independence_under_hypothesis h)
    have hfp : f '' Set.range p = Set.range (S.frame_point_map y) := by
      rw [← Set.range_comp]; rfl
    have adjoin_algebraic : ∀ j, IsAlgebraic (Algebra.adjoin k (Set.range p)) (t j) := fun j => by
      rw [← algebraic_preservation_under_injective_hom f, hfp]
      exact (integral_element_under_hypothesis (implies_valuation_adjoin_integrality_automorphism h) j).isAlgebraic
    have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range p)) K := ⟨fun a => by
      have ha : IsAlgebraic (Algebra.adjoin k (insert b₀ (Set.range t))) a := by
        rw [← IntermediateField.isAlgebraic_adjoin_iff]
        exact isAlgebraic_algebraMap
          (⟨a, by rw [htop]; trivial⟩ : IntermediateField.adjoin k (insert b₀ (Set.range t)))
      refine ha.adjoin_of_forall_isAlgebraic fun x hx => ?_
      rcases hx.1 with rfl | ⟨j, rfl⟩
      · exact hb₀.adjoin_of_forall_isAlgebraic fun x hx => by
          obtain ⟨j, rfl⟩ := hx.1
          exact adjoin_algebraic j
      · exact adjoin_algebraic j⟩
    rw [← (hp.isTranscendenceBasis_iff_isAlgebraic.2 halg).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hc' : valuation_ideal_condition (O.comap (f : K →+* Ω)) t D := by
    refine ⟨fun c => ?_, fun i => hc.2.1 i, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap]
      exact (f.commutes c).symm ▸ hc.1 c
    · rw [hc.2.2 P, comap_valuation_lt_one_iff_valuation_adjoin_integrality_automorphism]
      have : f (aeval t P) = aeval y P := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
      exact Iff.of_eq (congrArg (fun a => O.valuation a < 1) this.symm)
  obtain ⟨v, fatou_component, hon⟩ := valuation_ring_extension_exists_reduction_valuation_roth t _ D hc' (by rw [hD.2.2, pred_trace])
  have hg : v.valuation_bound_by_exp b₀ 0 := by
    rw [v.zero_iff_val_le_one, ← Valuation.mem_valuationSubring_iff]
    change b₀ ∈ valuation_subring_of_valuation_reduction_valuation_roth v
    rw [fatou_component]
    exact hb
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩ := exists_integral_element_with_unit_valuation t hon hg
  refine ⟨f s, ?_, ?_, ?_⟩
  · have heq : v.val.IsEquiv (O.comap (f : K →+* Ω)).valuation := by
      rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
      exact fatou_component
    have h1 : (O.comap (f : K →+* Ω)).valuation s = 1 := by
      rw [← map_one (O.comap (f : K →+* Ω)).valuation, ← heq.eq_iff, hs1, map_one]
    have h2 := comap_valuation_le_iff_valuation_subring_ring_homomorphism (f : K →+* Ω) O s 1
    have h3 := comap_valuation_le_iff_valuation_subring_ring_homomorphism (f : K →+* Ω) O 1 s
    simp only [h1, map_one, le_refl, true_iff] at h2 h3
    exact le_antisymm h2 h3
  · have := integral_preservation_under_hom f _ pfaffian_as_determinant_of_submatrix
    rwa [hft] at this
  · have := integral_preservation_under_hom f _ h_unit_valuation_2
    rwa [hft, map_mul] at this
theorem integral_equivalence_under_composition {κ K L ι' : Type} [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra κ L]
    (f : K →ₐ[κ] L) (u : ι' → K) (b : K) : IsIntegral (Algebra.adjoin κ (Set.range (f ∘ u))) (f b) ↔
      IsIntegral (Algebra.adjoin κ (Set.range u)) b := by
  have hA : ∀ a, a ∈ Algebra.adjoin κ (Set.range (f ∘ u)) ↔ ∃ a' ∈ Algebra.adjoin κ (Set.range u), f a' = a := by
    intro a
    rw [Set.range_comp, Algebra.adjoin_image]
    exact Subalgebra.mem_map
  rw [D.integral_iff_valuation_subring, D.integral_iff_valuation_subring]
  constructor
  · intro H O hO
    obtain ⟨O', h_comap_bound⟩ := exists_lies_over_height_one (f : K →+* L) O
    have hb : b ∈ O'.comap (f : K →+* L) := H O' fun a ha => by
      obtain ⟨a', ha', rfl⟩ := (hA a).1 ha
      have : a' ∈ O'.comap (f : K →+* L) := h_comap_bound ▸ hO a' ha'
      exact this
    rwa [h_comap_bound] at hb
  · intro H O hO
    exact H (O.comap (f : K →+* L)) fun a ha => hO _ ((hA _).2 ⟨a, ha, rfl⟩)

theorem valuation_lt_one_iff_val_lt_one_valuation_adjoin_integrality_automorphism {κ K : Type} [Field κ] [Field K] [Algebra κ K] (v : surjective_valuation_structure κ K) (a : K) :
    (valuation_subring_of_valuation_reduction_valuation_roth v).valuation a < 1 ↔ v.val a < 1 :=
  (Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one.symm

theorem valuation_map_eq_zero_iff_val_lt_one {κ K : Type} [Field κ] [Field K] [Algebra κ K] (v : surjective_valuation_structure κ K) {a : K}
    (ha : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v a = 0 ↔ v.val a < 1 := by
  simp only [valuation_reduced_set, ha, dite_true]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, ← valuation_lt_one_iff_val_lt_one_valuation_adjoin_integrality_automorphism]

theorem aeval_preserves_valuation_subring_and_residue {κ K ι' : Type} [Field κ] [Field K] [Algebra κ K] (v : surjective_valuation_structure κ K) (u : ι' → K)
    (hu : ∀ i, u i ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (P : MvPolynomial ι' κ) :
    aeval u P ∈ valuation_subring_of_valuation_reduction_valuation_roth v ∧ aeval (fun i => valuation_reduced_set v (u i)) P = valuation_reduced_set v (aeval u P) := by
  have h_main_bound : ∀ a (h : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v), valuation_reduced_set v a = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨a, h⟩ := fun a h => by simp only [valuation_reduced_set, h, dite_true]
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨by simpa using k_in_integral_closure_range v a, ?_⟩
    rw [aeval_C, aeval_C, h_main_bound _ (k_in_integral_closure_range v a)]
    rfl
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := hq
    have hs : aeval u p + aeval u q ∈ valuation_subring_of_valuation_reduction_valuation_roth v := add_mem hp1 integral_valued_implies_bounded_denominator
    refine ⟨by simpa using hs, ?_⟩
    rw [map_add, map_add, hp2, norm_inv_two_rat_le_one, h_main_bound _ hs, h_main_bound _ hp1, h_main_bound _ integral_valued_implies_bounded_denominator, ← map_add]
    rfl
  | mul_X p i hp =>
    obtain ⟨hp1, hp2⟩ := hp
    have hs : aeval u p * u i ∈ valuation_subring_of_valuation_reduction_valuation_roth v := mul_mem hp1 (hu i)
    refine ⟨by simpa using hs, ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, hp2, h_main_bound _ hs, h_main_bound _ hp1, h_main_bound _ (hu i), ← map_mul]
    rfl

theorem exists_numerator_clearing (h : S.span_relation_weighted_sum_generators y) {D : Ideal S.R} (hD : D.IsPrime) {c : Ω} (hc : IsAlgebraic (S.subfield_gen y) c)
    (H : ∀ (O : ValuationSubring Ω) (D' : Ideal S.R), S.is_good_prime D' → D' ≤ D → valuation_ideal_condition O y D' → c ∈ O) :
    ∃ s ∉ D, IsIntegral (m_theorem k y) (aeval y s * c) := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ⟨1, fun h1 => hD.ne_top ((Ideal.eq_top_iff_one D).2 h1), by rw [mul_zero]; exact isIntegral_zero⟩
  let E : IntermediateField k Ω := IntermediateField.adjoin k (insert c (Set.range y))
  have h_y_witness_2 : ∀ i, y i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have h_ce_upper : c ∈ E := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  let t : S.ι → E := fun i => ⟨y i, h_y_witness_2 i⟩
  let large_bound_formula : E := ⟨c, h_ce_upper⟩
  have h_alg_map_in_e : large_bound_formula ≠ 0 := fun h0 => hc0 (congrArg Subtype.val h0)
  let f : E →ₐ[k] Ω := E.val
  let F : IntermediateField k E := IntermediateField.adjoin k (Set.range t)
  have hcF : IsIntegral F large_bound_formula := by
    have hc' : IsAlgebraic (Algebra.adjoin k (Set.range y)) c :=
      IntermediateField.isAlgebraic_adjoin_iff.1 hc
    obtain ⟨a, ha0, ha⟩ := hc'.exists_integral_multiple
    obtain ⟨a', ha', bilinear_form_add_left_pointwise_product_bilinear_shift⟩ : ∃ a' ∈ Algebra.adjoin k (Set.range t), f a' = a := by
      have : (a : Ω) ∈ Algebra.adjoin k (Set.range (f ∘ t)) := a.2
      rw [Set.range_comp, Algebra.adjoin_image] at this
      exact Subalgebra.mem_map.1 this
    have hint : IsIntegral (Algebra.adjoin k (Set.range t)) (a' * large_bound_formula) := by
      rw [← integral_equivalence_under_composition f, map_mul, bilinear_form_add_left_pointwise_product_bilinear_shift]
      exact ha
    have h_a_ne_zero : a' ≠ 0 := fun h0 => ha0 (Subtype.ext (by rw [← bilinear_form_add_left_pointwise_product_bilinear_shift, h0, map_zero]; rfl))
    have halg : IsAlgebraic (Algebra.adjoin k (Set.range t)) large_bound_formula :=
      IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h_a_ne_zero)
        (isAlgebraic_algebraMap (⟨a', ha'⟩ : Algebra.adjoin k (Set.range t))) hint.isAlgebraic
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 halg).isIntegral
  have evaluate_at_onepoint : FiniteDimensional F E := by
    have h1 : FiniteDimensional F F⟮large_bound_formula⟯ := IntermediateField.adjoin.finiteDimensional hcF
    have htop : (F⟮large_bound_formula⟯ : IntermediateField F E) = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      have hle : E ≤ ((F⟮large_bound_formula⟯ : IntermediateField F E).restrictScalars k).map f := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (rfl | ⟨i, rfl⟩)
        · exact (IntermediateField.mem_map _).2 ⟨large_bound_formula, IntermediateField.mem_adjoin_simple_self F large_bound_formula, rfl⟩
        · exact (IntermediateField.mem_map _).2 ⟨t i, IntermediateField.algebraMap_mem _
            (⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : F), rfl⟩
      obtain ⟨z', hz', z_decomposition⟩ := (IntermediateField.mem_map _).1 (hle z.2)
      rwa [show z' = z from Subtype.ext z_decomposition] at hz'
    rw [htop] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv
  have hn : Algebra.trdeg k E = S.n := by
    let x : Fin S.n → E := fun i => t (.inl i)
    have hind : AlgebraicIndependent k x := AlgebraicIndependent.of_comp f (algebraic_independence_under_hypothesis h)
    have hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range x)) (t j) := fun j =>
      (integral_equivalence_under_composition f x (t j)).1 (integral_element_under_hypothesis (implies_valuation_adjoin_integrality_automorphism h) j)
    have is_algebraic_instance : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) E := ⟨fun a => by
      have ha : IsAlgebraic (Algebra.adjoin k (Set.range t)) a :=
        IntermediateField.isAlgebraic_adjoin_iff.1 (is_algebraic_instance.isAlgebraic a)
      refine ha.adjoin_of_forall_isAlgebraic fun z hz => ?_
      obtain ⟨j, rfl⟩ := hz.1
      exact (hint j).isAlgebraic⟩
    have hb : IsTranscendenceBasis k x :=
      isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨hind, halg⟩
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hP : ∀ v : surjective_valuation_structure k E, ∃ P : S.R, P ∉ D ∧ (residue_trdeg_condition t v → v.to_fin_conversion large_bound_formula < 0 → v.valuation_bound_by_exp (aeval t P) 1) := by
    intro v
    by_cases fatou_component : residue_trdeg_condition t v ∧ v.to_fin_conversion large_bound_formula < 0
    swap
    · exact ⟨1, fun h1 => hD.ne_top ((Ideal.eq_top_iff_one D).2 h1), fun h1 h2 => (fatou_component ⟨h1, h2⟩).elim⟩
    obtain ⟨fatou_component, hneg⟩ := fatou_component
    have htv : ∀ i, t i ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun i => v.zero_iff_val_le_one.1 (fatou_component.1 i)
    obtain ⟨O, hO⟩ := exists_lies_over_height_one (f : E →+* Ω) (valuation_subring_of_valuation_reduction_valuation_roth v)
    have hmem : ∀ a : E, f a ∈ O ↔ a ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun a => by rw [← hO]; rfl
    have hlt : ∀ a : E, O.valuation (f a) < 1 ↔ v.val a < 1 := fun a => by
      have := comap_valuation_lt_one_iff_valuation_adjoin_integrality_automorphism (f : E →+* Ω) O a
      rw [hO, valuation_lt_one_iff_val_lt_one_valuation_adjoin_integrality_automorphism] at this
      exact this.symm
    have h_val_ideal : valuation_ideal_condition O y (witt_ideal k fun i => valuation_reduced_set v (t i)) := by
      refine ⟨fun c' => (hmem _).2 (k_in_integral_closure_range v c'), fun i => (hmem (t i)).2 (htv i), fun P => ?_⟩
      obtain ⟨h1, h2⟩ := aeval_preserves_valuation_subring_and_residue v t htv P
      have hfP : f (aeval t P) = aeval y P := MvPolynomial.comp_aeval_apply t f P
      rw [witt_ideal, RingHom.mem_ker, h2, valuation_map_eq_zero_iff_val_lt_one v h1, ← hlt, hfP]
    have log_height_division_bound : S.is_good_prime (witt_ideal k fun i => valuation_reduced_set v (t i)) := by
      obtain ⟨hprime, hle⟩ := prime_ideal_from_valuation_subring_valuation_adjoin_integrality_automorphism h_val_ideal
      refine ⟨hprime, h ▸ hle, ?_⟩
      rw [← reduction_valuation_roth.D.eq_trdeg_quotient, fatou_component.2, hn]
    have hnot : ¬ (witt_ideal k fun i => valuation_reduced_set v (t i)) ≤ D := fun hle => by
      have h_s_c_ne_zero : large_bound_formula ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (hmem large_bound_formula).1 (H O _ log_height_division_bound hle h_val_ideal)
      have := (v.le_valuation_iff_int h_alg_map_in_e).1 (v.zero_iff_val_le_one.2 h_s_c_ne_zero)
      omega
    obtain ⟨P, hP1, hP2⟩ := Set.not_subset.1 hnot
    refine ⟨P, hP2, fun _ _ => ?_⟩
    obtain ⟨h1, h2⟩ := aeval_preserves_valuation_subring_and_residue v t htv P
    rw [v.val_lt_one_iff_val_pos, ← valuation_map_eq_zero_iff_val_lt_one v h1, ← h2]
    exact hP1
  choose P h_product_bound_3 h_matrix_identity using hP
  have hfin := nonzero_valuation_finite_reduction_valuation_roth (k := k) t h_alg_map_in_e
  set T := hfin.toFinset
  let m : surjective_valuation_structure k E → ℕ := fun v => (-v.to_fin_conversion large_bound_formula).toNat
  refine ⟨∏ v ∈ T, P v ^ m v, fun hmem => ?_, ?_⟩
  · obtain ⟨v, -, fatou_component⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hD)).1 hmem
    exact h_product_bound_3 v (hD.mem_of_pow_mem _ fatou_component)
  · have hf : aeval y (∏ v ∈ T, P v ^ m v) * c = f (aeval t (∏ v ∈ T, P v ^ m v) * large_bound_formula) := by
      rw [map_mul, MvPolynomial.comp_aeval_apply]
      rfl
    rw [hf]
    refine (integral_equivalence_under_composition f t _).2 (integral_from_all_valuations_vanishing (k := k) t fun w hw => ?_)
    rw [map_prod]
    by_cases hw' : w.to_fin_conversion large_bound_formula < 0
    · have h_w_mem_t : w ∈ T := hfin.mem_toFinset.2 ⟨hw, hw'.ne⟩
      have h1 : w.valuation_bound_by_exp (∏ v ∈ T, aeval t (P v ^ m v)) (∑ v ∈ T, if v = w then (m w : ℤ) else 0) :=
        surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x fun v _ => by
          split_ifs with hvw
          · subst hvw
            simpa [map_pow] using (h_matrix_identity v hw hw').pow (m v)
          · exact surjective_valuation_structure.valuation_bound_by_exp.aeval hw.1 _
      simp only [Finset.sum_ite_eq', h_w_mem_t, ite_true] at h1
      refine (h1.mul (w.at_valuation large_bound_formula)).mono ?_
      simp only [m]
      omega
    · have h0 : w.valuation_bound_by_exp large_bound_formula 0 := (w.le_valuation_iff_int h_alg_map_in_e).2 (by omega)
      simpa using (surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x (n := fun _ => (0 : ℤ)) fun v _ => surjective_valuation_structure.valuation_bound_by_exp.aeval hw.1 (P v ^ m v)).mul h0
end sys

end
end reduction_valuation_roth.quotient_eval_jacobian_determinant
