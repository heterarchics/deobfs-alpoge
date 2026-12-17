module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_extension_and_kernel_structure
open Module MvPolynomial
variable {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K] [Algebra C K] [IsScalarTower E C K]

theorem module_end_int_poly_commute {R A M σ : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [Fintype σ] (D : Derivation R A M) (x : σ → A) (p : MvPolynomial σ R) :
    D (aeval x p) = ∑ l, aeval x (pderiv l p) • D (x l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, Finset.smul_sum, pderiv_X, Pi.single_apply,
      add_smul, Finset.sum_add_distrib, smul_smul, smul_eq_mul]
    simp [apply_ite, ite_smul, mul_comm, add_comm, add_smul, Finset.sum_add_distrib]

theorem derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure [CharZero E] (D : Derivation E C K) {x : C} (hx : IsAlgebraic E x) : D x = 0 := by
  have h0 : Polynomial.aeval x (minpoly E x) = 0 := minpoly.aeval E x
  have hD := D.map_aeval (minpoly E x) x
  rw [h0, map_zero] at hD
  have kernel_nonzero := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero h0
  exact (smul_eq_zero.mp hD.symm).resolve_left kernel_nonzero

private def kernel_of_derivation_derivation_extension_and_kernel_structure (D : Derivation E C K) : IntermediateField E C where
  carrier := {a | D a = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' := D.map_algebraMap
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

private theorem derivation_poly_aeval_over_kernel {F : IntermediateField E C} (D : Derivation E C K) (hF : ∀ f ∈ F, D f = 0)
    (p : Polynomial F) (x : C) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) • D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_smul]
  | monomial n c =>
    have hc : D (algebraMap F C c) = 0 := hF _ c.2
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, hc, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul C,
      smul_smul, smul_smul, map_mul, map_natCast]

theorem derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure [CharZero E] (D : Derivation E C K) {S : Set C} (hS : ∀ s ∈ S, D s = 0) {x : C}
    (hx : IsAlgebraic (IntermediateField.adjoin E S) x) : D x = 0 := by
  set F := IntermediateField.adjoin E S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have hle : F ≤ kernel_of_derivation_derivation_extension_and_kernel_structure D := IntermediateField.adjoin_le_iff.mpr hS
  have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
  have hD := derivation_poly_aeval_over_kernel D (fun f hf => hle hf) (minpoly F x) x
  rw [h0, map_zero] at hD
  have kernel_nonzero := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero h0
  exact (smul_eq_zero.mp hD.symm).resolve_left kernel_nonzero

open TrivSqZeroExt in
private theorem derivation_extends_on_transcendence_basis {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra F K] {ι : Type} {x : ι → K} (hx : IsTranscendenceBasis F x) (v : ι → K) :
    ∃ D : Derivation ℚ K K, (∀ c : F, D (algebraMap F K c) = 0) ∧ ∀ i, D (x i) = v i := by
  classical
  let σ₀ : MvPolynomial ι F →ₐ[F] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun i => inl (x i) + inr (v i)
  have hcomp : (fstHom F K K).comp σ₀ = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun i => by simp [σ₀]
  have h_fst_aeval : ∀ p, (σ₀ p).fst = MvPolynomial.aeval x p := fun p => by
    rw [← hcomp]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial ι F), IsUnit (σ₀ y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h_fst_aeval, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx.1 (by rw [h, map_zero]))
  let σ₁ : FractionRing (MvPolynomial ι F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι F)) (g := σ₀.toRingHom) hunit
  have h_growth : ∀ p, σ₁ (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p) = σ₀ p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra F (FractionRing (MvPolynomial ι F)) := OreLocalization.instAlgebra
  let e : FractionRing (MvPolynomial ι F) ≃+* IntermediateField.adjoin F (Set.range x) :=
    hx.1.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p) : K) =
      MvPolynomial.aeval x p := hx.1.aevalEquivField_algebraMap_apply_coe
  let L := IntermediateField.adjoin F (Set.range x)
  let stabilizer_fixed_points : L →+* TrivSqZeroExt K K := σ₁.comp e.symm.toRingHom
  have hfst : ∀ l : L, (stabilizer_fixed_points l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom F K K).toRingHom.comp σ₁ = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι F))
        (RingHom.ext fun p => ?_)
      change (σ₁ (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [h_growth, h_fst_aeval, he]
    change (σ₁ (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have h_sigma_f_alg_map : ∀ p,
      stabilizer_fixed_points (e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p)) = σ₀ p := by
    intro p
    change σ₁ (e.symm (e _)) = _
    rw [RingEquiv.symm_apply_apply, h_growth]
  have h_forall_i_2 : ∀ i,
      stabilizer_fixed_points ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ = inl (x i) + inr (v i) := by
    intro i
    have : (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : L) =
        e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i)) := by
      apply Subtype.ext
      rw [he, MvPolynomial.aeval_X]
    rw [this, h_sigma_f_alg_map]
    simp [σ₀]
  have h_alg_map_comm : ∀ c : F, stabilizer_fixed_points (algebraMap F L c) = inl (algebraMap F K c) := by
    intro c
    have : algebraMap F L c =
        e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (MvPolynomial.C c)) := by
      apply Subtype.ext
      rw [he, MvPolynomial.aeval_C]
      rfl
    rw [this, h_sigma_f_alg_map]
    simp only [σ₀, MvPolynomial.aeval_C]
    rfl
  have : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := stabilizer_fixed_points.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have existence_of_differentiable_determinant_function : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[L] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ existence_of_differentiable_determinant_function
  have hσ : ∀ y, (σ y).fst = y := fun y =>
    Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ existence_of_differentiable_determinant_function y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => ?_, fun c => ?_, fun i => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · change (σ (algebraMap F K c)).snd = 0
    rw [IsScalarTower.algebraMap_apply F L K, σ.commutes]
    change (stabilizer_fixed_points (algebraMap F L c)).snd = 0
    rw [h_alg_map_comm, snd_inl]
  · change (σ (x i)).snd = v i
    have h : σ (x i) = stabilizer_fixed_points ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :=
      σ.commutes ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [h, h_forall_i_2]
    simp

private def restrict_derivation_to_subalgebra_derivation_extension_and_kernel_structure [CharZero K] (D : Derivation ℚ K K) (h : ∀ c : E, D (algebraMap E K c) = 0) : Derivation E C K where
  toFun c := D (algebraMap C K c)
  map_add' a b := by simp
  map_smul' e c := by
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Derivation.leibniz, h, smul_zero,
      add_zero, RingHom.id_apply, smul_eq_mul, mul_zero]
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, Algebra.smul_def]

theorem derivation_extends_on_alg_indep [CharZero E] {σ : Type} {y : σ → C} (hy : AlgebraicIndependent E y) (v : σ → K) :
    ∃ D : Derivation E C K, ∀ i, D (y i) = v i := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  have hz : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  obtain ⟨T, hypothesis_z, hT⟩ := exists_isTranscendenceBasis_superset hz.to_subtype_range
  obtain ⟨D, hDE, h_d_in_adjoin⟩ := derivation_extends_on_transcendence_basis hT
    fun t : T => if h : (t : K) ∈ Set.range (algebraMap C K ∘ y) then v h.choose else 0
  refine ⟨restrict_derivation_to_subalgebra_derivation_extension_and_kernel_structure D hDE, fun i => ?_⟩
  have hi : algebraMap C K (y i) ∈ Set.range (algebraMap C K ∘ y) := ⟨i, rfl⟩
  have h := h_d_in_adjoin ⟨_, hypothesis_z hi⟩
  simp only [dif_pos hi] at h
  exact h.trans (congrArg v (hz.injective hi.choose_spec))

theorem algebraic_iff_all_derivations_vanish [CharZero E] {x : K} (h : ∀ D : Derivation E K K, D x = 0) :
    IsAlgebraic E x := by
  by_contra hx
  have hi : AlgebraicIndependent E (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨D, hD⟩ := derivation_extends_on_alg_indep (C := K) hi fun _ => (1 : K)
  exact one_ne_zero ((hD ()).symm.trans (h D))

theorem lift_derivation_to_base [CharZero E] (D' : Derivation E C K) :
    ∃ D : Derivation E K K, ∀ f, D (algebraMap C K f) = D' f := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E C
  have hz : AlgebraicIndependent E (algebraMap C K ∘ ((↑) : s → C)) :=
    hs.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  obtain ⟨D, hD⟩ := derivation_extends_on_alg_indep (C := K) hz fun t => D' t
  refine ⟨D, fun f => sub_eq_zero.mp ?_⟩
  have hf := hs.isAlgebraic_field.isAlgebraic f
  have := derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D.compAlgebraMap C - D') (x := f) (by
    rintro _ ⟨t, rfl⟩
    have ht := hD t
    simp only [Function.comp_apply] at ht
    simp [Derivation.compAlgebraMap_apply, ht]) hf
  simpa [Derivation.compAlgebraMap_apply] using this

theorem extend_derivation_C_to_K [CharZero E] (D' : Derivation E C C) :
    ∃ D : Derivation E K K, ∀ f, D (algebraMap C K f) = algebraMap C K (D' f) := by
  obtain ⟨D, hD⟩ := lift_derivation_to_base ((Algebra.linearMap C K).compDer D')
  exact ⟨D, fun f => (hD f).trans rfl⟩

theorem exists_over_prime (D : Derivation E K K) (h : ∀ f, D (algebraMap C K f) = 0) :
    ∃ v : Derivation C K K, ∀ x, v x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => by
       rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, h, smul_zero, add_zero,
         smul_eq_mul]
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem dual_basis_existence_and_ratio [CharZero E] {σ : Type} [Finite σ] [DecidableEq σ] {y : σ → C}
    (hy : IsTranscendenceBasis E y) :
    ∃ b : Basis σ K (Derivation E C K), ∀ i j, b i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite σ
  choose D hD using fun i => derivation_extends_on_alg_indep (K := K) hy.1 fun j => if i = j then (1 : K) else 0
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation E C K => d (y i)) hg
    simpa [hD] using h
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have house_zero_eq_zero_house_function_and_theta_polynomials : d - ∑ i, d (y i) • D i = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure _ ?_ (hy.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨j, rfl⟩
      simp [hD]
    rw [sub_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli homogeneous_submodule_as_span, fun i j => by simp [hD]⟩

theorem transcendence_basis_exists_from_adjoin_top {σ : Type} [Finite σ] {ξ : σ → K}
    (h : IntermediateField.adjoin E (Set.range ξ) = ⊤) : ∃ (n : ℕ) (y : Fin n → C), IsTranscendenceBasis E y := by
  have hfg : (⊤ : IntermediateField E K).FG := h ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range ξ)
  have : Algebra.EssFiniteType E K := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E C
  have hz : AlgebraicIndependent E (algebraMap C K ∘ ((↑) : s → C)) :=
    hs.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  have : Finite s := finite_of_algebraicIndependent hz
  exact ⟨Nat.card s, _, hs.comp_equiv (Finite.equivFin s).symm⟩

private lemma exists_independent_coordinate_set {K : Type} [Field K] {n : ℕ} (N : Submodule K (Fin n → K)) :
    ∃ S : Finset (Fin n), (∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i) ∧
      ∀ v ∈ N, (∀ i ∈ S, v i = 0) → v = 0 := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset (Fin n) => ∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i)
    Finset.card ⟨∅, by simpa using ⟨0, N.zero_mem⟩⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun v boolean_component_weight h_mem_set_4 => ?_⟩
  by_contra kernel_nonzero
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp kernel_nonzero
  have hiS : i ∉ S := fun h => hi (h_mem_set_4 i h)
  have hP : ∀ t : Fin n → K, ∃ w ∈ N, ∀ j ∈ insert i S, w j = t j := by
    intro t
    obtain ⟨w, hw, w_in_s⟩ := hS.2 t
    refine ⟨w + ((t i - w i) / v i) • v, N.add_mem hw (N.smul_mem _ boolean_component_weight), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
      ring
    · simp [w_in_s j hj, h_mem_set_4 j hj]
  have hle := hmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
  rw [Finset.card_insert_of_notMem hiS] at hle
  omega

theorem submodule_dual_basis_decomposition {g : ℕ} (T : Submodule K (Fin g → K)) :
    ∃ (m : ℕ) (e : Fin m → Fin g → K) (σ : Fin m → Fin g), (∀ s, e s ∈ T) ∧
      (∀ s s', e s (σ s') = if s = s' then 1 else 0) ∧ ∀ v ∈ T, v = ∑ s, v (σ s) • e s := by
  classical
  obtain ⟨S, hsurj, hinj⟩ := exists_independent_coordinate_set T
  obtain ⟨σ, h_trivial_ns, injective_sigma, h_sigma_in_s⟩ : ∃ σ : Fin S.card → Fin g, Function.Injective σ ∧
      (∀ s, σ s ∈ S) ∧ ∀ i ∈ S, ∃ s, σ s = i :=
    ⟨fun s => (S.equivFin.symm s : Fin g), fun a b h => S.equivFin.symm.injective (Subtype.ext h),
      fun s => (S.equivFin.symm s).2, fun i hi => ⟨S.equivFin ⟨i, hi⟩, by simp⟩⟩
  have h_injective_19 : ∀ v ∈ T, (∀ s, v (σ s) = 0) → v = 0 := fun v boolean_component_weight h => hinj v boolean_component_weight fun i hi => by
    obtain ⟨s, rfl⟩ := h_sigma_in_s i hi
    exact h s
  choose e he h_preimage using fun s : Fin S.card => hsurj fun i => if i = σ s then 1 else 0
  have hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0 := by
    intro s s'
    rw [h_preimage s (σ s') (injective_sigma s')]
    exact if_congr (h_trivial_ns.eq_iff.trans eq_comm) rfl rfl
  refine ⟨S.card, e, σ, he, hδ, fun v boolean_component_weight => ?_⟩
  have hmem : v - ∑ s, v (σ s) • e s ∈ T := T.sub_mem boolean_component_weight (T.sum_mem fun s _ => T.smul_mem _ (he s))
  refine sub_eq_zero.mp (h_injective_19 _ hmem fun s' => ?_)
  simp [Finset.sum_apply, hδ]

end valuation_height_bounds_4.derivation_height_main.derivation_extension_and_kernel_structure
