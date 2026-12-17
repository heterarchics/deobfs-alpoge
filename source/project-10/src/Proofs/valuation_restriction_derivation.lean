module
public import Proofs.ultrafilter_discriminant_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.weighted_family.derivation_valuation_restriction_tools
open NumberField Module TrivSqZeroExt

theorem derivation_on_transcendence_basis_homogeneous_aeval_and_localization {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {ι : Type} {x : ι → K} (hx : IsTranscendenceBasis κ x) (v : ι → K) :
    ∃ D : Derivation ℚ K K, (∀ c ∈ κ, D c = 0) ∧ ∀ i, D (x i) = v i := by
  classical
  let h_prime_order : MvPolynomial ι κ →ₐ[κ] TrivSqZeroExt K K := MvPolynomial.aeval fun i => inl (x i) + inr (v i)
  have h0 : (fstHom κ K K).comp h_prime_order = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun i => by
      show (h_prime_order (MvPolynomial.X i)).fst = MvPolynomial.aeval x (MvPolynomial.X i)
      simp only [h_prime_order, MvPolynomial.aeval_X, fst_add, fst_inl, fst_inr, add_zero]
  have k_nonneg : ∀ p, (h_prime_order p).fst = MvPolynomial.aeval x p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial ι κ), IsUnit (h_prime_order y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, k_nonneg, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx.1 (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial ι κ) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι κ)) (g := h_prime_order.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p) = h_prime_order p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra κ (FractionRing (MvPolynomial ι κ)) := OreLocalization.instAlgebra
  let e : FractionRing (MvPolynomial ι κ) ≃+* IntermediateField.adjoin κ (Set.range x) :=
    hx.1.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p) : K) =
      MvPolynomial.aeval x p := hx.1.aevalEquivField_algebraMap_apply_coe
  let L := IntermediateField.adjoin κ (Set.range x)
  let stabilizer_fixed_points : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (stabilizer_fixed_points l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom ℚ K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι κ)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, k_nonneg, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have complex_sign_to_zmod2 : ∀ (p : MvPolynomial ι κ) (y : K) (hy : y ∈ L), MvPolynomial.aeval x p = y →
      stabilizer_fixed_points ⟨y, hy⟩ = h_prime_order p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := stabilizer_fixed_points.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom ℚ K K).toRingHom with commutes' := fun l => hfst l }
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
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ existence_of_differentiable_determinant_function
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ existence_of_differentiable_determinant_function y
  have h_sigma_f_alg_map : ∀ (y : K) (hy : y ∈ L), σ y = stabilizer_fixed_points ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => ?_, fun c hc => ?_, fun i => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · have supported_by_k : c ∈ L := L.algebraMap_mem ⟨c, hc⟩
    show (σ c).snd = 0
    rw [h_sigma_f_alg_map c supported_by_k, complex_sign_to_zmod2 (MvPolynomial.C ⟨c, hc⟩) c supported_by_k (MvPolynomial.aeval_C _ _)]
    simp only [h_prime_order, MvPolynomial.aeval_C]
    rfl
  · have hxL : x i ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    show (σ (x i)).snd = v i
    rw [h_sigma_f_alg_map (x i) hxL, complex_sign_to_zmod2 (MvPolynomial.X i) (x i) hxL (MvPolynomial.aeval_X _ _)]
    simp only [h_prime_order, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

theorem alg_indep_preserved_under_surjective_map {M L ι : Type} [Field M] [Field L] [CharZero M] [CharZero L] (g : M →+* L)
    (κ' : IntermediateField ℚ M) (κ : IntermediateField ℚ L) (is_unit_preserved_under_ring_map : ∀ c ∈ κ', g c ∈ κ)
    (h_normal_form : ∀ c ∈ κ, ∃ c' ∈ κ', g c' = c) {T : ι → M} (hT : AlgebraicIndependent κ' T) :
    AlgebraicIndependent κ (g ∘ T) := by
  let r : κ' →+* κ :=
    { toFun := fun c => ⟨g (c : M), is_unit_preserved_under_ring_map (c : M) c.2⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g (a : M) (b : M))
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g (a : M) (b : M)) }
  have hr : Function.Bijective r :=
    ⟨fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h)), fun c =>
      let ⟨c', hc', h⟩ := h_normal_form c c.2
      ⟨⟨c', hc'⟩, Subtype.ext h⟩⟩
  let f : κ →+* κ' := (RingEquiv.ofBijective r hr).symm.toRingHom
  have hf : ∀ c, g (f c : M) = (c : L) := fun c =>
    congrArg Subtype.val ((RingEquiv.ofBijective r hr).apply_symm_apply c)
  rw [algebraicIndependent_iff] at hT ⊢
  intro p hp
  have h1 : MvPolynomial.aeval T (p.map f) = 0 := by
    apply g.injective
    rw [map_zero, ← hp]
    simp only [MvPolynomial.aeval_def]
    rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
    exact RingHom.ext hf
  exact MvPolynomial.map_injective f f.injective (by rw [hT _ h1, map_zero])

theorem gen_sub_iterate {K K₀ L : Type} [Field K] [Field K₀] [Field L] (J : K₀ →+* L) (ι : K →+* L)
    (h : ∀ p, ∃ q, J q = ι p) : ∃ ι' : K →+* K₀, ∀ p, J (ι' p) = ι p := by
  choose f hf using h
  exact ⟨
    { toFun := f
      map_one' := J.injective (by rw [hf, map_one, map_one])
      map_mul' := fun a b => J.injective (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := J.injective (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => J.injective (by rw [hf, map_add, map_add, hf, hf]) }, hf⟩

def valuation_restriction_derivation_valuation_restriction_tools_dup {K₀ K F : Type} [Field K₀] [Field K] [Field F] (J : K₀ →+* K) (z : valuation_data_diophantine_approximation_framework_2 K F) : valuation_data_diophantine_approximation_framework_2 K₀ F where
  A := z.A.comap J
  φ := z.φ.comp (J.restrict (z.A.comap J) z.A fun _ hx => hx)

theorem valuation_restriction_evaluates {K₀ K F : Type} [Field K₀] [Field K] [Field F] (J : K₀ →+* K) (z : valuation_data_diophantine_approximation_framework_2 K F) (y : K₀) :
    (valuation_restriction_derivation_valuation_restriction_tools_dup J z).val y = z.val (J y) := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  by_cases h : J y ∈ z.A
  · rw [dif_pos (show y ∈ (valuation_restriction_derivation_valuation_restriction_tools_dup J z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show y ∉ (valuation_restriction_derivation_valuation_restriction_tools_dup J z).A from h), dif_neg h]

theorem valuation_zero_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  rw [dif_pos z.A.zero_mem]
  exact map_zero z.φ

theorem valuation_inv_nonzero {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have h1 : z.φ ⟨x, hx⟩ * z.φ ⟨x⁻¹, hx'⟩ = 1 := by
    rw [← map_mul]
    convert map_one z.φ
    exact Subtype.ext (mul_inv_cancel₀ h0)
  unfold valuation_data_diophantine_approximation_framework_2.val at h
  rw [dif_pos hx] at h
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

section auxiliary_system_monotonicity
variable {K₀ K₁ : Type} [Field K₀] [CharZero K₀] [Field K₁] [CharZero K₁] [Algebra K₀ K₁]

def derivation_comp_algebra_map (D : Derivation ℚ K₁ K₁) : Derivation ℚ K₀ K₁ where
  toFun y := D (algebraMap K₀ K₁ y)
  map_add' a b := show D (algebraMap K₀ K₁ (a + b)) = D (algebraMap K₀ K₁ a) + D (algebraMap K₀ K₁ b) by
    rw [map_add, map_add]
  map_smul' q y := show D (algebraMap K₀ K₁ (q • y)) = q • D (algebraMap K₀ K₁ y) by
    rw [map_rat_smul, D.map_smul]
  map_one_eq_zero' := show D (algebraMap K₀ K₁ 1) = 0 by rw [map_one, D.map_one_eq_zero]
  leibniz' a b := show D (algebraMap K₀ K₁ (a * b)) =
      a • D (algebraMap K₀ K₁ b) + b • D (algebraMap K₀ K₁ a) by
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def a, Algebra.smul_def b]

def derivation_extend_algebra_map (D₀ : Derivation ℚ K₀ K₀) : Derivation ℚ K₀ K₁ where
  toFun y := algebraMap K₀ K₁ (D₀ y)
  map_add' a b := show algebraMap K₀ K₁ (D₀ (a + b)) = algebraMap K₀ K₁ (D₀ a) + algebraMap K₀ K₁ (D₀ b) by
    rw [map_add, map_add]
  map_smul' q y := show algebraMap K₀ K₁ (D₀ (q • y)) = q • algebraMap K₀ K₁ (D₀ y) by
    rw [D₀.map_smul, map_rat_smul]
  map_one_eq_zero' := show algebraMap K₀ K₁ (D₀ 1) = 0 by rw [D₀.map_one_eq_zero, map_zero]
  leibniz' a b := show algebraMap K₀ K₁ (D₀ (a * b)) =
      a • algebraMap K₀ K₁ (D₀ b) + b • algebraMap K₀ K₁ (D₀ a) by
    rw [D₀.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, Algebra.smul_def a, Algebra.smul_def b]

def derivation_sub_linear_combination {ι : Type} [Fintype ι] (E : Derivation ℚ K₀ K₁) (c : ι → K₁) (F : ι → Derivation ℚ K₀ K₁) :
    Derivation ℚ K₀ K₁ where
  toFun y := E y - ∑ i, c i * F i y
  map_add' a b := show E (a + b) - ∑ i, c i * F i (a + b) =
      (E a - ∑ i, c i * F i a) + (E b - ∑ i, c i * F i b) by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' q y := show E (q • y) - ∑ i, c i * F i (q • y) = q • (E y - ∑ i, c i * F i y) by
    simp only [Derivation.map_smul, smul_sub, Finset.smul_sum, mul_smul_comm]
  map_one_eq_zero' := show E 1 - ∑ i, c i * F i 1 = 0 by simp
  leibniz' a b := show E (a * b) - ∑ i, c i * F i (a * b) =
      a • (E b - ∑ i, c i * F i b) + b • (E a - ∑ i, c i * F i a) by
    simp only [Derivation.leibniz, mul_add, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, mul_smul_comm]
    abel

end auxiliary_system_monotonicity

theorem derivation_expansion_via_transcendence_basis_derivation_valuation_restriction_tools_dup (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {K₀ K₁ : Type} [Field K₀] [CharZero K₀] [Field K₁] [CharZero K₁]
    (J : K₀ →+* K₁) (infinite_place_coefficient_data : IntermediateField ℚ K₀) {s : ℕ} (T₀ : Fin s → K₀) (hT : IsTranscendenceBasis infinite_place_coefficient_data T₀)
    (D₀ : Fin s → Derivation ℚ K₀ K₀) (boolean_component_weight : ∀ l, ∀ c ∈ infinite_place_coefficient_data, D₀ l c = 0)
    (hd : ∀ l m, D₀ l (T₀ m) = if l = m then 1 else 0) (D : Derivation ℚ K₁ K₁) (hD : ∀ c ∈ infinite_place_coefficient_data, D (J c) = 0)
    (y : K₀) : D (J y) = ∑ l, D (J (T₀ l)) * J (D₀ l y) := by
  letI := J.toAlgebra
  let Δ : Derivation ℚ K₀ K₁ :=
    derivation_sub_linear_combination (derivation_comp_algebra_map D) (fun l => D (J (T₀ l))) fun l => derivation_extend_algebra_map (D₀ l)
  have hκ : ∀ c ∈ infinite_place_coefficient_data, Δ c = 0 := fun c hc => show D (J c) - ∑ l, D (J (T₀ l)) * J (D₀ l c) = 0 by
    simp [hD c hc, boolean_component_weight _ c hc]
  have hb : ∀ m, Δ (T₀ m) = 0 := fun m => show D (J (T₀ m)) - ∑ l, D (J (T₀ l)) * J (D₀ l (T₀ m)) = 0 by
    simp [hd]
  have h := ext K₀ infinite_place_coefficient_data K₁ (Fin s) T₀ hT Δ hκ hb
  have hy : D (J y) - ∑ l, D (J (T₀ l)) * J (D₀ l y) = 0 := congrArg (fun d : Derivation ℚ K₀ K₁ => d y) h
  exact sub_eq_zero.mp hy

theorem sum_distribute_linear_combination {K₁ ι : Type} [Field K₁] [Fintype ι] (c f g : ι → K₁) (a b : K₁) :
    ∑ i, c i * (a * f i + b * g i) = a * ∑ i, c i * f i + b * ∑ i, c i * g i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem derivation_expansion_via_transcendence_data (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {K K₁ : Type} [Field K] [CharZero K] [Field K₁] [CharZero K₁]
    [Algebra K K₁] {s : ℕ} (𝒯 : tower_data_probabilistic_independence_bounds K K₁ s) (E : Derivation ℚ K₁ K₁)
    (hE : ∀ c ∈ 𝒯.κ, E (algebraMap K K₁ c) = 0) (y : K₁) :
    E y = ∑ a, E (algebraMap K K₁ (𝒯.T a)) * 𝒯.D a y := by
  set c : Fin s → K₁ := fun a => E (algebraMap K K₁ (𝒯.T a))
  let Δ : Derivation ℚ K K₁ := derivation_sub_linear_combination (derivation_comp_algebra_map E) c fun a => derivation_comp_algebra_map (𝒯.D a)
  have hκ : ∀ x ∈ 𝒯.κ, Δ x = 0 := fun x hx =>
    show E (algebraMap K K₁ x) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ x) = 0 by
      simp [hE x hx, 𝒯.vertical _ x hx]
  have hb : ∀ b, Δ (𝒯.T b) = 0 := fun b =>
    show E (algebraMap K K₁ (𝒯.T b)) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ (𝒯.T b)) = 0 by
      simp [𝒯.dual, c]
  have h := ext K 𝒯.κ K₁ (Fin s) 𝒯.T 𝒯.basis Δ hκ hb
  have h1 : ∀ k : K, E (algebraMap K K₁ k) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ k) = 0 := fun k =>
    congrArg (fun d : Derivation ℚ K K₁ => d k) h
  haveI := 𝒯.instance_construction_discriminant_height_main
  have : Algebra.IsSeparable K K₁ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale K K₁ := Algebra.FormallyEtale.of_isSeparable K K₁
  let Δ' : Derivation K K₁ K₁ :=
    { toFun := fun y => E y - ∑ a, c a * 𝒯.D a y
      map_add' := fun a b => show E (a + b) - ∑ i, c i * 𝒯.D i (a + b) =
          (E a - ∑ i, c i * 𝒯.D i a) + (E b - ∑ i, c i * 𝒯.D i b) by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun k y => show E (k • y) - ∑ i, c i * 𝒯.D i (k • y) = k • (E y - ∑ i, c i * 𝒯.D i y) by
        have e1 : ∑ i, c i * 𝒯.D i (algebraMap K K₁ k * y) = algebraMap K K₁ k * ∑ i, c i * 𝒯.D i y +
            y * ∑ i, c i * 𝒯.D i (algebraMap K K₁ k) := by
          simp only [Derivation.leibniz, smul_eq_mul]
          exact sum_distribute_linear_combination _ _ _ _ _
        rw [Algebra.smul_def, Algebra.smul_def, e1, E.leibniz, smul_eq_mul, smul_eq_mul]
        linear_combination y * h1 k
      map_one_eq_zero' := show E 1 - ∑ i, c i * 𝒯.D i 1 = 0 by simp
      leibniz' := fun a b => show E (a * b) - ∑ i, c i * 𝒯.D i (a * b) =
          a • (E b - ∑ i, c i * 𝒯.D i b) + b • (E a - ∑ i, c i * 𝒯.D i a) by
        simp only [Derivation.leibniz, smul_eq_mul, sum_distribute_linear_combination]
        ring }
  have hsub : Subsingleton (Derivation K K₁ K₁) :=
    (KaehlerDifferential.linearMapEquivDerivation K K₁).symm.injective.subsingleton
  have hy : E y - ∑ a, c a * 𝒯.D a y = 0 :=
    congrArg (fun d : Derivation K K₁ K₁ => d y) (Subsingleton.elim Δ' 0)
  exact sub_eq_zero.mp hy

theorem dual_derivations_linearly_independent_derivation_valuation_restriction_tools_dup (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {K K₁ : Type} [Field K] [CharZero K] [Field K₁]
    [CharZero K₁] [Algebra K K₁] {s : ℕ} (𝒯 : tower_data_probabilistic_independence_bounds K K₁ s) {n : ℕ} (t : Fin n → K₁)
    (ht : AlgebraicIndependent (𝒯.κ.map (algebraMap K K₁).toRatAlgHom) t) :
    LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) := by
  classical
  obtain ⟨U, hU, hbasis⟩ := exists_isTranscendenceBasis_superset
    (R := 𝒯.κ.map (algebraMap K K₁).toRatAlgHom) (s := Set.range t) ht.to_subtype_range
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  obtain ⟨E, h_e_eq_zero, h_eval_eq_5⟩ := derivation_on_transcendence_basis_homogeneous_aeval_and_localization _ hbasis
    fun u => if (u : K₁) = t m then 1 else 0
  have jacobian_nondegenerate : ∀ k, E (t k) = if k = m then 1 else 0 := by
    intro k
    rw [h_eval_eq_5 ⟨t k, hU ⟨k, rfl⟩⟩]
    simp [ht.injective.eq_iff]
  have hcol : ∀ a, ∑ k, g k * 𝒯.D a (t k) = 0 := fun a => by
    simpa [Finset.sum_apply] using congrFun hg a
  have vanishes_on_subfield : ∀ c ∈ 𝒯.κ, E (algebraMap K K₁ c) = 0 := fun c hc =>
    h_e_eq_zero _ ⟨c, hc, rfl⟩
  calc g m = ∑ k, g k * E (t k) := by simp [jacobian_nondegenerate]
    _ = ∑ k, g k * ∑ a, E (algebraMap K K₁ (𝒯.T a)) * 𝒯.D a (t k) :=
      Finset.sum_congr rfl fun k _ => by rw [derivation_expansion_via_transcendence_data ext 𝒯 E vanishes_on_subfield (t k)]
    _ = ∑ a, E (algebraMap K K₁ (𝒯.T a)) * ∑ k, g k * 𝒯.D a (t k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by simp [hcol]

end bounded_height_framework.V.adelic_transcendence_setup.weighted_family.derivation_valuation_restriction_tools

namespace bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open diophantine_approximation_height_bounds derivation_valuation_restriction_tools

theorem global_implication_chain_to_matrix_height_bound : derivation_valuation_restriction_tools_dup := by
  intro dual ext constants contraction compare P 𝒰 K K₁ _ _ _ _ _ s 𝒯 ι
  classical
  let κ₁ : IntermediateField ℚ K₁ := 𝒯.κ.map (algebraMap K K₁).toRatAlgHom
  let M : Subfield K₁ := Subfield.closure ((κ₁ : Set K₁) ∪ Set.range (ι ∘ P.x))
  haveI : CharZero M := M.subtype.charZero
  let κ' : IntermediateField ℚ M := κ₁.comap M.subtype.toRatAlgHom
  have h_nonzero_support_iff : ∀ i, ι (P.x i) ∈ M := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  let default_sup_element : Fin (P.M + 1) → M := fun i => ⟨ι (P.x i), h_nonzero_support_iff i⟩
  let y' : Finset M := Finset.univ.image default_sup_element
  have hs : IntermediateField.adjoin κ' (y' : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro k _
    have hle : M ≤ (IntermediateField.adjoin κ' (y' : Set M)).toSubfield.map M.subtype := by
      show Subfield.closure _ ≤ _
      rw [Subfield.closure_le]
      intro a ha
      rcases ha with ha | ⟨i, rfl⟩
      · exact Subfield.mem_map.mpr ⟨⟨a, Subfield.subset_closure (Or.inl ha)⟩,
          (IntermediateField.adjoin κ' (y' : Set M)).algebraMap_mem
            (⟨⟨a, Subfield.subset_closure (Or.inl ha)⟩, ha⟩ : κ'), rfl⟩
      · exact Subfield.mem_map.mpr ⟨default_sup_element i, IntermediateField.subset_adjoin κ' _ (by simp [y']), rfl⟩
    obtain ⟨b, hb, h_dim_bound⟩ := Subfield.mem_map.mp (hle k.2)
    exact (Subtype.ext h_dim_bound : b = k) ▸ hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin κ' (y' : Set M)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨tsum_power_series, htS, h_subset_basis⟩ := exists_isTranscendenceBasis_subset (R := κ') (y' : Set M)
  haveI : Finite tsum_power_series := ((y'.finite_toSet).subset htS).to_subtype
  let s' := Nat.card tsum_power_series
  let T : Fin s' → M := Subtype.val ∘ (Finite.equivFin tsum_power_series).symm
  have hT : IsTranscendenceBasis κ' T := h_subset_basis.comp_equiv (Finite.equivFin tsum_power_series).symm
  have h_t_eq_s : ∀ k, ∃ i, default_sup_element i = T k := fun k => by
    have := htS ((Finite.equivFin tsum_power_series).symm k).2
    simp only [y', Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at this
    exact this
  choose c_k_in_T h_case using h_t_eq_s
  obtain ⟨K₀, _, _, j, infinite_place_coefficient_data, T₀, y₀, h_second_component_3, hfg, transcendence_basis, h_j_not_mem_t, h_im_le_flatness, triple_bound⟩ :=
    constants M κ' s' T (Fin (P.M + 1)) default_sup_element hT
  obtain ⟨D₀, hv₀, hd₀⟩ := dual K₀ infinite_place_coefficient_data s' T₀ transcendence_basis
  let J : K₀ →+* K₁ := M.subtype.comp j
  have algebra_map_exists : ∀ c ∈ infinite_place_coefficient_data, ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c := fun c hc => by
    obtain ⟨c₀, hc₀, h⟩ := (triple_bound c hc : J c ∈ κ₁)
    exact ⟨c₀, hc₀, h⟩
  have term_cwctxp : ∀ a, ∀ c ∈ infinite_place_coefficient_data, 𝒯.D a (J c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := algebra_map_exists c hc
    rw [← h]
    exact 𝒯.vertical a c₀ hc₀
  have h_eval_norm_lower : ∀ i, J (y₀ i) = ι (P.x i) := fun i => congrArg M.subtype (congrFun h_im_le_flatness i)
  have hrange : ∀ p : P.K, ∃ q, J q = ι p := by
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        J.toRatAlgHom.fieldRange.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show ∃ q, J q = ι (P.x i)
      exact ⟨y₀ i, h_eval_norm_lower i⟩
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
      rw [P.adjoin_eq_top]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := gen_sub_iterate J ι hrange
  have h_top_fg : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.adjoin_eq_top]⟩
  have h_norm_le_t : T₀ = ι' ∘ (P.x ∘ c_k_in_T) := funext fun k => J.injective (by
    show M.subtype (j (T₀ k)) = J (ι' (P.x (c_k_in_T k)))
    rw [hι']
    exact congrArg M.subtype ((congrFun h_j_not_mem_t k).trans (h_case k).symm))
  have nonvanishing_log_representation : ∀ u : Fin P.n → P.K, wronskian_determinant_diophantine_approximation_framework_2_2 P.shift_deriv u = P.determinant_ratio u := fun u => by
    unfold wronskian_determinant_diophantine_approximation_framework_2_2 Pair.determinant_ratio
    rw [← Matrix.det_transpose]
    rfl
  obtain ⟨ψ, S, G, N, h_subset, -, -, hC⟩ : ∃ (ψ : K₀) (S G : Finset K₀) (N : ℕ), (∀ c ∈ S, c ∈ infinite_place_coefficient_data) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 K₀ F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin s' → Fin P.n,
          z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (ι' ∘ 𝒰.u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι' (wronskian_determinant_diophantine_approximation_framework_2_2 P.shift_deriv (𝒰.u a)))) ≤ N * μ * w (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (ι' ∘ 𝒰.u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι' (wronskian_determinant_diophantine_approximation_framework_2_2 P.shift_deriv (𝒰.u a)))) ≤ μ * w (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (ι' ∘ 𝒰.u a ∘ e)))) :=
    contraction ⟨K₀, infinite_place_coefficient_data, h_second_component_3, hfg, s', T₀, transcendence_basis, D₀, hv₀, hd₀⟩ P.K h_top_fg ι' P.n P.shift_deriv (P.x ∘ c_k_in_T) h_norm_le_t 𝒰.B 𝒰.u
      𝒰.ne_zero fun a => by rw [nonvanishing_log_representation]; exact 𝒰.nonzero_charzero a
  let t : Fin s' → K₁ := fun k => J (T₀ k)
  let B' := {p : 𝒰.B × (Fin s' → Fin P.n) // wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (ι' ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}
  let v : B' → Fin s' → K₀ := fun p k => ι' (𝒰.u p.1.1 (p.1.2 k))
  let build_matrix_substituted_poly : B' → Fin s' → K₁ := fun p k => ι (𝒰.u p.1.1 (p.1.2 k))
  let A : B' → Matrix (Fin s') (Fin s') K₁ := fun p => J.mapMatrix (Matrix.of fun l k => D₀ l (v p k) / v p k)
  let pre : K₀ → K := fun c => if h : ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c then h.choose else 0
  let adjoin_range_t : Finset K := S.image pre
  let tower_fixed_subgroup : Finset K₁ := G.image J ∪ (Finset.univ.image fun β => ι (P.determinant_ratio (𝒰.u β))) ∪
    (Finset.univ.image fun β => (ι (P.determinant_ratio (𝒰.u β)))⁻¹) ∪
    (Finset.univ.image fun q : 𝒰.B × Fin P.n => ι (𝒰.u q.1 q.2)) ∪
    (Finset.univ.image fun q : 𝒰.B × Fin P.n => (ι (𝒰.u q.1 q.2))⁻¹)
  refine ⟨s', B', inferInstance, t, build_matrix_substituted_poly, A, adjoin_range_t, tower_fixed_subgroup, N, ?_, ?_, ?_, ?_⟩
  ·
    apply dual_derivations_linearly_independent_derivation_valuation_restriction_tools_dup ext 𝒯 t
    have h := alg_indep_preserved_under_surjective_map M.subtype κ' κ₁ (fun c hc => hc)
      (fun c hc => ⟨⟨c, Subfield.subset_closure (Or.inl hc)⟩, hc, rfl⟩) hT.1
    have ht : t = M.subtype ∘ T := funext fun k => congrArg M.subtype (congrFun h_j_not_mem_t k)
    rw [ht]
    exact h
  ·
    intro β
    refine ⟨?_, fun k => ⟨(map_ne_zero ι).mpr (𝒰.ne_zero _ _), fun a => ?_⟩⟩
    · show (J.mapMatrix _).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero J).mpr β.2
    · have hu : build_matrix_substituted_poly β k = J (v β k) := (hι' _).symm
      rw [hu, derivation_expansion_via_transcendence_basis_derivation_valuation_restriction_tools_dup ext J infinite_place_coefficient_data T₀ transcendence_basis D₀ hv₀ hd₀ (𝒯.D a) (term_cwctxp a) (v β k), Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      show _ = 𝒯.D a (J (T₀ l)) * J (D₀ l (v β k) / v β k)
      rw [map_div₀, mul_div_assoc]
  ·
    intro c hc
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hc
    simp only [pre]
    split_ifs with h
    · exact h.choose_spec.1
    · exact 𝒯.κ.zero_mem
  ·
    intro F _ _ z hz a b
    have h_z_in_analytic : ∀ g ∈ G, g ∈ (valuation_restriction_derivation_valuation_restriction_tools_dup J z).A := fun g hg => hz _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J hg)))))
    obtain ⟨hψ, log_bound⟩ := hC F (valuation_restriction_derivation_valuation_restriction_tools_dup J z) h_z_in_analytic
    have complex_sign_to_zmod2 : ∀ y, (valuation_restriction_derivation_valuation_restriction_tools_dup J z).val y = z.val (J y) := valuation_restriction_evaluates J z
    have hj : ∀ β, z.val (ι (P.determinant_ratio (𝒰.u β))) ≠ 0 := fun β =>
      valuation_inv_nonzero z (hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
        (hz _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
        ((map_ne_zero ι).mpr (𝒰.nonzero_charzero β))
    have hu : ∀ β i, z.val (ι (𝒰.u β i)) ≠ 0 := fun β i =>
      valuation_inv_nonzero z (hz _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i))))))
        (hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))
        ((map_ne_zero ι).mpr (𝒰.ne_zero β i))
    have hpre : ∀ c ∈ S, algebraMap K K₁ (pre c) = J c := fun c hc => by
      have h : ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c := algebra_map_exists c (h_subset c hc)
      simp only [pre, dif_pos h]
      exact h.choose_spec.2
    obtain ⟨a', b', hab⟩ := compare F 𝒰.B B' (Fin P.n) (Fin s') adjoin_range_t
      (fun β => z.val (ι (P.determinant_ratio (𝒰.u β)))) (fun β i => z.val (ι (𝒰.u β i)))
      (fun β => z.val (A β).det) (fun β k => z.val (build_matrix_substituted_poly β k)) (fun c : adjoin_range_t => z.val (algebraMap K K₁ (c : K)))
      ((valuation_restriction_derivation_valuation_restriction_tools_dup J z).val ψ) N hψ hj hu (by
        intro w μ hμ hy β
        have hS : ∀ c ∈ S, w ((valuation_restriction_derivation_valuation_restriction_tools_dup J z).val c) ≤ μ := fun c hc => by
          rw [complex_sign_to_zmod2, ← hpre c hc]
          exact hy ⟨pre c, Finset.mem_image_of_mem pre hc⟩
        obtain ⟨e, he0, he1, e2_intertwining⟩ := log_bound w μ hμ hS β
        have kernel_nonzero : wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (ι' ∘ 𝒰.u β ∘ e) ≠ 0 := fun h0 => he0 (by rw [h0, valuation_zero_height_bound_algebraic_independence])
        have det_ratio_eq : (valuation_restriction_derivation_valuation_restriction_tools_dup J z).val (ι' (wronskian_determinant_diophantine_approximation_framework_2_2 P.shift_deriv (𝒰.u β))) = z.val (ι (P.determinant_ratio (𝒰.u β))) := by
          rw [complex_sign_to_zmod2, hι', nonvanishing_log_representation]
        have det_bound_divisibility : (valuation_restriction_derivation_valuation_restriction_tools_dup J z).val (wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (ι' ∘ 𝒰.u β ∘ e)) = z.val (A ⟨(β, e), kernel_nonzero⟩).det := by
          rw [complex_sign_to_zmod2]
          exact congrArg z.val (RingHom.map_det J _)
        refine ⟨⟨(β, e), kernel_nonzero⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
        · have h1 := he1
          rw [det_ratio_eq, det_bound_divisibility] at h1
          exact h1
        · have h2 := e2_intertwining hw
          rw [det_ratio_eq, det_bound_divisibility] at h2
          exact h2) a b
    refine ⟨a', b', hab.trans_eq ?_⟩
    rw [Finset.sum_coe_sort adjoin_range_t fun c => ht (z.val (algebraMap K K₁ c))]

end bounded_height_framework.V.adelic_transcendence_setup.weighted_family
