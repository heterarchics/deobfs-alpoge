module
public import Proofs.derivation_basis_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence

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
  have h_growth_2 : ∀ p, σ₁ (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p) = σ₀ p :=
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
      rw [h_growth_2, h_fst_aeval, he]
    change (σ₁ (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have h_sigma_f_alg_map : ∀ p,
      stabilizer_fixed_points (e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p)) = σ₀ p := by
    intro p
    change σ₁ (e.symm (e _)) = _
    rw [RingEquiv.symm_apply_apply, h_growth_2]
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

theorem algebraic_from_derivations {K : Type} [Field K] [CharZero K]
    (K' : IntermediateField ℚ K) {x : K}
    (hx : ∀ D : Derivation ℚ K K, (∀ y ∈ K', D y = 0) → D x = 0) :
    IsAlgebraic K' x := by
  classical
  by_contra h
  have hi : AlgebraicIndepOn K' id ({x} : Set K) := algebraicIndependent_unique_type_iff.mpr h
  obtain ⟨T, h_prod_ne_zero, hT⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨D, prod_ne_zero_3, h_d_in_adjoin⟩ := derivation_extends_on_transcendence_basis hT
    fun t : T => if (t : K) = x then (1 : K) else 0
  have h1 : D x = 1 := by
    simpa using h_d_in_adjoin ⟨x, h_prod_ne_zero rfl⟩
  have h0 : D x = 0 := hx D fun y hy => prod_ne_zero_3 ⟨y, hy⟩
  exact one_ne_zero (h1.symm.trans h0)

end valuation_height_bounds_3.derivations_and_power_series_independence
