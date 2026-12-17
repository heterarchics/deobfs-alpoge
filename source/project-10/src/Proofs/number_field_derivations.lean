module
public import Proofs.algebraic_height_bounds_setup
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open TrivSqZeroExt

theorem exists_derivation_kronecker_delta {s : ℕ} {K : Type} [Field K] [Algebra (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K] [FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K]
    (i : Fin s) : ∃ D : Derivation ℤ K K, ∀ j,
      D (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X j))) = if i = j then 1 else 0 := by
  classical
  let ι : mv_poly_over_int s →+* K := (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K).comp (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))
  let h_prime_order : mv_poly_over_int s →ₐ[ℤ] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun j => inl (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X j))) + inr (if i = j then (1 : K) else 0)
  have h0 : ∀ p, (h_prime_order p).fst = ι p := by
    have key : (fstHom ℤ K K).toRingHom.comp h_prime_order.toRingHom = ι := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          (((fstHom ℤ K K).toRingHom.comp h_prime_order.toRingHom).comp MvPolynomial.C) (ι.comp MvPolynomial.C)) r
      · simp [h_prime_order, ι]
        split_ifs <;> simp
    intro p
    exact RingHom.congr_fun key p
  have hinj : Function.Injective ι :=
    (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K).injective.comp (IsFractionRing.injective (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))
  have hunit : ∀ y : nonZeroDivisors (mv_poly_over_int s), IsUnit (h_prime_order y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hinj (by rw [h, map_zero]))
  let σ1 : fraction_ring_of_mv_poly_algebraic_height_bounds_5 s →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (mv_poly_over_int s)) (g := h_prime_order.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) p) = h_prime_order p := fun p => IsLocalization.lift_eq _ _
  have hfst : ∀ f : fraction_ring_of_mv_poly_algebraic_height_bounds_5 s, (σ1 f).fst = algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K f := by
    have key : (fstHom ℤ K K).toRingHom.comp σ1 = algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (mv_poly_over_int s)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) p)
      rw [hσ1, h0]
      rfl
    intro f
    exact RingHom.congr_fun key f
  haveI : CharZero (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))
  haveI : Algebra.IsAlgebraic (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K := Algebra.IsAlgebraic.of_finite (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K
  haveI : Algebra.IsSeparable (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K := Algebra.FormallyEtale.of_isSeparable (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K
  letI : Algebra (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (TrivSqZeroExt K K) := σ1.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[fraction_ring_of_mv_poly_algebraic_height_bounds_5 s] K :=
    { (fstHom ℤ K K).toRingHom with commutes' := fun f => hfst f }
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
  let σ : K →ₐ[fraction_ring_of_mv_poly_algebraic_height_bounds_5 s] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K) π hπ existence_of_differentiable_determinant_function
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ existence_of_differentiable_determinant_function y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toIntLinearMap fun a b => ?_, fun j => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X j)))).snd = _
    have h : σ (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X j))) =
        σ1 (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X j)) :=
      σ.commutes (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X j))
    rw [h, hσ1]
    simp [h_prime_order]
    split_ifs <;> simp

theorem number_field_derivation_existence_instance : number_field_derivation_existence := by
  intro s K _
  choose D hD using fun i => exists_derivation_kronecker_delta (s := s) (K := K) i
  exact ⟨⟨D, hD⟩⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
