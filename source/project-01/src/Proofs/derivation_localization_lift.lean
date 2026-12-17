module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

variable {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

open TrivSqZeroExt

def Derivation.to_ring_hom_triv_sq_zero (D : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := inl (algebraMap A K a) + inr (algebraMap A K (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [D.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

omit [Algebra R K] [IsScalarTower R A K] in
theorem Derivation.to_ring_hom_is_unit (D : Derivation R A A) (y : nonZeroDivisors A) :
    IsUnit (Derivation.to_ring_hom_triv_sq_zero (K := K) D y) := by
  rw [isUnit_iff_isUnit_fst]
  simp [Derivation.to_ring_hom_triv_sq_zero, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) y.2]

def Derivation.lift_to_localization (D : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (Derivation.to_ring_hom_is_unit (K := K) D)

omit [Algebra R K] [IsScalarTower R A K] in
private theorem lift_eval_on_algebra_map (D : Derivation R A A) (a : A) :
    Derivation.lift_to_localization (K := K) D (algebraMap A K a) =
      inl (algebraMap A K a) + inr (algebraMap A K (D a)) :=
  IsLocalization.lift_eq _ _

omit [Algebra R K] [IsScalarTower R A K] in
private theorem lift_fst_eq_id (D : Derivation R A A) (x : K) :
    (Derivation.lift_to_localization (K := K) D x).fst = x := by
  have h : (fstHom K K K).toRingHom.comp (Derivation.lift_to_localization (K := K) D) = RingHom.id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => by
      simp [lift_eval_on_algebra_map])
  exact RingHom.congr_fun h x

def Derivation.to_derivation_K (D : Derivation R A A) : Derivation R K K where
  toFun x := (Derivation.lift_to_localization (K := K) D x).snd
  map_add' x y := by simp
  map_smul' r x := by
    rw [Algebra.smul_def, map_mul, snd_mul, lift_fst_eq_id, IsScalarTower.algebraMap_apply R A K,
      lift_eval_on_algebra_map]
    simp [D.map_algebraMap, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp [snd_mul, lift_fst_eq_id]
    ring

theorem Derivation.derivation_commutes_with_algebra_map_ring_localization_derivation (D : Derivation R A A) (a : A) :
    Derivation.to_derivation_K (K := K) D (algebraMap A K a) = algebraMap A K (D a) := by
  change (Derivation.lift_to_localization (K := K) D (algebraMap A K a)).snd = _
  simp [lift_eval_on_algebra_map]

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
