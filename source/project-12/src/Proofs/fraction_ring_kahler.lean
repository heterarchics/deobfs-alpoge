module
public import Proofs.diophantine_approx_bound_2

@[expose] public section

namespace bounded_height_framework.V.homogeneous_aeval_and_localization

open MvPolynomial

variable (k : ℕ)

def mv_poly_fraction_ring_homogeneous_aeval_and_localization : Type := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable instance : Field (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance : CharZero (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k))

instance : IsScalarTower ℚ (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization k)), ← RingHom.comp_apply, eq_ratCast]

instance : Algebra.FormallyEtale (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

noncomputable def kaehler_differential_basis_homogeneous_aeval_and_localization : Module.Basis (Fin k) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) Ω[mv_poly_fraction_ring_homogeneous_aeval_and_localization k⁄ℚ] :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k)).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin k))

noncomputable def derivation_basis_homogeneous_aeval_and_localization :
    Module.Basis (Fin k) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) (Derivation ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k)) :=
  (kaehler_differential_basis_homogeneous_aeval_and_localization k).dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization k))

theorem derivation_evaluates_on_variable (i j : Fin k) :
    derivation_basis_homogeneous_aeval_and_localization k j (algebraMap (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) (X i)) = if i = j then 1 else 0 := by
  have h1 : ∀ y, derivation_basis_homogeneous_aeval_and_localization k j y = (kaehler_differential_basis_homogeneous_aeval_and_localization k).dualBasis j (KaehlerDifferential.D ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) y) :=
    fun _ => rfl
  have h2 : KaehlerDifferential.D ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) (algebraMap (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) (X i)) =
      kaehler_differential_basis_homogeneous_aeval_and_localization k i := by
    rw [kaehler_differential_basis_homogeneous_aeval_and_localization, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  rw [h1, h2, Module.Basis.dualBasis_apply_self]

end bounded_height_framework.V.homogeneous_aeval_and_localization
