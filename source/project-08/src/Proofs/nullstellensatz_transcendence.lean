module
public import Proofs.kahler_differential_rank

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial

abbrev mv_poly_ring_valuation_transcendence_main (n : ℕ) : Type := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ

def coeff_pair_eval {F : Type} [CommRing F] (n : ℕ) (G : F[X][X]) : Fin (n + 1) × Fin (n + 1) → F :=
  fun p => (G.coeff p.2).coeff p.1

def weak_nullstellensatz_condition {F : Type} [Field F] [CharZero F] {n : ℕ} (I : Ideal (mv_poly_ring_valuation_transcendence_main n)) (f : mv_poly_ring_valuation_transcendence_main n)
    (ρ : Fin (n + 1) × Fin (n + 1) → F) : Prop :=
  (∀ p ∈ I, MvPolynomial.aeval ρ p = 0) ∧ MvPolynomial.aeval ρ f ≠ 0

abbrev residue_field_valuation_transcendence_main {n : ℕ} (℘ : Ideal (mv_poly_ring_valuation_transcendence_main n)) [℘.IsPrime] : Type := FractionRing (mv_poly_ring_valuation_transcendence_main n ⧸ ℘)

def generic_polynomial {n : ℕ} (℘ : Ideal (mv_poly_ring_valuation_transcendence_main n)) [℘.IsPrime] : (residue_field_valuation_transcendence_main ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (algebraMap (mv_poly_ring_valuation_transcendence_main n ⧸ ℘) (residue_field_valuation_transcendence_main ℘) (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) *
      C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

end bounded_height_framework.valuation_transcendence_main
