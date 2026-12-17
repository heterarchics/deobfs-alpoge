module
public import Mathlib

@[expose] public section

open Polynomial

namespace bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc

def witt_vector_p_adic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (g : (WittVector p S)[X]) (a : S),
    (g.map WittVector.constantCoeff).eval a = 0 → IsUnit ((derivative (g.map WittVector.constantCoeff)).eval a) →
    ∃ Θ : WittVector p S, Θ.coeff 0 = a ∧ ∀ j < n, (g.eval Θ).coeff j = 0

def hensel_lift_uniqueness_witt_vector_weighted_homogeneity_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (g : (WittVector p S)[X]) (a : S)
    (Θ tiling_type : WittVector p S), IsUnit ((derivative (g.map WittVector.constantCoeff)).eval a) →
    Θ.coeff 0 = a → tiling_type.coeff 0 = a → (∀ j < n, (g.eval Θ).coeff j = 0) → (∀ j < n, (g.eval tiling_type).coeff j = 0) →
    ∀ j < n, Θ.coeff j = tiling_type.coeff j

def explicit_polynomial_formula_for_hensel_lift_witt_vector_weighted_homogeneity_4_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r n : ℕ), ∃ P : ℕ → MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p),
    (∀ j, (P j).totalDegree ≤ (2 * r + 2) ^ (j + 1) * p ^ j) ∧
    ∀ (S : Type) [CommRing S] [Algebra (ZMod p) S] (g : (WittVector p S)[X]) (a u : S) (Θ : WittVector p S),
      g.Monic → g.natDegree = r → u * (derivative (g.map WittVector.constantCoeff)).eval a = 1 → Θ.coeff 0 = a →
      (∀ j < n, (g.eval Θ).coeff j = 0) →
      ∀ j < n, Θ.coeff j = MvPolynomial.aeval (fun o : Option (Option (Fin r × Fin n)) =>
        o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) (P j)

end bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc
