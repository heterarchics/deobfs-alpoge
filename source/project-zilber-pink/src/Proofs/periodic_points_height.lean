module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.periodic_points_height_bound
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)
def poly_map_proportional (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x y : Projectivization F (Fin (M + 1) → F)) : Prop :=
  ∃ c : F, c ≠ 0 ∧ lift f x.rep = c • y.rep
def homogeneous_power_representation_periodic_points_height_bound (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (q β : ℕ)
    (P : Set (Projectivization F (Fin (M + 1) → F))) : Prop :=
  ∃ A : Fin (M + 1) → Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ j l, (A j l).IsHomogeneous (β - q)) ∧
    ∀ x ∈ P, ∀ j, x.rep j ^ β = ∑ l, eval x.rep (A j l * f l)
def has_degenerate_orbit (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Projectivization F (Fin (M + 1) → F)) :
    Prop := ∃ (i j : ℕ) (c : F), i < j ∧ (lift f)^[j] x.rep = c • (lift f)^[i] x.rep

def bounded_periodic_points_finite_set (d : ℕ) : Prop := ∀ M q β : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ P : Set (Projectivization F (Fin (M + 1) → F)), P.Finite → (∀ x ∈ P, ∃ y ∈ P, poly_map_proportional f x y) →
        homogeneous_power_representation_periodic_points_height_bound f q β P → P.ncard ≤ B

def uniform_bnd_all_dims : Prop := ∀ d, bounded_periodic_points_finite_set d

def bounded_periodic_points_algebraic : Prop := ∀ N q d : ℕ, 2 ≤ q → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) →
        {x | has_degenerate_orbit f x}.encard ≤ B

def degree_bounded_torsion_points : Prop := ∀ M q β d : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ (G : Type) [AddCommGroup G] (ι : G → Projectivization F (Fin (M + 1) → F)) (n : ℤ), Function.Injective ι →
        (∀ g, poly_map_proportional f (ι g) (ι (n • g))) → homogeneous_power_representation_periodic_points_height_bound f q β (Set.range ι) → {g : G | IsOfFinAddOrder g}.encard ≤ B

def periodic_points_char_zero : Prop := ∀ N q : ℕ, 1 ≤ q → ∃ β, q ≤ β ∧ ∀ (F : Type) [Field F] [CharZero F]
  (f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F), (∀ l, (f l).IsHomogeneous q) →
    (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) → homogeneous_power_representation_periodic_points_height_bound f q β Set.univ
def dim_one_implies_all_dims : Prop := bounded_periodic_points_finite_set 1 → uniform_bnd_all_dims
def char_zero_and_all_dims_implies_algebraic_bound : Prop := periodic_points_char_zero → uniform_bnd_all_dims → bounded_periodic_points_algebraic
def all_dims_implies_torsion_bound : Prop := uniform_bnd_all_dims → degree_bounded_torsion_points

end bounded_height_framework.periodic_points_height_bound
