module
public import Proofs.weierstrass_normalization

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

noncomputable def partial_fraction_sum_j_invariant_torsion {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) (x : k) : k :=
  x + ∑ t ∈ s, (c t / (x - a t) ^ 2 + d t / (x - a t))

noncomputable def product_of_squares {ι k : Type*} [Field k] (a : ι → k) (s : Finset ι) : k[X] :=
  ∏ t ∈ s, (X - C (a t)) ^ 2

noncomputable def derivative_like_polynomial {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) : k[X] :=
  X * product_of_squares a s + ∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) *
    ∏ u ∈ s.erase t, (X - C (a u)) ^ 2

structure elliptic_curve_addition_law {A K : Type*} [AddCommGroup A] [Field K] (N : AddSubgroup A) (g₂ g₃ : K)
    (X Y : A → K) : Prop where
  to_multilinear_map : ∀ a ∉ N, Y a ^ 2 = 4 * X a ^ 3 - g₂ * X a - g₃
  neg : ∀ a ∉ N, X (-a) = X a ∧ Y (-a) = -Y a
  periodic : ∀ a b, a - b ∈ N → X a = X b ∧ Y a = Y b
  add : ∀ a b, a ∉ N → b ∉ N → a + b ∉ N → X a ≠ X b →
    X (a + b) = ((Y a - Y b) / (X a - X b)) ^ 2 / 4 - X a - X b ∧
      Y (a + b) = -(Y a + (Y a - Y b) / (X a - X b) * (X (a + b) - X a))
  double : ∀ a ∉ N, a + a ∉ N →
    X (a + a) = ((12 * X a ^ 2 - g₂) / (2 * Y a)) ^ 2 / 4 - 2 * X a ∧
      Y (a + a) = -(Y a + (12 * X a ^ 2 - g₂) / (2 * Y a) * (X (a + a) - X a))
  fibre : ∀ a b, a ∉ N → b ∉ N → X a = X b → a - b ∈ N ∨ a + b ∈ N
  sup_icIci_family : ∀ a ∉ N, Y a = 0 ↔ a + a ∈ N

def lattice_comap_mul (M : PeriodPair) (m : ℕ) : AddSubgroup ℂ :=
  M.lattice.toAddSubgroup.comap (AddMonoidHom.mulLeft (m : ℂ))

def lattice_as_add_subgroup_of_mdivision (M : PeriodPair) (m : ℕ) : AddSubgroup (lattice_comap_mul M m) :=
  M.lattice.toAddSubgroup.comap (lattice_comap_mul M m).subtype

noncomputable def weierstrass_p_into_subfield (M : PeriodPair) (K : Subfield ℂ) (m : ℕ) (a : lattice_comap_mul M m) : K :=
  if h : M.weierstrassP a ∈ K then ⟨_, h⟩ else 0

noncomputable def deriv_weierstrass_p_into_subfield (M : PeriodPair) (K : Subfield ℂ) (m : ℕ) (a : lattice_comap_mul M m) : K :=
  if h : M.derivWeierstrassP a ∈ K then ⟨_, h⟩ else 0

end valuation_height_bounds_4.entropy_structure
