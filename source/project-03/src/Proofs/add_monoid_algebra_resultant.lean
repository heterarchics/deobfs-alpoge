module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial

variable {ι : Type*} {B : Type*} [CommRing B]

abbrev add_monoid_algebra_int_indexed (ι : Type*) (B : Type*) [CommRing B] := AddMonoidAlgebra B (ι → ℤ)

def finsupp_to_int_function_hom (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def mv_polynomial_to_add_monoid_algebra_hom (ι : Type*) (B : Type*) [CommRing B] : MvPolynomial ι B →+* add_monoid_algebra_int_indexed ι B :=
  AddMonoidAlgebra.mapDomainRingHom B (finsupp_to_int_function_hom ι)

def renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (J : Finset ι) (f : add_monoid_algebra_int_indexed ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∀ i ∉ J, 0 ≤ a i

def coeff_support_sum_eq [Fintype ι] (m : ℤ) (f : add_monoid_algebra_int_indexed ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∑ i, a i = m

structure uniform_card_and_degree {κ : Type*} (n : ℕ) (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B) : Prop where
  card_eq : ∀ J, c J ≠ 0 → J.card = n
  atom_in_empty_support : ∀ J l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (c J l)

def degree_shifted_by_twist [Fintype ι] {κ : Type*} (μ : κ → ℤ)
    (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B) : Prop :=
  ∀ J l, coeff_support_sum_eq (μ l) (c J l)

def alternating_sum_over_subsets [LinearOrder ι] {M : Type*} [AddCommGroup M] (c : Finset ι → M) (J : Finset ι) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • c (J.erase j)

structure graded_complex (ι : Type*) (B : Type*) [CommRing B] where
  rank : ℕ → ℕ
  twist : (j : ℕ) → Fin (rank j) → ℤ
  diff : (j : ℕ) → Matrix (Fin (rank j)) (Fin (rank (j + 1))) (MvPolynomial ι B)
  homogeneous : ∀ j k l, diff j k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = twist (j + 1) l - twist j k ∧ (diff j k l).IsHomogeneous n
  diff_mul_diff : ∀ j, diff j * diff (j + 1) = 0

namespace graded_complex

variable (C : graded_complex ι B)

def apply_diff_matrix (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B) :
    Finset ι → Fin (C.rank j) → add_monoid_algebra_int_indexed ι B :=
  fun J => ((C.diff j).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec (c J)

def twist_shift (j : ℕ) (m : ℤ) : Fin (C.rank j) → ℤ := fun l => m - C.twist j l

def span_power (j : ℕ) (d : ℤ) : Submodule B (Fin (C.rank j) → MvPolynomial ι B) :=
  Submodule.pi Set.univ fun l =>
    if 0 ≤ d - C.twist j l then homogeneousSubmodule ι B (d - C.twist j l).toNat else ⊥

def map_graded_complex {B' : Type*} [CommRing B'] (φ : B →+* B') : graded_complex ι B' where
  rank := C.rank
  twist := C.twist
  diff j := (C.diff j).map (MvPolynomial.map φ)
  homogeneous j k l h := by
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l (fun h0 => h (by simp [h0]))
    exact ⟨n, hn, hh.map φ⟩
  diff_mul_diff j := by
    rw [← Matrix.map_mul, C.diff_mul_diff, Matrix.map_zero _ (map_zero _)]

def exactness_above_degree (j : ℕ) (d₀ : ℤ) : Prop :=
  ∀ d, d₀ ≤ d → ∀ v ∈ C.span_power (j + 1) d, (C.diff j).mulVec v = 0 →
    ∃ u, (C.diff (j + 1)).mulVec u = v

abbrev cohomology_at_zero (d : ℤ) : Type _ :=
  C.span_power 0 d ⧸ (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
    (C.span_power 0 d).subtype

variable [Fintype ι] [LinearOrder ι]

def decomposition_property_graded_complex_exactness (q n : ℕ) (m : ℤ) : Prop :=
  ∀ (c : Finset ι → Fin (C.rank q) → add_monoid_algebra_int_indexed ι B)
    (e : Finset ι → Fin (C.rank (q + 1)) → add_monoid_algebra_int_indexed ι B),
    uniform_card_and_degree n c → degree_shifted_by_twist (C.twist_shift q m) c → uniform_card_and_degree (n + 1) e →
      alternating_sum_over_subsets c = C.apply_diff_matrix q e →
      ∃ (b : Finset ι → Fin (C.rank q) → add_monoid_algebra_int_indexed ι B)
        (f : Finset ι → Fin (C.rank (q + 1)) → add_monoid_algebra_int_indexed ι B),
        uniform_card_and_degree (n - 1) b ∧ degree_shifted_by_twist (C.twist_shift q m) b ∧
        uniform_card_and_degree n f ∧ degree_shifted_by_twist (C.twist_shift (q + 1) m) f ∧
        c = alternating_sum_over_subsets b + C.apply_diff_matrix q f

end graded_complex

open Classical in
def select_vertex (i₀ : ι) (a : ι → ℤ) : ι :=
  if h : ∃ i, 0 ≤ a i then h.choose else i₀

def boundary_operator [Fintype ι] [LinearOrder ι] {κ : Type*} (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B) : Finset ι → κ → add_monoid_algebra_int_indexed ι B :=
  fun K l => AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (Finset.univ.biUnion fun i => (c (insert i K) l).coeff.support)
      (fun a => if vertex a ∈ K then 0 else
        (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a)
      (by
        intro a ha
        by_cases boolean_component_weight : vertex a ∈ K
        · simp [boolean_component_weight] at ha
        · simp only [boolean_component_weight, ↓reduceIte] at ha
          exact Finset.mem_biUnion.2 ⟨vertex a, Finset.mem_univ _,
            Finsupp.mem_support_iff.2 fun h0 => ha (by simp [h0])⟩)

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
