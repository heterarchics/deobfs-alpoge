module
public import Mathlib

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

open MvPolynomial

def ideal_membership_property (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def ideal_membership_with_monic_var (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin (q + 1)) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    (∃ a, (f a).coeff (Finsupp.single 0 m) = 1) →
    ∀ g : MvPolynomial (Fin (q + 1)) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def matrix_aeval_hom_multivariate_ideal_membership {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => ∑ j, C (A i j) * X j

def resultant_of_pair {K : Type} [Field K] {q : ℕ} (m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K) : MvPolynomial (Fin q) K :=
  (finSuccEquiv K q f).resultant (finSuccEquiv K q g) m m

def base_case_zero_vars : Prop := ∀ m, ideal_membership_property 0 m 1

def degree_zero_homogeneous_constant : Prop := ∀ q N, ideal_membership_property (q + 1) 0 N

def finsupp_degree_ideal : Prop :=
  ∀ (K : Type) [Field K] (q N N' : ℕ) (J : Ideal (MvPolynomial (Fin q) K)), N ≤ N' →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ J) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N' → g ∈ J

def matrix_aeval_properties : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K),
    matrix_aeval_hom_multivariate_ideal_membership B (matrix_aeval_hom_multivariate_ideal_membership A f) = matrix_aeval_hom_multivariate_ideal_membership (A * B) f ∧ matrix_aeval_hom_multivariate_ideal_membership 1 f = f ∧
    (∀ m, f.IsHomogeneous m → (matrix_aeval_hom_multivariate_ideal_membership A f).IsHomogeneous m) ∧
    (∀ (L : Type) [Field L] [Algebra K L] (t : Fin n → L),
      aeval t (matrix_aeval_hom_multivariate_ideal_membership A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f) ∧
    (∀ (m : ℕ) (h : 0 < n), f.IsHomogeneous m →
      (matrix_aeval_hom_multivariate_ideal_membership A f).coeff (Finsupp.single ⟨0, h⟩ m) = eval (fun i => A i ⟨0, h⟩) f)

def reduce_q_plus_one_to_q : Prop := matrix_aeval_properties → ∀ q m N, ideal_membership_with_monic_var q m N → ideal_membership_property (q + 1) m N

def resultant_in_ideal : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → f.IsHomogeneous m →
    g.IsHomogeneous m → rename Fin.succ (resultant_of_pair m f g) ∈ Ideal.span {f, g}

def resultant_degree : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), f.IsHomogeneous m →
    g.IsHomogeneous m → (resultant_of_pair m f g).IsHomogeneous (m * m)

def resultant_common_zero : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [IsAlgClosed L] [Algebra K L] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K),
    0 < m → f.IsHomogeneous m → f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous m → ∀ t : Fin q → L,
    aeval t (resultant_of_pair m f g) = 0 → ∃ T : L, aeval (Fin.cons T t) f = 0 ∧ aeval (Fin.cons T t) g = 0

def linear_multivariate_polynomial : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (ι : Type) [Fintype ι] (m : ℕ) (s : Fin (m + 1) ↪ K)
    (c : Finset (ι → L)), c.card ≤ m → 0 ∉ c → ∃ u : ι → Fin (m + 1), ∀ w ∈ c, ∑ a, algebraMap K L (s (u a)) * w a ≠ 0

def division_by_monic_homogeneous : Prop :=
  ∀ (K : Type) [Field K] (q m D : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → m ≤ D → f.IsHomogeneous m →
    f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous D →
    ∃ (h : MvPolynomial (Fin (q + 1)) K) (r : Fin m → MvPolynomial (Fin q) K), (∀ j, (r j).IsHomogeneous (D - j)) ∧
      g = h * f + ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ (r j)

def main_induction_step_multivariate_ideal_membership : Prop :=
  finsupp_degree_ideal → resultant_in_ideal → resultant_degree → resultant_common_zero → linear_multivariate_polynomial → division_by_monic_homogeneous →
    ∀ q m N, 0 < m → 0 < N → ideal_membership_property q (m ^ 2) N → ideal_membership_with_monic_var q m (N + m - 1)

end bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership
