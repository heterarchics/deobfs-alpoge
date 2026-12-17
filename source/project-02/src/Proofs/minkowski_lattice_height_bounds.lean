module
public import Proofs.height_product_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure zeta_function_structure (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def zeta_function_structure.analytic_extension_into_cone (A : zeta_function_structure K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0

def zeta_function_structure.mk_place_matrix_data {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) : zeta_function_structure K n where
  T := T
  inf w := Matrix.of fun i j => L (h_infinite_place w i) j
  fin v := Matrix.of fun i j => L (main_upper_bound_expression v i) j

def bounded_integral_vectors {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def minkowski_bound_constant (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def finite_place_abs_norm_height_and_lattice_definitions (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def energy_vector (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ))}

def archimedean_height (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def lattice_volume_bound (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v)

def bool_injection (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def successive_minima_condition (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ energy_vector A a ∧ lam k = archimedean_height A b (x k) ∧
    ∀ z ∈ energy_vector A a, z ∉ bool_injection x k.val → lam k ≤ archimedean_height A b z

def restrict_columns (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev s_subsets_of_fin_n (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def equiv_s_subsets_to_fin (n s : ℕ) : s_subsets_of_fin_n n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def index_to_s_subset (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((equiv_s_subsets_to_fin n s).symm I).1.orderEmbOfFin ((equiv_s_subsets_to_fin n s).symm I).2

def compound_matrix {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (index_to_s_subset n s I) (index_to_s_subset n s J)).det

def max_minors_matrix {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (index_to_s_subset n s I a)).det

def submodule_basis_vectors (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def submodule_max_minors (U : Submodule K (Fin n → K)) : ℝ := weighted_sum_sieve_parameters_and_approximation (max_minors_matrix (submodule_basis_vectors U))

def reindex_max_minors {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  max_minors_matrix fun a => L (J a)

def orthogonality_submodule {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {subspace_membership_implies_domain | ∀ J : Fin k → Fin R, reindex_max_minors L J ⬝ᵥ om = 0 → reindex_max_minors L J ⬝ᵥ subspace_membership_implies_domain = 0}
  add_mem' := by
    intro p q hp hq J left_kernel_of_one_minus_eps
    simp [dotProduct_add, hp J left_kernel_of_one_minus_eps, hq J left_kernel_of_one_minus_eps]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J left_kernel_of_one_minus_eps
    simp [dotProduct_smul, hp J left_kernel_of_one_minus_eps]

def is_special_submodule {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ orthogonality_submodule L (max_minors_matrix (submodule_basis_vectors T)) = Submodule.span K {max_minors_matrix (submodule_basis_vectors T)}

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
