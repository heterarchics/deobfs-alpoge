import Proofs.teichmuller_witt_expansion
import Proofs.graded_ideal_witt_constructions
import Auxiliary.weight_bounded_filtration
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def witt_vector_alternating_det {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (computable_with_exp_bound K fun _
    : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => teichm_ller_lift p (fun _ : ι => m + 1) K (y
      b (skip_index_height_and_lattice_definitions j i)))

def witt_vector_linear_combination_polynomial_system_degree_bounds_2 (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (computable_with_exp_bound K fun _ : ι => m + 1))) :
    witt_vector_family p (Fin N) (MvPolynomial σ (computable_with_exp_bound K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : computable_with_exp_bound K (fun _ : ι => m + 1) →+* _) (teichm_ller_lift p (fun _ : ι => m +
      1) K (y b i))
end Defs

section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

def reindex_to_two_vars (v : tree_node_tree_pullback_submodule fun _ : Fin 2 => m + 1) : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def restricted_weight (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def restricted_finsupp_weight (a : grid_index_type fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (restricted_weight m j₁ j₂ p) a

variable (K : Type) [Field K]

def aeval_variable_splitting_homomorphism :
    computable_with_exp_bound K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound K fun _ : Fin
                                2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1,
      v.1.2), v.2⟩) else X v

def coefficient_extraction_via_aeval (b : grid_index_type fun _ : Fin N => m + 1) (P : computable_with_exp_bound K fun _ : Fin N => m +
    1) : computable_with_exp_bound K fun _ : Fin 2 => m + 1 :=
  (aeval_variable_splitting_homomorphism m j₁ j₂ K P).coeff b
end Two

def evaluation_submodule_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : computable_with_exp_bound K fun _ : Fin N => m + 1) (γ : ℝ) (topologically_generates : Submodule K (computable_with_exp_bound K
        fun _ : ι => m + 1)),
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (evaluated_witt_vector_sum p K m N y a) Q ∈
        topologically_generates) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (computable_with_exp_bound K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K σ m N y a) Q).coeff β ∈
    topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (c * γ)

def witt_vector_divisibility_conditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y
        x.1 x.2) →
    (∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (teichm_ller_lift p (fun _ : ι => m
        + 1) K l)) ∧
    (∀ j, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (witt_vector_alternating_det p K m y j)) ∧
    (∀ j, map_stab p (fun _ : ι => m + 1) K (signed_determinant_polynomial K y j) = ((witt_vector_alternating_det p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (computable_with_exp_bound K fun _ : ι => m + 1),
      (∀ b, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c
          b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b i) = if i = j then witt_vector_alternating_det p K
          m y j₁ else 0) ∧
      (∑ b, c b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(witt_vector_alternating_det p K m y j).coeff 0

def variable_splitting_coefficient_identity_polynomial_system_degree_bounds_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m :
      ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : computable_with_exp_bound K fun _ : Fin N => m + 1) (b : grid_index_type fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, restricted_finsupp_weight m j₁ j₂ p b ≤ restricted_finsupp_weight m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m +
      1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : grid_index_type fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I)
        P)).coeff b =
      t ^ ((m + 1) * restricted_finsupp_weight m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I
          (coefficient_extraction_via_aeval m j₁ j₂ K b P))


def variable_splitting_height_bound_polynomial_system_degree_bounds_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : computable_with_exp_bound K fun _ : Fin N => m + 1,
    (∀ (b : grid_index_type fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ weight_eq_submodule p (fun _ : Fin N => m + 1) K 1 γ →
      coefficient_extraction_via_aeval m j₁ j₂ K b P ∈
        weight_eq_submodule p (fun _ : Fin 2 => m + 1) K 1 (γ - (restricted_finsupp_weight m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m +
                            1))) ∧
    (P ≠ 0 → ∃ b : grid_index_type fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, restricted_finsupp_weight m j₁ j₂ p b ≤ restricted_finsupp_weight m j₁ j₂ p
          a) ∧ coefficient_extraction_via_aeval m j₁ j₂ K b P ≠ 0)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
