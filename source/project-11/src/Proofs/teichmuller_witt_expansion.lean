import Proofs.index_type_injections
import Proofs.frobenius_lift_filtration
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def teichmuller_geometric_partial_sum (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def binomial_expansion_teichmuller (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff
      0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def coeff_product_teichmuller_power : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p
      S), ∀ j < n,
    (y * teichmuller_geometric_partial_sum p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def evaluated_witt_vector_sum (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    witt_vector_family p (Fin N) (computable_with_exp_bound K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* computable_with_exp_bound K fun _ : ι => m + 1) (a b) * teichm_ller_lift p (fun _ : ι => m +
      1) K (y b i)

def signed_determinant_polynomial {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (skip_index_height_and_lattice_definitions j i)) :
      MvPolynomial ι K))
end Bin

def degree_bound_base (m partition_product_lift : ℕ) : ℕ := (partition_product_lift + 2 * m + 4) ^ (4 * m + 2) + (m + 1) * partition_product_lift
def degree_bound_total (N m partition_product_lift : ℕ) : ℕ := 4 * N * (m + 1) * (degree_bound_base m partition_product_lift + partition_product_lift + 1)

def main_lemma_statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype
      ι] [DecidableEq ι]
    (N m partition_product_lift : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → degree_bound_base m partition_product_lift < p →
  ∀ (P₀ : computable_with_exp_bound K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ weight_eq_submodule p (fun _ : Fin N => m +
      1) K 1 γ → γ ≤ partition_product_lift →
  ∀ (topologically_generates : Submodule K (computable_with_exp_bound K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : grid_index_type fun _ : Fin N => m + 1), field_extension_degree p 1 I ≤ 4 * m + 3 →
      ev K (fun _ : Fin N => m + 1) (evaluated_witt_vector_sum p K m N y a) (D p K I P₀) ∈ topologically_generates) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ degree_bound_base m partition_product_lift ∧
      map_stab p (fun _ : ι => m + 1) K (aeval ![signed_determinant_polynomial K y j₁, signed_determinant_polynomial K y j₂] h) ∈
        topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (degree_bound_total N m partition_product_lift)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
