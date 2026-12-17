module
public import Proofs.witt_vector_eval_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def witt_vector_indexed_construction (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    tree_truncation_data p (Fin N) (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) :=
  fun i => teichmuller_geometric_partial_sum p (m + 1) (teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K 0) *
    teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K i.succ

def witt_coeff_support_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* computable_with_exp_bound K fun _ : ι => n) (c b) *
        teichm_ller_lift p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ dual_vector_sum_formula p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def witt_coeff_valuation_pattern : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((witt_vector_indexed_construction p K m N i).coeff j).support,
      level_weight p a 0 = m * p ^ j ∧ level_weight p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → level_weight p a k.succ = 0

def wit_vector_coeff_support_constraint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N → WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((teichm_ller_lift p (fun _ : ι => n) K u - teichm_ller_lift p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* computable_with_exp_bound K fun _ : ι => n) (c k) * teichm_ller_lift p (fun _ : ι => n) K (y k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      level_weight p a u + level_weight p a e = p ^ j ∧ level_weight p a u + ∑ k, level_weight p a (y k) = p ^ j

def teichmuller_ev_weighted_degree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : computable_with_exp_bound K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ weight_eq_submodule p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : tree_truncation_data p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def matrix_inverse_witt_evaluation_identity_height_and_lattice_definitions_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (homogeneous_approximation : Matrix (Fin N) (Fin N) (WittVector p K)),
    homogeneous_approximation.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : tree_truncation_data p (Fin N) S)
      (P : computable_with_exp_bound K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (homogeneous_approximation i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N homogeneous_approximation⁻¹) P) = ev K (fun _ : Fin N => m + 1) z P

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
