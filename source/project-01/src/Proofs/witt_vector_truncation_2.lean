import Proofs.parameterized_paulson_type

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3.witt_truncation_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def witt_truncation_eval (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : valuation_ring_structure p ι (computable_with_exp_bound K fun _ : Fin d => n) :=
  valuation_ring_structure.iterated_frobenius (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)

def evaluation_commutes_with_truncation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : computable_with_exp_bound K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (witt_truncation_eval p n K dep Ξ) R) =
      ev K dep (valuation_ring_structure.iterated_frobenius (fun l => n - dep l) fun l => eval z (Ξ l)) R

def norm_bound_preservation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : computable_with_exp_bound K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N →
    ev K dep (witt_truncation_eval p n K dep Ξ) R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin d => n) K 1 (e₀ * N)

def valuation_bound_preservation_witt_truncation_evaluation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : computable_with_exp_bound K dep),
    (∀ l, dep l ≤ n) → R ∈ comap_submodule_graded_ideal_witt_constructions dep K (valuation_ring_structure.iterated_frobenius (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (witt_truncation_eval p n K dep Ξ) R ∈ comap_submodule_graded_ideal_witt_constructions (fun _ : Fin d => n) K y 1 θ

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3.witt_truncation_evaluation
