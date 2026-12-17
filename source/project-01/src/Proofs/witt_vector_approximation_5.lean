module
public import Proofs.witt_matrix_existence
public import Proofs.witt_vector_divisibility_3

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_framework.step_case
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def witt_vector_map_commute : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    valuation_ring_structure.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (weighted_object_construction p K m θ e) =
      valuation_weight_filtration.H_det_one (companion_matrix_2x2 θ)
        ![valuation_ring_structure.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 1 ^ e *
            valuation_ring_structure.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 2,
          valuation_ring_structure.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 0]

def weight_bound_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))),
    valuation_weight_filtration.bounded_pole_structure (fun v => companion_matrix_2x2 (θ v)) m μ₁ μ₂ T (rename (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) (a : spanning_communicator_condition (const_fin_fun 3 (m + 1))),
      a ∈ (ev K _ (weighted_object_construction p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * matrix_witt_frobenius_action.wt p I ≤ a (eval_unit_family m)

def normalized_weight_identity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))),
    degree_2 p 1 a = (Finsupp.weight (valuation_weight_filtration.weight_value p) (a.mapDomain fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

def inductive_step_witt_approximation_core : Prop := ∀ q c m l : ℕ, matrix_witt_vector_existence_property 2 q c m l → nonzero_polynomial_existence_property q (c + 2) m l

end bounded_height_framework_2.height_bound_framework.step_case
