import Proofs.witt_vector_encoding

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def vector_to_constant_matrix {A : Type} (r : A → witt_vector_over_Zp p) : Matrix Unit A (witt_vector_over_Zp p) := Matrix.of fun _ => r

def fin_reverse_index (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def witt_vector_shift_identity (ξ : encoding_function_type W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (V : product_finite_type → ZMod (p ^ n)) (v : A → witt_vector_over_Zp p)
    (j : Fin n), proper_analytic_action_data (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → matrix_submodule_retraction (vector_to_constant_matrix v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (vector_to_constant_matrix (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (vector_to_constant_matrix (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (vector_to_constant_matrix (Sum.elim 0 1)) (Pi.single ((), fin_reverse_index j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (vector_to_constant_matrix (Sum.elim ((p : witt_vector_over_Zp p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), fin_reverse_index j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (vector_to_constant_matrix (Sum.elim 0 1)) (Pi.single ((), fin_reverse_index j) 1)

def witt_vector_norm_squared_identity (ξ : encoding_function_type W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → product_finite_type → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), proper_analytic_action_data (fun ω α => Sum.elim Z V α ω) →
    hermitian_norm (((N + 1 : ℕ) : ℝ≥0)⁻¹ • partial_sum_in_set (fun s => if h : s < N + 1 then
                   ξ (Sum.elim Z V) (vector_to_constant_matrix (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      hermitian_norm (ξ (Sum.elim Z V) (vector_to_constant_matrix (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)

def integral_element_implies_membership : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun ζ ξ κ => transport_condition ξ → encoding_properties ζ ξ κ → witt_vector_shift_identity ξ

def integral_element_implies_membership_v2 : Prop := zeta_xi_predicate_quantifier fun ζ ξ κ => encoding_properties ζ ξ κ → witt_vector_norm_squared_identity ξ

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
