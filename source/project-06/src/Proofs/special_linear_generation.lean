import Proofs.witt_vector_encoding

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

def hessenberg_distance_frame : Prop := zeta_xi_predicate_quantifier fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  row_op_closed_property ξ (1 : Matrix B B (witt_vector_over_Zp _)) ∧ ∀ g h : Matrix B B (witt_vector_over_Zp _), row_op_closed_property ξ g → row_op_closed_property ξ h → row_op_closed_property ξ (g * h)

def witt_congruence_const_coeff : Prop := zeta_xi_predicate_quantifier fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (witt_vector_over_Zp p)), (∀ a b, (p : witt_vector_over_Zp p) ^ n ∣ g a b - h a b) → row_op_closed_property ξ g → row_op_closed_property ξ h

def preserves_transvections : Prop := zeta_xi_predicate_quantifier fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → row_op_closed_property ξ (Matrix.transvection a b (c : witt_vector_over_Zp p))

def preserves_diagonal_teichmuller : Prop := zeta_xi_predicate_quantifier fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ), row_op_closed_property ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))))

def special_linear_generates : Prop := matrix_extension_to_sl → zeta_xi_predicate_quantifier fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_over_Zp p)), g.det = 1 → row_op_closed_property ξ g) → transport_condition ξ

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
