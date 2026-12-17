module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def embed_fin3_into_index_type_a (R : ℕ) (i : Fin 3) : index_type_a_diophantine_approximation_bounds_3 R := Sum.inl (Fin.castSucc (Fin.castSucc i))

def lift_homogeneous_polynomial_map (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (Fin 3) => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) :=
  aeval fun v => Option.elim v.1.1 ((map_homogeneous_poly p n R F (Sum.inl 0)).coeff v.1.2)
    fun i => X (⟨(embed_fin3_into_index_type_a R i, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n))

def degree_weight_function_diophantine_approximation_bounds_3 (d : ℕ) : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then (d : ℝ) else 1

def indicator_none : Option (Fin 3) → ℝ := fun l => if l = none then 1 else 0

def indicator_some2_or_none : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then 1 else 0

def main_existence_statement_diophantine_approximation_bounds_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (E : ℝ),
    F.IsHomogeneous d → A ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E →
    A ∈ ideal_from_witt_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_aeval_polynomial p n F) t →
    ∃ Q ∈ weight_eq_submodule p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (degree_weight_function_diophantine_approximation_bounds_3 d) E ⊓ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_some2_or_none t,
      lift_homogeneous_polynomial_map p n R F Q = rename_algebra_hom p n R A

def norm_bound_statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (Fin 3) => n)) (E : ℝ),
    1 ≤ d → F.IsHomogeneous d → E ≤ k →
    Q ∈ weight_eq_submodule p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (degree_weight_function_diophantine_approximation_bounds_3 d) E ⊓ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_none 1 →
    lift_homogeneous_polynomial_map p n R F Q ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k

def refined_norm_intersection_statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (Fin 3) => n))
    (E lam s M : ℝ) (τ : index_type_a_diophantine_approximation_bounds_3 R → ℝ), 1 ≤ d → F.IsHomogeneous d → 0 ≤ lam → M ≤ d * (1 + s) →
    τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    Q ∈ weight_eq_submodule p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (degree_weight_function_diophantine_approximation_bounds_3 d) E ⊓ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_some2_or_none t ⊓ weight_lt_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_none 1 →
    lift_homogeneous_polynomial_map p n R F Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E ⊓
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_at_two R) ((t : ℝ) - 1)

end bounded_height_framework.diophantine_approximation_bounds_2
