import Proofs.teichmuller_witt_eval

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 zero_label constant_degree_element)

private theorem prod_single_eq_prod {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : index_type_v1 ι Unit s → witt_vector_over_Zp p) (hx : (x zero_label).coeff 0 = 1) (b : grid_index_type (fun _ : index_type_v1 ι Unit s => n)) (e : ℕ) :
    ((b + Finsupp.single (constant_degree_element n hn) e).prod fun (i : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := constant_degree_element n hn) (b := e) (pow_zero ((x zero_label).coeff 0))
    (h := fun (i : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (constant_degree_element (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff (constant_degree_element (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem unit_coeff_one_frobenius_eval_invariance : unit_coeff_one_eval_invariance := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (constant_degree_element n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact prod_single_eq_prod hn x hx a _

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
