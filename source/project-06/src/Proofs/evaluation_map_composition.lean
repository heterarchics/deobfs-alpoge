import Proofs.minkowski_approximation
import Proofs.lattice_map_laws

namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_data)

variable {T : problem_data} {p : ℕ} [Fact p.Prime] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {A : Type} [Fintype A]

theorem evaluation_identity_via_map_composition (ξ : encoding_function_type W T.n) (Z : A → product_finite_type → ZMod (p ^ T.n))
    (w : G.almost_commutes_with_matrix T.dep → A → witt_vector_over_Zp p) (σ : ℝ) (s : ultrafilter_data) (Y : T.V → T.ι → witt_vector_over_Zp p) (hY : Y T.o = 0)
    (b : Bool) (x : boolean_formula (move_type T.ι T.V)) :
    eval_step_composition ξ Z w σ s Y x =
      ((up T s b x).map (G.step_data_transference_main.map fun v : tree_truncation_data T => Y v.1)).eval (step_map_x ξ Z w σ) := by
  have hf : (fun v : tree_truncation_data T => Y v.1) 0 = 0 := hY
  unfold eval_step_composition up
  rw [map_bind_map]
  congr 2
  funext a
  exact (map_S_composition s (fun v : tree_truncation_data T => Y v.1) hf (fun v => ((v, b) : tree_truncation_data T)) a).symm

end bounded_height_framework.algebraic_number_theory_minkowski
