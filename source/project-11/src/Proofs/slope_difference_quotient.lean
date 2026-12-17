import Proofs.sieve_main_bounds_2

noncomputable section

namespace multivariate_polynomial_homogeneous.sieve_main_bounds
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable {T : bounded_height_framework.problem_data} {s : scale_params} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.boolean_formula.holds_free_lattice_evaluation.projection_conjunction {v : Option T.V} {x : boolean_formula (indexed_family_sieve_main_bounds T)}
    (hx : x.holds_free_lattice_evaluation (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T v a)) :
    x.holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.valid_params_structure T m) :=
  hx.mono fun _ h => h.1

theorem sieve_data_sieve_main_bounds.slope_lower_bound (L : sieve_data_sieve_main_bounds T s m dp w ε) (v : Option T.V)
    (x : boolean_formula (indexed_family_sieve_main_bounds T))
    (hx : x.holds_free_lattice_evaluation (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T v a))
    (hw : expression_node_count x ≤ w) :
    -((3 * (expression_node_count x : ℝ) - 2) * ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.slope_lower_bound_2 v a hx.1 hx.2
    simp only [expression_node_count, boolean_formula.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : expression_node_count x + expression_node_count y ≤ w := hw
    have := L.max_difference_of_two_omegas_bound v (x ⊓ y) ⟨hx.projection_conjunction, hy.projection_conjunction⟩ hw'
    have := L.h_sieve_bound_2 v x y
    have := L.h_sieve_nonneg x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [expression_node_count, boolean_formula.eval, boolean_formula.eval_inf] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : expression_node_count x + expression_node_count y ≤ w := hw
    have := L.max_difference_of_two_omegas_bound v (x ⊔ y) ⟨hx.projection_conjunction, hy.projection_conjunction⟩ hw'
    have := L.h_sieve_bound_2 v x y
    have := L.h_sieve_nonneg x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [expression_node_count, boolean_formula.eval, boolean_formula.eval_sup] at *
    push_cast
    linarith

theorem sieve_data_sieve_main_bounds.difference_quotient_upper_bound (L : sieve_data_sieve_main_bounds T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : boolean_formula (indexed_family_sieve_main_bounds T))
    (hx : x.holds_free_lattice_evaluation (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T v a))
    (hx' : x'.holds_free_lattice_evaluation (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T v a))
    (hw : expression_node_count x + expression_node_count x' ≤ w) :
    L.carrier_to_real_2 (x.eval L.value) (x'.eval L.value) ≤ 3 * w * ε := by
  have hsup := L.max_difference_of_two_omegas_bound v (x ⊔ x') ⟨hx.projection_conjunction, hx'.projection_conjunction⟩ hw
  have hinf := L.max_difference_of_two_omegas_bound v (x ⊓ x') ⟨hx.projection_conjunction, hx'.projection_conjunction⟩ hw
  have := L.h_sieve_bound_2 v x x'
  have := L.slope_lower_bound v x hx (by omega)
  have := L.slope_lower_bound v x' hx' (by omega)
  have : ((expression_node_count x : ℝ) + expression_node_count x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [boolean_formula.eval_sup, boolean_formula.eval_inf] at hsup hinf
  nlinarith

end multivariate_polynomial_homogeneous.sieve_main_bounds
