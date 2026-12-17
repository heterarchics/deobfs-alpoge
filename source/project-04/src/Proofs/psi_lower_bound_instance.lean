import Proofs.bound_growth_evaluation

namespace bounded_height_framework.E.local_field_graph_evaluation.approximation_transfer_3
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem psi_lower_bound_instance : psi_lower_bound := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.kernel_trivial_on_subspace v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T v a) ∧ y.holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T v a) := hx
    have hw' : expression_node_count x + expression_node_count y ≤ w := hw
    have h_theta_param : (boolean_formula.inf x y).holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m) ∧ y.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (boolean_formula.inf x y) h_theta_param hw'
    have hs := L.classified_sets_in v x y
    have fiber_card_bound_2 := L.io_nonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((expression_node_count x + expression_node_count y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T v a) ∧ y.holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T v a) := hx
    have hw' : expression_node_count x + expression_node_count y ≤ w := hw
    have h_theta_param : (boolean_formula.sup x y).holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m) ∧ y.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (boolean_formula.sup x y) h_theta_param hw'
    have hs := L.classified_sets_in v x y
    have fiber_card_bound_2 := L.io_nonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((expression_node_count x + expression_node_count y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem psi_implies_io_instance : psi_implies_io := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have h_theta_param : ∀ y : boolean_formula (cone_small_valuation T), y.holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T v a) → y.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (boolean_formula.sup x x') (⟨h_theta_param x hx, h_theta_param x' hx'⟩ : x.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m) ∧ x'.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (boolean_formula.inf x x') (⟨h_theta_param x hx, h_theta_param x' hx'⟩ : x.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m) ∧ x'.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m)) hw
  have hs := L.classified_sets_in v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((expression_node_count x : ℝ) + (expression_node_count x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end bounded_height_framework.E.local_field_graph_evaluation.approximation_transfer_3
