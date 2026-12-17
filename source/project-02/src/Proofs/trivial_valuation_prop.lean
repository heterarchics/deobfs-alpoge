import Proofs.bounded_submodule_norm
import Proofs.quadratic_form_valuation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem trivial_theorem_valuation_module_main_theorems : existence_of_module_approximation_implication := by
  intro hO hL hI L Ω K _ _ _ _ _ t x ht hx W _ _ ρ G e hG
  obtain ⟨o, ho⟩ := (hO ρ).1
  have : Module.Finite K W := Module.Finite.of_basis e
  have hC : ∃ M, chain_of_boxes L Ω o G e M := by
    have h : ∀ i, ∃ N, matrix_reduction_step L Ω G (.span K (e '' {j | monomial_order_lt_single o j i})) (e i) N := fun i =>
      ((hL L Ω K t x ht hx W G _ (e i)).1 hG
        (e.linearIndependent.notMem_span_image (fun hi => (lt_irrefl i) ((ho i i).1 hi))))
    exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  obtain ⟨M, hM⟩ := hC
  exact ⟨M, ((hI L Ω K t x ht hx W ρ G e o M ho).1).2 hM⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
