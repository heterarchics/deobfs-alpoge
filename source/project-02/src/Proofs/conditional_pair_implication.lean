import Proofs.main_conjecture_hypotheses

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

theorem core_conjunction (h1 : main_implies_statement) (h2 : adelic_implies_main) (h3 : finite_set_implication) (h4 : final_implication_main_approximation_theorem) (h5 : main_conjecture_five_hypotheses_prop) (p : main_hypotheses_bundle_main_approximation_theorem)
    (m : main_theorem_hypotheses_bundle_main_approximation_theorem_2) (f : bundled_prop_structure_with_evaluation_and_reduction) (c : Core) (d : derivation_nondegeneracy) :
    (galois_scheme_definitions → main_height_bound_scheme_height_bounds) ∧ (main_conjecture_statement_scheme_height_bounds_3 → uniform_height_bound_statement_scheme_height_bounds) :=
  have deg_lex_monomial_order := h3 (h2 p m.split (h1 d)) m.chi_norm_sq_vanishes m.coords
  ⟨h4 p deg_lex_monomial_order f c, h5 p deg_lex_monomial_order f c⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
