import Proofs.diophantine_approximation_heights

namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

theorem conjecture_main_statement_holds : prop_chain_3 := by
  intro hT hV P m k N f hf ε hε
  obtain ⟨U, B, hU⟩ := hV P m k N f hf ε hε
  refine ⟨U, ((9 * B * B.factorial : ℕ) : ℝ), fun d => ?_⟩
  intro F _ _ hd φ
  have h1 := hU d F hd φ
  have h2 := hT B F
  subst hd
  simp only [height_error_bound, normalized_log_discriminant_algebraic_number_theory_minkowski] at h2
  beta_reduce at h1 ⊢
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
