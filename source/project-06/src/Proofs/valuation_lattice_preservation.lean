import Proofs.approximation_main_framework

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem rel_preservation_under_val {α L : Type} [Lattice L] [valued_lattice L] {f g : α → L}
    (h : ∀ x : boolean_formula α, valued_lattice.val (x.eval f) = valued_lattice.val (x.eval g)) (x y : boolean_formula α) :
    valued_lattice.rel (x.eval f) (y.eval f) = valued_lattice.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [boolean_formula.eval] at hxy
  simp only [valued_lattice.rel, h x, hxy]

private theorem matrix_of {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    matrix_submodule_retraction (Matrix.of (single_embedding_main_theorem_framework dep p)) := by
  unfold matrix_submodule_retraction
  have hrows : (fun α l => (Matrix.of (single_embedding_main_theorem_framework dep p) α l).coeff 0) =
      fun α => Pi.basisFun (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (G.almost_commutes_with_matrix dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [single_embedding_main_theorem_framework]
    · simp [single_embedding_main_theorem_framework, hl]
  rw [hrows]
  exact (Pi.basisFun (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (G.almost_commutes_with_matrix dep)).linearIndependent

theorem instance_main_theorem_framework : auxiliary_implication_chain_main_theorem_framework := by
  intro hF hU ι _ _ dep n k hι not_indep_x hk ε hε epsilon_minus_one_mem lam_ge_hundred hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC morphism_evaluation_at_points hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) morphism_evaluation_at_points hw (fun i => i.elim)
  have hrel := rel_preservation_under_val (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (single_embedding_main_theorem_framework dep p) x hC morphism_evaluation_at_points hw hE
    (matrix_of dep p))
  have hbase : relative_ratio ξ Z w σ ⟨A, ε, hA, hε⟩ = relative_ratio ξ E (single_embedding_main_theorem_framework dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι not_indep_x hk ε hε epsilon_minus_one_mem lam_ge_hundred hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
