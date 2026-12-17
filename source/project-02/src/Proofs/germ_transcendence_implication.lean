module
public import Proofs.germ_properties
public import Proofs.size_tower_growth_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem

theorem main_implication_step_theorem : germ_transcendence_height_implies_polynomial_evaluation := by
  intro hS F _ 𝒢 a X L ι _ y P hs ha hX hι hy hP
  exact ⟨(valuation_commutes_with_aeval_algebraic_independence_derivations_2 𝒢.z y (fun l => (hy l).1) P).1,
    (hS a X L 𝒢.s 𝒢.K ι 𝒢.T y 𝒢.basis hs ha hX hι fun l => (hy l).2).1 P hP⟩

end bounded_height_framework.V.height_bound_roth_theorem
