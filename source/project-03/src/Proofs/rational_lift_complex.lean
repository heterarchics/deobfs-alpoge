import Proofs.computable_function_closure
import Proofs.standard_etale_chart
import Proofs.ring_hom_algebraic_surjection
import Proofs.complex_exp_symmetry_2

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

theorem exists_rational_lift_of_complex_ex (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) : ∃ E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ t, e (E t) = ex t := by
  choose E hE using fun t : ℚ => ring_hom_surjects_onto_algebraic e (approximation_hypotheses_valuation_definitions.ex_rational_is_algebraic t)
  exact ⟨E, hE⟩

end lattice_reindexing_linear_maps.K

end
