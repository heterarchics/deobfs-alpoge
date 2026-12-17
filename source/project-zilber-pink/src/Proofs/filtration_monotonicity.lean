import Proofs.diophantine_approximation_estimates
import Proofs.spectral_lift_constructions
import Proofs.zmod_reduction_lift

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation

namespace filtration_monotonicity
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {η l : ℝ}

theorem approximate_function (h : valid_params_probabilistic_independence_bounds p η l) (L : iterative_sequence_structure D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ eqv_and_measurable_structure (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := valuation_lift_structure.Lift.box (O := O) h hG hG' (O.lift_one_zero_up_succ h hG)
  exact ⟨(O.lift_one_zero_up_succ h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.Z_is_equivalence,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end filtration_monotonicity

theorem filtration_construction : filtration_monotonicity := by
  intro p _ _ analytic_continuation_data n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, Z_is_equivalence, flat⟩ := filtration_monotonicity.approximate_function h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (up_lift_composition_lemma j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨monotonicity_of_up_lift hj' le, ?_, ?_⟩
  · exact up_preserves_property_lift_interpolation_and_zmod_reduction_3 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' Z_is_equivalence
  · exact monotonicity_of_up_lift (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end bounded_height_framework.E.main_result_estimates
