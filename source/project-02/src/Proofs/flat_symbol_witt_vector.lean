import Proofs.witt_vector_eval_divisibility

noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace main_polar_statement

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

theorem flat_symbol_succ_recurrence (f : combinatorial_data_structure r) :
    Flat.symbol p (m + 1) f.constraint_vector =
      teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 2)) *
                       (teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl 1) -
                         (punctured_nhdb_image_power f.1 : WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p (m + 1) (move_type r))) * teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl 0)) -
        teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 0)) ^ f.e * teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 1)) := by
  rw [Flat.symbol, ← coe_eval₂Hom]
  simp only [combinatorial_data_structure.constraint_vector, line_chart, map_sub, map_mul, map_pow, map_intCast, eval₂Hom_X']

theorem flat_index_identity (f : combinatorial_data_structure r) : f.e * f.masked_perturbed_ratio_flat_main_constructions 0 + f.masked_perturbed_ratio_flat_main_constructions 1 = f.masked_perturbed_ratio_flat_main_constructions 2 + 1 := by
  obtain ⟨j, _ | i⟩ := f
  · show r * 1 + 2 = r + 1 + 1
    omega
  · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
    omega

theorem teichmuller_truncation_identity_flat_one_witt_vector_evaluation (f : combinatorial_data_structure r) (w : WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p (m + 1) (move_type r)))
    (hw : WittVector.truncate (m + 1) (teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 2)) * w) =
      WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 2))).coeff 0 ^ (m + 1)))) :
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
          teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl 1)) =
      WittVector.truncate (m + 1)
        (WittVector.map C (punctured_nhdb_image_power f.1 : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) *
            (WittVector.teichmuller p ((teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
              teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl 0)) +
          teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 0)) ^ f.e *
            (teichm_ller_lift p (constant_succ (move_type r) m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (f, 1)) * w) +
          Flat.symbol p (m + 1) f.constraint_vector * w) := by
  rw [flat_symbol_succ_recurrence, map_intCast]
  simp only [map_add, map_mul, map_sub, map_pow] at hw ⊢
  rw [← hw]
  ring

end main_polar_statement
end bounded_height_framework.Flat.One
