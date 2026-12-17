import Proofs.height_proportionality_relation
import Proofs.theta_series_summability

namespace matrix_quadratic_forms_2.height_approximation_main.period_domain_height_bound

open ring_automorphism_lifting.K

variable {g M N c : ℕ}

def scale_bounded_vector (c₀ : 0 < c) (h : c * M = N) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N :=
  (fun i => ⟨c * b.1 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.1 i).2 c₀⟩,
    fun i => ⟨c * b.2 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.2 i).2 c₀⟩)

theorem scale_preserves_opaque_invariant (c₀ : 0 < c) (h : c * M = N) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : scaled_y0 (scale_bounded_vector c₀ h b) = scaled_y0 b := by
  subst h
  have c₁ : (c : ℝ) ≠ 0 := by exact_mod_cast c₀.ne'
  ext i <;> simp only [scaled_y0, scale_bounded_vector, Nat.cast_mul] <;> rw [mul_div_mul_left _ _ c₁]

theorem scale_quadratic_form_evaluation_identity (c₀ : 0 < c) (h : c * M = N) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M)
    (x : V (Fin g)) : cone_eval_at_scaled_point M Ω b ((c : ℝ) • x) = cone_eval_at_scaled_point N Ω (scale_bounded_vector c₀ h b) x := by
  have e : (M : ℝ) • (c : ℝ) • x = (N : ℝ) • x := by rw [smul_smul, ← h]; push_cast; ring_nf
  simp only [cone_eval_at_scaled_point, evaluation_2, extend_derivations_to_adjoin, Matrix.of_apply, scale_preserves_opaque_invariant, e]

theorem symmetric_matrix_specialization (c₀ : 0 < c) (h : c * 8 = N) {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : Ω.IsSymm)
    (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) : evaluate_quadratic_form 8 Ω b = evaluation_2 N Ω 0 (scale_bounded_vector c₀ h b) := by
  simp [evaluate_quadratic_form, evaluation_2, extend_derivations_to_adjoin, scale_preserves_opaque_invariant, sym, theta_at_none_equals_base sym_implies, approximation_hypotheses_valuation_definitions.ex_zero]

end matrix_quadratic_forms_2.height_approximation_main.period_domain_height_bound
