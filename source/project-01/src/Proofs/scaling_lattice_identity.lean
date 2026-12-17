import Proofs.quadratic_form_auxiliary_data
import Proofs.symmetric_form_smul

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : abelian_variety_data g k C Γ}

theorem abelian_variety_data.scaling_identity_for_lattice_vector {l : V (Fin g)} (hl : X.map l = 0) (t : V (Fin g)) :
    sqrt_eight_lambda_eta 1 (16 • l) (sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic X.Ω)) = ex (2 * sym ((16 : ℝ) • t) l) • sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic X.Ω) := by
  conv_rhs => rw [← (abelian_variety_data.omega_satisfies_predicate (X := X)).2 l hl]
  rw [gaussian_shift_composition, gaussian_shift_composition, add_comm, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry _ t, sym_smul_right_matrix_quadratic_forms, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, smul_smul, ← approximation_hypotheses_valuation_definitions.ex_additive_law]
  congr 2
  push_cast
  ring

theorem span_membership_from_condition_matrix_quadratic_forms_2 : span_membership_from_condition_matrix_quadratic_forms_3 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k))) : ∀ c : _ → ℂ, F = ∑ b, c b • sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → integer_symplectic_pairing X.map.ker ((16 : ℝ) • scaled_y0 b)) → F ∈ Submodule.span ℂ (Set.range X.sigma_eval_def) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : integer_symplectic_pairing X.map.ker ((16 : ℝ) • scaled_y0 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ : ∃ l, X.map l = 0 ∧ 1 - ex (2 * sym ((16 : ℝ) • scaled_y0 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl => (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (sym ((16 : ℝ) • scaled_y0 a) l : ℂ) = _ * (n : ℂ) by linear_combination hn)
      refine ih (fun b => (1 - ex (2 * sym ((16 : ℝ) • scaled_y0 a) l))⁻¹ * (c b *
        (ex (2 * sym ((16 : ℝ) • scaled_y0 b) l) - ex (2 * sym ((16 : ℝ) • scaled_y0 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, approximation_hypotheses_valuation_definitions.sum_compat]
        simp only [approximation_hypotheses_valuation_definitions.smul_compat_theta_exponential_symmetry, abelian_variety_data.scaling_identity_for_lattice_vector hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (ex (2 * sym ((16 : ℝ) • scaled_y0 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.symm_implies.matrix_image (m := 16 * k) ⟨8 * k, by ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.modular_form_even_weight.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end matrix_quadratic_forms_2
