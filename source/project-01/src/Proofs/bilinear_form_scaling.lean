import Proofs.symplectic_interchange_condition
import Proofs.matrix_analytic_derivative
import Proofs.complex_exp_symmetry_2

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : symmetry_data_matrix_quadratic_forms_2 ν} {κ : ℂ}

omit [DecidableEq ν] in
theorem exp_norm_eq_one (t : ℝ) : ‖ex t‖ = 1 := by simp [complex_exp_norm_complex_exponential_fundamentals]

theorem symmetry_data_matrix_quadratic_forms_2.interchange_condition.eq_trdeg_quotient (h : T.interchange_condition Ω W κ) (c a : V ν) : sqrt_eight_lambda_eta 1 c (relation_data_fast_growing_bounds_algebraic Ω) a =
    κ * ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map c)) * sqrt_eight_lambda_eta 1 (T.map c + main_result_degree_four 2 T.pair_of_fin2) (relation_data_fast_growing_bounds_algebraic W) (T.map a) := by
  rw [sqrt_eight_lambda_eta, h.2.2, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, map_add, add_assoc, ← T.sym_map, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_add_right_theta_exponential_symmetry]
  simp only [ofReal_one, one_mul, ofReal_add, approximation_hypotheses_valuation_definitions.ex_additive_law]
  ring

theorem option_matrix_det_eq (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem symmetry_data_matrix_quadratic_forms_2.interchange_condition.option_matrix_existence_with_det_power (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      cons_derivations Ω c = (κ * ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map c))) • cons_derivations W (T.map c + main_result_degree_four 2 T.pair_of_fin2) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [option_matrix_det_eq A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.eq_trdeg_quotient c 0
    simp only [sqrt_eight_lambda_eta, map_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, approximation_hypotheses_valuation_definitions.ex_zero, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, theta_at_none_equals_base sym_implies.1, theta_at_none_equals_base hW.1, this, sym]
  | some j =>
    obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := has_deriv_at_scaled_vector sym_implies c a
    have h2 := (has_deriv_at_scaled_vector hW (T.map c + main_result_degree_four 2 T.pair_of_fin2) (T.map a)).const_mul
      (κ * ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map c)))
    simp only [h.eq_trdeg_quotient c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem symmetry_data_matrix_quadratic_forms_2.exists_gamma_property (T : symmetry_data_matrix_quadratic_forms_2 ν) :
    ∃ γ : equivalence_transform_data ν, ∀ Ω W κ, symmetric_positive_definite_imaginary Ω → symmetric_positive_definite_imaginary W → T.interchange_condition Ω W κ → γ.perm_preserves_agreement_sets Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (main_result_degree_four n l) = main_result_degree_four n l' := fun n l =>
    (T.h_energy_surjective l).imp fun l' e => by rw [main_result_degree_four, main_result_degree_four, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (main_result_degree_four 2 T.pair_of_fin2)),
    fun a => ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map a)), fun n a a' => ?_, ⟨T.pair_of_fin2, by simp⟩,
    fun a => exp_norm_eq_one _, fun M l _ => ?_⟩, fun Ω W κ sym_implies hW h => ⟨κ, h.1, fun a => ?_, fun A => ?_⟩⟩
  · simp only [congruent_mod_lattice_matrix_quadratic_forms_2, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.sym_inv_2 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, main_result_degree_four, main_result_degree_four, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, main_result_degree_four, main_result_degree_four, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.pair_of_fin2.1 ⬝ᵥ l'.2 - T.pair_of_fin2.2 ⬝ᵥ l'.1)]
    generalize T.pair_of_fin2.1 ⬝ᵥ l'.2 - T.pair_of_fin2.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, sqrt_eight_lambda_eta, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.option_matrix_existence_with_det_power sym_implies hW
    have e : (of fun i j => cons_derivations Ω (A i) j) = of (fun i j => (κ * ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map (A i)))) *
        ((of fun i j => cons_derivations W (T.map (A i) + main_result_degree_four 2 T.pair_of_fin2) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [theta_determinant, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, theta_determinant]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem symmetry_data_matrix_quadratic_forms_2.interchange_condition.norm_scaling_existence (h : T.interchange_condition Ω W κ) (c : V ν) : ∃ a, ‖relation_data_fast_growing_bounds_algebraic Ω a‖ = ‖κ‖ * ‖relation_data_fast_growing_bounds_algebraic W c‖ := by
  refine ⟨T.map.symm (c - main_result_degree_four 2 T.pair_of_fin2), ?_⟩
  rw [h.2.2, sqrt_eight_lambda_eta, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    exp_norm_eq_one, one_mul]

end matrix_quadratic_forms_2
