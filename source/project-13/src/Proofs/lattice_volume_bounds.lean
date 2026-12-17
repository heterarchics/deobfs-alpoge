import Proofs.unit_scaling_matrix_preservation
import Proofs.evaluation_lipschitz_scaling
import Proofs.sieve_bilinear_implication
import Proofs.axiom_conjunction_holds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

set_option maxHeartbeats 800000 in
theorem conjecture_variant_5_holds : conjecture_variant_5_statement := by
  intro density_zero_filter house move box_existence_main metric gram finish order swap full aux hypothesis_single_2_2 A n L hN 𝒜 σ _ _ _ _ z
      w o α γ Y D c lemma_nat_inequality step
    sieve_swap_invariance Y₁ hY lift Z indexed_family_indep
  obtain ⟨y, ⟨fin, approximation_step_frobenius_approximation_convergence, hD⟩, rep⟩ := lift Z indexed_family_indep
  obtain ⟨K, k, un⟩ : ∃ K k, lattice_step_insertion.parameter_constraints_structure_lattice_approximation_construction L K k := ⟨_, _, lattice_step_insertion.lattice_invariant_bounds hN⟩
  obtain ⟨m_theorem, hensel_lift_main, h_lattice_bound_2, errs, a, fact, coefficient_inl, h_last⟩ := lattice_swap_step.lattice_invariant_bounds hN
  have M := density_zero_filter L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => lemma_nat_inequality.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o lemma_nat_inequality.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, un_height_component, hT, below, -, -, -, diophantine_approximation_and_covering⟩ := un.height
  obtain ⟨-, -, h_sieve_constant, space⟩ := un.sieve_constant
  obtain ⟨-, -, ex, x1, h_mem_9⟩ := un.range
  have u_at_least_100 := hN.U_at_least_100.1
  have param_bound : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := lemma_nat_inequality.complexity_card_filter; omega)
  have C_r2_times_combined_plus_T_pow : ∑ β, o β ≤ L.U := le_of_add_le_left lemma_nat_inequality.sum
  have h_sum_le_lu : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 C_r2_times_combined_plus_T_pow
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left lemma_nat_inequality.card
  have pi_ne_zero_3 := hN.normalized_squared_norm.1
  have h_radius := un.valuation_subring_triple_property.1
  have mu_is_nonzero : 0 ≤ L.μ₁ := by linarith
  have drop_first_var_aeval := L.S.kappa_nonneg
  have h_mul_le_11 : c * L.ε + 5 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right param_bound (by linarith))
  have h_homogeneous_dynamics : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right param_bound mu_is_nonzero)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have flat_case_split : ∀ p, L.π ≤ p → L.S.good_tuple_structure_truncated_gauge_approximation Z p :=
      fun p hp P hP => ((box_existence_main Z _ L.x indexed_family_indep).1 L.S lemma_nat_inequality.lam_ge_100 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.normalized_squared_norm).trans hp)⟩
  have approximation_valuation_monotone : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _)
        ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have h_sc_conditions : weighted_distance L.S (equiv_from_composition (o ∘ Equiv.swap α γ)) 0 = weighted_distance L.S (equiv_from_composition o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, h_small_bound, -⟩ := un.norm (weighted_distance L.S (equiv_from_composition o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left drop_first_var_aeval (by exact_mod_cast Nat.one_le_of_lt approximation_valuation_monotone))
        (sq ▸ mul_le_mul_of_nonneg_right h_sum_le_lu drop_first_var_aeval)
  have obj : A.equivariant_module L.ρ L.top y := ⟨fin, approximation_step_frobenius_approximation_convergence, hD.trans (below D c lemma_nat_inequality.ht (by linarith))⟩
  have valuation_subring_integral := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by
    push_cast; ring
  have low : ∀ {x : A.M.F}, A.equivariant_module L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.main_arithmetic_geometry_results x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans m_theorem),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans hensel_lift_main)⟩
  have T_r_determine_point : twisted_all_steps_in_complement (transformed_process 1 (canonical_choice id Z)) Z L.π :=
    le_trans (show probability_x (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [probabilistic_independence_bounds.probability_x]) pi_ne_zero_3.le
  have shift_matrix_factorization : compatible_weight_pair id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, distance_map_preserves⟩ := sieve_swap_invariance Z indexed_family_indep
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) =
      -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have trdeg_bound_via_alg_hom : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _)
        ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have def_X : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.step_function_structure_matrix_step_filtration_foundations (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.equivariant_module (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.ef 0) ∧
            L.S.multiplicative_homomorphism_structure Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          equiv_from_composition (o ∘ Equiv.swap α γ)) (C.ef 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2))
              (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q vandermonde_and_nonvanishing hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.computable_with_exp_bound) (2 * L.J)
        (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) vandermonde_and_nonvanishing).ne')
      ((house _ 0).2.1.trans ((house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : witt_vector_over_Zp P.1) ∧ ∀ β,
          IsUnit (P.2 (Function.update (1 : σ → A.computable_with_exp_bound) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (scale_weight_by_unit (Function.update 1 γ m) w) _ (fun _ : Unit => γ)
        (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ C_r2_times_combined_plus_T_pow)
          ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, sum_problem_instance_parameters⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP lemma_nat_inequality.order).1 _ sum_problem_instance_parameters).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := distance_map_preserves (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (trdeg_bound_via_alg_hom v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ indexed_family_indep.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP lemma_nat_inequality.order).2 α γ _ _ m ne (by omega)
              (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨h_c_lower_bound, int_bound⟩ := hC 0 (by simpa using (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 0 (2 * L.J)
                                                      (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.computable_with_exp_bound, extend_weight_by_correction (fun _ : Unit => γ) (fun _ => α)
        (fun _ => (0 : A.computable_with_exp_bound)) w' = w' from
      fun w' => by funext β l; simp [extend_weight_by_correction]] at int_bound
    refine ⟨C, h_c_lower_bound, M.mono (M.and int_bound unit) (by linarith) fun P hP ⟨h, _, sum_problem_instance_parameters⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ sum_problem_instance_parameters).1 h₁)).smul
        (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one,
        one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have param_constraints : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y :=
      fun index_three hb =>
    (mul_le_mul fact hb index_three (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, boolean_component_pair, lie_algebra_data⟩ := def_X 1 one_pos
      (param_constraints (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', aeval_support_subset_expansion⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _
      (pos_iff_ne_zero.2 Kne) boolean_component_pair.1
    (boolean_component_pair.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) lie_algebra_data
        (flat_case_split _ le_rfl) indexed_family_indep.1 T_r_determine_point shift_matrix_factorization card
    (weights.trans (sum' ▸ h_sum_le_lu))
  have h_sup_le : L.S.main_arithmetic_geometry_results y := low ⟨fin, approximation_step_frobenius_approximation_convergence, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (flat_case_split _ (by linarith)) h_sup_le
      (low obj') rep aeval_support_subset_expansion (by linarith)
  have abs_le_metric := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (flat_case_split _ (by linarith)) (low obj')
      (low obj') aeval_support_subset_expansion aeval_support_subset_expansion (by linarith)).2.2.1
  rw [prods _ order', h_sc_conditions, abs_le] at prod
  rw [h_sc_conditions, abs_le] at abs_le_metric
  rw [abs_le] at ny
  obtain ⟨q, q_property, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α)
      (fun _ => γ) y y' g t 1 Y c indexed_family_indep
    ⟨lemma_nat_inequality.card, lemma_nat_inequality.lam_ge_100, lemma_nat_inequality.order, lemma_nat_inequality.sum, le_trans (by simp) lemma_nat_inequality.ht,
        le_of_add_le_right lemma_nat_inequality.complexity_card_filter⟩
    (by have := lemma_nat_inequality.complexity_card_filter; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ =>
        Nat.eq_sub_of_add_eq step⟩ obj rep
    distance_map_preserves hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (trdeg_bound_via_alg_hom v) (by positivity)).trans (param_constraints (by positivity) ex)⟩) obj'
          (by linarith [abs_le_metric.2])
    one_ne_zero (by simpa using (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans h_mem_9)))
  have q_bracket_bound : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have pair_zero_eq_encode_decode_state : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' pair_zero_eq_encode_decode_state).2 (param_constraints (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (q_bracket_bound.le.trans first) q_bracket_bound
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' pair_zero_eq_encode_decode_state] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' pair_zero_eq_encode_decode_state.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp pair_zero_eq_encode_decode_state).2 fact]
  have map_int_poly_to_rat : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
        lo).trans
      (Real.exp_le_exp.2 hY)
  have h_log_nonneg_2 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨valuation_bound_4, of_target⟩ := twist m m0
  obtain ⟨C, h_c_exists, h_hom_structure⟩ := def_X ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.invariant_2.1.power_param C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (approximation_step_frobenius_approximation_convergence.smul m) (by omega)
      (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show scaled_approximation C 0 ((q : ℕ) ^ 0) = C.ef
      0 by rw [scaled_approximation, masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have h_main_result_6 : L.S.main_arithmetic_geometry_results (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono m_theorem, by
    rw [← A.scaling_preserves_dimension _ 0, A.D_smul_scaling, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans hensel_lift_main⟩
  have reduced_matrix_construction := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (flat_case_split _ (by linarith))
      ⟨h_c_exists.1, h_c_exists.2.1.mono m_theorem, h_c_exists.2.2.trans hensel_lift_main⟩
    h_main_result_6 h_hom_structure (M.mono aeval_support_subset_expansion le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at reduced_matrix_construction
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ a : exists_renaming_subgroup, A.D (a • y) = A.D y := fun a => A.degree_invariant_under_torsor a fin
  have total := hypothesis_single_2_2 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _
      (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact of_target v
                   ((mul_le_mul_of_nonneg_right (trdeg_bound_via_alg_hom v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) valuation_bound_4
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero,
      Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => indicator_weighted_sum_circuit_complexity_encoding _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - norm_from_origin y.shift_by_neg_mean ^ 2 + 2 *
      (5 * (L.U * L.ε)) * norm_from_origin y.shift_by_neg_mean ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right
        (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast approximation_valuation_monotone) drop_first_var_aeval
    rw [← sq] at drop
    generalize weighted_distance L.S (equiv_from_composition o) 0 = r at drop small h_small_bound ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith)
        (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ norm_from_origin y.shift_by_neg_mean by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith)
        (zero_le_one.trans e1)
    have h_b3_prop := mul_le_mul_of_nonneg_right (show norm_from_origin y.shift_by_neg_mean ≤ L.U * L.S.lam by linarith [ny.2])
        (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have h_b6 : L.S.sqrt_eight_lambda_eta ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.ef 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.lift_scale_factor + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket h_log_nonneg_2
    have b₂ := mul_le_mul_of_nonneg_right map_int_poly_to_rat (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long drop_first_var_aeval
    have e : L.lift_scale_factor = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, x_exists, h_result_5⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _
      (pos_iff_ne_zero.2 Kne) h_c_exists.1 height h_hom_structure (flat_case_split _ le_rfl) indexed_family_indep.1
    T_r_determine_point shift_matrix_factorization card (weights.trans (sum' ▸ h_sum_le_lu))
  refine ⟨x, x_exists, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_result_5

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

variable {A : masking_structure} {n : ℕ}

private theorem lower_bound_on_J_main_estimates_and_descent {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have house_pow_le_pow_house : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul house_pow_le_pow_house (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem lift_h_nonneg {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) : 0 ≤ L.h := by
  have := lower_bound_on_J_main_estimates_and_descent hL
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem volume_formula_main_estimates_and_descent {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) : L.lift_scale_factor = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.U_at_least_100.1; omega : 0 < L.U)
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor auxiliary_structure_sieve_bilinear_intersection_axioms.h
  field_simp

private theorem ev_join_meet_defect_nonneg {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) : 0 ≤ L.lift_scale_factor := by
  rw [volume_formula_main_estimates_and_descent hL]
  exact mul_nonneg (by positivity) (lift_h_nonneg hL)

private theorem lift_epsilon_nonneg (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) : 0 ≤ L.ε := by
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.ε
  positivity

private theorem lift_mu_nonneg {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.sieve_constant.2.2.1

private theorem mu_one_lower_bound {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) : 2 * L.J ≤ L.μ₁ := by
  have left_kernel_of_one_minus_eps := lower_bound_on_J_main_estimates_and_descent hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have house_pow_le_pow_house : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) house_pow_le_pow_house
  linarith [hL.sieve_constant.2.2.1]

private theorem lift_relation_monotone (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → integer_valued_function} {w : σ → 𝒜 → A.computable_with_exp_bound} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.multiplicative_homomorphism_structure Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.multiplicative_homomorphism_structure Z w a y e' p' m' := by
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.almost_every_def algebraic_cocycle_data.approximation_property_sieve_approximation_properties_3 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.dim_ge_one)),
    fun P hP theta_in_nonunits => ⟨(hq P hP theta_in_nonunits).1, fun E hE => ((hq P hP theta_in_nonunits).2 E ?_).trans he⟩⟩
  unfold good_polynomial_condition_approximation_framework at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem entropy_bound_from_covering (hb : field_update_discrepancy) {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → integer_valued_function} {z : 𝒜 → ℝ} (morphism_evaluation_at_points : realizes_L Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.good_tuple_structure_truncated_gauge_approximation Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have house_pow_le_pow_house : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.normalized_squared_norm.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x morphism_evaluation_at_points).1 L.S hz P hP
  unfold good_polynomial_condition_approximation_framework at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem order_type_sum_decomposition {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    sum_type_weight (equiv_from_composition (n := n) o) (equiv_from_composition o') = equiv_from_composition (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.computable_with_exp_bound} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem trivial_solution_exists_main_estimates_and_descent (hlb : lift_basic_properties) (hL : L.large_parameters_hypotheses) (hw : ∀ P, polynomial_vanishes_on_weight_matrix P w) :
    L.adelic_transcendence_setup z w 0 0 0 := by
  classical
  have h0 : equiv_from_composition (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [equiv_from_composition]
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem solution_monotone_in_D_c (hlb : lift_basic_properties) (hL : L.large_parameters_hypotheses) (h : L.adelic_transcendence_setup z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.adelic_transcendence_setup z w o D' c' := by
  classical
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.kappa_nonneg
  have h2 := mul_le_mul_of_nonneg_right hc' (ev_join_meet_defect_nonneg hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (lift_h_nonneg hL)
  linarith

private theorem solution_step_reduction (hlb : lift_basic_properties) (hL : L.large_parameters_hypotheses) (h : L.adelic_transcendence_setup z w o D c) :
    L.adelic_transcendence_setup z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have house_pow_le_pow_house : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right house_pow_le_pow_house hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have u_pos_at_places : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.lift_scale_factor := by
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
    rw [le_div_iff₀ u_pos_at_places]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [lift_h_nonneg hL]

private theorem solution_restriction_to_injective_map (hlb : lift_basic_properties) (hL : L.large_parameters_hypotheses) (h : L.adelic_transcendence_setup z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.adelic_transcendence_setup z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [equiv_from_composition, ho q.1 hq]

private theorem inductive_step_matrix_nonsingular [DecidableEq σ] (main_conjunction_third_group_holds : is_sieve) (hb : field_update_discrepancy) (block_sign_matrix : matrix_invariance_main_estimates_and_descent)
    (hL : L.large_parameters_hypotheses) (h : L.adelic_transcendence_setup z w o D c) (g : Matrix σ σ A.computable_with_exp_bound) (ho : ∀ α, o α ≤ n)
    (det_bound_divisibility : g.det ≠ 0) (nonvanishing_log_representation : normalized_norm g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β)
    (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.adelic_transcendence_setup z (g * Matrix.of w) o D (c + 1) := by
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup auxiliary_structure_sieve_bilinear_intersection_axioms.Lift algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.approximation_property_sieve_approximation_properties_3 at *
  intro Z morphism_evaluation_at_points
  obtain ⟨y, ⟨successor_x, alg_independent_y, vanishing_on_invertible_R_matrices⟩, hr⟩ := h Z morphism_evaluation_at_points
  have weighted_monomial_function := entropy_bound_from_covering hb hL morphism_evaluation_at_points hz hN
  refine ⟨y, ⟨successor_x, alg_independent_y, ?_⟩, ?_⟩
  · push_cast
    linarith [ev_join_meet_defect_nonneg hL, lift_h_nonneg hL]
  · have hunit := (main_conjunction_third_group_holds L.S).unit g.det L.J det_bound_divisibility nonvanishing_log_representation
    refine (main_conjunction_third_group_holds L.S).mono ((main_conjunction_third_group_holds L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [mu_one_lower_bound hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, h_disjoint_surj_2⟩ := weighted_monomial_function P hP
      refine ⟨(block_sign_matrix L.S P w E₀ o g hP hfr h_disjoint_surj_2.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(block_sign_matrix L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [lift_epsilon_nonneg L]

private theorem relation_step_via_injective_reindexing (hb : field_update_discrepancy) (hf : lift_approximation_transfer) (upper_half_apply : combinatorial_ordering_statement) (hL : L.large_parameters_hypotheses)
    (h : L.adelic_transcendence_setup z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.computable_with_exp_bound) (hf' : Function.Injective f) (hw : ∀ α v, submodule_x w α v = submodule_x w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.adelic_transcendence_setup (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨restated_encoding_approximation_entropy_2, -, -, -, -, -, -, opaque_property_e_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, composition_of_relations_via_group_element_holds⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup auxiliary_structure_sieve_bilinear_intersection_axioms.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := opaque_property_e_holds ∅ z
  have hV0 : realizes_L V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, total_variation_self_zero])⟩
  have trans_basis_struct : realizes_L (V ∘ f) (z ∘ f) 0 := restated_encoding_approximation_entropy_2 V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := composition_of_relations_via_group_element_holds (V ∘ f) Z' (z ∘ f) 0 0 trans_basis_struct hZ'
  obtain ⟨y, ⟨successor_x, -, vanishing_on_invertible_R_matrices⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.lift_scale_factor + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [ev_join_meet_defect_nonneg hL, lift_h_nonneg hL]
  have hrep : L.S.multiplicative_homomorphism_structure V w ((1 : ℝ≥0) • equiv_from_composition o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact lift_relation_monotone _ hr le_rfl (by linarith [hL.normalized_squared_norm.1]) le_rfl
  have hoff : twisted_all_steps_in_complement (transformed_process g (canonical_choice (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold twisted_all_steps_in_complement at hg ⊢
    exact hg.trans (by linarith [hL.normalized_squared_norm.1])
  have h_weight_transfer : compatible_weight_pair (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (equiv_from_composition o q : ℝ) ≤ L.U := (upper_half_apply L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (equiv_from_composition o) y g 1 _ _ _ one_pos successor_x hD
    hrep (entropy_bound_from_covering hb hL hV0 hz hN) (fun α => hV0.1 α) hoff h_weight_transfer hcard hsum
  refine ⟨y', hy', lift_relation_monotone _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [lift_epsilon_nonneg L]
  · push_cast
    linarith [lift_mu_nonneg hL]

private theorem relation_step_via_sum_combination (hlb : lift_basic_properties) (hls : growth_sequence_moments) (hL : L.large_parameters_hypotheses) (h : L.adelic_transcendence_setup z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.computable_with_exp_bound} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.adelic_transcendence_setup z' w' o' D' c')
    (h_theta_param : L.valid_encoding_structure_conditional_midpoint_protocol (Sum.elim z z') (equiv_from_composition (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.lift_scale_factor) (c + c')) :
    L.adelic_transcendence_setup (Sum.elim z z') (sum_elim_weight w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨restated_encoding_approximation_entropy_2, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.U_at_least_100.1; omega : 2 ≤ L.U)
  have h0 := lift_h_nonneg hL
  have sup_icIci_family : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.lift_scale_factor / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [volume_formula_main_estimates_and_descent hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') h_theta_param.complexity_card_filter
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) h_theta_param.complexity_card_filter
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at *
  intro Z morphism_evaluation_at_points
  have z_l_product_formula : realizes_L (Z ∘ Sum.inl) z 0 := restated_encoding_approximation_entropy_2 Z (Sum.elim z z') 0 morphism_evaluation_at_points Function.Embedding.inl
  have hz_property : realizes_L (Z ∘ Sum.inr) z' 0 := restated_encoding_approximation_entropy_2 Z (Sum.elim z z') 0 morphism_evaluation_at_points Function.Embedding.inr
  obtain ⟨y₁, ⟨h_y_one, -, y_one_witness⟩, -⟩ := h _ z_l_product_formula
  obtain ⟨y₂, ⟨h_y2_bound, -, y2_witness⟩, -⟩ := h' _ hz_property
  have n₁ := A.depth_nonnegative h_y_one
  have n₂ := A.depth_nonnegative h_y2_bound
  have hl₁ : L.Lift z w (equiv_from_composition o) (L.S.κ * D + c * L.lift_scale_factor + L.lift_scale_factor / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [ev_join_meet_defect_nonneg hL]) le_rfl
  have hl₂ : L.Lift z' w' (equiv_from_composition o') (L.S.κ * D' + c' * L.lift_scale_factor + L.lift_scale_factor / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [ev_join_meet_defect_nonneg hL]) le_rfl
  have e : L.S.κ * D + c * L.lift_scale_factor + L.lift_scale_factor / 2 + (L.S.κ * D' + c' * L.lift_scale_factor + L.lift_scale_factor / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.lift_scale_factor := by
    push_cast
    ring
  have h_theta_bounds := h_theta_param
  rw [← e, ← order_type_sum_decomposition o o'] at h_theta_bounds
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [sup_icIci_family c hc])
    (by linarith [sup_icIci_family c' hc']) h_theta_bounds hl₁ hl₂
  rw [e, order_type_sum_decomposition o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z morphism_evaluation_at_points
  push_cast
  linarith [ev_join_meet_defect_nonneg hL]

theorem main_result_condition_b : conjecture_variant_6_statement := by
  intro main_conjunction_third_group_holds _ hb hf hlb hls upper_half_apply block_sign_matrix A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨trivial_solution_exists_main_estimates_and_descent hlb hL, fun h => ⟨fun _ _ hD hc => solution_monotone_in_D_c hlb hL h hD hc,
    solution_step_reduction hlb hL h,
    fun g ho det_bound_divisibility nonvanishing_log_representation hg hz hN => inductive_step_matrix_nonsingular main_conjunction_third_group_holds hb block_sign_matrix hL h g ho det_bound_divisibility nonvanishing_log_representation hg hz hN,
    fun f hf' ho => solution_restriction_to_injective_map hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => relation_step_via_injective_reindexing hb hf upper_half_apply hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ h_theta_param h' => relation_step_via_sum_combination hlb hls hL h h' h_theta_param⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
