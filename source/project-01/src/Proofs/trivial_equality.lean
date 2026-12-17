import Proofs.lattice_bounds_conjunction
import Proofs.evaluation_lipschitz_scaling

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple)

set_option maxHeartbeats 800000 in
theorem trivial_equality_main_estimates_and_descent : condition_a := by
  intro density_zero_filter house move box_existence_main metric gram finish order swap full aux hypothesis_single_2_2 A n L hN 𝒜 σ _ _ _ _ z w o α γ Y D c lemma_nat_inequality step
    existence_of_bilinear_forms Y₁ hY lift Z indexed_family_indep
  obtain ⟨y, ⟨fin, approximation_step_frobenius_approximation_convergence, hD⟩, rep⟩ := lift Z indexed_family_indep
  obtain ⟨K, k, un⟩ : ∃ K k, linear_independence_descent.parameter_constraints_germ_weight_and_complexity_bounds L K k := ⟨_, _, linear_independence_descent.main_conjunction_of_bounds hN⟩
  obtain ⟨m_theorem, data_structure_height_bounds_and_theta_series_approximation, h_lattice_bound_2, errs, a, fact, coefficient_inl, h_last_2⟩ := swap_order_preserves_lift.main_conjunction_of_bounds hN
  have M := density_zero_filter L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => lemma_nat_inequality.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o lemma_nat_inequality.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, un_height_component, hT, below, -, -, -, diophantine_approximation_and_covering⟩ := un.height
  obtain ⟨-, -, h_sieve_constant_2, space⟩ := un.sieve_constant
  obtain ⟨-, -, ex, x1, h_mem_27⟩ := un.range
  have u_at_least_100 := hN.U_at_least_100.1
  have param_bound_2 : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := lemma_nat_inequality.homogeneous_independent_count_bound; omega)
  have C_r2_times_combined_plus_T_pow : ∑ β, o β ≤ L.U := le_of_add_le_left lemma_nat_inequality.sum
  have h_sum_le_lu : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 C_r2_times_combined_plus_T_pow
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left lemma_nat_inequality.card
  have pi_ne_zero_3 := hN.normalized_squared_norm.1
  have h_radius_3 := un.valuation_subring_triple_property.1
  have mu_is_nonzero : 0 ≤ L.μ₁ := by linarith
  have var_index_eq := L.S.kappa_nonneg
  have h_mul_le_17 : c * L.ε + 5 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right param_bound_2 (by linarith))
  have h_homogeneous_dynamics : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right param_bound_2 mu_is_nonzero)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have fg_implies_finite_span : ∀ p, L.π ≤ p → L.S.smooth_nonvanishing_theta_structure Z p := fun p hp P hP => ((box_existence_main Z _ L.x indexed_family_indep).1 L.S lemma_nat_inequality.sigma_tendsto_at_top P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.normalized_squared_norm).trans hp)⟩
  have approximation_valuation_monotone : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _) ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have h_sc_conditions : gt_implies_trivial_gt L.S (index_indicator (o ∘ Equiv.swap α γ)) 0 = gt_implies_trivial_gt L.S (index_indicator o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, h_small_bound, -⟩ := un.norm (gt_implies_trivial_gt L.S (index_indicator o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left var_index_eq (by exact_mod_cast Nat.one_le_of_lt approximation_valuation_monotone)) (sq ▸ mul_le_mul_of_nonneg_right h_sum_le_lu var_index_eq)
  have obj : A.equivariant_module L.ρ L.top y := ⟨fin, approximation_step_frobenius_approximation_convergence, hD.trans (below D c lemma_nat_inequality.ht (by linarith))⟩
  have spec_condition_a := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by push_cast; ring
  have low : ∀ {x : A.M.F}, A.equivariant_module L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.main_arithmetic_geometry_results x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans m_theorem),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans data_structure_height_bounds_and_theta_series_approximation)⟩
  have equiv_centers : exists_nonvanishing_homogeneous (transformed_process 1 (primrec_fst_of_tuple id Z)) Z L.π :=
    le_trans (show probability_x (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [probabilistic_independence_bounds.probability_x]) pi_ne_zero_3.le
  have shift_matrix_factorization : compatible_weight_transfer id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, distance_map_preserves⟩ := existence_of_bilinear_forms Z indexed_family_indep
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) = -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have trdeg_bound_via_alg_hom : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _) ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have def_X : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.step_function_structure_matrix_step_filtration_foundations (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.equivariant_module (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.ef 0) ∧ L.S.multiplicative_homomorphism_structure Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          index_indicator (o ∘ Equiv.swap α γ)) (C.ef 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q elliptic_curve_axioms hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.computable_with_exp_bound) (2 * L.J) (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) elliptic_curve_axioms).ne')
      ((house _ 0).2.1.trans ((house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : witt_vector_over_Zp P.1) ∧ ∀ β, IsUnit (P.2 (Function.update (1 : σ → A.computable_with_exp_bound) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (scaled_weight_main_estimates_and_descent (Function.update 1 γ m) w) _ (fun _ : Unit => γ) (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ C_r2_times_combined_plus_T_pow) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, sum_problem_instance_parameters⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP lemma_nat_inequality.order).1 _ sum_problem_instance_parameters).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := distance_map_preserves (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (trdeg_bound_via_alg_hom v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ indexed_family_indep.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP lemma_nat_inequality.order).2 α γ _ _ m ne (by omega) (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨h_c_lower_bound, int_bound⟩ := hC 0 (by simpa using (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 0 (2 * L.J) (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.computable_with_exp_bound, modified_weights (fun _ : Unit => γ) (fun _ => α) (fun _ => (0 : A.computable_with_exp_bound)) w' = w' from
      fun w' => by funext β l; simp [modified_weights]] at int_bound
    refine ⟨C, h_c_lower_bound, M.mono (M.and int_bound unit) (by linarith) fun P hP ⟨h, _, sum_problem_instance_parameters⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ sum_problem_instance_parameters).1 h₁)).smul (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one, one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have param_constraints : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y := fun index_three hb =>
    (mul_le_mul fact hb index_three (Real.exp_pos _).le).trans (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, boolean_component_pair, lie_algebra_data⟩ := def_X 1 one_pos (param_constraints (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', aeval_support_subset_expansion⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _ (pos_iff_ne_zero.2 Kne) boolean_component_pair.1
    (boolean_component_pair.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) lie_algebra_data (fg_implies_finite_span _ le_rfl) indexed_family_indep.1 equiv_centers shift_matrix_factorization card
    (weights.trans (sum' ▸ h_sum_le_lu))
  have h_sup_le : L.S.main_arithmetic_geometry_results y := low ⟨fin, approximation_step_frobenius_approximation_convergence, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (fg_implies_finite_span _ (by linarith)) h_sup_le (low obj') rep aeval_support_subset_expansion (by linarith)
  have abs_le_metric := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (fg_implies_finite_span _ (by linarith)) (low obj') (low obj') aeval_support_subset_expansion aeval_support_subset_expansion (by linarith)).2.2.1
  rw [prods _ order', h_sc_conditions, abs_le] at prod
  rw [h_sc_conditions, abs_le] at abs_le_metric
  rw [abs_le] at ny
  obtain ⟨q, q_property, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α) (fun _ => γ) y y' g t 1 Y c indexed_family_indep
    ⟨lemma_nat_inequality.card, lemma_nat_inequality.sigma_tendsto_at_top, lemma_nat_inequality.order, lemma_nat_inequality.sum, le_trans (by simp) lemma_nat_inequality.ht, le_of_add_le_right lemma_nat_inequality.homogeneous_independent_count_bound⟩
    (by have := lemma_nat_inequality.homogeneous_independent_count_bound; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => Nat.eq_sub_of_add_eq step⟩ obj rep
    distance_map_preserves hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (trdeg_bound_via_alg_hom v) (by positivity)).trans (param_constraints (by positivity) ex)⟩) obj' (by linarith [abs_le_metric.2])
    one_ne_zero (by simpa using (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans h_mem_27)))
  have field_extension_valuation_closure : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have pair_zero_eq_eq : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' pair_zero_eq_eq).2 (param_constraints (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (field_extension_valuation_closure.le.trans first) field_extension_valuation_closure
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' pair_zero_eq_eq] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' pair_zero_eq_eq.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp pair_zero_eq_eq).2 fact]
  have split_matrix_action : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans lo).trans
      (Real.exp_le_exp.2 hY)
  have h_log_nonneg_4 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨valuation_bound_10, of_target⟩ := twist m m0
  obtain ⟨C, h_c_exists, h_hom_structure⟩ := def_X ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.invariant_2.1.modified_energy_functional C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (approximation_step_frobenius_approximation_convergence.smul m) (by omega) (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show scaled_approximation C 0 ((q : ℕ) ^ 0) = C.ef 0 by rw [scaled_approximation, masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have h_main_result_17 : L.S.main_arithmetic_geometry_results (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono m_theorem, by
    rw [← A.scaling_preserves_dimension _ 0, A.D_smul_scaling, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans data_structure_height_bounds_and_theta_series_approximation⟩
  have reduced_matrix_construction := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (fg_implies_finite_span _ (by linarith)) ⟨h_c_exists.1, h_c_exists.2.1.mono m_theorem, h_c_exists.2.2.trans data_structure_height_bounds_and_theta_series_approximation⟩
    h_main_result_17 h_hom_structure (M.mono aeval_support_subset_expansion le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at reduced_matrix_construction
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ a : exists_renaming_subgroup, A.D (a • y) = A.D y := fun a => A.degree_invariant_under_torsor a fin
  have total := hypothesis_single_2_2 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _ (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact of_target v ((mul_le_mul_of_nonneg_right (trdeg_bound_via_alg_hom v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) valuation_bound_10
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero, Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => indicator_weighted_sum_circuit_complexity_encoding _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : inner_product_def y.shift_by_neg_mean y'.shift_by_neg_mean + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - hermitian_norm y.shift_by_neg_mean ^ 2 + 2 * (5 * (L.U * L.ε)) * hermitian_norm y.shift_by_neg_mean ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast approximation_valuation_monotone) var_index_eq
    rw [← sq] at drop
    generalize gt_implies_trivial_gt L.S (index_indicator o) 0 = r at drop small h_small_bound ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith) (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ hermitian_norm y.shift_by_neg_mean by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) (zero_le_one.trans e1)
    have h_b3_prop := mul_le_mul_of_nonneg_right (show hermitian_norm y.shift_by_neg_mean ≤ L.U * L.S.lam by linarith [ny.2]) (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have h_b6 : L.S.sqrt_eight_lambda_eta ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε), mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.ef 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.lift_scale_factor + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket h_log_nonneg_4
    have b₂ := mul_le_mul_of_nonneg_right split_matrix_action (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long var_index_eq
    have e : L.lift_scale_factor = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, x_exists, h_result_20⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _ (pos_iff_ne_zero.2 Kne) h_c_exists.1 height h_hom_structure (fg_implies_finite_span _ le_rfl) indexed_family_indep.1
    equiv_centers shift_matrix_factorization card (weights.trans (sum' ▸ h_sum_le_lu))
  refine ⟨x, x_exists, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_result_20

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
