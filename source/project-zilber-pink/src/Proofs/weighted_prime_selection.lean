import Proofs.lattice_bounds_conjunction
import Proofs.padic_val_log_sum
import Proofs.projection_orth_decomp
import Proofs.step_function_lipschitz_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)

namespace prime_selection_with_approximation
theorem exists_small_weighted_prime {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes} (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem coprime_from_small_padic_val_norm {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0) {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs := ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem weight_factorization_commutation {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    scaled_weight_main_estimates_and_descent (fun α => if ∃ β, bot β = α then t else 1) (modified_weights top bot (fun _ => t * N) w) =
      modified_weights top bot (fun _ => N) (scaled_weight_main_estimates_and_descent (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [scaled_weight_main_estimates_and_descent, modified_weights, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ => Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}
theorem lattice_bounds_conjunction (h : L.lifting_hypotheses) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := shift_by_integer_preserves_lift.lattice_bounds_conjunction h
  obtain ⟨t_is_divisible_by_p, -, h_lattice_bound_2, -⟩ := swap_order_preserves_lift.lattice_bounds_conjunction h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, h_mem_24⟩ := un.range
  have h_sieve_constant_2 := un.sieve_constant.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, entropy_bound_m, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, data_structure_height_bounds_and_theta_series_approximation, h_eta_ne_one⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have beta_representation_prop : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ beta_representation_prop hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ beta_representation_prop
  have lam_fst_eq_sum_smul : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have tower_one_lower_bound : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) lam_fst_eq_sum_smul
  have product_triple_le : (1 : ℝ) ≤ L.ρ := tower_one_lower_bound.trans (Nat.le_ceil _)
  have rho_eq_s_on_G2 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.f_prime_additive.nonneg
  have spec_condition_a := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 := (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_, ?_, ?_, ?_⟩
  · rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤ 40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans lam_fst_eq_sum_smul) (show 19 < 30 by norm_num), mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans lam_fst_eq_sum_smul)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num), le_mul_of_one_le_right (zero_le_one.trans (one 30)) lam_fst_eq_sum_smul, one 3]
  · have h_fourier_cond : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.cubic_rational_function_identity := by exact_mod_cast t_is_divisible_by_p
    have h_quadratic_fourier : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.cubic_rational_function_identity :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         beta_representation_prop (by norm_num)) (by positivity)).trans h_fourier_cond
    have bad_reduction_condition : (1 : ℝ) ≤ L.S.cubic_rational_function_identity := by exact_mod_cast L.S.one_le
    have schwarz_form_and_metric_smoothness : 0 ≤ L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3 := by positivity
    have equivalence_invariance_statement : L.J ≤ L.top := by
      rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top]
      exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le beta_representation_prop (one_le_pow₀ lam_fst_eq_sum_smul))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤ 2 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans (show _ ≤ 2 * (L.S.cubic_rational_function_identity : ℝ) ^ 2 by
        linarith [le_self_pow₀ bad_reduction_condition two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_quadratic_fourier c0) (by positivity))).trans_eq (by ring)
    have t₂ : error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤ 2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3)) := by
      rw [error_term_bound_sieve_bilinear_intersection_axioms]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans (mul_le_mul_of_nonneg_left h_fourier_cond
        (by positivity))) (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_fourier_cond 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have sieve_constant : 12 * L.S.data_structure_height_bounds_and_theta_series_approximation ≤ L.S.sieve_constant := by
      have zero_pos_def : 0 ≤ L.S.data_structure_height_bounds_and_theta_series_approximation := le_trans (by positivity) data_structure_height_bounds_and_theta_series_approximation
      rw [algebraic_cocycle_data.sieve_constant, le_div_iff₀ L.S.h_eta_pos_3, algebraic_cocycle_data.entropy_bound_m]
      linarith [mul_le_of_le_one_right zero_pos_def h_eta_ne_one, show 0 ≤ L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w schwarz_form_and_metric_smoothness (show 0 < 60 by norm_num), w schwarz_form_and_metric_smoothness (show 26 < 60 by norm_num), w spec_condition_a (show 0 < 50 by norm_num),
      w spec_condition_a (show 6 < 50 by norm_num), w spec_condition_a (show 26 < 50 by norm_num), w spec_condition_a (show 32 < 50 by norm_num)]
  · rw [error_term_bound_sieve_bilinear_intersection_axioms]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) product_triple_le)))
end prime_selection_with_approximation
open prime_selection_with_approximation

theorem opaque_main_result_365 : hypothesis_chain_long := by
  intro density_zero_filter house move box_construction_main metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y y' g t s Y c indexed_family_indep jacobian_u_bound_exp param_bound
    uniform_height_bound_for_genus_at_least_two obj rep distance_pair_transfer hY h_card_bound_24 ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, shift_by_integer_preserves_lift.good_parameters_structure_diophantine_approximation_parameters L K k := ⟨_, _, shift_by_integer_preserves_lift.lattice_bounds_conjunction hN⟩
  obtain ⟨t_is_divisible_by_p, data_structure_height_bounds_and_theta_series_approximation, h_lattice_bound_2, -⟩ := swap_order_preserves_lift.lattice_bounds_conjunction hN
  obtain ⟨space, root, one, total, error_term_def⟩ := lattice_bounds_conjunction hN
  obtain ⟨𝒬, valuation_matrix, many⟩ := hN.aux
  have M := density_zero_filter L.S
  obtain ⟨h0, -, hT, -, -, -, -, diophantine_approximation_and_covering⟩ := un.height
  obtain ⟨-, -, -, x1, h_mem_24⟩ := un.range
  have h_sieve_constant_2 := un.sieve_constant.2.2.1
  have pi_ne_zero_3 := hN.normalized_squared_norm.1
  have h_radius_3 := un.valuation_subring_triple_property.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.U_at_least_100.1
  have h_mul_le_17 : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 param_bound) (by linarith)
  have h_homogeneous_dynamics : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 param_bound) (by linarith)
  have height_bind_le : L.S.compatible_family_truncated_gauge_approximation Z (95 * L.π) := fun P hP => ((box_construction_main Z _ L.x indexed_family_indep).1 L.S jacobian_u_bound_exp.tower_one_lower_bound P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left jacobian_u_bound_exp.card))
      zero_le_two) (Real.exp_pos _).le).trans un.normalized_squared_norm).trans (by linarith))⟩
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.d_invariant_under _ 0, A.D_smul_eq, NNReal.coe_natCast]
  have exists_structure_with_range_property : ∀ a : exists_renaming_subgroup, A.D (a • y) = A.D y := fun a => A.degree_invariant_under_torsor a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ, is_admissible_log_weight f ((L.U : ℝ) ^ 13 * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y → dist
        ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.main_hypotheses_bundle_automorphic_transfer_framework_2, u = fun α => if ∃ β, bot β = α then (t i : A.main_hypotheses_bundle_automorphic_transfer_framework_2) else 1 := ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (2 * L.J) (by exact_mod_cast t0) ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.ratfunc_eval_and_deriv_pair P Z (scaled_weight_main_estimates_and_descent u w) (index_indicator o) y (c * L.ε) (95 * L.π) ∧ ∀ N : ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.ratfunc_eval_and_deriv_pair P Z (modified_weights top bot (fun _ => N) (scaled_weight_main_estimates_and_descent u w)) (index_indicator o) (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP jacobian_u_bound_exp.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := distance_pair_transfer (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ indexed_family_indep.1 o₁ o₂
      rw [hu, ← weight_factorization_commutation uniform_height_bound_for_genus_at_least_two.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP jacobian_u_bound_exp.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (scaled_weight_main_estimates_and_descent u w) o top bot y (fun v => g (t i * -((v : ℕ) + 1))) c _ jacobian_u_bound_exp.order
      (le_of_add_le_left jacobian_u_bound_exp.sum) uniform_height_bound_for_genus_at_least_two obj (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : exists_renaming_subgroup), (N : ℝ) ≤ Real.exp Y → L.S.multiplicative_homomorphism_structure Z (modified_weights top bot (fun _ => (N : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (scaled_weight_main_estimates_and_descent u w))
        (index_indicator o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) → ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.box_sum_over_finite_set N)) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨h_c_lower_bound_2, int_bound⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have reduced_matrix_construction := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ height_bind_le
        ⟨h_c_lower_bound_2.1, h_c_lower_bound_2.2.1.mono t_is_divisible_by_p, h_c_lower_bound_2.2.2.trans data_structure_height_bounds_and_theta_series_approximation⟩
        ⟨(obj.1.map_submodule_by_linear a).smul _, ((asymptotic_bounds_and_scaling.group_action_preserves_bounded obj.2.1 a).smul _).mono t_is_divisible_by_p, by
          rw [scale, exists_structure_with_range_property]
          refine ((mul_le_mul_of_nonneg_left (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans data_structure_height_bounds_and_theta_series_approximation⟩ int_bound
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at reduced_matrix_construction
      refine ((A.filter_add_step q).g_lipschitz_and_bilinear_bound _ _).1.trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans ?_)
      rw [normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1)) (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← normed_smul_metric_space.dist_smul_nnreal, ← mul_smul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_natCast]
      refine reduced_matrix_construction.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.f_prime_additive.base_structure_exists.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small nilpotent_vector_in_span => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exists_structure_with_range_property _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show modified_weights top bot (fun _ => ((0 : ℕ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (scaled_weight_main_estimates_and_descent u w) = scaled_weight_main_estimates_and_descent u w by
          funext α l; simp [modified_weights]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans nilpotent_vector_in_span) (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.main_hypotheses_bundle_automorphic_transfer_framework_2)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero) (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith) (zero_le_one.trans m1)]
  choose f fiber_sum_bound_chart_section_projection Z_satisfies_relation using steps
  have transcendence_degree_extension_finiteness : 0 < L.U ^ 6 := pow_pos (by have := hN.U_at_least_100.1; omega) 6
  have h_smul_4 := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.f_prime_additive.box.box _ y' (L.U ^ 6 * L.ρ) (Nat.mul_pos transcendence_degree_extension_finiteness (by have := un.weight.2.2.2; omega)) h_smul_4 obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ transcendence_degree_extension_finiteness))).1
  have d1 := A.dim_ge_one
  obtain ⟨q, hq, small⟩ := exists_small_weighted_prime (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J)) (g := fun q =>
    A.B.vec_single_of_vanishing q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (fiber_sum_bound_chart_section_projection i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have spec_condition_a := h0.trans hT
        linarith [A.D_nonneg_witness_weighted_valuation (h_smul_4.box obj'.1), obj'.2.2, mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤ (L.U : ℝ) ^ 13 by exact_mod_cast h_card_bound_24)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (has_sum_log_padic_val_int (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left h_lattice_bound_2 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (fiber_sum_bound_chart_section_projection i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (valuation_matrix q hq).1, (valuation_matrix q hq).2, coprime_from_small_padic_val_norm sne (by linarith), fun m m0 => ⟨?_, fun i =>
    Z_satisfies_relation i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (fiber_sum_bound_chart_section_projection i).1 q) (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.filter_add_step q).b ((m : ℝ≥0) • y') ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) - fin_sum_inclusion ((m : ℝ≥0) • y).is_rat_of ((m : ℝ≥0) • y').is_rat_of ≤ _ :=
    L.S.f_prime_additive.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 transcendence_degree_extension_finiteness
  rw [← step_function_structure_entropy_decomposition_determinant.step_zero_eq_self ((m : ℝ≥0) • y'), (A.filter_add_step q).b_scales_linearly, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, bracket_group_invariant, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : p_adic_norm_formula y'.is_rat_of ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) norm 2) (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith) (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1), mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
