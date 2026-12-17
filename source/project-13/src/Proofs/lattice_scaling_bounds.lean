import Proofs.unit_scaling_matrix_preservation
import Proofs.log_absval_padic_sum
import Proofs.orthogonal_pair_projection
import Proofs.evaluation_lipschitz_scaling
import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)

namespace prime_selection_bound
theorem exists_small_g_in_prime_set {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem padic_val_coprime_in_ring_of_integers {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem weight_scaling_commutes_with_product {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    scale_weight_by_unit (fun α => if ∃ β, bot β = α then t else 1) (extend_weight_by_correction top bot (fun _ => t * N) w) =
      extend_weight_by_correction top bot (fun _ => N) (scale_weight_by_unit (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [scale_weight_by_unit, extend_weight_by_correction, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}
theorem lattice_invariant_bounds (h : L.large_parameters_hypotheses) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := lattice_step_insertion.lattice_invariant_bounds h
  obtain ⟨m_theorem, -, h_lattice_bound_2, -⟩ := lattice_swap_step.lattice_invariant_bounds h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, h_mem_9⟩ := un.range
  have h_sieve_constant := un.sieve_constant.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, entropy_bound_m, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, hensel_lift_main, h_eta_ne_one⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have independent_set_extension_defect_element : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ independent_set_extension_defect_element hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ independent_set_extension_defect_element
  have lam_fst_eq_sum_smul : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have lam_ge_100 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) lam_fst_eq_sum_smul
  have product_triple_le : (1 : ℝ) ≤ L.ρ := lam_ge_100.trans (Nat.le_ceil _)
  have rho_eq_s_on_G2 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.f_is_additive.nonneg
  have valuation_subring_integral := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans lam_fst_eq_sum_smul) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans lam_fst_eq_sum_smul)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) lam_fst_eq_sum_smul, one 3]
  · have h_fourier_cond : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.quadratic_fourier_condition := by exact_mod_cast m_theorem
    have h_quadratic_fourier : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.quadratic_fourier_condition :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         independent_set_extension_defect_element (by norm_num)) (by positivity)).trans h_fourier_cond
    have reduction_lattice_bound : (1 : ℝ) ≤ L.S.quadratic_fourier_condition := by exact_mod_cast L.S.one_le
    have schwarz_form_and_metric_smoothness : 0 ≤ L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3 := by positivity
    have equivalence_invariance_statement : L.J ≤ L.top := by
      rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le independent_set_extension_defect_element (one_le_pow₀ lam_fst_eq_sum_smul))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.quadratic_fourier_condition : ℝ) ^ 2 by
        linarith [le_self_pow₀ reduction_lattice_bound two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_quadratic_fourier c0) (by positivity))).trans_eq (by ring)
    have t₂ : error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ)    ^ 3)) := by
      rw [error_term_bound_sieve_bilinear_intersection_axioms]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left h_fourier_cond
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_fourier_cond 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have sieve_constant : 12 * L.S.hensel_lift_main ≤ L.S.sieve_constant := by
      have norm_quotient_bound : 0 ≤ L.S.hensel_lift_main := le_trans (by positivity) hensel_lift_main
      rw [algebraic_cocycle_data.sieve_constant, le_div_iff₀ L.S.h_eta_pos_3, algebraic_cocycle_data.entropy_bound_m]
      linarith [mul_le_of_le_one_right norm_quotient_bound h_eta_ne_one, show 0 ≤ L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w schwarz_form_and_metric_smoothness (show 0 < 60 by norm_num), w schwarz_form_and_metric_smoothness (show 26 < 60 by norm_num),
        w valuation_subring_integral (show 0 < 50 by norm_num),
      w valuation_subring_integral (show 6 < 50 by norm_num), w valuation_subring_integral (show 26 < 50 by norm_num),
          w valuation_subring_integral (show 32 < 50 by norm_num)]
  · rw [error_term_bound_sieve_bilinear_intersection_axioms]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) product_triple_le)))
end prime_selection_bound
open prime_selection_bound

theorem conjecture_variant_3_instance : conjecture_variant_3_statement := by
  intro density_zero_filter house move box_existence_main metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c indexed_family_indep lemma_nat_inequality param_bound
    uniform_height_bound_for_genus_at_least_two obj rep distance_map_preserves hY h_card_bound_10 ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, lattice_step_insertion.parameter_constraints_structure_lattice_approximation_construction L K k := ⟨_, _, lattice_step_insertion.lattice_invariant_bounds hN⟩
  obtain ⟨m_theorem, hensel_lift_main, h_lattice_bound_2, -⟩ := lattice_swap_step.lattice_invariant_bounds hN
  obtain ⟨space, root, one, total, error_term_def⟩ := lattice_invariant_bounds hN
  obtain ⟨𝒬, valuation_matrix, many⟩ := hN.aux
  have M := density_zero_filter L.S
  obtain ⟨h0, -, hT, -, -, -, -, diophantine_approximation_and_covering⟩ := un.height
  obtain ⟨-, -, -, x1, h_mem_9⟩ := un.range
  have h_sieve_constant := un.sieve_constant.2.2.1
  have pi_ne_zero_3 := hN.normalized_squared_norm.1
  have h_radius := un.valuation_subring_triple_property.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.U_at_least_100.1
  have h_mul_le_11 : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 param_bound) (by linarith)
  have h_homogeneous_dynamics : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 param_bound) (by linarith)
  have flat_case_split : L.S.good_tuple_structure_truncated_gauge_approximation Z (95 * L.π) := fun P hP =>
      ((box_existence_main Z _ L.x indexed_family_indep).1 L.S lemma_nat_inequality.lam_ge_100 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left lemma_nat_inequality.card))
      zero_le_two) (Real.exp_pos _).le).trans un.normalized_squared_norm).trans (by linarith))⟩
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.scaling_preserves_dimension _ 0, A.D_smul_scaling, NNReal.coe_natCast]
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ a : exists_renaming_subgroup, A.D (a • y) = A.D y := fun a => A.degree_invariant_under_torsor a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      is_admissible_log_weight f ((L.U : ℝ) ^ 13 * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.computable_with_exp_bound, u = fun α => if ∃ β, bot β = α then (t i : A.computable_with_exp_bound) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.computable_with_exp_bound) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.approximation_property_sieve_approximation_properties_3 P Z (scale_weight_by_unit u w) (equiv_from_composition o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.approximation_property_sieve_approximation_properties_3 P Z (extend_weight_by_correction top bot (fun _ => N) (scale_weight_by_unit u w)) (equiv_from_composition o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP lemma_nat_inequality.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := distance_map_preserves (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ indexed_family_indep.1 o₁ o₂
      rw [hu, ← weight_scaling_commutes_with_product uniform_height_bound_for_genus_at_least_two.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP lemma_nat_inequality.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (scale_weight_by_unit u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ lemma_nat_inequality.order
      (le_of_add_le_left lemma_nat_inequality.sum) uniform_height_bound_for_genus_at_least_two obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : exists_renaming_subgroup), (N : ℝ) ≤ Real.exp Y →
        L.S.multiplicative_homomorphism_structure Z (extend_weight_by_correction top bot (fun _ => (N : A.computable_with_exp_bound)) (scale_weight_by_unit u w))
        (equiv_from_composition o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.ef N))
            ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨h_c_lower_bound, int_bound⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have reduced_matrix_construction := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ flat_case_split
        ⟨h_c_lower_bound.1, h_c_lower_bound.2.1.mono m_theorem, h_c_lower_bound.2.2.trans hensel_lift_main⟩
        ⟨(obj.1.map_scalar_mult a).smul _, ((asymptotic_bounds_and_scaling.group_action_preserves_predicate obj.2.1 a).smul _).mono m_theorem, by
          rw [scale, indicator_weighted_sum_circuit_complexity_encoding]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans hensel_lift_main⟩ int_bound
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at reduced_matrix_construction
      refine ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans ?_)
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine reduced_matrix_construction.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.f_is_additive.def_X.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small implies_sieve_eventually => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => indicator_weighted_sum_circuit_complexity_encoding _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show extend_weight_by_correction top bot (fun _ => ((0 : ℕ) : A.computable_with_exp_bound)) (scale_weight_by_unit u w) =
            scale_weight_by_unit u w by
          funext α l; simp [extend_weight_by_correction]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans implies_sieve_eventually)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.computable_with_exp_bound)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f fiber_sum_bound_chart_section_projection of_target using steps
  have transcendence_degree_extension_finiteness : 0 < L.U ^ 6 := pow_pos (by have := hN.U_at_least_100.1; omega) 6
  have h_smul_2 := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.f_is_additive.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos transcendence_degree_extension_finiteness (by have := un.weight.2.2.2; omega)) h_smul_2 obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ transcendence_degree_extension_finiteness))).1
  have d1 := A.dim_ge_one
  obtain ⟨q, hq, small⟩ := exists_small_g_in_prime_set (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.Sub_scaled q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (fiber_sum_bound_chart_section_projection i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have valuation_subring_integral := h0.trans hT
        linarith [A.depth_nonnegative (h_smul_2.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast h_card_bound_10)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (log_absval_as_sum_padic_valuations (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left h_lattice_bound_2 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (fiber_sum_bound_chart_section_projection i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (valuation_matrix q hq).1, (valuation_matrix q hq).2, padic_val_coprime_in_ring_of_integers sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    of_target i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (fiber_sum_bound_chart_section_projection i).1 q)
                             (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.prime_subgroup q).b ((m : ℝ≥0) • y') ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) - inner_product_form ((m : ℝ≥0) • y).shift_by_neg_mean
      ((m : ℝ≥0) • y').shift_by_neg_mean ≤ _ :=
    L.S.f_is_additive.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 transcendence_degree_extension_finiteness
  rw [← step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps ((m : ℝ≥0) • y'), (A.prime_subgroup q).b_scalar_linearity, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps,
      step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, smul_distance_invariant, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : norm_from_origin y'.shift_by_neg_mean ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace prime_power_approximation_existence

theorem scaling_map_lipschitz_bound {A : masking_structure} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • x)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.prime_subgroup q).sub_unit_has_trivial_valuation x y) (Nat.cast_nonneg m)

theorem dist_inverse_scaling_identity {A : masking_structure} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inverse_scaling_bound {A : masking_structure} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inverse_scaling_identity (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul from_membership he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem chain_antitone {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.scaled_lambda 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.q_pow_ge_one_nat 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.card_is_finite.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 45)) hK.card_is_finite.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have reduction_coordinate_height_dichotomy := hK.card_is_finite.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end prime_power_approximation_existence

open prime_power_approximation_existence in
theorem prop_m_standard_approximation_step_bound_main_estimates_and_descent : prop_hypothesis_chain_1 := by
  intro embedding_bounds_implies_sieve_2 height_submultiplicative_main prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist group_action_extension A n K hK σ _ _ _ Z z α γ a y hc
    h_weight_eq hcard kernel_nonzero h_index_eq sieve_nonzero_cond y_exists hrp zero_set_degree_bound_degree_bounds_and_linear_dependence
  have hM := embedding_bounds_implies_sieve_2 K.S
  have height_bound_bilinear := (prop_e_bilinear K).1 σ
  have height_product_bound_height_invariance_and_dependence := (h_sieve_axioms K hK).2 Z z hc hcard
  have hL := prop_d_main_chain K hK Z (K.prodLift_x σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, h_submult_bound, -, -⟩ := height_submultiplicative_main (F := A.F) 0 0
  have from_membership : 1 ≤ K.k := le_trans (hK.q_pow_ge_one_nat 122) hK.nodes.1
  have transfer_prop_a : 2 ≤ K.k := by
    have := hK.hundred_times_pow_Q_le_pow_Q_nat (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have h_k_le_d : (0 : ℝ) < K.k := by exact_mod_cast from_membership
  have he1 : 1 ≤ K.scaled_lambda 60 := hK.w_ge_one_bounded le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.normalized_squared_norm.1.le (hK.q_pow_ge_one 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.hundred_times_pow_Q_le_pow_Q_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have bounded_submodule_family : K.S.good_tuple_structure_truncated_gauge_approximation Z ((10 : ℕ) * K.π) := height_product_bound_height_invariance_and_dependence.1 h_weight_eq 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have n_negative : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_injective_5 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have h_factorial_bound : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have h_exp_bound_3 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.growth_rate_param) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.growth_rate_param := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast h_factorial_bound v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.growth_rate_param) ≤ Real.exp K.growth_rate_param * Real.exp (z γ + K.growth_rate_param) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.growth_rate_param) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 sieve_nonzero_cond
  choose g hg using fun v => height_product_bound_height_invariance_and_dependence.2.1 α γ (N v) kernel_nonzero (h_exp_bound_3 v)
  obtain ⟨C, h_sum_sieve, last_component⟩ := group_action_extension K hK Z (K.prodLift_x σ) (K.prodLift_x σ) α γ a y N g
    (fun v => compose_phi_with_projection (update_add_multiple_main_estimates_and_descent α γ (N v))) hloc kernel_nonzero zero_set_degree_bound_degree_bounds_and_linear_dependence h_injective_5 h_factorial_bound y_exists hrp height_bound_bilinear.frame
    fun v => ⟨le_trans (hg v) hπ, height_bound_bilinear.add α γ (N v) kernel_nonzero h_index_eq⟩
  obtain ⟨G, h_step_witness, h_step_witness_2⟩ := K.S.f_is_additive.def_X.step C transfer_prop_a n_negative
  rw [h_sum_sieve] at h_step_witness
  have h_q_pow_le_rho : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.card_is_finite.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 45)) hK.card_is_finite.1)
    exact_mod_cast this
  have h_eps_pos : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have h_ae_nonsingular := hM.of_prime h_step_witness h_eps_pos
  have hX :
      2 * (K.k * A.D y + error_term_bound_sieve_bilinear_intersection_axioms K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have h_eventually_2 := hK.D0_pos
    have h1 : K.k * A.D y + error_term_bound_sieve_bilinear_intersection_axioms K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left y_exists.2.2 h_k_le_d.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have h_ceil_bound_4 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h_pow_le_pow_5 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.hundred_times_pow_Q_le_pow_Q (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.sieve_constant.2.2
      have hη := hK.eta_le_one
      have hμ := hK.lift_mu_nonneg
      have rho_d_nonneg : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h_pow_le_pow_5
      nlinarith [mul_le_mul_of_nonneg_right h_ceil_bound_4 h_eventually_2.le]
    rw [div_le_iff₀ h_eps_pos, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h_one_le_k : (1 : ℝ) ≤ K.k := by exact_mod_cast from_membership
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.lift_mu_nonneg h_one_le_k
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono h_ae_nonsingular hX fun P _ hP m hm cardinality_bound_2 => ?_
  have integral_valued_implies_bounded_denominator : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have nonvanishing_log_representation : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg integral_valued_implies_bounded_denominator.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h_exp_bound_4 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.growth_rate_param) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := height_product_bound_height_invariance_and_dependence.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) kernel_nonzero h_exp_bound_4
  refine ⟨g', hg', ?_⟩
  have hy : K.circuit_decomposition_def Z (K.prodLift_x σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.scaled_lambda 60) 100 1 :=
    hL.card_is_finite a y (K.scaled_lambda 60) 100 y_exists hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.computable_with_exp_bound) ≠ (N v : A.computable_with_exp_bound) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [n_negative v]
  have h_log_bound_2 : log_house (0 : A.computable_with_exp_bound) ≤ 3 * K.J := by
    have := h_submult_bound 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.j_positive]
  have h0 := last_component 0 h_log_bound_2 (by simpa using hsN 0 le_rfl)
  have h_claim_2 :
      extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.computable_with_exp_bound)) (K.prodLift_x σ) = K.prodLift_x σ := by
    funext β l
    simp [extend_weight_by_correction]
  rw [h_claim_2] at h0
  have d0 := prop_i_approx_dist K hK Z _ _ _ _ _ _ _ 100 99 1 2 bounded_submodule_family hy h0 (by norm_num) (by norm_num) hcc
  have polynomial_coefficients_and_size : dist y ((K.k : ℝ≥0)⁻¹ • C.ef 0) ≤ 4 * K.scaled_lambda 60 := by
    refine dist_inverse_scaling_bound from_membership he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have h_log_house_bound : log_house (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.computable_with_exp_bound) ≤ 3 * K.J := by
    have := h_submult_bound _ _ nonvanishing_log_representation hu.le
    linarith [hK.j_positive]
  have hU := last_component _ h_log_house_bound (hsN _ (by positivity))
  have hgy := hL.carry Z (compose_phi_with_projection (update_add_multiple_main_estimates_and_descent α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (height_bound_bilinear.add α γ _ kernel_nonzero h_index_eq) hy
  have d1 := prop_i_approx_dist K hK Z _ _ _ _ _ _ _ 99 99 1 2 bounded_submodule_family hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.ef (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.computable_with_exp_bound)) ≤ 4 * K.scaled_lambda 60 := by
    refine dist_inverse_scaling_bound from_membership he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have norm_sq_eq_2 : g' • (A.prime_subgroup P.1).scale_selection ((m : ℝ≥0) • y) = (A.prime_subgroup P.1).scale_selection ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.embed_equivariant P.1 g' ((m : ℝ≥0) • y) 0 chain_of_boxes.o).1]
    exact congrArg _ (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g' _ y)
  have reduce_polynomial_identity_to_S := (h_step_witness_2 P.1 m).trans (chain_antitone hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.computable_with_exp_bound) = ((P.1 : ℕ) : A.computable_with_exp_bound) ^ m := by push_cast; rfl
  have e1 := (scaling_map_lipschitz_bound P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have eval_rename_sum_inr_eq_aeval_map := (scaling_map_lipschitz_bound P.1 m y _).trans (mul_le_mul_of_nonneg_left polynomial_coefficients_and_size (Nat.cast_nonneg m))
  rw [dist_comm] at eval_rename_sum_inr_eq_aeval_map reduce_polynomial_identity_to_S
  rw [hcast] at e1
  have mul_le_mul_bound_2 := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have mem_map_witness : 0 ≤ (m : ℝ) * K.scaled_lambda 60 := mul_nonneg (Nat.cast_nonneg m) (hK.w_pos 60).le
  rw [norm_sq_eq_2]
  calc _ ≤ _ := dist_triangle4 _
        ((A.prime_subgroup P.1).scale_selection ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.ef (((P.1 : ℕ) : A.computable_with_exp_bound) ^ m)))
        ((A.prime_subgroup P.1).scale_selection ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.ef 0)) _
    _ ≤ m * (4 * K.scaled_lambda 60) + m * K.scaled_lambda 60 + m * (4 * K.scaled_lambda 60) := add_le_add (add_le_add e1 reduce_polynomial_identity_to_S) eval_rename_sum_inr_eq_aeval_map
    _ ≤ m * K.scaled_lambda 59 := by linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
