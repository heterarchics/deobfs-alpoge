import Proofs.local_height_descent_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

namespace polymath16_main_hypothesis

theorem coprime_norm_not_divisible_place_value_and_house_bounds_2 {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have kernel_nonzero : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ kernel_nonzero)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx


theorem place_value_bounds_2 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ} {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

theorem log_place_value_bounds {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ local_height_weight (s - (c : 𝓞 F)) ∧ local_height_weight (s - (c : 𝓞 F)) ≤ Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => place_value_bounds_2 w h1 h2 hs
  have house_pow_le_pow_house : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← house_pow_le_pow_house]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤ (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← house_pow_le_pow_house]
    gcongr with w
    linarith [(hb w).2]
  unfold local_height_weight bounded_height_framework.one_le_pow_2
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith


theorem ball_bounds {A : masking_structure} {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : p_adic_norm_formula y ≤ R :=
  (bounded_at_one_iff.2 hy).scaled_component_has.ball_bounds R.cast_nonneg A.lift_sum_formula.le

theorem le_R {A : masking_structure} {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : p_adic_norm_formula y.is_rat_of ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.le_R (L := A.M.Sub Unit) A.lift_sum_formula y).trans (ball_bounds hy)

theorem absolute_value_leq_norm {A : masking_structure} {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : |y.step_mean| ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.abs_value_bound_by_norm (L := A.M.Sub Unit) A.lift_sum_formula y).trans (ball_bounds hy)

theorem weighted_sum_lower_bound_place_value_and_house_bounds_2 {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L) (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem real_inequality_bound_log_real_inequality_bounds (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), bound_expression_main_estimates_and_descent F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K), bound_expression_main_estimates_and_descent F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * entropy_bound_m (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with h_l_eq
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have filter_eval_clear_denominator : 0 ≤ entropy_bound_m (4 * K + 1) := by
    unfold entropy_bound_m
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), bound_expression_main_estimates_and_descent F (j + 2) 1 + bound_expression_main_estimates_and_descent F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * entropy_bound_m (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have j_not_in_k : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := entropy_bound_m_is_monotone (show j + 2 ≤ 4 * K + 1 by omega)
    have double_poly_map := entropy_bound_m_is_monotone (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold bound_expression_main_estimates_and_descent log_discr_bound
    push_cast
    rw [← h_l_eq]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left j_not_in_k (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_left j_not_in_k (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem linear_times_function_bound (K : ℕ) : (K : ℝ) * entropy_bound_m (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : entropy_bound_m (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [entropy_bound_m, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

theorem transformed_pair_is_coprime {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ} (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (h_card_mul_le : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have distance_bound_for_approximants_probabilistic_independence_bounds : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at h_card_mul_le; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (distance_bound_for_approximants_probabilistic_independence_bounds.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem lattice_map_bot_is_bot (A : masking_structure) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] : A.B.conjugate_tau ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (eigenvalue_scaling_condition_p_adic_valuation_galois_2.equal_measure_and_leq_implies_eq eigenvalue_scaling_condition_p_adic_valuation_galois_2.bottom_is_valid (A.B.approx_dual_basis ℓ ⊥).1 bot_le
    (by rw [(A.B.approx_dual_basis ℓ ⊥).2, eigenvalue_scaling_condition_p_adic_valuation_galois_2.bot_val_is_zero, finite_strict_complete_distance.rank_bot_zero])).symm

end polymath16_main_hypothesis

open polymath16_main_hypothesis in
theorem main_theorem_instance_of_polymath16_hypothesis : polymath16_main_hypothesis := by
  intro h_intro_16 h_witness_13 hDiv h_eval_eq_17 bounding_constant_existence_2 h_second_component_18 h_nonvanishing_frame A hA
  refine ⟨fun C s Q hs hQ => ⟨(bounding_constant_existence_2 A C s Q hs hQ).1, (bounding_constant_existence_2 A C s Q hs hQ).2.1⟩, ?_, fun C => h_nonvanishing_frame A C⟩
  intro k R H N z C q m R' s y hy hyR h_bounded_scaling_eq hN hcop h_coeff_bound_2
  set Q : ℕ := (q : ℕ) ^ m with q_zero_eq
  set n := (A.filter_add_step q).nonunit_iff_valuation_lt_one y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have h_one_le_gr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have one_minus_eps_commutes_with_ad : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [q_zero_eq]
  have quadratic_form_real_part_nonnegativity : (A.filter_add_step q).atom_2 n = 0 := ((A.filter_add_step q).g_lipschitz_and_bilinear_bound y y).2.1
  have hst : A.B.scalar_operator_bounded q n := hA.1.nu q y hy
  have height_bound_with_discriminant_height_and_lattice_definitions := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_one_le_gr] at h1
    rw [← one_minus_eps_commutes_with_ad] at h_coeff_bound_2
    nlinarith
  have s_coprime : IsCoprime s (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) := by simpa [q_zero_eq] using hcop
  have simplified_place_product_bound : house (s : A.F) ≤ Q := by rw [one_minus_eps_commutes_with_ad]; linarith
  have h_intro_77 : ∀ e, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (C.E.atom_collection e) := fun e => (C.E.unit_step_membership (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, scaled_ker_projection, mean, steps, h_approximation_conv⟩ := bounding_constant_existence_2 A C s Q hs hQ
  obtain ⟨𝔓, x, h_witness_3_3, hx, tor⟩ := h_second_component_18 A C s Q hA hs hQ s_coprime
  have h_q_not_prime : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, boolean_component_weight⟩ := h_witness_3_3 q hq
    have hu : s - (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≠ 0 := sub_ne_zero.2 (hs v)
    refine coprime_norm_not_divisible_place_value_and_house_bounds_2 q.2 hu ?_ boolean_component_weight
    exact transformed_pair_is_coprime q.2 h_bounded_scaling_eq (hN v) (C.le v) hcop h_coeff_bound_2
  have hsum := h_intro_16 A q n (of_mem_x C s Q) (k * R) quadratic_form_real_part_nonnegativity fin scaled_ker_projection
  have cone_witt_cond := h_witness_13 A C.E q n quadratic_form_real_part_nonnegativity
  have ev := fun j => h_eval_eq_17 A q n s Q j (C.E.atom_collection (j + 1)) 𝔓 hA hst hQ s_coprime simplified_place_product_bound (h_intro_77 _) h_q_not_prime
  have dvd_map := fun j => hDiv A q n s Q j (C.E.atom_collection j) hA hst hQ s_coprime simplified_place_product_bound (h_intro_77 _)
  have step : ∀ j : ℕ, -local_height_with_log_weight A q n ((of_mem_x C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      local_height_with_log_weight A q n (C.E.atom_collection j) - local_height_with_log_weight A q n (C.E.atom_collection (j + 1)) -
      Real.log Q * (finite_strict_complete_distance.theta_log_map (C.E.atom_collection j) - j * finite_strict_complete_distance.theta_log_map ((of_mem_x C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.relation_defect ℓ (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1)) (C.E.atom_collection (j + 1))).toReal +
      (bound_expression_main_estimates_and_descent A.F (j + 2) 1 + bound_expression_main_estimates_and_descent A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := dvd_map j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at A1
  have telescoping_valuation_bound : ∑ j ∈ Finset.range (2 * (k * R)), local_height_with_log_weight A q n (C.E.atom_collection j) -
      ∑ j ∈ Finset.range (2 * (k * R)), local_height_with_log_weight A q n (C.E.atom_collection (j + 1)) =
      local_height_with_log_weight A q n (C.E.atom_collection 0) - local_height_with_log_weight A q n (C.E.atom_collection (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at h_approximation_conv
  rw [← hsum, telescoping_valuation_bound, h_approximation_conv] at A1
  have h_matrix_eq : C.E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]
  rw [h_matrix_eq, C.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3] at cone_witt_cond
  simp only [C.scaled_ker_projection, Finset.sum_neg_distrib] at cone_witt_cond
  have vanishing_limit_criterion : local_height_with_log_weight A q n (C.E.atom_collection 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (h_intro_77 0)
    have index_three : A.B.prime_eval_at_point q (C.E.atom_collection 0) n = 0 := by
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty (C.E.atom_collection 0) ⊥, structure_tate_data.prime_eval_at_point, lattice_map_bot_is_bot, ring_like_structure_on_relation.height_of_bot_is_zero n.pt.2]
    unfold local_height_with_log_weight
    rw [index_three, mul_zero, add_zero]
    exact d0
  have analytic_continuation_bound_instance := real_inequality_bound_log_real_inequality_bounds A.F (k * R)
  have linear_bound := linear_times_function_bound (k * R)
  set f := of_mem_x C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with hessian_def
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at cone_witt_cond analytic_continuation_bound_instance linear_bound
  have h_step_filtration_3 : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R := fun v => by
    have := C.E.int v
    rwa [C.scaled_ker_projection, C.range] at this
  have hmf := absolute_value_leq_norm scaled_ker_projection
  have bounded_integer_matrix_span := le_R scaled_ker_projection
  rw [hK] at hmf bounded_integer_matrix_span
  have l_pos : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_deriv_formula : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have norm_times_unit : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have nat_le_mul_height : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have choice_q_H_pi_bound : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_one_le_gr]
      exact le_mul_of_one_le_left h_one_le_gr.le norm_times_unit
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_one_le_gr]
      exact mul_le_mul_of_nonneg_right nat_le_mul_height h_one_le_gr.le
    obtain ⟨lo, hi⟩ := log_place_value_bounds (s := s) hQ h1 h2 (by rw [one_minus_eps_commutes_with_ad]; exact h_coeff_bound_2)
    have cast : s - ((N v * Q : ℤ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) = s - (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, c0_prime_bound⟩ := hx v
    have := mul_nonneg transition_matrix_existence l_pos
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.step_mean) * (R - (z v).step_mean) - p_adic_norm_formula f.is_rat_of * p_adic_norm_formula (z v).is_rat_of| ≤ 5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.step_mean| ≤ 2 * (k * R) := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).step_mean| ≤ 2 * R := (abs_sub _ _).trans (by rw [abs_of_nonneg r_nonneg]; linarith [absolute_value_leq_norm (h_step_filtration_3 v)])
    have a3 := le_R (h_step_filtration_3 v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul bounded_integer_matrix_span a3 (norm_nonneg_normed_cone_structure_3 _) (by positivity)
    have two_pow_le_ack_three := mul_nonneg (norm_nonneg_normed_cone_structure_3 f.is_rat_of) (norm_nonneg_normed_cone_structure_3 (z v).is_rat_of)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg two_pow_le_ack_three]
    linarith
  have key := weighted_sum_lower_bound_place_value_and_house_bounds_2 t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.step_mean) * (R - (z v).step_mean) - p_adic_norm_formula f.is_rat_of * p_adic_norm_formula (z v).is_rat_of) h_deriv_formula hM
  have matrix_decomposition_approximation_and_galois_equivariance : ∑ v, ((k * R + f.step_mean) * (R - (z v).step_mean) - p_adic_norm_formula f.is_rat_of * p_adic_norm_formula (z v).is_rat_of) =
      (k * R + f.step_mean) * (k * R - f.step_mean) - p_adic_norm_formula f.is_rat_of * ∑ v, p_adic_norm_formula (z v).is_rat_of := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [matrix_decomposition_approximation_and_galois_equivariance] at key
  have h_red := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp (L := A.M.Sub Unit) A.lift_sum_formula f
  have alg : -t * (p_adic_norm_formula f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.step_mean) * (k * R - f.step_mean) -
      p_adic_norm_formula f.is_rat_of * ∑ v, p_adic_norm_formula (z v).is_rat_of) = t * (p_adic_norm_formula f.is_rat_of * (∑ v, p_adic_norm_formula (z v).is_rat_of - p_adic_norm_formula f.is_rat_of)) := by
    rw [show p_adic_norm_formula f ^ 2 = p_adic_norm_formula f.is_rat_of ^ 2 + f.step_mean ^ 2 by linarith]
    ring
  have h_log_eq : t = m * Real.log (q : ℕ) := by rw [ht, one_minus_eps_commutes_with_ad, Real.log_pow]
  have transfer_prop_a : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 transfer_prop_a) (mul_nonneg (sq_nonneg (R : ℝ)) l_pos)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) = 5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have h_log_nonneg_6 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) l_pos
      rw [this]
      linarith
    · have from_membership : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, from_membership⟩)).trans (C.le ⟨0, from_membership⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [hessian_def, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) := Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left transfer_prop_a (mul_nonneg (sq_nonneg (R : ℝ)) l_pos)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have h_sum_bound_4 : 0 ≤ error_term_polynomial 2000 k R H := by unfold error_term_polynomial; positivity
  have h_error_term_le : error_term_polynomial 2000 k R H ≤ (k + 1) * error_term_polynomial 2000 k R H := le_mul_of_one_le_left h_sum_bound_4 (by linarith)
  have h_poly_ineq_2 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * constant_log_degree_bound A.F := by unfold constant_log_degree_bound; positivity
  have h_error_term_eq : error_term_polynomial 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold error_term_polynomial; ring
  have h_degree_eq_6 : ((k : ℝ) * R) ^ 2 * constant_log_degree_bound A.F = 100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold constant_log_degree_bound; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at linear_bound
  rw [← h_log_eq]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
