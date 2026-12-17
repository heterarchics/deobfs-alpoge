module
public import Proofs.diophantine_height_bounds
public import Proofs.adjoin_root_transcendental

public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open Polynomial Real bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.heights_valuations_kahler

namespace factor_degree_growth_bounds

private def aux_growth_function (G : ℕ → ℕ) (n : ℕ) : ℕ := G (G ((n + 2) ^ 4) * (n + 1))

private theorem bivariate_swap_coeff_symm (p : ℚ[X][X]) (i k : ℕ) :
    ((Bivariate.swap p).coeff k).coeff i = (p.coeff i).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = k <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

private theorem bivariate_swap_natDegree_bound_iff (p : ℚ[X][X]) (n : ℕ) :
    (∀ i, (p.coeff i).natDegree ≤ n) ↔ (Bivariate.swap p).natDegree ≤ n := by
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext i
    rw [bivariate_swap_coeff_symm, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hk)
  · intro h i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [← bivariate_swap_coeff_symm, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), coeff_zero]

private theorem divisor_coeff_degree_bound {p q : ℚ[X][X]} {n : ℕ} (hq : q ∣ p) (hp : p ≠ 0)
    (h : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ i, (q.coeff i).natDegree ≤ n := by
  rw [bivariate_swap_natDegree_bound_iff] at h ⊢
  refine (natDegree_le_of_dvd (map_dvd Bivariate.swap hq) fun h0 => hp ?_).trans h
  exact Bivariate.swap.injective (h0.trans (map_zero _).symm)

private theorem monic_divisor_leading_coeff_unit {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := h
  have := hP.leadingCoeff
  rw [leadingCoeff_mul] at this
  exact ⟨⟨q.leadingCoeff, r.leadingCoeff, this, by rw [mul_comm]; exact this⟩, rfl⟩

private theorem irreducible_divisor_positive_degree {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    0 < q.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hq.not_isUnit
  rw [eq_C_of_natDegree_eq_zero h0]
  have := monic_divisor_leading_coeff_unit hP h
  rw [leadingCoeff, h0] at this
  exact this.map C

private theorem monic_irreducible_factor_same_zeros {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧ ∀ a b : ℚ, Q.evalEval a b = 0 ↔ q.evalEval a b = 0 := by
  obtain ⟨c, hc1⟩ : ∃ c : ℚ[X], c * q.leadingCoeff = 1 := ⟨_, (monic_divisor_leading_coeff_unit hP h).val_inv_mul⟩
  have hcu : IsUnit c := ⟨⟨c, q.leadingCoeff, hc1, by rw [mul_comm]; exact hc1⟩, rfl⟩
  have hc : IsUnit (C c : ℚ[X][X]) := hcu.map C
  refine ⟨C c * q, ?_, (irreducible_isUnit_mul hc).2 hq, hc.mul_left_dvd.2 h, fun a b => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hc1
  · rw [evalEval_mul, evalEval_C, mul_eq_zero, or_iff_right]
    have := (hcu.map (evalRingHom a)).ne_zero
    rwa [coe_evalRingHom] at this

private theorem sl2_bruhat_decomposition {P : ℚ[X][X]} (hP : P.Monic) {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) (kernel_nonzero : T.Nonempty) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧
      T.card ≤ P.natDegree * (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
  set m := UniqueFactorizationMonoid.factors P with hm
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP.ne_zero
  have hcover : ∀ z ∈ T, ∃ q ∈ m, q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := by
    intro z hz
    have h0 := hT z hz
    rw [← hu, evalEval_mul, evalEval_multiset_prod] at h0
    have hu0 : evalEval (z 0 : ℚ) (z 1 : ℚ) (u : ℚ[X][X]) ≠ 0 := by
      have := (u.isUnit.map (evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ))).ne_zero
      rwa [coe_evalEvalRingHom] at this
    obtain ⟨q, hq, zero_character_bounded_denominator⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_right hu0))
    exact ⟨q, hq, zero_character_bounded_denominator⟩
  have total_coeff_degree : m.card ≤ P.natDegree := by
    have h1 : m.prod.natDegree ≤ P.natDegree := natDegree_le_of_dvd ⟨u, hu.symm⟩ hP.ne_zero
    have h0 : (0 : ℚ[X][X]) ∉ m := fun h => (UniqueFactorizationMonoid.irreducible_of_factor 0 h).ne_zero rfl
    rw [natDegree_multiset_prod m h0] at h1
    have h2 := Multiset.card_nsmul_le_sum (s := m.map natDegree) (a := 1) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact irreducible_divisor_positive_degree hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
        (UniqueFactorizationMonoid.irreducible_of_factor q hq))
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨z, hz⟩ := kernel_nonzero
  obtain ⟨q₀, hq₀, -⟩ := hcover z hz
  obtain ⟨q, hq, hmax⟩ := m.toFinset.exists_max_image
    (fun q => (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card) ⟨q₀, Multiset.mem_toFinset.2 hq₀⟩
  rw [Multiset.mem_toFinset] at hq
  obtain ⟨Q, h_witness_exists, hQi, hQP, hQz⟩ := monic_irreducible_factor_same_zeros hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    (UniqueFactorizationMonoid.irreducible_of_factor q hq)
  refine ⟨Q, h_witness_exists, hQi, hQP, ?_⟩
  rw [Finset.filter_congr fun z _ => hQz (z 0 : ℚ) (z 1 : ℚ)]
  calc T.card ≤ (m.toFinset.biUnion fun q => T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨q', hq', q_ne_zero_3⟩ := hcover z hz
        exact Finset.mem_biUnion.2 ⟨q', Multiset.mem_toFinset.2 hq', Finset.mem_filter.2 ⟨hz, q_ne_zero_3⟩⟩
    _ ≤ ∑ q ∈ m.toFinset, (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := Finset.card_biUnion_le
    _ ≤ m.toFinset.card • (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ ≤ P.natDegree * (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le m).trans total_coeff_degree)

private theorem natDegree_le_of_le {Q : ℚ[X][X]} {n m : ℕ} (h : bounded_bivariate_polynomial Q n) (hnm : n ≤ m) : bounded_bivariate_polynomial Q m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem bound_monotone_in_J {Q : ℚ[X][X]} {J J' : ℝ} {T : Finset (Fin 2 → ℤ)} (h : bounded_height_rational_points Q J T) (left_kernel_of_one_minus_eps : J ≤ J') :
    bounded_height_rational_points Q J' T :=
  fun z hz => ⟨fun i => ((h z hz).1 i).trans (exp_le_exp.2 left_kernel_of_one_minus_eps), (h z hz).2⟩

private theorem condition_monotone_in_degree_degree_bounds_and_monotonicity {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : bounded_degree_poly_pair S d a A B) : bounded_degree_poly_pair S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem predicate_monotone_in_exponent_factor_degree_growth_bounds_2 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : quadratic_factorization_of_rational_function S d a T) : quadratic_factorization_of_rational_function S d b T := by
  obtain ⟨A, B, p, r, α, β, E, hf, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result, hd_one_one⟩ := h
  exact ⟨A, B, p, r, α, β, E, condition_monotone_in_degree_degree_bounds_and_monotonicity hab hf, h1, h2, h3, h4, h5.trans hab, reduction_coordinate_height_dichotomy.trans hab, h7, z_sub_x_ne_zero, h_sub_ne_zero,
    eval_sum_result.trans hab, hd_one_one⟩

private theorem condition_monotone_in_bound_degree_bounds_and_monotonicity {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : square_factorization_property S d a T) : square_factorization_property S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, condition_monotone_in_degree_degree_bounds_and_monotonicity hab hf, condition_monotone_in_degree_degree_bounds_and_monotonicity hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem pow_pow_two_le (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem growth_function_lower_bound_factor_degree_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) :=
  (hG.lower_tail_sup _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))

private theorem growth_function_aux_upper_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : G ((n + 2) ^ 4) ≤ aux_growth_function G n :=
  hG.1 (((hG.lower_tail_sup _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))))

private theorem growth_function_shifted_upper_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : G (n + 1) ≤ aux_growth_function G n :=
  hG.1 ((show n + 1 ≤ (n + 2) ^ 4 from (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by norm_num) _)).trans
    (growth_function_lower_bound_factor_degree_growth_bounds hG n))

private theorem g_cubic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : 16 * n ^ 3 ≤ aux_growth_function G n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans ((growth_function_lower_bound_factor_degree_growth_bounds hG n).trans (hG.lower_tail_sup _).le)

private theorem iterate6_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : aux_growth_function G n ≤ G^[6] n := by
  have a1 : (n + 2) ^ 4 ≤ G^[2] n := hG.iterate_grow_power_bound (i := 1) (by simpa using (hG.lower_tail_sup n).le)
    (by have := hG.frame_growth_lower_bound n; simp only [Function.iterate_one]; omega)
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.iterate_bound_apply_g a1
  have a3 : n + 1 ≤ G^[3] n := by have := hG.sum_le_iterate_bound 3 n; omega
  have a_le_t_minus_invR_times_J_with_Q : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := hG.entropy_subadditive a2 a3
  exact (hG.iterate_bound_apply_g a_le_t_minus_invR_times_J_with_Q).trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl)

private theorem iterate7_linear_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : n * aux_growth_function G n ≤ G^[7] n :=
  hG.entropy_subadditive (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 6 n) (iterate6_lower_bound hG n)

private theorem constant_bound_from_cardinality {n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (left_kernel_of_one_minus_eps : 0 ≤ J) (h : T.card ≤ B) :
    cardinality_bound_or_parametrization (fun _ => B) n J T := by
  left
  calc (T.card : ℝ) ≤ B := by exact_mod_cast h
    _ ≤ B * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (by positivity))

private theorem monotone_finite_field_bound {G : ℕ → ℕ} {m n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h : cardinality_bound_or_parametrization G m J T) (hnm : n ≤ m) (hB : G m ≤ B) : cardinality_bound_or_parametrization (fun _ => B) n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    refine h.trans (mul_le_mul (by exact_mod_cast hB) (exp_le_exp.2 ?_) (exp_pos _).le (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · right
    refine ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hB), fun i => (hp i).trans hB, fun x hx => ?_⟩
    obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := hs x hx
    exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) left_kernel_of_one_minus_eps)), pfaffian_as_determinant_of_submatrix⟩

private theorem subset_bound_extension {G' : ℕ → ℕ} {n B : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h : cardinality_bound_or_parametrization (fun _ => B) n J T₀) (hsub : T₀ ⊆ T) (hcard : T.card ≤ n * T₀.card) (h1 : n * B ≤ G' n)
    (h2 : B ≤ G' n) : cardinality_bound_or_parametrization G' n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    calc (T.card : ℝ) ≤ n * T₀.card := by exact_mod_cast hcard
      _ ≤ n * (B * exp (J / (n + 1))) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((n * B : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
      _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (exp_pos _).le
  · right
    refine ⟨p, T', hT'.trans hsub, ?_, fun i => (hp i).trans h2, fun x hx => ?_⟩
    · calc T.card ≤ n * T₀.card := hcard
        _ ≤ n * (B * T'.card) := Nat.mul_le_mul_left _ hc
        _ = n * B * T'.card := by ring
        _ ≤ G' n * T'.card := Nat.mul_le_mul_right _ h1
    · obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := hs x hx
      exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) left_kernel_of_one_minus_eps)), pfaffian_as_determinant_of_submatrix⟩

private theorem cardinality_exponential_bound_2 {D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop}
    (mono : ∀ {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}, a ≤ b → D S d a T →
      D S d b T)
    {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (uniformly_bounded_implies_bounded_on_product : vanishing_weight_condition G D) (count : height_and_cardinality_bounds G D) {n : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J)
    {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (hm : Q.Monic) (hi : Irreducible Q) (hd : bounded_bivariate_polynomial Q n)
    (hz : bounded_height_rational_points Q J T) (hD : D (k := AlgebraicClosure ℚ) (fun _ => True) Q.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ aux_growth_function G n * exp (J / (n + 1)) := by
  obtain ⟨F, _, _, hF, hDF⟩ := uniformly_bounded_implies_bounded_on_product Q.natDegree ((n + 2) ^ 4) J T (hd.1.trans (pow_pow_two_le n)) left_kernel_of_one_minus_eps
    (fun z hypothesis_z => (hz z hypothesis_z).1) hD
  have h_snd_eq_zero := growth_function_lower_bound_factor_degree_growth_bounds hG n
  have h1 : 1 ≤ G ((n + 2) ^ 4) := by have := hG.frame_growth_lower_bound ((n + 2) ^ 4); omega
  have h_coeff_eq_5 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by exact_mod_cast h1
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h_abs_bound_3 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.c_plus_8_le_C (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h2 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) := h_abs_bound_3.trans hF'
  have hJ1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have h_period_domain_exists : J ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := (pow_pow_two_le n).trans h_snd_eq_zero
  have hc := count (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * J) Q T F hJ1 hm hi (natDegree_le_of_le hd hn)
    (bound_monotone_in_J hz h_period_domain_exists) ⟨hF.1.trans hF', hF.2⟩ (mono h2 hDF)
  refine hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

private theorem from_polynomial_data (branch : power_series_hahn_embedding) (submodule_order_ge : valuation_submodule_existence) (main_result_15 : order_ge_submodule)
    (fraction : integral_dependence_and_valuation) (ramification_case_2 : ramification_case) (approx_and_divis : approximation_and_divisibility) (common : common_zeros_bound)
    {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (high : zero_set_cardinality_bound_heights_valuations_kahler G) (lift_implies_diophantine_counting_height_bounds : vanishing_weight_condition G quadratic_factorization_of_rational_function)
    (lift_preserves_property_diophantine_counting_height_bounds_3 : vanishing_weight_condition G square_factorization_property) (polynomial : bounded_height_interpolation G) (count_unit_absolute_values : height_and_cardinality_bounds G quadratic_factorization_of_rational_function)
    (cubic_factorization : height_and_cardinality_bounds G square_factorization_property) {n : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : bounded_bivariate_polynomial Q n) (hz : bounded_height_rational_points Q J T) :
    cardinality_bound_or_parametrization (fun _ => aux_growth_function G n) n J T := by
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hpos : 0 < Q.natDegree := irreducible_divisor_positive_degree hm dvd_rfl hi
  by_cases h_extra_15 : ∀ z ∈ T, (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0
  · refine constant_bound_from_cardinality j_squared_eq_neg_one (le_trans ?_ (g_cubic_lower_bound hG n))
    have kernel_nonzero : derivative Q ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative Q).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (Fin 2 → ℤ)) ⊆ {z : Fin 2 → ℤ | Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧
        (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0} := fun z hypothesis_z => ⟨(hz z hypothesis_z).2, h_extra_15 z hypothesis_z⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n Q (derivative Q) hm hi hd kernel_nonzero hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at h_extra_15
  obtain ⟨z, hypothesis_z, norm_nonneg_z⟩ := h_extra_15
  obtain ⟨K, _, _, t, y, infimum_related_value⟩ := bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations.namespace_marker Q hi hpos
  obtain ⟨h_separation, ι, hι⟩ := branch K Q t y (z 0 : ℚ) (z 1 : ℚ) hm infimum_related_value (hz z hypothesis_z).2 norm_nonneg_z
  by_cases hg : 2 ≤ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank ℚ K
  · refine constant_bound_from_cardinality j_squared_eq_neg_one (le_trans ?_ (growth_function_shifted_upper_bound hG n))
    have h_set_eq_singleton := high n ℚ K Q t y h_separation hg infimum_related_value hd hm.isPrimitive
    rw [Module.finrank_self] at h_set_eq_singleton
    have hsub : (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) '' ↑T ⊆ {p : ℚ × ℚ | Q.evalEval p.1 p.2 = 0} := by
      rintro _ ⟨z, hypothesis_z, rfl⟩
      exact (hz z hypothesis_z).2
    have hinj : Set.InjOn (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) ↑T := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq, Int.cast_inj] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2
    have h := Set.encard_le_encard hsub
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.trans h_set_eq_singleton
  have hV : ∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, valuation_ring_order_condition ι j f := by
    intro j
    obtain ⟨V, h1, h2⟩ := submodule_order_ge K Q t y (z 0 : ℚ) (z 1 : ℚ) ι hm infimum_related_value (hz z hypothesis_z).2 norm_nonneg_z h_separation hι j
    exact ⟨V, by omega, h2⟩
  have generic_point_result := (main_result_15 K ι h_separation hV).elim
    (ramification_case_2 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm infimum_related_value h_separation hd hι hz)
    (approx_and_divis fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm infimum_related_value h_separation hd hι hz)
  rcases generic_point_result with hp | hu | hc
  · exact monotone_finite_field_bound j_squared_eq_neg_one (polynomial _ J Q T left_kernel_of_one_minus_eps hm (natDegree_le_of_le hd (pow_pow_two_le n)) hz hp) (pow_pow_two_le n)
      (growth_function_aux_upper_bound hG n)
  · exact Or.inl (cardinality_exponential_bound_2 (D := quadratic_factorization_of_rational_function) predicate_monotone_in_exponent_factor_degree_growth_bounds_2 hG lift_implies_diophantine_counting_height_bounds count_unit_absolute_values left_kernel_of_one_minus_eps hm hi hd hz hu)
  · exact Or.inl (cardinality_exponential_bound_2 (D := square_factorization_property) condition_monotone_in_bound_degree_bounds_and_monotonicity hG lift_preserves_property_diophantine_counting_height_bounds_3 cubic_factorization left_kernel_of_one_minus_eps hm hi hd hz hc)

end factor_degree_growth_bounds

open factor_degree_growth_bounds in
theorem lifted_growth_property (branch : power_series_hahn_embedding) (submodule_order_ge : valuation_submodule_existence) (main_result_15 : order_ge_submodule)
    (fraction : integral_dependence_and_valuation) (ramification_case_2 : ramification_case) (approx_and_divis : approximation_and_divisibility) (common : common_zeros_bound)
    (G G' : ℕ → ℕ) (hG : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') (high : valuation_height_bounds_4.heights_valuations_kahler.zero_set_cardinality_bound_heights_valuations_kahler G)
    (lift_implies_diophantine_counting_height_bounds : vanishing_weight_condition G quadratic_factorization_of_rational_function) (lift_preserves_property_diophantine_counting_height_bounds_3 : vanishing_weight_condition G square_factorization_property) (polynomial : bounded_height_interpolation G)
    (count_unit_absolute_values : height_and_cardinality_bounds G quadratic_factorization_of_rational_function) (cubic_factorization : height_and_cardinality_bounds G square_factorization_property) : factor_degree_growth_bounds G' := by
  intro n J P T left_kernel_of_one_minus_eps hP hd hz
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hT
  · left
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨Q, h_witness_exists, hQi, hQP, hcard⟩ := sl2_bruhat_decomposition hP (fun z hypothesis_z => (hz z hypothesis_z).2) hT
  have hq_exists : bounded_bivariate_polynomial Q n :=
    ⟨(natDegree_le_of_dvd hQP hP.ne_zero).trans hd.1, divisor_coeff_degree_bound hQP hP.ne_zero hd.2⟩
  have h_eventually_eq : bounded_height_rational_points Q J (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) := fun z hypothesis_z => by
    rw [Finset.mem_filter] at hypothesis_z
    exact ⟨(hz z hypothesis_z.1).1, hypothesis_z.2⟩
  exact subset_bound_extension j_squared_eq_neg_one (from_polynomial_data branch submodule_order_ge main_result_15 fraction ramification_case_2 approx_and_divis common hG.1 high
    lift_implies_diophantine_counting_height_bounds lift_preserves_property_diophantine_counting_height_bounds_3 polynomial count_unit_absolute_values cubic_factorization left_kernel_of_one_minus_eps h_witness_exists hQi hq_exists h_eventually_eq) (Finset.filter_subset _ _)
    (hcard.trans (Nat.mul_le_mul_right _ hd.1)) (hG.le (iterate7_linear_bound hG.1 n) (by norm_num))
    (hG.le (iterate6_lower_bound hG.1 n) (by norm_num))

end valuation_height_bounds_4.diophantine_counting_height_bounds
