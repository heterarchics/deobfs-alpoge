module
public import Proofs.normalized_log_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField diophantine_approximation_height_bounds Finset
open height_bounds_and_valuations_2
namespace height_bounds_and_valuations_2

section congruence_modulus_condition
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, fiber_product_construction⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, fiber_product_construction⟩

theorem approximation_trivial_base_case (t y : K) (c : F) : homogeneous_eval_membership_relation F t y 0 (ht c) (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_,
    by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_C]
      split_ifs
      · exact le_rfl
      · simp [height_nonneg_height_reduction_main_theorem]
    · simp [height_nonneg_height_reduction_main_theorem]
  · rw [coeff_one]
    split_ifs <;> simp [height_nonneg_height_reduction_main_theorem]

theorem identity_height_bound (t y : K) : homogeneous_eval_membership_relation F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · rw [coeff_one]
    split_ifs <;> simp

theorem polynomial_height_bound_height_bounds_and_valuations_2 {F : Type} [Field F] [NumberField F] (n : ℕ) {p : F[X]}
    {derivation_height_bounds_2 : ℝ} (h : ∀ j, ht (p.coeff j) ≤ derivation_height_bounds_2) : polynomial_height_height_bounds_and_valuations_2 n p ≤ (n + 1) * derivation_height_bounds_2 := by
  refine (polynomial_height_le_sum_coeff_heights n p).trans ?_
  calc ∑ i : Fin (n + 1), ht (p.coeff i) ≤ ∑ _i : Fin (n + 1), derivation_height_bounds_2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (n + 1) * derivation_height_bounds_2 := by simp

theorem log_product_bound_height_bounds_and_valuations_2 {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    Real.log ((a * b : ℕ)) ≤ 2 * Real.log (L : ℕ) := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg L
    linarith
  · have h2 : a * b ≤ L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul ha hb
    have h3 : Real.log ((L : ℝ) ^ 2) = 2 * Real.log (L : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← h3]
    apply Real.log_le_log (by exact_mod_cast h)
    exact_mod_cast h2

theorem height_inequality_pair {c g H Hc option_bool_fin_pair_type : ℝ} (hc : 0 ≤ c) (hg : 1 ≤ g) (hH : 0 ≤ H)
    (h_continuous_on : 0 ≤ Hc) (hL : 0 ≤ option_bool_fin_pair_type) :
    2 * Hc + (c * ((g + 1) * H) + c * (2 * option_bool_fin_pair_type)) + 2 * option_bool_fin_pair_type ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * option_bool_fin_pair_type) ∧
      c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * option_bool_fin_pair_type)) + c * (2 * option_bool_fin_pair_type) ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * option_bool_fin_pair_type) := by
  have hcg : 0 ≤ c * g := mul_nonneg hc (by linarith)
  have g_le_poly_bound : 0 ≤ (g + 1) * H := mul_nonneg (by linarith) hH
  constructor
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * option_bool_fin_pair_type) -
        (2 * Hc + (c * ((g + 1) * H) + c * (2 * option_bool_fin_pair_type)) + 2 * option_bool_fin_pair_type) =
        Hc * (c * g + c + (g - 1)) + (g + 1) * H * (c ^ 2 + c + 1) + 2 * (c + 1) ^ 2 * option_bool_fin_pair_type := by
      ring
    have t1 : 0 ≤ Hc * (c * g + c + (g - 1)) := mul_nonneg h_continuous_on (by linarith)
    have t2 : 0 ≤ (g + 1) * H * (c ^ 2 + c + 1) :=
      mul_nonneg g_le_poly_bound (add_nonneg (add_nonneg (sq_nonneg c) hc) zero_le_one)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : 0 ≤ 2 * (c + 1) ^ 2 * option_bool_fin_pair_type := mul_nonneg (by positivity) hL
    linarith
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * option_bool_fin_pair_type) -
        (c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * option_bool_fin_pair_type)) + c * (2 * option_bool_fin_pair_type)) =
        (g + 1) * Hc + (c + 1) * ((g + 1) * H) + 4 * option_bool_fin_pair_type := by
      ring
    have t1 : 0 ≤ (g + 1) * Hc := mul_nonneg (by linarith) h_continuous_on
    have t2 : 0 ≤ (c + 1) * ((g + 1) * H) := mul_nonneg (by linarith) g_le_poly_bound
    linarith

theorem approximation_linear_combination {ι : Type} [Fintype ι] {t y : K}
    (pred_trace : Transcendental F t) {g : ℕ} (hg : 1 ≤ g) {H Hc : ℝ} (hH : 0 ≤ H) (h_continuous_on : 0 ≤ Hc)
    (f : ι → K) (hf : ∀ l, homogeneous_eval_membership_relation F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (h_nonvanishing_3 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (h_e_eq_zero : E ≠ 0) (hE : E.natDegree ≤ 1)
    (span_eps_eq_span_h : ∀ j, ht (E.coeff j) ≤ Hc) :
    homogeneous_eval_membership_relation F t y ((Fintype.card ι + 2) * g + 1)
      ((Fintype.card ι + 1) * ((g + 1) * (Hc + (Fintype.card ι + 1) * H) +
        2 * (Fintype.card ι + 2) * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))))
      ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  choose A B hB hA h_l1_norm_height h_remaining_5 h_m_bound fiber_product_construction using hf
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → F[X], Q = fun l => ∏ l', if l' = l then (1 : F[X]) else B l' :=
    ⟨_, rfl⟩
  have jacobian_nondegenerate : aeval t E ≠ 0 := fun h => pred_trace ⟨E, h_e_eq_zero, h⟩
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  have q_diagonal_mul_b : ∀ l, Q l * B l = ∏ l', B l' := by
    intro l
    have h1 : B l = ∏ l', if l' = l then B l' else 1 := by simp
    rw [hQ, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l' _ => ?_
    split_ifs with h <;> simp [h]
  have hq_exists : ∀ l, (Q l).natDegree ≤ Fintype.card ι * g := by
    intro l
    rw [hQ]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => by
      split_ifs <;> simp [h_l1_norm_height]).trans (by simp))
  have h_degree_bound_24 : (∏ l', B l').natDegree ≤ Fintype.card ι * g :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => h_l1_norm_height l').trans
      (by simp))
  have h_deg : ∀ i, (∑ l, C (P l * Q l) * A l).coeff i = ∑ l, P l * Q l * (A l).coeff i := by
    intro i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have h_nat_degree_bound_4 : ∀ i l, (P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
    fun i l => natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (hP l) (hq_exists l))) ((hA l).2 i))
  have hpQ : ∀ l, polynomial_height_height_bounds_and_valuations_2 (Fintype.card ι * g) (Q l) ≤ Fintype.card ι * ((g + 1) * H) +
      Fintype.card ι * Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) := by
    intro l
    have h := mahler_inequality_product Finset.univ (fun l' => if l' = l then (1 : F[X]) else B l') g
      (fun l' _ => by split_ifs <;> simp [h_l1_norm_height])
    rw [hcard] at h
    have h2 : ∑ l' ∈ Finset.univ, polynomial_height_height_bounds_and_valuations_2 g (if l' = l then (1 : F[X]) else B l') ≤
        ∑ _l' ∈ (Finset.univ : Finset ι), (g + 1) * H := by
      refine Finset.sum_le_sum fun l' _ => ?_
      split_ifs
      · exact polynomial_height_bound_height_bounds_and_valuations_2 g fun j => by rw [coeff_one]; split_ifs <;> simp [hH]
      · exact polynomial_height_bound_height_bounds_and_valuations_2 g (h_m_bound l')
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    rw [hQ]
    beta_reduce at h ⊢
    linarith
  refine ⟨∑ l, C (P l * Q l) * A l, E * ∏ l, B l,
    mul_ne_zero h_e_eq_zero (Finset.prod_ne_zero_iff.mpr fun l _ => hB l), ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (natDegree_C_mul_le _ _).trans ((hA l).1.trans (by nlinarith))
  · rw [h_deg i]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => (h_nat_degree_bound_4 i l).trans (by nlinarith)
  · exact natDegree_mul_le.trans (by nlinarith)
  · rw [h_deg i]
    have nat_degree_bound_2 : (∑ l, P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => h_nat_degree_bound_4 i l
    have h1 := coeff_le_polynomial_height nat_degree_bound_2 j
    have h2 := mahler_inequality_sum Finset.univ (fun l => P l * Q l * (A l).coeff i)
      (g + Fintype.card ι * g + g)
    rw [hcard] at h2
    have h_indicator_sum := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have lambda_slope : Real.log (((g + Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_product_bound_height_bounds_and_valuations_2 (by nlinarith) (by nlinarith)
    have h_lin_indep_4 : Real.log (((g + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_product_bound_height_bounds_and_valuations_2 (by nlinarith) (by nlinarith)
    have log_card_bound : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_product_bound_height_bounds_and_valuations_2 (by nlinarith) (by nlinarith)
    have s_eq_lam : Real.log (((g + Fintype.card ι * g + g + 2) * (g + Fintype.card ι * g + g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_product_bound_height_bounds_and_valuations_2 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have log_height_bound_2 : ∀ l, polynomial_height_height_bounds_and_valuations_2 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        (g + 1) * Hc + Fintype.card ι * ((g + 1) * H) + (g + 1) * H +
          (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))) := by
      intro l
      have m1 := polynomial_mul_height_bound (natDegree_mul_le.trans (add_le_add (hP l) (hq_exists l)))
        ((hA l).2 i)
      have double_poly_map := polynomial_mul_height_bound (hP l) (hq_exists l)
      have q := hpQ l
      have p1 := polynomial_height_bound_height_bounds_and_valuations_2 g (h_nonvanishing_3 l)
      have a1 := polynomial_height_bound_height_bounds_and_valuations_2 g (fun j => h_remaining_5 l i j)
      have mul_le_mul_left_2 := mul_le_mul_of_nonneg_left log_card_bound hc0
      linarith
    have hs : ∑ l ∈ Finset.univ, polynomial_height_height_bounds_and_valuations_2 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        ∑ _l ∈ (Finset.univ : Finset ι), ((g + 1) * Hc + Fintype.card ι * ((g + 1) * H) +
          (g + 1) * H + (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)))) :=
      Finset.sum_le_sum fun l _ => log_height_bound_2 l
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
    have mul_lambda_le := mul_le_mul_of_nonneg_left s_eq_lam hc0
    have hb := (height_inequality_pair (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH h_continuous_on h_indicator_sum).2
    linarith
  · have hN : (E * ∏ l', B l').natDegree ≤ 1 + Fintype.card ι * g :=
      natDegree_mul_le.trans (add_le_add hE h_degree_bound_24)
    have h1 := coeff_le_polynomial_height hN j
    have h2 := polynomial_mul_height_bound hE h_degree_bound_24
    have h3 := mahler_inequality_product Finset.univ B g (fun l _ => h_l1_norm_height l)
    rw [hcard] at h3
    have h4 : ∑ l ∈ Finset.univ, polynomial_height_height_bounds_and_valuations_2 g (B l) ≤ ∑ _l ∈ (Finset.univ : Finset ι), (g + 1) * H :=
      Finset.sum_le_sum fun l _ => polynomial_height_bound_height_bounds_and_valuations_2 g (h_m_bound l)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h4
    have h5 := polynomial_height_bound_height_bounds_and_valuations_2 1 span_eps_eq_span_h
    norm_num at h5
    have h_indicator_sum := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have l1 : Real.log (((1 + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_product_bound_height_bounds_and_valuations_2 (by nlinarith) (by nlinarith)
    have q_times_H1_times_exp_le_H1_pi : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_product_bound_height_bounds_and_valuations_2 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have H1_pi_plus_terms_le_exp_T := mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi hc0
    have hb := (height_inequality_pair (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH h_continuous_on h_indicator_sum).1
    linarith
  · have key : ∀ l, aeval t (P l * Q l) * (aeval t (B l) * f l) =
        aeval t (∏ l', B l') * (aeval t (P l) * f l) := by
      intro l
      rw [← q_diagonal_mul_b l]
      simp only [map_mul]
      ring
    rw [eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C]
    simp only [← fiber_product_construction]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [key]
    rw [← Finset.mul_sum, map_mul]
    field_simp

theorem height_bound_X_times_polynomial {F : Type} [Field F] [NumberField F] {p : F[X]} {H : ℝ}
    (hH : 0 ≤ H) (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) : ht ((X * p).coeff j) ≤ H := by
  cases j with
  | zero => simpa [coeff_X_mul_zero] using hH
  | succ n => rw [coeff_X_mul]; exact hp n

theorem height_bound_degree_one_product {F : Type} [Field F] [NumberField F] {E p : F[X]}
    {H matrix_degree_bounds_and_growth : ℝ} (hH : 0 ≤ H) (hE : E.natDegree ≤ 1) (span_eps_eq_span_h : ∀ j, ht (E.coeff j) ≤ matrix_degree_bounds_and_growth)
    (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) :
    ht ((E * p).coeff j) ≤ 2 * (H + matrix_degree_bounds_and_growth) + Real.log 2 := by
  have sorted_enumeration_tail := Polynomial.eq_X_add_C_of_natDegree_le_one hE
  have h2 : (C (E.coeff 1) * X + C (E.coeff 0)) * p = C (E.coeff 1) * (X * p) + C (E.coeff 0) * p := by
    ring
  rw [sorted_enumeration_tail, h2, coeff_add, coeff_C_mul, coeff_C_mul]
  have h3 := ht_add_le_valuation_height_bounds_5 (E.coeff 1 * (X * p).coeff j) (E.coeff 0 * p.coeff j)
  have h4 := ht_mul_le_valuation_height_bounds_5 (E.coeff 1) ((X * p).coeff j)
  have h5 := ht_mul_le_valuation_height_bounds_5 (E.coeff 0) (p.coeff j)
  have reduction_coordinate_height_dichotomy := height_bound_X_times_polynomial hH hp j
  linarith [span_eps_eq_span_h 0, span_eps_eq_span_h 1, hp j]

theorem approximation_scalar_multiple_quotient {t y f₀ : K} (pred_trace : Transcendental F t) {g : ℕ} {H matrix_degree_bounds_and_growth : ℝ}
    (hH : 0 ≤ H) (h_nonneg_11 : 0 ≤ matrix_degree_bounds_and_growth) (hf : homogeneous_eval_membership_relation F t y g H f₀) (c : F) (E : F[X]) (h_e_eq_zero : E ≠ 0)
    (hE : E.natDegree ≤ 1) (span_eps_eq_span_h : ∀ j, ht (E.coeff j) ≤ matrix_degree_bounds_and_growth) :
    homogeneous_eval_membership_relation F t y (g + 1) (2 * (H + matrix_degree_bounds_and_growth) + ht c + Real.log 2) (algebraMap F K c * f₀ / aeval t E) := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, fiber_product_construction⟩ := hf
  have jacobian_nondegenerate : aeval t E ≠ 0 := fun h => pred_trace ⟨E, h_e_eq_zero, h⟩
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := height_nonneg_height_reduction_main_theorem c
  refine ⟨C (C c) * A, E * B, mul_ne_zero h_e_eq_zero hB, ⟨?_, fun i => ?_⟩, ?_, fun i j => ?_,
    fun j => ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (Nat.le_succ g))
  · rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((hA.2 i).trans (Nat.le_succ _))
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_C_mul, coeff_C_mul]
    have := ht_mul_le_valuation_height_bounds_5 c ((A.coeff i).coeff j)
    linarith [h_remaining_5 i j]
  · have := height_bound_degree_one_product hH hE span_eps_eq_span_h h_m_bound j
    linarith
  · rw [eval₂_mul, eval₂_C, ← fiber_product_construction, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    field_simp

end congruence_modulus_condition

end height_bounds_and_valuations_2
end valuation_height_bounds_4.heights_valuations_kahler
