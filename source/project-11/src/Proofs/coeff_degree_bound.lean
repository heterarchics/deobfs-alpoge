import Proofs.iterate_step_operator
import Proofs.coefficient_sum_house_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def coeff_nat_degree_bounded (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : coeff_nat_degree_bounded P a) (hab : a ≤ b) :
    coeff_nat_degree_bounded P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : coeff_nat_degree_bounded P a) (hQ : coeff_nat_degree_bounded Q b) :
    coeff_nat_degree_bounded (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.sub_2 {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : coeff_nat_degree_bounded P d) (hQ : coeff_nat_degree_bounded Q d) :
    coeff_nat_degree_bounded (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : coeff_nat_degree_bounded P d) (hQ : coeff_nat_degree_bounded Q d) :
    coeff_nat_degree_bounded (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma pred_of_natDegree_le {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : coeff_nat_degree_bounded (C p) d :=
    fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma constant_poly_has_degree_zero (m : ℕ) : coeff_nat_degree_bounded (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact pred_of_natDegree_le (natDegree_natCast m).le

omit [NumberField K] in
private lemma coeff_derivative_house_gauss_norm_bounds (P : (𝓞 K)[X][X]) (i : ℕ) : (pred_preserved_by_derivative P).coeff i =
    derivative (P.coeff i) := by
  rw [pred_preserved_by_derivative, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma natDegree_derivative_le_2 (P : (𝓞 K)[X][X]) : (pred_preserved_by_derivative P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_derivative_house_gauss_norm_bounds, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.pred_preserved_by_derivative {P : (𝓞 K)[X][X]} {d : ℕ} (h : coeff_nat_degree_bounded P d) : coeff_nat_degree_bounded (pred_preserved_by_derivative P) d :=
    fun i => by
  rw [coeff_derivative_house_gauss_norm_bounds]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.derivative_preserves {P : (𝓞 K)[X][X]} {d : ℕ} (h : coeff_nat_degree_bounded P d) :
    coeff_nat_degree_bounded (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma derivative_of_constant_embedding (p : (𝓞 K)[X]) : pred_preserved_by_derivative (C p) = C (derivative p) := by
  rw [pred_preserved_by_derivative, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem natDegree_bound_house_gauss_norm_bounds (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (operator_on_polynomial_ring M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((operator_on_polynomial_ring M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have h_ne_zero_right : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have r_nonneg : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR h_ne_zero_right r_nonneg hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * pred_preserved_by_derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((natDegree_derivative_le_2 A).trans hA)).trans
          (by omega)
    have t2 : (pred_preserved_by_derivative M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          ((natDegree_derivative_le_2 M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have symplectic_action_implies_matrix_en : (C M.Δ * pred_preserved_by_derivative A - pred_preserved_by_derivative M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) bound_on_bind_one_pow_lie_lattice_entry_bounds)
    unfold operator_on_polynomial_ring
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
          (natDegree_C _).le) symplectic_action_implies_matrix_en).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have h_a_double_prime : coeff_nat_degree_bounded A n := hA'
    have hgi : coeff_nat_degree_bounded (pred_preserved_by_derivative M.g) (2 * D) := coeff_nat_degree_bounded.pred_preserved_by_derivative fun i => (hg.2 i).1
    have hBi : coeff_nat_degree_bounded M.B (2 * D) := fun i => (hB.2 i).1
    have h_ev_eq_2 : coeff_nat_degree_bounded (C M.R) (2 * D) := pred_of_natDegree_le r_nonneg
    have coeff_bound_2 : coeff_nat_degree_bounded (C M.Δ) (2 * D) := pred_of_natDegree_le h_ne_zero_right
    have h_coeff_bound_7 : coeff_nat_degree_bounded (C (derivative M.R)) (2 * D) :=
      pred_of_natDegree_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans r_nonneg))
    have h_coeff_degree_bound : coeff_nat_degree_bounded (C (derivative M.Δ)) (2 * D) :=
      pred_of_natDegree_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h_ne_zero_right))
    have hX : coeff_nat_degree_bounded (C M.Δ * pred_preserved_by_derivative A - pred_preserved_by_derivative M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((coeff_bound_2.mul h_a_double_prime.pred_preserved_by_derivative).mono (by omega)).sub_2
          (((hgi.mul hBi).mul h_a_double_prime.derivative_preserves).mono (by omega))).sub_2
        ((((constant_poly_has_degree_zero _).mul h_coeff_degree_bound).mul h_a_double_prime).mono (by omega))
    have hK : coeff_nat_degree_bounded (operator_on_polynomial_ring M e c k A) (n + 6 * D) :=
      ((((constant_poly_has_degree_zero e).mul h_ev_eq_2).mul hX).mono (by omega)).add
        (((((constant_poly_has_degree_zero c).mul h_coeff_bound_7).mul coeff_bound_2).mul h_a_double_prime).mono (by omega))
    exact hK j

private lemma norm_of_nat_le_self_height_bound_transcendence (m : ℕ) : house_sum_bivariate_poly (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [house_sum_bivariate_poly]
  | succ m ih =>
    have h1 : house_sum_bivariate_poly (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using house_sum_pow_le (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (iterated_house_add_le _ _).trans (add_le_add ih h1)

private lemma gauss_norm_neg_poly (P : (𝓞 K)[X][X]) : house_sum_bivariate_poly (-P) = house_sum_bivariate_poly P := by
  simp [house_sum_bivariate_poly, house]

private lemma norm_sub_triangle_height_bound_transcendence (P Q : (𝓞 K)[X][X]) : house_sum_bivariate_poly (P - Q) ≤ house_sum_bivariate_poly P + house_sum_bivariate_poly Q := by
  rw [sub_eq_add_neg, ← gauss_norm_neg_poly Q]
  exact iterated_house_add_le _ _

private lemma norm_derivative_constant_bound {p : (𝓞 K)[X]} {m : ℕ} (h : poly_bounded_predicate (C p) m Λ) :
    house_sum_bivariate_poly (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← derivative_of_constant_embedding]
  exact (house_coeff_derivative_sum_le (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (house_bound_polynomial_total h) (Nat.cast_nonneg _))

theorem height_bound_house_gauss_norm_bounds (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ)
    (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    house_sum_bivariate_poly (operator_on_polynomial_ring M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * house_sum_bivariate_poly A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have moller_column_decomposition : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have moller_character_formula : 0 ≤ d := zero_le_one.trans moller_column_decomposition
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have h_q_plus_one_bound : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) moller_column_decomposition]))
      (Real.one_le_exp hΛ)
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ {P : (𝓞 K)[X][X]}, poly_bounded_predicate P (2 * δ ^ 3) Λ → house_sum_bivariate_poly P ≤ Q := fun h => by
    have := house_bound_polynomial_total h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have house_bound_5 : ∀ {p : (𝓞 K)[X]}, poly_bounded_predicate (C p) (2 * δ ^ 3) Λ → house_sum_bivariate_poly (C (derivative p)) ≤
      2 * d ^ 3 * Q :=
    fun h => by
      have := norm_derivative_constant_bound h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := iterated_house_nonneg A
  have h_block_diag_support := log_height_upper_bound_height_bounds_and_monotonicity hR
  have h_norm_bound_7 := log_height_upper_bound_height_bounds_and_monotonicity hΔ
  have le_power_sum_bound := log_height_upper_bound_height_bounds_and_monotonicity hB
  have h_result_7 := house_bound_5 hR
  have h_delta := house_bound_5 hΔ
  have house_bound_4 : house_sum_bivariate_poly (pred_preserved_by_derivative M.g) ≤ 2 * d ^ 3 * Q := by
    have := (house_coeff_derivative_sum_le M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (log_height_upper_bound_height_bounds_and_monotonicity hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have local_weight_at_prime : house_sum_bivariate_poly (pred_preserved_by_derivative A) ≤ n * house_sum_bivariate_poly A := house_coeff_derivative_sum_le A n hA'
  have h_deriv_house_bound : house_sum_bivariate_poly (derivative A) ≤ n * house_sum_bivariate_poly A :=
    (house_derivative_le_degree_mul_house A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : house_sum_bivariate_poly (e : (𝓞 K)[X][X]) ≤ d :=
    (norm_of_nat_le_self_height_bound_transcendence e).trans (by rw [hd]; exact_mod_cast he)
  have span_2 : house_sum_bivariate_poly (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (norm_of_nat_le_self_height_bound_transcendence c).trans (by rw [hd]; exact_mod_cast hc)
  have make_tuple : house_sum_bivariate_poly ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (norm_of_nat_le_self_height_bound_transcendence _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have ball_norm_equivalence : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := iterated_house_nonneg (K := K)
  have step : house_sum_bivariate_poly (operator_on_polynomial_ring M e c k A) ≤ house_sum_bivariate_poly (e : (𝓞 K)[X][X]) * house_sum_bivariate_poly (C M.R) *
      (house_sum_bivariate_poly (C M.Δ) * house_sum_bivariate_poly (pred_preserved_by_derivative A) + house_sum_bivariate_poly (pred_preserved_by_derivative M.g) * house_sum_bivariate_poly M.B * house_sum_bivariate_poly
          (derivative A) +
        house_sum_bivariate_poly ((k + 1 : ℕ) : (𝓞 K)[X][X]) * house_sum_bivariate_poly (C (derivative M.Δ)) * house_sum_bivariate_poly A) +
      house_sum_bivariate_poly (c : (𝓞 K)[X][X]) * house_sum_bivariate_poly (C (derivative M.R)) * house_sum_bivariate_poly
          (C M.Δ) * house_sum_bivariate_poly A := by
    unfold operator_on_polynomial_ring
    refine (iterated_house_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (house_mul_le_mul_height_bound_transcendence _ _).trans (mul_le_mul (house_mul_le_mul_height_bound_transcendence _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (norm_sub_triangle_height_bound_transcendence _ _).trans (add_le_add ((norm_sub_triangle_height_bound_transcendence _ _).trans (add_le_add
        (house_mul_le_mul_height_bound_transcendence _ _) ((house_mul_le_mul_height_bound_transcendence _ _).trans
            (mul_le_mul_of_nonneg_right (house_mul_le_mul_height_bound_transcendence _ _)
        (hs _))))) ((house_mul_le_mul_height_bound_transcendence _ _).trans
            (mul_le_mul_of_nonneg_right (house_mul_le_mul_height_bound_transcendence _ _) (hs _))))
    · exact (house_mul_le_mul_height_bound_transcendence _ _).trans (mul_le_mul_of_nonneg_right ((house_mul_le_mul_height_bound_transcendence _ _).trans
        (mul_le_mul_of_nonneg_right (house_mul_le_mul_height_bound_transcendence _ _) (hs _))) (hs _))
  have second_order_expansion_identity_derivation_extension : house_sum_bivariate_poly (operator_on_polynomial_ring M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * house_sum_bivariate_poly A := by
    have h_log_height_nonneg_2 : 0 ≤ Q := zero_le_one.trans h_q_plus_one_bound
    have h_taylor_eq := mul_le_mul be h_block_diag_support (hs _) moller_character_formula
    have hX1 := mul_le_mul h_norm_bound_7 local_weight_at_prime (hs _) h_log_height_nonneg_2
    have hX2 := mul_le_mul (mul_le_mul house_bound_4 le_power_sum_bound (hs _) (by positivity)) h_deriv_house_bound (hs _) (by positivity)
    have h_x_cubed_le := mul_le_mul_of_nonneg_right (mul_le_mul make_tuple h_delta (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul span_2 h_result_7 (hs _) (by positivity)) h_norm_bound_7 (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul h_taylor_eq (add_le_add (add_le_add hX1 hX2) h_x_cubed_le)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
        (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have key : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have h_log_height_nonneg_2 : 0 ≤ Q := zero_le_one.trans h_q_plus_one_bound
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ moller_column_decomposition (by norm_num))
      (pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ moller_column_decomposition (by norm_num))
      (pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)) (by positivity) (by positivity)
    have parametric_hypotheses_imply_cardinality_bound : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ moller_column_decomposition (by norm_num))
      (pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)) (by positivity) (by positivity)
    have pair_four_eq_and := mul_le_mul_of_nonneg_left ball_norm_equivalence (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have pair_five_eq_ex := mul_le_mul_of_nonneg_left ball_norm_equivalence (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, pair_five_eq_ex]
  have graded_eigenvector_fixed : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) moller_column_decomposition]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have exp_nilpotent_intertiner : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have house_pow_le_pow_house : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
      calc 37908 * d ^ 30 ≤ 2 ^ 70 * d ^ 30 := by gcongr; norm_num
        _ ≤ (d + 1) ^ 70 * (d + 1) ^ 30 := by gcongr <;> linarith
        _ = (d + 1) ^ 100 := by ring
        _ ≤ Real.exp d ^ 100 := by gcongr
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by
          rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact second_order_expansion_identity_derivation_extension.trans (mul_le_mul_of_nonneg_right (key.trans graded_eigenvector_fixed) ha)

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
