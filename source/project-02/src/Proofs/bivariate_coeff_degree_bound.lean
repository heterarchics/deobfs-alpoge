import Proofs.step_operator_iteration
import Proofs.house_sum_coefficient_bound

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def coeff_nat_degree_bounded (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : coeff_nat_degree_bounded P a) (hab : a ≤ b) : coeff_nat_degree_bounded P b :=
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
private lemma coeff_nat_degree_bounded_C {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : coeff_nat_degree_bounded (C p) d := fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma constant_poly_has_degree_zero (m : ℕ) : coeff_nat_degree_bounded (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact coeff_nat_degree_bounded_C (natDegree_natCast m).le

omit [NumberField K] in
private lemma coeff_derivative_of_bivariate (P : (𝓞 K)[X][X]) (i : ℕ) : (partial_derivative_wrt_second_var P).coeff i = derivative (P.coeff i) := by
  rw [partial_derivative_wrt_second_var, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma natDegree_derivative_le_2 (P : (𝓞 K)[X][X]) : (partial_derivative_wrt_second_var P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_derivative_of_bivariate, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.partial_derivative_wrt_second_var {P : (𝓞 K)[X][X]} {d : ℕ} (h : coeff_nat_degree_bounded P d) : coeff_nat_degree_bounded (partial_derivative_wrt_second_var P) d := fun i => by
  rw [coeff_derivative_of_bivariate]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma coeff_nat_degree_bounded.bounded_complexity_derivative {P : (𝓞 K)[X][X]} {d : ℕ} (h : coeff_nat_degree_bounded P d) :
    coeff_nat_degree_bounded (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma derivative_of_constant_embedding (p : (𝓞 K)[X]) : partial_derivative_wrt_second_var (C p) = C (derivative p) := by
  rw [partial_derivative_wrt_second_var, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem degree_bound_of_main_operator (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (step_operator M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((step_operator M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have h_ne_zero_right : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have r_nonneg : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR h_ne_zero_right r_nonneg hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * partial_derivative_wrt_second_var A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((natDegree_derivative_le_2 A).trans hA)).trans (by omega)
    have t2 : (partial_derivative_wrt_second_var M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le ((natDegree_derivative_le_2 M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le) hA).trans
        (by omega)
    have symplectic_action_implies_matrix_en : (C M.Δ * partial_derivative_wrt_second_var A - partial_derivative_wrt_second_var M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) bound_on_bind_one_pow_lie_lattice_entry_bounds)
    unfold step_operator
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        symplectic_action_implies_matrix_en).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
        (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have h_a_double_prime : coeff_nat_degree_bounded A n := hA'
    have hgi : coeff_nat_degree_bounded (partial_derivative_wrt_second_var M.g) (2 * D) := coeff_nat_degree_bounded.partial_derivative_wrt_second_var fun i => (hg.2 i).1
    have hBi : coeff_nat_degree_bounded M.B (2 * D) := fun i => (hB.2 i).1
    have h_ev_eq_2 : coeff_nat_degree_bounded (C M.R) (2 * D) := coeff_nat_degree_bounded_C r_nonneg
    have coeff_bound_4 : coeff_nat_degree_bounded (C M.Δ) (2 * D) := coeff_nat_degree_bounded_C h_ne_zero_right
    have h_coeff_bound_10 : coeff_nat_degree_bounded (C (derivative M.R)) (2 * D) :=
      coeff_nat_degree_bounded_C ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans r_nonneg))
    have h_coeff_degree_bound : coeff_nat_degree_bounded (C (derivative M.Δ)) (2 * D) :=
      coeff_nat_degree_bounded_C ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h_ne_zero_right))
    have hX : coeff_nat_degree_bounded (C M.Δ * partial_derivative_wrt_second_var A - partial_derivative_wrt_second_var M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((coeff_bound_4.mul h_a_double_prime.partial_derivative_wrt_second_var).mono (by omega)).sub_2 (((hgi.mul hBi).mul h_a_double_prime.bounded_complexity_derivative).mono (by omega))).sub_2
        ((((constant_poly_has_degree_zero _).mul h_coeff_degree_bound).mul h_a_double_prime).mono (by omega))
    have hK : coeff_nat_degree_bounded (step_operator M e c k A) (n + 6 * D) :=
      ((((constant_poly_has_degree_zero e).mul h_ev_eq_2).mul hX).mono (by omega)).add
        (((((constant_poly_has_degree_zero c).mul h_coeff_bound_10).mul coeff_bound_4).mul h_a_double_prime).mono (by omega))
    exact hK j

private lemma norm_of_nat_le_self_height_bound_transcendence (m : ℕ) : total_house (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [total_house]
  | succ m ih =>
    have h1 : total_house (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using house_pow_le_max_one_pow (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (iterated_house_add_le _ _).trans (add_le_add ih h1)

private lemma gauss_norm_neg_poly (P : (𝓞 K)[X][X]) : total_house (-P) = total_house P := by
  simp [total_house, house]

private lemma house_sub_le_add_height_bound_transcendence (P Q : (𝓞 K)[X][X]) : total_house (P - Q) ≤ total_house P + total_house Q := by
  rw [sub_eq_add_neg, ← gauss_norm_neg_poly Q]
  exact iterated_house_add_le _ _

private lemma norm_derivative_constant_bound {p : (𝓞 K)[X]} {m : ℕ} (h : field_extension_data (C p) m Λ) :
    total_house (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← derivative_of_constant_embedding]
  exact (house_coeff_derivative_sum_le (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (house_le_poly_exp h) (Nat.cast_nonneg _))

theorem norm_bound_main_operator (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ) (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    total_house (step_operator M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * total_house A := by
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
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ {P : (𝓞 K)[X][X]}, field_extension_data P (2 * δ ^ 3) Λ → total_house P ≤ Q := fun h => by
    have := house_le_poly_exp h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have house_bound_5 : ∀ {p : (𝓞 K)[X]}, field_extension_data (C p) (2 * δ ^ 3) Λ → total_house (C (derivative p)) ≤ 2 * d ^ 3 * Q :=
    fun h => by
      have := norm_derivative_constant_bound h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := iterated_house_nonneg A
  have h_block_diag_support := log_height_upper_bound_height_bounds_and_monotonicity hR
  have h_norm_bound_14 := log_height_upper_bound_height_bounds_and_monotonicity hΔ
  have le_power_sum_bound := log_height_upper_bound_height_bounds_and_monotonicity hB
  have h_result_39 := house_bound_5 hR
  have h_delta_2 := house_bound_5 hΔ
  have house_bound_4 : total_house (partial_derivative_wrt_second_var M.g) ≤ 2 * d ^ 3 * Q := by
    have := (house_coeff_derivative_sum_le M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (log_height_upper_bound_height_bounds_and_monotonicity hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have prime_eval_at_point : total_house (partial_derivative_wrt_second_var A) ≤ n * total_house A := house_coeff_derivative_sum_le A n hA'
  have h_deriv_house_bound : total_house (derivative A) ≤ n * total_house A :=
    (house_derivative_le_degree_mul_house A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : total_house (e : (𝓞 K)[X][X]) ≤ d := (norm_of_nat_le_self_height_bound_transcendence e).trans (by rw [hd]; exact_mod_cast he)
  have span_2 : total_house (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 := (norm_of_nat_le_self_height_bound_transcendence c).trans (by rw [hd]; exact_mod_cast hc)
  have make_tuple : total_house ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (norm_of_nat_le_self_height_bound_transcendence _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have ball_norm_equivalence : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := iterated_house_nonneg (K := K)
  have step : total_house (step_operator M e c k A) ≤ total_house (e : (𝓞 K)[X][X]) * total_house (C M.R) *
      (total_house (C M.Δ) * total_house (partial_derivative_wrt_second_var A) + total_house (partial_derivative_wrt_second_var M.g) * total_house M.B * total_house (derivative A) +
        total_house ((k + 1 : ℕ) : (𝓞 K)[X][X]) * total_house (C (derivative M.Δ)) * total_house A) +
      total_house (c : (𝓞 K)[X][X]) * total_house (C (derivative M.R)) * total_house (C M.Δ) * total_house A := by
    unfold step_operator
    refine (iterated_house_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (house_norm_mul_le_root_height_bounds_3 _ _).trans (mul_le_mul (house_norm_mul_le_root_height_bounds_3 _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (house_sub_le_add_height_bound_transcendence _ _).trans (add_le_add ((house_sub_le_add_height_bound_transcendence _ _).trans (add_le_add
        (house_norm_mul_le_root_height_bounds_3 _ _) ((house_norm_mul_le_root_height_bounds_3 _ _).trans (mul_le_mul_of_nonneg_right (house_norm_mul_le_root_height_bounds_3 _ _)
        (hs _))))) ((house_norm_mul_le_root_height_bounds_3 _ _).trans (mul_le_mul_of_nonneg_right (house_norm_mul_le_root_height_bounds_3 _ _) (hs _))))
    · exact (house_norm_mul_le_root_height_bounds_3 _ _).trans (mul_le_mul_of_nonneg_right ((house_norm_mul_le_root_height_bounds_3 _ _).trans
        (mul_le_mul_of_nonneg_right (house_norm_mul_le_root_height_bounds_3 _ _) (hs _))) (hs _))
  have second_order_expansion_identity_derivation_extension : total_house (step_operator M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * total_house A := by
    have h_log_height_nonneg_2 : 0 ≤ Q := zero_le_one.trans h_q_plus_one_bound
    have h_taylor_eq := mul_le_mul be h_block_diag_support (hs _) moller_character_formula
    have hX1 := mul_le_mul h_norm_bound_14 prime_eval_at_point (hs _) h_log_height_nonneg_2
    have hX2 := mul_le_mul (mul_le_mul house_bound_4 le_power_sum_bound (hs _) (by positivity)) h_deriv_house_bound (hs _) (by positivity)
    have h_x_cubed_le := mul_le_mul_of_nonneg_right (mul_le_mul make_tuple h_delta_2 (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul span_2 h_result_39 (hs _) (by positivity)) h_norm_bound_14 (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add (mul_le_mul h_taylor_eq (add_le_add (add_le_add hX1 hX2) h_x_cubed_le)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _)) (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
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
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact second_order_expansion_identity_derivation_extension.trans (mul_le_mul_of_nonneg_right (key.trans graded_eigenvector_fixed) ha)

end bounded_height_framework.height_bound_transcendence
