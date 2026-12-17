import Mathlib
import Proofs.derivation_transcendence
import Proofs.modified_cross_product

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.polynomial_coefficient_identities

open Polynomial

noncomputable section

section Coeff

variable {sum_lo_sq_times : Type} [Field sum_lo_sq_times]

theorem coeff_X2_derivative_identity (G : (sum_lo_sq_times[X])[X]) (i : ℕ) :
    ((X : (sum_lo_sq_times[X])[X]) ^ 2 * derivative G).coeff i = ((i : sum_lo_sq_times[X]) - 1) * (X * G).coeff i := by
  rcases i with _ | _ | j
  · rw [coeff_X_pow_mul', if_neg (by omega), coeff_X_mul_zero]; simp
  · rw [coeff_X_pow_mul', if_neg (by omega)]; simp
  · rw [coeff_X_pow_mul', if_pos (by omega), coeff_X_mul, coeff_derivative]
    push_cast; ring_nf

theorem coeff_w_operator_decomposition (G : (sum_lo_sq_times[X])[X]) (i : ℕ) :
    (isogeny_rational_function G).coeff i = 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (G.coeff (i + 1) * ((i : sum_lo_sq_times[X]) + 1)) - ((i : sum_lo_sq_times[X]) - 1) * (X * G).coeff i := by
  rw [isogeny_rational_function, coeff_sub, coeff_C_mul, formal_derivative_coefficientwise_coeff, add_mul, coeff_add, coeff_C_mul, coeff_derivative,
    coeff_X2_derivative_identity]
  ring

theorem coeff_linear_polynomial_times_G (G : (sum_lo_sq_times[X])[X]) (b c : sum_lo_sq_times[X]) (i : ℕ) :
    ((C b - C c * X) * G).coeff i = b * G.coeff i - c * (X * G).coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]

end Coeff

section set_indicator_representation

variable {sum_lo_sq_times K : Type} [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]

theorem w_operator_factorization_under_vanishing (l r : K) (G : (sum_lo_sq_times[X])[X]) (hG : G ≠ 0) (aeval_height_bound_height_valuation_bounds : ev l r G = 0)
    (hm1 : 1 ≤ G.natDegree)
    (exists_orthogonal_nilpotent_element : ∀ H : (sum_lo_sq_times[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0)
    (hprim : ∀ c : sum_lo_sq_times[X], C c ∣ G → IsUnit c) (hL : ev l r (isogeny_rational_function G) = 0) :
    ∃ b : sum_lo_sq_times[X], isogeny_rational_function G = (C b - C (G.natDegree : sum_lo_sq_times[X]) * X) * G := by
  set m := G.natDegree with hm
  set g := G.leadingCoeff with hg
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set H := isogeny_rational_function G + C (m : sum_lo_sq_times[X]) * X * G with hH
  have h_continuous_on : ∀ i, m < i → H.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hH, coeff_add, coeff_w_operator_decomposition, show C (m : sum_lo_sq_times[X]) * X * G = C (m : sum_lo_sq_times[X]) * (X * G) by ring,
      coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 + 1 by omega)]
    by_cases hj : j = m
    · subst hj; simp only [derivative_zero, mul_zero, zero_mul, sub_zero]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show m < j by omega)]; simp
  have h_diff_on_ball_5 : H.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr h_continuous_on
  have h_ev_zero : ev l r H = 0 := by
    rw [hH, ev_add_tree_pullback_submodule, ev_mul_approximation, ev_mul_approximation, hL, aeval_height_bound_height_valuation_bounds]; simp
  set H' := C g * H - C (H.coeff m) * G with h_apply_9
  have h_eval_zero_7 : ev l r H' = 0 := by
    rw [h_apply_9, map_evaluation_lemma, ev_mul_approximation, ev_mul_approximation, h_ev_zero, aeval_height_bound_height_valuation_bounds]; simp
  have coeff_vanishes : ∀ i, m - 1 < i → H'.coeff i = 0 := by
    intro i hi
    rw [h_apply_9, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases hasFDeriv_im_of_hasDerivAt : i = m
    · subst hasFDeriv_im_of_hasDerivAt
      have : G.coeff m = g := by rw [hg, hm]; rfl
      rw [this]; ring
    · rw [h_continuous_on i (by omega), coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)]; ring
  have height_pos_x : H' = 0 := exists_orthogonal_nilpotent_element H' h_eval_zero_7 (by
    have := natDegree_le_iff_coeff_eq_zero.mpr coeff_vanishes
    omega)
  have log_height_division_bound : C g ∣ C (H.coeff m) * G := ⟨H, by rw [h_apply_9, sub_eq_zero] at height_pos_x; rw [height_pos_x]⟩
  obtain ⟨b, hb⟩ := gauss_sum_quadratic G hprim g hg0 (H.coeff m) log_height_division_bound
  refine ⟨b, ?_⟩
  have h1 : C g * H = C g * (C b * G) := by
    rw [h_apply_9, sub_eq_zero] at height_pos_x; rw [height_pos_x, hb, C_mul, mul_assoc]
  have h2 : H = C b * G := mul_left_cancel₀ (by simpa using hg0) h1
  rw [hH] at h2
  linear_combination h2

end set_indicator_representation

section Pure

variable {sum_lo_sq_times : Type} [Field sum_lo_sq_times]

theorem computable_add_self (p : sum_lo_sq_times[X]) (n : ℕ) : (2 * X * (X - 1) * derivative p).coeff (n + 1) =
    2 * ((n : sum_lo_sq_times) * p.coeff n - ((n : sum_lo_sq_times) + 1) * p.coeff (n + 1)) := by
  have e : (2 * X * (X - 1) * derivative p : sum_lo_sq_times[X]) =
      C 2 * (X ^ 2 * derivative p) - C 2 * (X * derivative p) := by simp only [map_ofNat]; ring
  rw [e, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
  rcases n with _ | n
  · simp [coeff_derivative]
  · rw [if_pos (by omega), coeff_derivative]
    simp only [show n + 1 + 1 - 2 = n by omega]
    push_cast; ring

theorem coeff_zero_of_two_x_x_minus_one_times_derivative (p : sum_lo_sq_times[X]) : (2 * X * (X - 1) * derivative p).coeff 0 = 0 := by
  simp [mul_coeff_zero]

theorem computable_quadratic_expression (q : sum_lo_sq_times[X]) (n : ℕ) : ((X ^ 2 - X) * q).coeff (n + 1) = (X * q).coeff n - q.coeff n := by
  rw [sub_mul, coeff_sub, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]

theorem coeff_zero_of_x_sq_minus_x_times_q (q : sum_lo_sq_times[X]) : ((X ^ 2 - X) * q).coeff 0 = 0 := by
  simp [mul_coeff_zero]

variable (G : (sum_lo_sq_times[X])[X]) (b : sum_lo_sq_times[X])

theorem coefficient_identity_for_G (h_good_structure_bound : isogeny_rational_function G = (C b - C (G.natDegree : sum_lo_sq_times[X]) * X) * G) (i : ℕ) :
    2 * X * (X - 1) * derivative (G.coeff i) - (X ^ 2 - X) * (C ((i : sum_lo_sq_times) + 1) * G.coeff (i + 1))
      - C ((i : sum_lo_sq_times) - 1) * (X * G).coeff i
      = b * G.coeff i - C (G.natDegree : sum_lo_sq_times) * (X * G).coeff i := by
  have h := congrArg (fun p => p.coeff i) h_good_structure_bound
  simp only [coeff_w_operator_decomposition, coeff_linear_polynomial_times_G] at h
  simp only [map_add, map_sub, map_natCast, map_one]
  linear_combination h

theorem b_eval_root_of_primality (hprim : ∀ c : sum_lo_sq_times[X], C c ∣ G → IsUnit c)
    (h_good_structure_bound : isogeny_rational_function G = (C b - C (G.natDegree : sum_lo_sq_times[X]) * X) * G) (c : sum_lo_sq_times) (hc : c * (c - 1) = 0) :
    b.eval c = 0 := by
  have hex : ∃ i, (G.coeff i).eval c ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    simp only [not_exists, not_not] at cubic_diophantine_bound_for_helper_fn
    have : C (X - C c) ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => dvd_iff_isRoot.mpr (cubic_diophantine_bound_for_helper_fn i))
    exact not_isUnit_X_sub_C c (hprim _ this)
  classical
  obtain ⟨j, hj, h_first_nonzero⟩ : ∃ j, (G.coeff j).eval c ≠ 0 ∧ ∀ i < j, (G.coeff i).eval c = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hxg : ((X * G).coeff j).eval c = 0 := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul]; exact h_first_nonzero j' (by omega)
  have h := congrArg (eval c) (coefficient_identity_for_G G b h_good_structure_bound j)
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_C, eval_one, hxg] at h
  have h3 : b.eval c * (G.coeff j).eval c = 0 := by
    linear_combination (-1 : sum_lo_sq_times) * h + (2 * eval c (derivative (G.coeff j))
      - (((j : sum_lo_sq_times) + 1) * eval c (G.coeff (j + 1)))) * hc
  exact (mul_eq_zero.mp h3).resolve_right hj

end Pure

section h_section_31

variable {sum_lo_sq_times : Type} [Field sum_lo_sq_times] (G : (sum_lo_sq_times[X])[X])

theorem exists_Top_element (hG : G ≠ 0) : ∃ k i₀ : ℕ, (∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) ∧
    G.coeff i₀ ≠ 0 ∧ (G.coeff i₀).natDegree + i₀ = k := by
  obtain ⟨i₀, hi₀, transition_matrix_existence⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    (fun i => (G.coeff i).natDegree + i)
  refine ⟨_, i₀, fun i hi => ?_, mem_support_iff.mp hi₀, transition_matrix_existence.symm⟩
  exact Finset.le_sup (f := fun i => (G.coeff i).natDegree + i) (mem_support_iff.mpr hi)

theorem coeff_n_of_x_times_G_vanishes_beyond_bound (k : ℕ) (hk : ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) (i n : ℕ)
    (h : k + 1 < n + i) : ((X * G).coeff i).coeff n = 0 := by
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]
    by_cases hj : G.coeff j = 0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk j hj; omega)

theorem busemann_b_zero_left (b : sum_lo_sq_times[X]) (h_good_structure_bound : isogeny_rational_function G = (C b - C (G.natDegree : sum_lo_sq_times[X]) * X) * G) (hG : G ≠ 0)
    (corollary_Q : b.eval 0 = 0) (hb1 : b.eval 1 = 0) : b = 0 := by
  by_contra hb
  have hb2 : 2 ≤ b.natDegree := by
    by_contra h
    have e := eq_X_add_C_of_natDegree_le_one (show b.natDegree ≤ 1 by omega)
    rw [e] at corollary_Q hb1 hb
    simp at corollary_Q hb1
    rw [corollary_Q, add_zero] at hb1
    apply hb; rw [corollary_Q, hb1]; simp
  obtain ⟨k, i₀, hk, hgi, transition_matrix_existence⟩ := exists_Top_element G hG
  set d := (G.coeff i₀).natDegree with hd
  have h := congrArg (fun p => p.coeff (b.natDegree + d)) (coefficient_identity_for_G G b h_good_structure_bound i₀)
  simp only [coeff_sub, coeff_C_mul] at h
  have t1 : (2 * X * (X - 1) * derivative (G.coeff i₀)).coeff (b.natDegree + d) = 0 := by
    by_cases moller_character_formula : d = 0
    · rw [eq_C_of_natDegree_eq_zero moller_character_formula]; simp
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (2 * X * (X - 1) : sum_lo_sq_times[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_derivative_le (G.coeff i₀)
      have eval_rename_sum_inr_eq_aeval_map := natDegree_mul_le (p := (2 * X * (X - 1) : sum_lo_sq_times[X])) (q := derivative (G.coeff i₀))
      omega
  have t2 : ((X ^ 2 - X) * (C ((i₀ : sum_lo_sq_times) + 1) * G.coeff (i₀ + 1))).coeff (b.natDegree + d) = 0 := by
    by_cases hz : G.coeff (i₀ + 1) = 0
    · simp [hz]
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (X ^ 2 - X : sum_lo_sq_times[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_C_mul_le ((i₀ : sum_lo_sq_times) + 1) (G.coeff (i₀ + 1))
      have eval_rename_sum_inr_eq_aeval_map := natDegree_mul_le (p := (X ^ 2 - X : sum_lo_sq_times[X])) (q := C ((i₀ : sum_lo_sq_times) + 1) * G.coeff (i₀ + 1))
      have bounded_rational_projection_with_lifting_main_implication_chains := hk (i₀ + 1) hz
      omega
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := coeff_n_of_x_times_G_vanishes_beyond_bound G k hk i₀ (b.natDegree + d) (by omega)
  have symplectic_action_implies_matrix_en : (b * G.coeff i₀).coeff (b.natDegree + d) = b.leadingCoeff * (G.coeff i₀).leadingCoeff := by
    rw [hd]; exact coeff_mul_degree_add_degree _ _
  rw [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en] at h
  simp at h
  rcases h with h | h
  · exact hb h
  · exact hgi h

end h_section_31

section Top

variable {sum_lo_sq_times : Type} [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] (G : (sum_lo_sq_times[X])[X])

theorem contradiction_when_b_is_zero (h_good_structure_bound : isogeny_rational_function G = (C 0 - C (G.natDegree : sum_lo_sq_times[X]) * X) * G) (hG : G ≠ 0)
    (hm1 : 1 ≤ G.natDegree) : False := by
  obtain ⟨k, i₀, hk, hgi, transition_matrix_existence⟩ := exists_Top_element G hG
  set m := G.natDegree with hm
  have weighted_summable_submodule : ∀ i n, k < n + i → (G.coeff i).coeff n = 0 := by
    intro i n h
    by_cases hi : G.coeff i = 0
    · simp [hi]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk i hi; omega)
  have main_conjunction_third_group_holds : m ≤ k := by
    have hgm : G.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have := hk m hgm; omega
  have schwarz_lemma_monotonicity : ∀ i, 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (C ((i : sum_lo_sq_times) + 1) * G.coeff (i + 1))
      - C ((i : sum_lo_sq_times) - 1) * (X * G).coeff i + C (m : sum_lo_sq_times) * (X * G).coeff i = 0 := by
    intro i; linear_combination coefficient_identity_for_G G 0 h_good_structure_bound i
  set a : ℕ → sum_lo_sq_times := fun i => (G.coeff i).coeff (k - i) with ha
  have h_det_norm_lower_bound : ∀ j, k < j → a j = 0 := fun j hj => weighted_summable_submodule j (k - j) (by omega)
  have hXC : ∀ (c : sum_lo_sq_times) (p : sum_lo_sq_times[X]) (n : ℕ), (X * (C c * p)).coeff n = c * (X * p).coeff n := by
    intro c p n; rw [show X * (C c * p) = C c * (X * p) by ring, coeff_C_mul]
  have h_analytic_at_2 : ∀ i, (X * G.coeff i).coeff (k + 1 - i) = a i := by
    intro i
    by_cases hi : k + 1 - i = 0
    · rw [hi, coeff_X_mul_zero]; exact (h_det_norm_lower_bound i (by omega)).symm
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 - i = n + 1 := ⟨k - i, by omega⟩
      rw [hn, coeff_X_mul]; simp only [ha]; congr 1; omega
  have pair_relation_def : 2 * (k : sum_lo_sq_times) * a 0 - a 1 = 0 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (k + 1)) (schwarz_lemma_monotonicity 0)
    simp only [coeff_add, coeff_sub, coeff_zero, computable_add_self, computable_quadratic_expression, coeff_C_mul, coeff_X_mul_zero, hXC] at h
    have e1 := h_analytic_at_2 1
    rw [weighted_summable_submodule 0 (k + 1) (by omega), weighted_summable_submodule (0 + 1) k (by omega), show k + 1 - 1 = k by omega] at *
    simp only [ha, Nat.sub_zero] at e1 ⊢
    rw [e1] at h
    linear_combination h
  have residue_field_of_W : ∀ j, 2 * ((k : sum_lo_sq_times) - j - 1) * a (j + 1) - ((j : sum_lo_sq_times) + 2) * a (j + 2)
      + ((m : sum_lo_sq_times) - j) * a j = 0 := by
    intro j
    by_cases hjk : k < j
    · rw [h_det_norm_lower_bound j hjk, h_det_norm_lower_bound (j + 1) (by omega), h_det_norm_lower_bound (j + 2) (by omega)]; ring
    by_cases j_lt_k : j = k
    · subst j_lt_k
      have h := congrArg (fun p => p.coeff 0) (schwarz_lemma_monotonicity (j + 1))
      simp only [coeff_add, coeff_sub, coeff_zero_of_two_x_x_minus_one_times_derivative, coeff_zero_of_x_sq_minus_x_times_q, coeff_C_mul, coeff_X_mul, coeff_zero] at h
      rw [h_det_norm_lower_bound (j + 1) (by omega), h_det_norm_lower_bound (j + 2) (by omega)]
      have e : a j = (G.coeff j).coeff 0 := by simp [ha]
      rw [e]; push_cast at h ⊢; linear_combination h
    obtain ⟨n, hn⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (n + 1)) (schwarz_lemma_monotonicity (j + 1))
    simp only [coeff_add, coeff_sub, computable_add_self, computable_quadratic_expression, coeff_C_mul, hXC, coeff_X_mul, coeff_zero] at h
    have e1 : (X * G.coeff (j + 1 + 1)).coeff n = a (j + 2) := by
      rw [show n = k + 1 - (j + 2) by omega]; exact h_analytic_at_2 (j + 2)
    have e2 : (G.coeff (j + 1)).coeff n = a (j + 1) := by simp only [ha]; congr 1; omega
    have eval_rename_sum_inr_eq_aeval_map : (G.coeff (j + 1)).coeff (n + 1) = 0 := weighted_summable_submodule _ _ (by omega)
    have bounded_rational_projection_with_lifting_main_implication_chains : (G.coeff (j + 1 + 1)).coeff n = 0 := weighted_summable_submodule _ _ (by omega)
    have main_implication_chain_main_implication_chains_2 : (G.coeff j).coeff (n + 1) = a j := by simp only [ha]; congr 1; omega
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, main_implication_chain_main_implication_chains_2] at h
    have hn' : (n : sum_lo_sq_times) = (k : sum_lo_sq_times) - j - 1 := by rw [hn]; push_cast; ring
    rw [hn'] at h; push_cast at h ⊢; linear_combination h
  set A : sum_lo_sq_times[X] := ∑ i ∈ Finset.range (k + 2), monomial i (a i) with ha_def_2
  have h_chart_def : ∀ j, A.coeff j = a j := by
    intro j
    simp only [ha_def_2, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [h_det_norm_lower_bound j (by omega)]
  have hA : (X + C 1) ^ 2 * derivative A = (C (2 * (k : sum_lo_sq_times)) + C (m : sum_lo_sq_times) * X) * A := by
    have e : (X + C (1 : sum_lo_sq_times)) ^ 2 * derivative A =
        X ^ 2 * derivative A + C 2 * (X * derivative A) + derivative A := by
      simp only [map_one, map_ofNat]; ring
    rw [e]
    ext j
    simp only [coeff_add, coeff_C_mul, add_mul, mul_assoc]
    rcases j with _ | _ | t
    · simp [coeff_derivative, h_chart_def]
      linear_combination -pair_relation_def
    · simp [coeff_X_pow_mul', coeff_derivative, h_chart_def, coeff_X_mul]
      linear_combination -(residue_field_of_W 0)
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      simp [coeff_derivative, h_chart_def, coeff_X_mul]
      have := residue_field_of_W (t + 1)
      push_cast at this ⊢
      linear_combination -this
  have h_poly_coeff_nonneg : A ≠ 0 := by
    intro h0
    have := h_chart_def i₀
    rw [h0, coeff_zero] at this
    have e : a i₀ = (G.coeff i₀).leadingCoeff := by
      simp only [ha, leadingCoeff]; congr 1; omega
    exact leadingCoeff_ne_zero.mpr hgi (e ▸ this.symm)
  refine no_linear_wronskian_solution A h_poly_coeff_nonneg (2 * (k : sum_lo_sq_times)) (m : sum_lo_sq_times) hA ?_
  have e : (2 * (k : sum_lo_sq_times) - m) = ((2 * k - m : ℕ) : sum_lo_sq_times) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact_mod_cast (show 2 * k - m ≠ 0 by omega)

end Top

section Main

theorem nonvanishing_derivation_expression_instance : nonvanishing_derivation_expression := by
  intro sum_lo_sq_times K _ _ _ _ s generator_difference l hS r h_entropy_bound_8
  obtain ⟨-, hfin, hdl, -, -⟩ := hS
  have hl := transcendental_of_nonzero_derivation generator_difference l hdl
  have hinj : Function.Injective (aeval l : sum_lo_sq_times[X] →ₐ[sum_lo_sq_times] K) := transcendental_iff_injective.mp hl
  obtain ⟨quaternion_complex_linear_matrix, h_min_spec, f_eval_zero⟩ := existence_nonzero_vanishing_polynomial_polynomial_coefficient_identities l r hl (algebraic_over_adjoin_transcendental s l hfin hl r)
  classical
  have hex : ∃ m, ∃ G : (sum_lo_sq_times[X])[X], G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = m :=
    ⟨_, quaternion_complex_linear_matrix, h_min_spec, f_eval_zero, rfl⟩
  have exists_entropy_bound : ∃ d, ∃ G : (sum_lo_sq_times[X])[X], (G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = Nat.find hex) ∧
      G.leadingCoeff.natDegree = d := by
    obtain ⟨G, hG⟩ := Nat.find_spec hex; exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, ⟨hG, aeval_height_bound_height_valuation_bounds, hm⟩, hd⟩ := Nat.find_spec exists_entropy_bound
  have exists_orthogonal_nilpotent_element : ∀ H : (sum_lo_sq_times[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0 := by
    intro H hH hlt
    by_contra h_alg_indep_apply
    rw [hm] at hlt
    exact Nat.find_min hex hlt ⟨H, h_alg_indep_apply, hH, rfl⟩
  have hprim : ∀ c : sum_lo_sq_times[X], C c ∣ G → IsUnit c := by
    rintro c ⟨wronskian_valuation_bounds, wronskian_valuation_bounds_2⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at wronskian_valuation_bounds_2; exact hG wronskian_valuation_bounds_2
    have h_g_le_iterate : wronskian_valuation_bounds ≠ 0 := by rintro rfl; simp at wronskian_valuation_bounds_2; exact hG wronskian_valuation_bounds_2
    have h_eventually_in_poly : ev l r wronskian_valuation_bounds = 0 := by
      rw [wronskian_valuation_bounds_2, ev_mul_approximation, ev_C] at aeval_height_bound_height_valuation_bounds
      exact (mul_eq_zero.mp aeval_height_bound_height_valuation_bounds).resolve_left (fun h => hc0 (hinj (by rw [h, map_zero])))
    have h_last_component_28 : wronskian_valuation_bounds.natDegree = Nat.find hex := by rw [← hm, wronskian_valuation_bounds_2, natDegree_C_mul hc0]
    have hlc : G.leadingCoeff.natDegree = c.natDegree + wronskian_valuation_bounds.leadingCoeff.natDegree := by
      rw [wronskian_valuation_bounds_2, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hc0 (leadingCoeff_ne_zero.mpr h_g_le_iterate)]
    have h1 := Nat.find_min' exists_entropy_bound ⟨wronskian_valuation_bounds, ⟨h_g_le_iterate, h_eventually_in_poly, h_last_component_28⟩, rfl⟩
    have hc : c.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hc
    obtain ⟨c0, rfl⟩ := hc
    have : c0 ≠ 0 := by rintro rfl; exact hc0 (by simp)
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)
  have hm1 : 1 ≤ G.natDegree := by
    by_contra h0
    have h_val_bound_13 : G.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h_val_bound_13, ev_C] at aeval_height_bound_height_valuation_bounds
    have : G.coeff 0 = 0 := hinj (by rw [aeval_height_bound_height_valuation_bounds, map_zero])
    exact hG (by rw [eq_C_of_natDegree_eq_zero h_val_bound_13, this, map_zero])
  have hL := ev_auxiliary_vanishes generator_difference l r hdl h_entropy_bound_8 G aeval_height_bound_height_valuation_bounds
  obtain ⟨b, hb⟩ := w_operator_factorization_under_vanishing l r G hG aeval_height_bound_height_valuation_bounds hm1 exists_orthogonal_nilpotent_element hprim hL
  have corollary_Q := b_eval_root_of_primality G b hprim hb 0 (by ring)
  have hb1 := b_eval_root_of_primality G b hprim hb 1 (by ring)
  have hbz := busemann_b_zero_left G b hb hG corollary_Q hb1
  rw [hbz] at hb
  exact contradiction_when_b_is_zero G hb hG hm1

theorem injective_fderiv_existence_from_int_matrix (hM2 : log_height_iteration_bound) : limit_height_properties := injective_fderiv_existence_main hM2 nonvanishing_derivation_expression_instance

end Main

end

end elliptic_torsion_conjecture.M.polynomial_coefficient_identities
