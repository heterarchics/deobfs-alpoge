module
public import Proofs.height_bound_predicates
public import Proofs.fiber_height_one_primes
public import Proofs.integral_valuation_height
public import Proofs.fractional_ideal_valuation
public import Proofs.height_discriminant_bounds_2

@[expose] public section

namespace computable_height_bounds_2

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

def bound_expr_2 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), c j) *
    (10 + 5 * (k * (k * (k + 2 * d * k * k * (d * k + 2)) +
        2 * (d * k) * k * k * (d * k * k + 2)) +
      2 * (d * k * k) * k * k * (d * k * k * k + 2)) +
      4 * (6 * k * k + 3 * k + 12))

theorem bound_expr_monotone {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    bound_expr_2 c d k ≤ bound_expr_2 c' d k := by
  unfold bound_expr_2
  gcongr with j
  exact h j

private theorem finset_sum_as_nat_rec_computable_height_bounds_2 (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem bound_expr_computable_2 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (bound_expr_2 c) := by
  have coefficients_realizable_as_mvpolynomials : Primrec fun p : ℕ × ℕ =>
      10 + 5 * (p.2 * (p.2 * (p.2 + 2 * p.1 * p.2 * p.2 * (p.1 * p.2 + 2)) +
          2 * (p.1 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 + 2)) +
        2 * (p.1 * p.2 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 * p.2 + 2)) +
        4 * (6 * p.2 * p.2 + 3 * p.2 + 12) := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have htop : Primrec fun p : ℕ × ℕ => p.1 * p.2 * p.2 * p.2 + 1 := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have reduce_polynomial_identity_to_S : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + c q.1 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hsum := Computable.nat_rec htop.to_comp (Computable.const 0) reduce_polynomial_identity_to_S
  show Computable fun p : ℕ × ℕ => bound_expr_2 c p.1 p.2
  refine (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 1) hsum) coefficients_realizable_as_mvpolynomials.to_comp).of_eq fun p => ?_
  simp only [bound_expr_2, finset_sum_as_nat_rec_computable_height_bounds_2]

section Proof

open NumberField IsDedekindDomain Module valuation_height_bounds_4.integral_valuation_height

private theorem bound_expr_real_cast (c : ℕ → ℕ) (d k : ℕ) :
    (bound_expr_2 c d k : ℝ) =
      (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ)) *
        (10 + 5 * iterated_disc_bound_coeff d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12)) := by
  simp only [bound_expr_2, iterated_disc_bound_coeff]
  push_cast
  ring

theorem bound_expr_growth {c : ℕ → ℕ} (hc : uniform_bound_property_a_def c) :
    uniform_bound_property_c_def (bound_expr_2 c) := by
  classical
  intro d k hk F _ _ hd f hfm finrank_pos_4 hsq hint S m x y hm hx hy hxy
  rw [Set.mem_singleton_iff] at hm
  subst hm
  set H := poly_height f with h_height_def
  set Q := 1 + H + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 S with q_zero_eq
  set a_bound := ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ) with h_product_eq
  set K : ℝ := 10 + 5 * iterated_disc_bound_coeff d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) with hK
  have h_alg_indep_apply : 0 ≤ H := Finset.sum_nonneg fun i _ => height_elem_nonneg _
  have h_ne_zero_right := discriminant_log_nonneg_valuation_height_bounds_5 F
  have h_sigma_exists_2 := nonneg_valuation_height_bounds_5_2 S
  have h_q_plus_one_bound : 1 ≤ Q := by linarith
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have sum_nonneg_7 : 0 ≤ a_bound := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h_fiber_product : 0 ≤ iterated_disc_bound_coeff d k := by
    simp only [iterated_disc_bound_coeff]
    positivity
  have hK1 : 10 ≤ K := by
    have : (0 : ℝ) ≤ 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) := by positivity
    linarith
  rw [bound_expr_real_cast]
  change ht x ≤ (1 + a_bound) * K * Q
  have h_quotient_eq : H + Real.log 2 ≤ Q := by linarith
  by_cases h0 : f.eval x = 0
  · have h1 : ht x ≤ H + Real.log 2 :=
      height_of_algebraic_integer_bound_valuation_height_bounds_5 (L := F) hfm (by rw [coe_aeval_eq_eval]; exact h0)
    calc ht x ≤ 1 * Q := by linarith
      _ ≤ (1 + a_bound) * K * Q :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
          (by linarith)
  obtain ⟨L, _, _, _, e₁, e₂, e₃, g, hfac, h_discriminant_bound, h_factorization_8⟩ :=
    exists_extension_splitting_into_three_roots discriminant_bound_for_field_adjoin hfm (by omega) h_q_plus_one_bound (by linarith) h_quotient_eq
  rw [hd, finrank_pos_4] at h_discriminant_bound h_factorization_8
  set p := f.map (algebraMap F L) with poly_map_exists
  have hp : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have pm_intertwining_2 : p.Monic := hfm.map _
  have hr₁ : p.eval e₁ = 0 := by rw [hfac]; simp
  have hr₂ : p.eval e₂ = 0 := by rw [hfac]; simp
  have hr₃ : p.eval e₃ = 0 := by rw [hfac]; simp
  have hi₁ := root_of_integral_monic_is_integral pm_intertwining_2 hp hr₁
  have hi₂ := root_of_integral_monic_is_integral pm_intertwining_2 hp hr₂
  have hi₃ := root_of_integral_monic_is_integral pm_intertwining_2 hp hr₃
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hsq
  have h_log_bound_34 : Squarefree p := hsep.map.squarefree
  have n₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (h_log_bound_34 _ ⟨(X - C e₃) * g, by rw [hfac]; ring⟩)
  have n₁₃ : e₁ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (h_log_bound_34 _ ⟨(X - C e₂) * g, by rw [hfac]; ring⟩)
  have n₂₃ : e₂ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₂ (h_log_bound_34 _ ⟨(X - C e₁) * g, by rw [hfac]; ring⟩)
  have h_aeval_zero_8 : ∀ {e : L}, p.eval e = 0 → aeval e f = 0 := fun he => by
    rw [aeval_def, ← eval_map]; exact he
  have hte : ∀ {e : L}, p.eval e = 0 → ht e ≤ Q := fun he =>
    (height_of_algebraic_integer_bound_valuation_height_bounds_5 hfm (h_aeval_zero_8 he)).trans h_quotient_eq
  have homogeneous_poly_deriv_at_zero : ∀ {e : L}, p.eval e = 0 → p.derivative.eval e ≠ 0 := fun he => by
    have := hsep.aeval_derivative_ne_zero (h_aeval_zero_8 he)
    rwa [aeval_def, ← eval_map, ← derivative_map] at this
  set δ := p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃ *
    ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) with h_det_eq_6
  have h_delta_nonneg : δ ≠ 0 := by
    simp only [h_det_eq_6, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨homogeneous_poly_deriv_at_zero hr₁, homogeneous_poly_deriv_at_zero hr₂⟩, homogeneous_poly_deriv_at_zero hr₃⟩, ⟨⟨sub_ne_zero.2 n₁₂, sub_ne_zero.2 n₁₃⟩,
      sub_ne_zero.2 n₂₃⟩⟩
  set T := primes_over_finite_set_valuation_height_bounds_5 L S ∪ support_finset δ with ht_def
  have delta_in_t : ∀ v ∉ T, v.valuation L δ = 1 := fun v boolean_component_weight => by
    by_contra kernel_nonzero
    exact boolean_component_weight (Finset.mem_union_right _ ((mem_support_iff_valuation_ne_one h_delta_nonneg).2 kernel_nonzero))
  set X₀ := algebraMap F L x
  have h_norm_le_t : integral_outside_set T X₀ :=
    monotone_in_set_integral_valuation_height (integral_outside_set.preserved_under_extension_valuation_height_bounds_5_4 hx) Finset.subset_union_left
  have hpX : p.eval X₀ = algebraMap F L (f.eval x) := by rw [poly_map_exists, eval_map, eval₂_at_apply]
  have hpX0 : p.eval X₀ ≠ 0 := by rw [hpX]; exact (_root_.map_ne_zero _).2 h0
  have hY : (algebraMap F L y) ^ 2 = p.eval X₀ := by rw [hpX, ← hxy, map_pow]
  have hPow := height_product_three_root_diffs_bound hp hi₁ hi₂ hi₃ hr₁ hr₂ hr₃ h_norm_le_t delta_in_t hY hpX0
  set P := (X₀ - e₁) * (X₀ - e₂) * (X₀ - e₃) with h_p_def_3
  have hP0 : P ≠ 0 := by
    intro hP
    apply hpX0
    rw [hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [h_p_def_3] at hP
    linear_combination (eval X₀ g) * hP
  obtain ⟨a, β, -, hPa, haI, hypotheses_imply_all_satisfying⟩ := number_field_main_wrapper L T 2 P (by norm_num) hP0 hPow
  have wronskian_vanishing_membership : integral_outside_set T P := fun v boolean_component_weight => by
    have hle : ∀ {e : L}, IsIntegral ℤ e → v.valuation L (X₀ - e) ≤ 1 := fun he =>
      (Valuation.map_sub _ _ _).trans (max_le (h_norm_le_t v boolean_component_weight) (valuation_integral_element_bounded v he))
    rw [h_p_def_3, map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hle hi₁) (hle hi₂)) (hle hi₃)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hP0 (by rw [hPa, zero_mul])
  have h_covering_4 : integral_outside_set T (a * β) := by
    refine integral_outside_set.support_power_descends (n := 2) two_pos fun v boolean_component_weight => ?_
    rw [show (a * β) ^ 2 = a * P by rw [hPa]; ring, map_mul]
    exact mul_le_one' (valuation_integral_element_bounded v haI) (wronskian_vanishing_membership v boolean_component_weight)
  have shifted_poly_eq := hc (finrank ℚ L) L rfl T a e₁ e₂ e₃ X₀ (a * β) ha0 hi₁ hi₂ hi₃ n₁₂ n₁₃ n₂₃ h_norm_le_t
    h_covering_4 (by rw [← h_p_def_3, hPa]; ring)
  rw [height_invariant_under_extension] at shifted_poly_eq
  have h_selector : ht a ≤ sum_log_abs_norm_valuation_height_bounds_5 T + 4 * (1 + Real.log |(discr L : ℝ)|) := by
    have h := hypotheses_imply_all_satisfying
    push_cast at h
    linarith
  set K₁ : ℝ := 6 * (k : ℝ) ^ 2 + 3 * k + 12 with hK₁
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_eval_zero_10 : ∀ {e : L}, p.eval e = 0 →
      ht (p.derivative.eval e) ≤ (2 * (k : ℝ) ^ 2 + k + 1) * Q := fun he => by
    have h := height_derivative_eval_bound finrank_pos_4 (by omega) (hte he)
    have h1 : (k : ℝ) ≤ k * Q := le_mul_of_one_le_right transition_matrix_existence h_q_plus_one_bound
    have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg _) h_q_plus_one_bound
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith only [h, h1, h2, h3, h_quotient_eq]
  have hdiff : ∀ a b : L, p.eval a = 0 → p.eval b = 0 → ht (a - b) ≤ 3 * Q := fun a b ha hb => by
    linarith only [ht_sub_le a b, hte ha, hte hb, linear_le_tower, h_q_plus_one_bound]
  have h_delta_witness : ht δ ≤ K₁ * Q := by
    have m₁ := height_mul_le_add_height_bound_algebraic_independence (p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃)
      ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))
    have m₂ := height_mul_le_add_height_bound_algebraic_independence (p.derivative.eval e₁ * p.derivative.eval e₂) (p.derivative.eval e₃)
    have m₃ := height_mul_le_add_height_bound_algebraic_independence (p.derivative.eval e₁) (p.derivative.eval e₂)
    have m₄ := height_mul_le_add_height_bound_algebraic_independence ((e₁ - e₂) * (e₁ - e₃)) (e₂ - e₃)
    have h_closure_3 := height_mul_le_add_height_bound_algebraic_independence (e₁ - e₂) (e₁ - e₃)
    have d₁ := h_eval_zero_10 hr₁
    have d₂ := h_eval_zero_10 hr₂
    have d₃ := h_eval_zero_10 hr₃
    have s₁ := hdiff _ _ hr₁ hr₂
    have s₂ := hdiff _ _ hr₁ hr₃
    have s₃ := hdiff _ _ hr₂ hr₃
    have h_kq_eq : K₁ * Q = 3 * ((2 * (k : ℝ) ^ 2 + k + 1) * Q) + 9 * Q := by rw [hK₁]; ring
    linarith only [m₁, m₂, m₃, m₄, h_closure_3, d₁, d₂, d₃, s₁, s₂, s₃, h_kq_eq]
  have h_t_upper : sum_log_abs_norm_valuation_height_bounds_5 T ≤ sum_log_abs_norm_valuation_height_bounds_5 S + 2 * ht δ :=
    (union_le_x _ _).trans
      (add_le_add (card_primes_over_le_card_S S) (support_sum_le_two_height δ))
  have h_eval_ne_zero := discriminant_log_nonneg_valuation_height_bounds_5 L
  have valuation_subring_integral_2 := nonneg_valuation_height_bounds_5_2 T
  have hB0 : 0 ≤ 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T := by
    linarith [height_elem_nonneg a, height_elem_nonneg e₁, height_elem_nonneg e₂, height_elem_nonneg e₃]
  have hB : 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T ≤
      K * Q := by
    have h_spectral_bound : K * Q = 10 * Q + 5 * (iterated_disc_bound_coeff d k * Q) + 4 * (K₁ * Q) := by
      rw [hK, hK₁]; ring
    linarith only [hte hr₁, hte hr₂, hte hr₃, h_selector, h_factorization_8, h_t_upper, h_delta_witness, q_zero_eq, h_alg_indep_apply, h_ne_zero_right, h_q_plus_one_bound, h_spectral_bound]
  have hc' : (c (finrank ℚ L) : ℝ) ≤ a_bound :=
    Finset.single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (by omega))
  calc ht x ≤ c (finrank ℚ L) * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| +
        sum_log_abs_norm_valuation_height_bounds_5 T) := shifted_poly_eq
    _ ≤ a_bound * (K * Q) := mul_le_mul hc' hB hB0 sum_nonneg_7
    _ ≤ (1 + a_bound) * K * Q := by
      have : (1 + a_bound) * K * Q = a_bound * (K * Q) + K * Q := by ring
      have h_upper_bound_9 : 0 ≤ K * Q := mul_nonneg (by linarith) (by linarith)
      linarith

end Proof

end computable_height_bounds_2
