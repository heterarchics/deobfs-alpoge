import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val.valuation_nat_taylor_bounds

open Polynomial
open scoped NNReal

variable {E : Type} [Field E]

theorem valuation_natCast_le_one (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem factorial_leq_growth (w : Valuation E ℝ≥0) {i N : ℕ} (h0 : 0 < i) (hi : i ≤ N) :
    w (N.factorial : E) ≤ w (i : E) := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial h0 hi
  rw [hm, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (by positivity) (valuation_natCast_le_one w m)

theorem taylor_commutes_with_derivative_nonarchimedean_gauss_norm (r : E) (f : E[X]) : taylor r (derivative f) = derivative (taylor r f) := by
  rw [taylor_apply, taylor_apply, derivative_comp]
  simp

theorem valuation_product_multiset {β : Valuation E ℝ≥0} {c : E} {ρ : ℝ} (hS : gauss_norm_structure β c ρ) (s : Multiset E[X]) :
    val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) s.prod c ρ = (s.map fun p => val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hS.const 1
  | cons p s ih => rw [Multiset.prod_cons, hS.mul, ih, Multiset.map_cons, Multiset.prod_cons]

end bounded_height_framework.scheme_height_bounds.Val.valuation_nat_taylor_bounds

namespace bounded_height_framework.scheme_height_bounds.Val

open Polynomial valuation_nat_taylor_bounds
open scoped NNReal

theorem valuation_extension_implies_root_bound : val_prop_15 := by
  classical
  intro hP E _ _ _ w f N α α' hf hN hα hα' kernel_nonzero
  by_contra hcon
  push Not at hcon
  set f' := derivative f with hf'
  have hr0 : 0 < w (α - α') := (Valuation.pos_iff w).2 (sub_ne_zero.2 kernel_nonzero)
  have hx0 : 0 < w (N.factorial : E) :=
    (Valuation.pos_iff w).2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))
  have bounded_integral_power_and_root : ∀ a, f'.IsRoot a → w (α - α') < w (N.factorial : E) * w (α - a) := hcon
  have hnα : ¬f'.IsRoot α := fun h => by
    have := bounded_integral_power_and_root α h
    simp at this
  have moller_character_formula : f' ≠ 0 := fun h => hnα (by simp [h])
  set r : ℝ := ((w (α - α') : ℝ≥0) : ℝ) with hr
  set x : ℝ := ((w (N.factorial : E) : ℝ≥0) : ℝ) with hx
  have h_r_lt_poly_f : 0 < r := by exact_mod_cast hr0
  have h_nonempty_6 : 0 < x := by exact_mod_cast hx0
  have hx1 : x ≤ 1 := by exact_mod_cast valuation_natCast_le_one w N.factorial
  obtain ⟨ρ, hρ, has_retraction⟩ : ∃ ρ : ℝ, r < x * ρ ∧ ∀ a, f'.IsRoot a → ρ ≤ w (α - a) := by
    by_cases hS : f'.roots.toFinset.Nonempty
    · obtain ⟨a, ha, exists_orthogonal_nilpotent_element⟩ := f'.roots.toFinset.exists_mem_eq_inf' hS (fun a => (w (α - a) : ℝ))
      refine ⟨f'.roots.toFinset.inf' hS (fun a => (w (α - a) : ℝ)), ?_, fun b hb => ?_⟩
      · rw [exists_orthogonal_nilpotent_element]
        have := bounded_integral_power_and_root a ((mem_roots moller_character_formula).1 (Multiset.mem_toFinset.1 ha))
        exact_mod_cast this
      · exact Finset.inf'_le _ (Multiset.mem_toFinset.2 ((mem_roots moller_character_formula).2 hb))
    · refine ⟨r / x + 1, ?_, fun b hb => absurd ⟨b, Multiset.mem_toFinset.2 ((mem_roots moller_character_formula).2 hb)⟩ hS⟩
      rw [mul_add, mul_div_cancel₀ _ h_nonempty_6.ne', mul_one]
      linarith
  have h_delta_bound_3 : 0 < ρ := by
    by_contra h
    push Not at h
    nlinarith
  have hS := hP E w α ρ h_delta_bound_3
  set a0 : ℝ := ((w (f'.eval α) : ℝ≥0) : ℝ) with ha0
  have h_a0_pos : 0 < a0 := by
    have : 0 < w (f'.eval α) := (Valuation.pos_iff w).2 hnα
    exact_mod_cast this
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f') IsAlgClosed.card_roots_eq_natDegree
  have hg : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms w) f' α ρ = a0 := by
    rw [ha0]
    conv_lhs => rw [← hsplit]
    conv_rhs => rw [← hsplit]
    rw [hS.mul, hS.const, valuation_product_multiset hS, Multiset.map_map, eval_mul, eval_C, eval_multiset_prod,
      Multiset.map_map, map_mul, NNReal.coe_mul]
    congr 1
    rw [map_multiset_prod, NNReal.coe_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    simp only [Function.comp_apply]
    rw [hS.lin, max_eq_right (has_retraction a ((mem_roots moller_character_formula).1 ha))]
    simp
  have h_deg : ∀ j, (w ((taylor α f').coeff j) : ℝ) * ρ ^ j ≤ a0 := fun j => hg ▸ hS.coeff f' j
  set g := taylor α f with g_def_2
  set T := α' - α with hT
  have h_w_mem_t : (w T : ℝ) = r := by rw [hr, hT, Valuation.map_sub_swap]
  have hgn : g.natDegree < g.natDegree + 2 := by omega
  have heval : g.eval T = 0 := by
    rw [g_def_2, taylor_eval, hT, sub_add_cancel]
    exact hα'
  rw [eval_eq_sum_range' hgn, Finset.sum_range_succ', Finset.sum_range_succ'] at heval
  have hg0 : g.coeff 0 = 0 := by rw [g_def_2, taylor_coeff_zero]; exact hα
  have hg1 : g.coeff 1 = f'.eval α := by rw [g_def_2, taylor_coeff_one]
  rw [hg0, zero_mul, add_zero, pow_one, hg1] at heval
  have hsum : (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1 + 1) * T ^ (i + 1 + 1)) =
      -(f'.eval α * T) := eq_neg_of_add_eq_zero_left heval
  have hlt : w (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1 + 1) * T ^ (i + 1 + 1)) <
      w (f'.eval α * T) := by
    refine w.map_sum_lt ?_ fun i _ => ?_
    · exact ((Valuation.pos_iff w).2 (mul_ne_zero hnα (sub_ne_zero.2 kernel_nonzero.symm))).ne'
    rw [map_mul, map_mul, map_pow, ← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_pow, h_w_mem_t]
    by_cases hi : i + 2 ≤ N
    ·
      have hrel : g.coeff (i + 2) * ((i + 2 : ℕ) : E) = (taylor α f').coeff (i + 1) := by
        rw [hf', taylor_commutes_with_derivative_nonarchimedean_gauss_norm, coeff_derivative, ← g_def_2]
        push_cast
        ring_nf
      set b : ℝ := ((w ((taylor α f').coeff (i + 1)) : ℝ≥0) : ℝ) with hb
      set c : ℝ := ((w (g.coeff (i + 2)) : ℝ≥0) : ℝ) with hc
      set wi : ℝ := ((w ((i + 2 : ℕ) : E) : ℝ≥0) : ℝ) with hwi
      have hbc : c * wi = b := by
        rw [hc, hwi, hb, ← NNReal.coe_mul, ← map_mul, hrel]
      have h_x_le_wi : x ≤ wi := by exact_mod_cast factorial_leq_growth w (by omega) hi
      have hc0 : 0 ≤ c := NNReal.coe_nonneg _
      have corollary_Q : 0 ≤ b := NNReal.coe_nonneg _
      have h_b_rho_le_a0 : b * ρ ^ (i + 1) ≤ a0 := h_deg (i + 1)
      have zero_character_bounded_denominator : 0 ≤ r / ρ := div_nonneg h_r_lt_poly_f.le h_delta_bound_3.le
      have q_pair : r / ρ < x := by rw [div_lt_iff₀ h_delta_bound_3]; linarith
      have integral_valued_implies_bounded_denominator : r / ρ ≤ 1 := (q_pair.trans_le hx1).le
      have pow_le_base : (r / ρ) ^ (i + 1) ≤ r / ρ := pow_le_of_le_one zero_character_bounded_denominator integral_valued_implies_bounded_denominator (by omega)
      have commutator_in_r : b * r ^ (i + 1) = b * ρ ^ (i + 1) * (r / ρ) ^ (i + 1) := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos h_delta_bound_3 _).ne']
      have h_bound_42 : b * r ^ (i + 1) < a0 * x := by
        rw [commutator_in_r]
        calc b * ρ ^ (i + 1) * (r / ρ) ^ (i + 1) ≤ a0 * (r / ρ) ^ (i + 1) :=
              mul_le_mul_of_nonneg_right h_b_rho_le_a0 (pow_nonneg zero_character_bounded_denominator _)
          _ ≤ a0 * (r / ρ) := mul_le_mul_of_nonneg_left pow_le_base h_a0_pos.le
          _ < a0 * x := mul_lt_mul_of_pos_left q_pair h_a0_pos
      have h_weight_eq_one : 0 < wi := h_nonempty_6.trans_le h_x_le_wi
      have key : c * r ^ (i + 1 + 1) * wi < a0 * r * wi := by
        calc c * r ^ (i + 1 + 1) * wi = b * r ^ (i + 1) * r := by rw [← hbc]; ring
          _ < a0 * x * r := mul_lt_mul_of_pos_right h_bound_42 h_r_lt_poly_f
          _ ≤ a0 * r * wi := by
            have := mul_le_mul_of_nonneg_left h_x_le_wi (mul_nonneg h_a0_pos.le h_r_lt_poly_f.le)
            linarith
      exact lt_of_mul_lt_mul_right key h_weight_eq_one.le
    · have hz : g.coeff (i + 1 + 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [g_def_2, natDegree_taylor]
        omega
      rw [hz, map_zero, NNReal.coe_zero, zero_mul]
      exact mul_pos h_a0_pos h_r_lt_poly_f
  rw [hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end bounded_height_framework.scheme_height_bounds.Val
