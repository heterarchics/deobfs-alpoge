import Proofs.empty_module_10
import Proofs.witt_vector_evaluation_3

open MvPolynomial

namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
open bounded_height_framework
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem ev_eq_eval_char_p {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) (int_to_witt_vector p K z) (map_stab p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (ev K (fun _ : ι => m + 1) (int_to_witt_vector p K z)).comp (map_stab p _ K) = aeval
      (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, map_stab, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (ev_witt_X_is_coeff (int_to_witt_vector p K z) _).trans (teichmuller_coeff_zero_graded_ideal_witt_constructions z l)
  exact DFunLike.congr_fun h f

private theorem abc_contradiction_derived (hS : valuation_divisibility_condition_diophantine_complexity_bounds) (hT : diophantine_approximation_property_diophantine_complexity_bounds_3) (complex_structure_sq : specific_polynomial_membership)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
        (hG : orbit_growth_height_bounds j r m D N)
    (hk : auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k) (hB : 2 ≤ B) (hC : certificate_definitions r m D N κ)
    (h_tower_var : witt_vector_submodule_bounds (variable_type_a r) (Fin 3) (theory_with_continuous_lub r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (co_intertwining : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (delta_bound_hypothesis : Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h_c_sq_bound : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hT j r m D N κ k a b c hj hr hDN hG hk ha hab
      co_intertwining hc h_c_sq_bound delta_bound_hypothesis
  have from_membership : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold auxiliary_degree_bound_diophantine_complexity_bounds at hk
    linarith
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) from_membership
  have h_smooth_number_bound := hS r k B (4 * Real.log c) from_membership (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have omega1_relation : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have neg_vec_bound_2 : bounded_height_framework.negation_vector ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold bounded_height_framework.negation_vector
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, h_mem_filter_snd, hkp, hF⟩ := h_tower_var (4 * Real.log c) z (corrected_polynomials r) (choose_witness r)
      (finsupp_of_map r m D κ) τ
    (weight_function_diophantine_complexity_bounds D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨h_smooth_number_bound.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨h_smooth_number_bound.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    omega1_relation neg_vec_bound_2
  have hK := complex_structure_sq p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [ev_eq_eval_char_p] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at h0
  have hpb : ¬ (p : ℤ) ∣ b := fun h => h_mem_filter_snd (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => h_mem_filter_snd (dvd_mul_of_dvd_right h _)
  have h_derivative_bound_2 : ((b : ℤ) : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).1 hpb
  have h_alg_map_in_e : ((a : ℤ) : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ p ^ m +
      ((b : ℤ) : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h_derivative_bound_2) h_alg_map_in_e) h0

theorem main_result_holds : valuation_divisibility_to_main_implication := by
  intro hS hT complex_structure_sq j r m D N κ k B hj hr hm hDN hG hk hB hC h_tower_var a b c ha hb co_intertwining hc hBc
  by_contra not_lt_hyp
  have delta_bound_hypothesis := not_lt.1 not_lt_hyp
  rcases le_total a b with hab | hba
  · exact abc_contradiction_derived hS hT complex_structure_sq hj hr hm hDN hG hk hB hC h_tower_var ha hab co_intertwining hc hBc delta_bound_hypothesis
  · refine abc_contradiction_derived hS hT complex_structure_sq hj hr hm hDN hG hk hB hC h_tower_var hb hba co_intertwining.symm (by omega) hBc ?_
    rwa [mul_comm b a]

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
