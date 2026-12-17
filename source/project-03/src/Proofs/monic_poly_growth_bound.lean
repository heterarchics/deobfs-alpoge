module
public import Proofs.transcendental_monic_polynomial_bound
public import Proofs.mv_poly_height_bounds

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation

private lemma X_unit_is_aux_degree_one : main_estimates_and_descent 1 (X () : MvPolynomial Unit ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

theorem iterated_monic_polynomial_growth_bound : iterated_bound_on_monic_polynomial := by
  intro G hG hT E g r t x chi_in_weighted_set ht hx hxi M m_le_threshold hM
  classical
  obtain ⟨⟨⟨h_extra_28, h_intro_var_52, h_intro_ctx, -, h_extra_param, theta_span_submodule_2, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, h_weighted_homog_sum⟩ := hT
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have iterate_tower_exp_ge_identity : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG h le_rfl
  have g_le_b : ∀ k, g ≤ G^[k] g := fun k => good_function_structure_probabilistic_independence_bounds.le_iterate_self hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := good_function_structure_probabilistic_independence_bounds.g_lower_bound_linear hG (G^[k] g); omega
  have hr : r ≤ g := by simpa using chi_in_weighted_set.2.1
  have gauge_approx_mono : ∀ k, E.good_tuple_structure_truncated_gauge_approximation (G^[k] g) t := fun k => alg_indep_data_algebraic_independence_bounding.good_tuple_structure_truncated_gauge_approximation.mono' chi_in_weighted_set (g_le_b k)
  have hx' : ∀ k, bounded_dependence_with_constant (G^[k] g) E.y x := fun k => approx_bound_monotone_degree (g_le_b k) hx
  obtain ⟨N, P, valuation_bound_submodule_2, -, hP⟩ := integral_element_height_bound_bounded_integral_presentation hG hInt h_extra_param E (G^[1] g) r t (gauge_approx_mono 1)
    (fun _ : Unit => x) (by simpa using pos 0) (fun _ => hx' 1) fun _ => hxi
  have hm : M.natDegree ≤ G^[10] g := by
    refine (degree_bound_scaled_root t M x hM (P ()) (hP ()).1 N valuation_bound_submodule_2.ne' (hP ()).2.2).trans ?_
    have := (hP ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have house_pow_le_pow_house : ∀ j, j ≤ G^[10] g → bounded_dependence_with_constant (G^[12] g) E.y (x ^ j) := fun j hj => by
    have hb : main_estimates_and_descent (G^[11] g) ((X () : MvPolynomial Unit ℤ) ^ j) :=
      mv_poly_height_mono (by rw [mul_one]; exact hj.trans (iterate_tower_exp_ge_identity (by norm_num)))
        (isDiv_pow X_unit_is_aux_degree_one j)
    rw [← it]
    refine (h_intro_var_52 E (G^[11] g) Unit).1 (fun _ => x) _ (fun _ => hx' 11)
      ⟨X () ^ j, 1, hb, ?_, by simp, by simp⟩
    simpa using mv_poly_height_constant (σ := Unit) (g := G^[11] g) 1 (by simp [Nat.one_le_two_pow])
  have not_indep_x : ∀ z : E.K, bounded_dependence_with_constant (G^[12] g) E.y z →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range t)) z →
      bounded_dependence_with_constant (G^[13] g) t z := fun z hz hzi => by
    rw [← it]
    refine h_intro_ctx E (G^[12] g) (Option (Fin r)) (fun o => o.elim z t) ⟨(gauge_approx_mono 12).1, ?_, ?_⟩
      (integral_element_breaks_independence hzi)
    · simpa using good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (hr.trans (g_le_b 11)) (pos 10)
    · rintro (_ | k)
      · exact hz
      · exact (gauge_approx_mono 12).2.2 k
  let E' : alg_indep_data_algebraic_independence_bounding := { K := E.K, τ := Fin r, y := t, indep := ht }
  have card_tau_bound : Fintype.card E'.τ ≤ G^[13] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (g_le_b 13)
  have truncated_gauge_approx_2 : E'.good_tuple_structure_truncated_gauge_approximation (G^[13] g) E'.y :=
    ⟨card_tau_bound, card_tau_bound, fun k => approx_bound_monotone_degree (pos 12) (bounded_dependence_degree_one_base_case t k)⟩
  have gauge_approx : E'.good_tuple_structure_truncated_gauge_approximation (G^[13] g) fun j : Fin M.natDegree => x ^ (j : ℕ) :=
    ⟨truncated_gauge_approx_2.1, by simpa using hm.trans (iterate_tower_exp_ge_identity (i := 10) (j := 13) (by norm_num)), fun j =>
      not_indep_x _ (house_pow_le_pow_house j (by have := j.2; omega)) (hxi.pow _)⟩
  have h_eval_eq_zero : M.eval₂ (aeval t).toRingHom x = 0 := (hM M).2 dvd_rfl
  have hmem : ∀ z ∈ IntermediateField.adjoin (gen t) {x},
      z ∈ Submodule.span (gen t) (Set.range fun j : Fin M.natDegree => x ^ (j : ℕ)) :=
    fun z hz => adjoin_element_in_span_powers_order_integral_closure t M m_le_threshold x h_eval_eq_zero 1 one_ne_zero x (by simp) z hz
  obtain ⟨a, p, q, hxa, represents_zero⟩ := exists_represents_zero_val hG theta_span_submodule_2 h_extra_param E' (G^[13] g) M.natDegree x
    (x ^ M.natDegree) gauge_approx truncated_gauge_approx_2 (not_indep_x _ (house_pow_le_pow_house M.natDegree hm) (hxi.pow _))
    (hmem _ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _))
  have ha : ∀ j, a j = -aeval t (M.coeff j) := by
    have h0 := linear_independence_powers_root t M m_le_threshold x hM (fun j => a j + aeval t (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (represents_zero j).2.2.2.1)
      (fun j => by
        have h := (represents_zero j).2.2.2.2
        change aeval t (q j) * a j = aeval t (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← hxa, monic_poly_root_expansion t M m_le_threshold x h_eval_eq_zero]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have combined_geometry_hyp : ∀ j : Fin M.natDegree, main_estimates_and_descent (G^[16] g) (M.coeff j) := fun j => by
    have h1 : bounded_dependence_with_constant (G^[15] g) E'.y (-a j) := by
      rw [← it]; exact (h_extra_28 E' (G^[14] g) (a j) (a j) (by rw [← it]; exact (represents_zero j).1)
        (by rw [← it]; exact (represents_zero j).1)).2.2.1
    rw [← it]
    refine h_weighted_homog_sum E' (G^[15] g) (M.coeff j) (card_tau_bound.trans (iterate_tower_exp_ge_identity (by norm_num))) ?_
    simpa [E', ha] using h1
  refine ⟨hm.trans (iterate_tower_exp_ge_identity (by norm_num)), fun k => ?_⟩
  rcases lt_trichotomy k M.natDegree with hk | hk | hk
  · exact mv_poly_height_mono (iterate_tower_exp_ge_identity (by norm_num)) (combined_geometry_hyp ⟨k, hk⟩)
  · rw [hk, m_le_threshold.coeff_natDegree]
    exact mv_poly_height_constant 1 (Nat.one_le_two_pow)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    exact ⟨by simp, by simp⟩

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence
