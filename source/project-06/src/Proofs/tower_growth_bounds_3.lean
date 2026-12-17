import Proofs.jacobian_criterion_height
import Proofs.tower_growth_bounds_4

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht)

namespace tower_growth_bounds

theorem height_nonneg_height_reduction_main_theorem {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_bound {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤ conductor_sum c := by
  unfold conductor_sum
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => height_nonneg_height_reduction_main_theorem (c k)]

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g P) (hg : g ≤ g') :
    bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem size_monotone_inductive_step_arithmetic {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : system_data σ r} {g g' : ℕ} (h : 𝓛.size_bound_class g)
    (hg : g ≤ g') : 𝓛.size_bound_class g' :=
  ⟨h.1.trans hg, fun i => integrality_degree_monotone_polynomial_homogenization_lift (h.2.1 i) hg, fun i => integrality_degree_monotone_polynomial_homogenization_lift (h.2.2 i) hg⟩

theorem monotone_number_field_degree_bound {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e') (hr : r ≤ r') : height_bound_exists_diophantine_approximation_framework_2 e' r' t := by
  obtain ⟨H, hH, total_coeff_degree, hc, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, hH, total_coeff_degree.trans he, fun α => (hc α).trans hr, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem approximation_trivial_zero {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ} {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : height_bound_exists_diophantine_approximation_framework_2 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem linear_independent_from_condition {k : Type} [Field k] {d : ℕ} {𝓛 : system_data (Fin d) 0} {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (boolean_component_weight : invertible_jacobian_matrix 𝓛 c a v) : LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, boolean_component_weight.1, Pi.zero_apply] at h0
  simpa using h0

theorem fraction_subtraction_inequality {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (j_squared_eq_neg_one : 0 ≤ J) (boolean_component_weight : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_poly_coeff_nonneg : 0 ≤ A := le_trans (div_nonneg j_squared_eq_neg_one (by positivity)) boolean_component_weight
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_poly_coeff_nonneg hs1
  have half_r_s_eq : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_extend_scalars : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_bound_by_cubed_c_times_j {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (log_height_bound_2 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C) (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (left_kernel_of_one_minus_eps : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have h_antidiag_card_bound : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have omega1_relation : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have valuation_bound_2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := Finset.sum_le_sum fun i _ => log_height_bound_2 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right h_antidiag_card_bound omega1_relation
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem gh_bound_by_j_over_q_plus_one {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (left_kernel_of_one_minus_eps : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast scaled_bound_tower hG
  push_cast at h1 left_kernel_of_one_minus_eps
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := left_kernel_of_one_minus_eps

theorem m_and_j_lower_bound {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (left_kernel_of_one_minus_eps : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast M_le_tower Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end tower_growth_bounds

theorem hypothesis_chain_for_main_holds : height_degree_bounds := by
  intro sl_condition h_norm_bound_3 h_equivariant_perm h_coeff_bounded_2 h_intro_30 h_charpoly_eval h_comap_aeval h_intro_var_13 h_second_component_12 k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize h_jacobian_nonvanishing hs hL h_zero_condition
    left_kernel_of_one_minus_eps
  have zeta_derivation : 6 ≤ degree_factorial_bound d := tower_growth_bounds.lower_bound_on_dim_function d
  have h_finrank_bound_3 : 16 * d ^ 2 ≤ degree_factorial_bound d := tower_growth_bounds.quadratic_lower_bound_on_dim_function d
  have h_one_le_mul : 4 * (n + 2) * degree_factorial_bound d ≤ tower_level_computation d n L := (tower_growth_bounds.lower_bounds_on d n L).2
  have hS0 : 0 ≤ height_bound_threshold (2 ^ 2 ^ tower_level_computation d n L) k := le_trans zero_le_one ((sl_condition k).2 _).1
  obtain ⟨theta_transform_law, hJ1⟩ := tower_growth_bounds.m_and_j_lower_bound (tower_growth_bounds.one_le_height_bound c) hS0 left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, charpoly_coeff_vector k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact tower_growth_bounds.approximation_trivial_zero (t := charpoly_coeff_vector k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg j_squared_eq_neg_one (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, boolean_component_weight⟩ := h_equivariant_perm k d 𝓛 c _ h_jacobian_nonvanishing
  obtain ⟨N, ξ, hN, hξ, cl_plus_aj_bound⟩ := h_intro_var_13 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (degree_factorial_bound d) := le_max_left _ _
  have hg2 : degree_factorial_bound d ≤ max (2 ^ 2 ^ L) (degree_factorial_bound d) := le_max_right _ _
  have hsize' := tower_growth_bounds.size_monotone_inductive_step_arithmetic hsize hg1
  rcases h_coeff_bounded_2 d k d _ N 𝓛 c _ v ξ le_rfl hsize' h_jacobian_nonvanishing boolean_component_weight fun i => tower_growth_bounds.integrality_degree_monotone_polynomial_homogenization_lift (hξ i) hg2 with
    hrel | h_weight_component
  ·
    have h_pos_zero_two := tower_growth_bounds.tower_bound_via h_norm_bound_3 d n L
    exact tower_growth_bounds.monotone_number_field_degree_bound hrel h_pos_zero_two
      (tower_growth_bounds.gh_bound_by_j_over_q_plus_one h_pos_zero_two (by linarith [tower_growth_bounds.one_le_height_bound c]) hS0 left_kernel_of_one_minus_eps)
  have hG := cl_plus_aj_bound k F x₀ 𝓛.s v hd hx0 hx1 (tower_growth_bounds.linear_independent_from_condition boolean_component_weight) h_weight_component
  obtain ⟨r, witness_and_props, c', x, V, A, f, hr, hsr, h_witness_exists_3, h_obtain_2, hc', h_extra_17, f_condition, hxf, hxP⟩ :=
    h_intro_30 k d _ (degree_factorial_bound d) N 𝓛 c _ v ξ (by omega) hg2 hsize' h_jacobian_nonvanishing boolean_component_weight hξ hz
  have h_nonneg_prod_2 : 2 * ((n : ℝ) + 2) * (degree_factorial_bound d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * degree_factorial_bound d : ℕ) : ℝ) ≤ (tower_level_computation d n L : ℝ) := by exact_mod_cast h_one_le_mul
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (degree_factorial_bound d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * defect_at_b x₀ - degree_factorial_bound d :=
    tower_growth_bounds.fraction_subtraction_inequality hs j_squared_eq_neg_one h_zero_condition h_nonneg_prod_2
  have hG' : green_function_bound x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine h_comap_aeval k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (charpoly_coeff_vector k d x₀) (ξ i) ≠ 0} => aeval (charpoly_coeff_vector k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (charpoly_coeff_vector k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (charpoly_coeff_vector k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have log_height_bound_2 : ∀ l, ht (x l) ≤ (degree_factorial_bound d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + degree_factorial_bound d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (h_charpoly_eval k F d x₀ hd).2 _ P hP
  have iterated_deriv_eq : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * degree_factorial_bound d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := tower_growth_bounds.sum_bound_by_cubed_c_times_j _ log_height_bound_2 hcard zeta_derivation h_finrank_bound_3 hJ1
  have valuation_bound_2 : 2 * degree_factorial_bound d ≤ degree_factorial_bound d ^ 3 := by
    have e : degree_factorial_bound d ^ 3 = degree_factorial_bound d * degree_factorial_bound d * degree_factorial_bound d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul zeta_derivation zeta_derivation))
  have hrel := h_second_component_12 k (degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r witness_and_props c' x V A (ht x₀) (by omega)
    (tower_growth_bounds.linear_exp_bound d n L hL) hs hr (by omega) h_witness_exists_3
    (tower_growth_bounds.size_monotone_inductive_step_arithmetic h_obtain_2 (tower_growth_bounds.double_max_exp_bound d L)) h_extra_17 (by rw [hc']; exact left_kernel_of_one_minus_eps) hsum hG'
  rw [f_condition] at hrel
  exact hrel

end bounded_height_framework.field_jacobian_criterion_main
