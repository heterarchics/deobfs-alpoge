import Proofs.irreducibility_degree_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open bounded_height_framework.D hiding polynomial_system_hypotheses cost_structure ceiling_quotient_formula arithmetic_expression_p_a_N closure_properties_root_height_bounds_3 nondivisibility_under_bound matrix_column_space existence_with_degree_constraints nonvanishing_factorization coefficient_congruence_refinement
open Polynomial

private theorem coeffwise_mod_decomposition {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h), ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_,
    fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finset_sum_coeff, finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem unique_remainder_mod_g {K : Type} [Field K] {G x y : K[X][X]} (h : G ∣ x - y)
    (hx : x.degree < G.degree) (hy : y.degree < G.degree) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h ((degree_sub_le x y).trans_lt (max_lt hx hy)))

theorem auxiliary_weight_bounds_implies_main_existence (h0 : auxiliary_weight_bounds) : main_existence_proposition_irreducibility_height_bounds := by
  unfold main_existence_proposition_irreducibility_height_bounds
  intro K _ _ p _ _ a N G b c Δ hA hp q qs vanishing_of_t_entries R R' hrep aeval_homogeneous_scaling_span_integrality_transcendence
  unfold auxiliary_weight_bounds at h0
  obtain ⟨hmul, bound_add_diophantine_approximation_bounds_7, hmono, hdt, homogeneous_poly_deriv_at_zero, infimum_related_value, h_deriv_bound, h_nat_degree_bound_2⟩ := h0 K a
  obtain ⟨r1, r2⟩ := hrep
  obtain ⟨choice_extension, homogeneous_scaling_result⟩ := aeval_homogeneous_scaling_span_integrality_transcendence
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have wronskian_valuation_bounds_2 : G ≠ 1 := by
    intro h; have h1 := hA.deg; rw [h, natDegree_one] at h1; have := hA.N2; omega
  have q_exists : (Δ ^ p).natDegree = p * Δ.natDegree := natDegree_pow _ _
  have h_e4_nonzero : (Δ ^ p).natDegree ≠ 0 := by
    have := hA.degree_bound_from_conditions
    have : 0 < p * Δ.natDegree := Nat.mul_pos hpp.pos (by omega)
    omega
  have height_bound_with_discriminant_height_and_lattice_definitions : Δ ^ p ≠ 0 := fun h => h_e4_nonzero (by rw [h, natDegree_zero])
  rw [← q_exists] at choice_extension homogeneous_scaling_result
  have hp' : (30 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have imaginary_part_inequality : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 30 * N by linarith) haN]
  have h_product_nonneg : (0 : ℤ) ≤ p * a * N := by positivity
  have h_an_ge_one : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have h_orthogonal_nilpotent : (0 : ℤ) ≤ degree_shift_bound_irreducibility_height_bounds p N := Nat.cast_nonneg _
  have tree_eval_degree_bound : nnreal_weighted_index a 0 (1 : K[X][X]) := by simpa using h_nat_degree_bound_2 0 0
  have h_weight_data_mul : ∀ (k : ℕ) (n : ℤ) (x : K[X][X]), nnreal_weighted_index a n x → nnreal_weighted_index a (k * n) (x ^ k) := by
    intro k n x hx
    induction k with
    | zero => simpa using tree_eval_degree_bound
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℤ) * n = k * n + n by push_cast; ring]
      exact hmul _ _ _ _ ih hx
  have eigenvector_condition_analytic_diophantine_approximation : nnreal_weighted_index a (a * N - a) (derivative G) := homogeneous_poly_deriv_at_zero _ _ hA.coeff_of_eval2_result
  have h_weight_data_2 : nnreal_weighted_index a (a * N - 1) (coeff_derivative_sum G) := hdt _ _ hA.coeff_of_eval2_result
  have prime_option_fn : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → nnreal_weighted_index a n Y →
      nnreal_weighted_index a (n - (Δ ^ p).natDegree) x := fun n x Y h_eval_nonzero hY =>
    (h_deriv_bound (n - (Δ ^ p).natDegree) (Δ ^ p) x height_bound_with_discriminant_height_and_lattice_definitions).1 (by rw [sub_add_cancel, h_eval_nonzero]; exact hY)
  obtain ⟨m, ρ, hu, hρ⟩ := coeffwise_mod_decomposition ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have weight_data_instance : nnreal_weighted_index a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ h_e4_nonzero
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG wronskian_valuation_bounds_2
    rw [hA.deg] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have main_conjunction_third_group_holds : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p = AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hb, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have exists_derivative_operator := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, main_conjunction_third_group_holds] at e1 e2 exists_derivative_operator
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul height_bound_with_discriminant_height_and_lattice_definitions]; exact degree_modByMonic_lt _ hG
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := by
    refine unique_remainder_mod_g ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, main_conjunction_third_group_holds]
    linear_combination e1 + AdjoinRoot.mk G c * exists_derivative_operator
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G := by
    refine unique_remainder_mod_g ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, main_conjunction_third_group_holds]
    linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * exists_derivative_operator
  have ht : C (Δ ^ p) * ((vanishing_of_t_entries - coeff_derivative_sum G ^ p * m) %ₘ G) = (R' + coeff_derivative_sum G ^ p * ρ) %ₘ G := by
    refine unique_remainder_mod_g ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, main_conjunction_third_group_holds]
    linear_combination e2 + AdjoinRoot.mk G (coeff_derivative_sum G) ^ p * exists_derivative_operator
  have h_forall_k_j : ∀ x : K[X][X], G ∣ x %ₘ G - x := fun x => AdjoinRoot.mk_eq_mk.1 (main_conjunction_third_group_holds x)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (vanishing_of_t_entries - coeff_derivative_sum G ^ p * m) %ₘ G, ρ, And.intro ?_ ?_, ?_, ?_, ?_,
    hmono _ _ _ (by rw [q_exists]; linarith) weight_data_instance, by rw [hq]; exact h_forall_k_j _, by rw [hs]; exact h_forall_k_j _, by rw [ht]; exact h_forall_k_j _⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, main_conjunction_third_group_holds]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, main_conjunction_third_group_holds]
    linear_combination e2 - AdjoinRoot.mk G (coeff_derivative_sum G) ^ p * AdjoinRoot.mk G m * hD
  · have h_weight_data : nnreal_weighted_index a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hmono _ _ _ (by linarith) choice_extension
    have W := prime_option_fn _ _ _ hq (infimum_related_value N _ G _ hG hA.deg hA.coeff_of_eval2_result (bound_add_diophantine_approximation_bounds_7 _ _ _ h_weight_data (hmul _ _ _ _ hA.omega_matrix_def weight_data_instance)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.arithmetic_expression_p_a_N; push_cast; nlinarith
  · have W := prime_option_fn _ _ _ hs (infimum_related_value N _ G _ hG hA.deg hA.coeff_of_eval2_result (hmul _ _ _ _ (h_weight_data_mul p _ _ eigenvector_condition_analytic_diophantine_approximation) weight_data_instance)).1
    refine hmono _ _ _ ?_ W
    unfold D.arithmetic_expression_p_a_N; push_cast; nlinarith
  · have h_weight_data : nnreal_weighted_index a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hmono _ _ _ (by nlinarith) homogeneous_scaling_result
    have W := prime_option_fn _ _ _ ht
      (infimum_related_value N _ G _ hG hA.deg hA.coeff_of_eval2_result (bound_add_diophantine_approximation_bounds_7 _ _ _ h_weight_data (hmul _ _ _ _ (h_weight_data_mul p _ _ h_weight_data_2) weight_data_instance)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.arithmetic_expression_p_a_N; push_cast; nlinarith

end bounded_height_framework.irreducibility_height_bounds
