import Proofs.valuation_derivative_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

private theorem coeff_wise_mod_decomposition {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem height_multiplicativity_power {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : weighted_degree_bound_root_height_bound_homogenization_3 a n x) (k : ℕ) : weighted_degree_bound_root_height_bound_homogenization_3 a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using weighted_degree_bound_root_height_bound_homogenization_3.valuation_monomial_valuation_properties_3 (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

theorem auxiliary_polynomial_construction_root_height_bound_homogenization {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : setup_conditions_root_height_bound_homogenization p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs vanishing_of_t_entries R R' : K[X][X]}
    (h : divisibility_pair p G b c Δ q qs vanishing_of_t_entries R R') (hR : degree_bound_pair p a N 0 R R') :
    ∃ q' h_q_exists_5 h_q_prime : K[X][X], divisibility_pair p G b c Δ q' h_q_exists_5 h_q_prime R R' ∧
      weighted_degree_bound_root_height_bound_homogenization_3 a (degree_param_root_height_bound_homogenization p a N : ℕ) q' ∧
      weighted_degree_bound_root_height_bound_homogenization_3 a ((degree_param_root_height_bound_homogenization p a N : ℤ) - (a + 1) * p) h_q_exists_5 ∧
      weighted_degree_bound_root_height_bound_homogenization_3 a ((degree_param_root_height_bound_homogenization p a N : ℤ) - 2 * p) h_q_prime := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨choice_extension, homogeneous_scaling_result⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have imaginary_part_inequality := hA.one_le
  have hN2 := hA.two_le
  have wronskian_valuation_bounds_2 : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have q_exists : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.h_nat_degree_eq]
  have h_e4_nonzero : (Δ ^ p).natDegree ≠ 0 := by
    rw [q_exists]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have height_bound_with_discriminant_height_and_lattice_definitions : Δ ^ p ≠ 0 := fun h => h_e4_nonzero (by rw [h, natDegree_zero])
  rw [← q_exists] at choice_extension homogeneous_scaling_result
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have h_submodule_base_ge_one : (1 : ℤ) ≤ a := by exact_mod_cast imaginary_part_inequality
  have h_n2_applied : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have h_product_nonneg_2 : (0 : ℤ) ≤ p * a * N := by positivity
  have h_an_ge_one : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have eigenvector_condition_analytic_diophantine_approximation : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N - a) (derivative G) := hA.valuation_property_2.valuation_derivative_shifted
  have h_weight_data_2 : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N - 1) (formal_derivative_x G) := hA.valuation_property_2.valuation_derivative
  have prime_option_fn : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → weighted_degree_bound_root_height_bound_homogenization_3 a n Y →
      weighted_degree_bound_root_height_bound_homogenization_3 a (n - (Δ ^ p).natDegree) x := fun n x Y h_eval_nonzero hY =>
    (weighted_degree_bound_root_height_bound_homogenization_3.valuation_const_mul_iff_valuation_properties_3 height_bound_with_discriminant_height_and_lattice_definitions).1 (by rw [sub_add_cancel, h_eval_nonzero]; exact hY)
  have infimum_related_value : ∀ {n : ℤ} {u : K[X][X]}, weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a n (u %ₘ G) := fun hu =>
    (weighted_degree_bound_root_height_bound_homogenization_3.valuation_mod_div hG hA.natDegree_eq hA.valuation_property_2 hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := coeff_wise_mod_decomposition ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have weight_data_instance : weighted_degree_bound_root_height_bound_homogenization_3 a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ h_e4_nonzero
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG wronskian_valuation_bounds_2
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have main_conjunction_third_group_holds : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.divisibility_condition, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have exists_derivative_operator := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, main_conjunction_third_group_holds] at e1 e2 exists_derivative_operator
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul height_bound_with_discriminant_height_and_lattice_definitions]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, main_conjunction_third_group_holds] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * exists_derivative_operator)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * exists_derivative_operator)
  have ht : C (Δ ^ p) * ((vanishing_of_t_entries - formal_derivative_x G ^ p * m) %ₘ G) = (R' + formal_derivative_x G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (formal_derivative_x G) ^ p * exists_derivative_operator)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (vanishing_of_t_entries - formal_derivative_x G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, main_conjunction_third_group_holds]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, main_conjunction_third_group_holds]
    linear_combination e2 - AdjoinRoot.mk G (formal_derivative_x G) ^ p * AdjoinRoot.mk G m * hD
  · have h_weight_data : weighted_degree_bound_root_height_bound_homogenization_3 a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      choice_extension.mono (by linarith)
    refine (prime_option_fn _ _ _ hq (infimum_related_value (h_weight_data.add (hA.val_prop_x.mul weight_data_instance)))).mono ?_
    unfold degree_param_root_height_bound_homogenization; push_cast; nlinarith
  · refine (prime_option_fn _ _ _ hs (infimum_related_value ((height_multiplicativity_power eigenvector_condition_analytic_diophantine_approximation p).mul weight_data_instance))).mono ?_
    unfold degree_param_root_height_bound_homogenization; push_cast; nlinarith
  · have h_weight_data : weighted_degree_bound_root_height_bound_homogenization_3 a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      homogeneous_scaling_result.mono (by nlinarith)
    refine (prime_option_fn _ _ _ ht (infimum_related_value (h_weight_data.add ((height_multiplicativity_power h_weight_data_2 p).mul weight_data_instance)))).mono ?_
    unfold degree_param_root_height_bound_homogenization; push_cast; nlinarith

end multivariate_polynomial_homogeneous.heights_valuations_kahler
