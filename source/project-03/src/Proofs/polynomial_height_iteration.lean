module
public import Proofs.bounded_span_coefficients
public import Proofs.poly_size_bounds
public import Proofs.diophantine_approx_polynomials
public import Proofs.homogeneous_poly_substitution
import all Proofs.homogeneous_poly_substitution

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d c : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : ℝ} {e : Fin (quadratic_in_m_t g d) → X.K}
  {la : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem bounded_product_coefficients (hG : good_function_structure_probabilistic_independence_bounds G) (hc : c ≤ G^[i] b) {n k l : ℕ} (hn : n ≤ G^[i] b)
    (exists_compatible_beta : k + l ≤ n) : bounded_height_representations X.F J e n (G^[i + 3] b)
      (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1 ^ k * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2 ^ l * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ^ (n - k - l)) := by
  have h_linear_map_3 : ∀ j : Fin 3, bounded_height_representations X.F J e 1 c (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la j) := fun j =>
    bounded_height_representations.unit_vector_list (l := fun a => (la j a : ℕ)) fun a => Nat.lt_succ_iff.mp (la j a).isLt
  have h := (((h_linear_map_3 1).pow k).mul ((h_linear_map_3 2).pow l)).mul ((h_linear_map_3 0).pow (n - k - l))
  rw [show k + l + (n - k - l) = n by omega] at h
  refine h.mono ?_
  have h1 : k * c ≤ G^[i + 1] b := hG.dual_scalar_mul_le ((show k ≤ n by omega).trans hn) hc
  have h2 : l * c ≤ G^[i + 1] b := hG.dual_scalar_mul_le ((show l ≤ n by omega).trans hn) hc
  have h3 : (n - k - l) * c ≤ G^[i + 1] b := hG.dual_scalar_mul_le ((show n - k - l ≤ n by omega).trans hn) hc
  exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1 h2) (hG.up h3 (by omega))

theorem polynomial_height_bound_diophantine_approximation_bounds_5 (hG : good_function_structure_probabilistic_independence_bounds G) (hc : c ≤ G^[i] b) {n : ℕ} (hn : n ≤ G^[i] b) {q : X.F[X][Y]}
    (hq : (make_size_from_height_scaled X.F J).half_module.size q ≤ G^[i] b) :
    bounded_height_representations X.F J e n (G^[i + 10] b) (poly_homogeneous_eval n q (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2)) := by
  unfold poly_homogeneous_eval
  have log_height_bound_2 : ∀ l ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1 - l),
      bounded_height_representations X.F J e n (G^[i + 4] b) (algebraMap X.F X.K ((q.coeff l).coeff k) * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1 ^ k *
        triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2 ^ l * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ^ (n - k - l)) := by
    intro l hl k hk
    rw [Finset.mem_range] at hl hk
    have hm := bounded_product_coefficients (X := X) (J := J) (e := e) (la := la) hG hc hn (show k + l ≤ n by omega)
    have hcf : (make_size_from_height_scaled X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 3] b :=
      hG.up ((make_size_from_height_scaled X.F J).coeff_bound_via_house hG ((make_size_from_height_scaled X.F J).poly_height_instance.coeff_bound_via_house hG hq l) k) (by omega)
    have h := (hm.smul hcf).mono (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := i + 3) le_rfl le_rfl)
    convert h using 1
    rw [Algebra.smul_def]
    ring
  have hinner : ∀ l ∈ Finset.range (n + 1), bounded_height_representations X.F J e n (G^[i + 6] b)
      (∑ k ∈ Finset.range (n + 1 - l), algebraMap X.F X.K ((q.coeff l).coeff k) * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1 ^ k *
        triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2 ^ l * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ^ (n - k - l)) := by
    intro l hl
    refine (bounded_height_representations.finsum_x (log_height_bound_2 l hl)).mono ?_
    rw [Finset.card_range]
    exact hG.dual_scalar_mul_le (hG.up ((Nat.sub_le _ _).trans (hG.iterate_succ_strict_growth hn)) (by omega)) (hG.iterate_succ_strict_growth le_rfl)
  refine (bounded_height_representations.finsum_x hinner).mono (hG.up ?_ (show i + 8 ≤ i + 10 by omega))
  rw [Finset.card_range]
  exact hG.dual_scalar_mul_le (hG.up (hG.iterate_succ_strict_growth hn) (by omega)) (hG.iterate_succ_strict_growth le_rfl)

variable (hG : good_function_structure_probabilistic_independence_bounds G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.bounded_generation_structure J e)
  (hE : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la E)
include hG hg hgb hd hc he hE

theorem good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_from_height {q : X.F[X][Y]} (hq : q.degree < (8 * g - 8 : ℕ))
    (hq_remaining : poly_degree_le (8 * g - 8) q)
    (h : bounded_height_representations X.F J e (8 * g - 8) (G^[i] b)
      (poly_homogeneous_eval (8 * g - 8) q (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2))) :
    (make_size_from_height_scaled X.F J).half_module.size q ≤ G^[i + 20] b := by
  classical
  have hs0 : triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ≠ 0 := hE.ne_zero_of_equiv.1
  have hnl : 8 * g - 8 ≤ G^[i + 3] b :=
    hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (by norm_num)) (hG.up hgb (by omega)))
  have weighted_monomial_function : Nat.card (Fin (quadratic_in_m_t g d)) ≤ G^[i + 6] b :=
    hG.fin_card_le_iterated_growth (hG.up (hG.dual_scalar_mul_le (hG.up (hG.iterate_succ_strict_growth hd) (show i + 1 ≤ i + 3 by omega))
      (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (by norm_num)) (hG.up (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hgb) (by omega)))) (by omega))
  have hcard : Nat.card (configuration_type_transcendence_size_parameter_2 (8 * g - 8)) ≤ G^[i + 6] b :=
    hG.subtype_card_le_iterated_growth _ (hG.up (hG.prod_card_le_iterated_growth (hG.fin_card_le_iterated_growth (hG.iterate_succ_strict_growth hnl))
      (hG.fin_card_le_iterated_growth (hG.up hnl (by omega)))) (by omega))
  have hmono : ∀ p : configuration_type_transcendence_size_parameter_2 (8 * g - 8), bounded_height_representations X.F J e (8 * g - 8) (G^[i + 6] b)
      (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1 ^ (p.1.1 : ℕ) * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2 ^ (p.1.2 : ℕ) *
        triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ^ (8 * g - 8 - p.1.1 - p.1.2)) := fun p =>
    (bounded_product_coefficients hG (hG.up hc (show i ≤ i + 3 by omega)) hnl p.2).mono (hG.up le_rfl (by omega))
  have hmem := evaluation_in_span_of_monomials q (coeff_eq_zero_of_degree_lt hq) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)
  obtain ⟨cf, hcf, hsum⟩ := bounded_generation_property.bounded_span_coefficients hG he.bounded_gen_prop weighted_monomial_function (hG.up hnl (by omega)) hcard hmono
    (h.mono (hG.up le_rfl (by omega))) hmem
  have v_le_bound_expr := aeval_expansion_formula_linear_recurrence_and_polynomial_bounds cf (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la) hs0
  have hq' := hq_remaining.homogeneous_to_aevalAeval hs0 (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2)
  have heq : q = bivariate_from_compositions cf := by
    rw [← sub_eq_zero]
    refine hE.poly_c_g_satisfies_condition.power_basis_linear_independence ?_ ?_
    · rw [hE.nat_degree_equals_A_degree hg]
      exact (degree_sub_le _ _).trans_lt (max_lt hq (bivariate_from_compositions_degree_bound cf))
    · rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ (pow_ne_zero (8 * g - 8) hs0) ?_
      simp only [ratio_first_second, ratio_first_third] at v_le_bound_expr ⊢
      rw [v_le_bound_expr, ← hsum, hq']
  have h_deg : ∀ k l, (make_size_from_height_scaled X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 17] b := by
    intro k l
    rw [heq, bivariate_from_compositions, finsetSum_coeff, finsetSum_coeff]
    refine (make_size_from_height_scaled X.F J).norm_finset_sum_le_padic_norm_bounds_and_embeddings hG (hG.fintype_card_le_iterated_growth (hG.up hcard (by omega))) fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hG.up (hcf p) (by omega)
      · exact (make_size_from_height_scaled X.F J).size_zero_le_iterated_bound hG
    · rw [coeff_zero]
      exact (make_size_from_height_scaled X.F J).size_zero_le_iterated_bound hG
  exact hG.up ((make_size_from_height_scaled X.F J).coeffwise_bound_implies_size_bound hG hq_remaining (hG.up hnl (by omega)) h_deg) (by omega)

end geometric_setup_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
