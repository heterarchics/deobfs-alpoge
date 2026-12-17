import Proofs.transcendence_degree_bounds_2
import Proofs.poly_coefficient_norms
import Proofs.degree_bound_growth_iterate

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (poly_degree_monotone_algebraic_independence_bounding evaluation_divisibility_monotone)

private theorem valuation_mul_ball_containment_transcendence {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) :
    bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_constant_number_field_approximation_and_witt_vectors {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_structure g (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m hm

private theorem poly_height_le_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hq.2 k)⟩

private theorem linear_poly_height_bound {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : bounded_height_number_field_structure n c) :
    bounded_univariate_poly_of_mv n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [bounded_height_number_field_structure] using hc
  · simpa using height_constant_number_field_approximation_and_witt_vectors (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using height_constant_number_field_approximation_and_witt_vectors (σ := σ) (g := n) (m := 0) (by simp)

private theorem height_bound_sum_product (hM : has_nat_size.algebraic_sum_product_matrix) (hC : has_nat_size.charpoly_degree_bound_bounded_complexity_framework) {τ K : Type} [Field K]
    (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic)
    (h_decomp_component : bounded_univariate_poly_of_mv n V) (h_bound_99 : bounded_univariate_poly_of_mv n W) (hα : V.eval₂ (aeval y).toRingHom α = 0)
    (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ bounded_univariate_poly_of_mv ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ bounded_univariate_poly_of_mv ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW h_decomp_component h_bound_99 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, poly_height_le_mono hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, poly_height_le_mono hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem succ_le_pow_succ {B k x : ℕ} (hB : 2 ≤ B) (h : x ≤ B ^ k) : x + 1 ≤ B ^ (k + 1) := by
  have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

private theorem iterated_square_plus_one_le_power {B k k' m : ℕ} (hB : 2 ≤ B) (hm : m + 1 ≤ B ^ k) (hk : 4 * k + 1 ≤ k') :
    (m ^ 2 + 2 * m + 1) ^ 2 + 1 ≤ B ^ k' := by
  have e : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [e]
  have h4 : (m + 1) ^ 4 ≤ B ^ (4 * k) := by rw [pow_mul']; exact Nat.pow_le_pow_left hm 4
  exact (succ_le_pow_succ hB h4).trans (Nat.pow_le_pow_right (by omega) hk)

private theorem tower_inequalities {g n0 n1 shift_two_2 : ℕ} (h0 : n0 = g * g + 1) (h1 : n1 = (n0 ^ 2 + 2 * n0 + 1) ^ 2)
    (h2 : shift_two_2 = (n1 ^ 2 + 2 * n1 + 1) ^ 2) :
    1 ≤ n0 ∧ 2 * g ≤ n0 ∧ g + 1 ≤ n0 ∧ n0 ≤ n1 ∧ n1 ≤ shift_two_2 ∧ shift_two_2 ≤ (shift_two_2 + 2) ^ 2 ∧ (shift_two_2 + 2) ^ 2 ≤ (g + 2) ^ 200 := by
  have hB : 2 ≤ g + 2 := by omega
  have s0 : n0 + 1 ≤ (g + 2) ^ 2 := by rw [h0]; nlinarith
  have s1 : n1 + 1 ≤ (g + 2) ^ 9 := by rw [h1]; exact iterated_square_plus_one_le_power hB s0 (by norm_num)
  have s2 : shift_two_2 + 1 ≤ (g + 2) ^ 37 := by rw [h2]; exact iterated_square_plus_one_le_power hB s1 (by norm_num)
  have main_theorem_chain_2_main_implication_chains : shift_two_2 + 2 ≤ (g + 2) ^ 38 := by have := succ_le_pow_succ hB s2; omega
  refine ⟨by omega, by rw [h0]; nlinarith, by rw [h0]; nlinarith, ?_, ?_,
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _), ?_⟩
  · rw [h1, show (n0 ^ 2 + 2 * n0 + 1) ^ 2 = (n0 + 1) ^ 4 by ring]
    exact (Nat.le_succ n0).trans (Nat.le_self_pow (by norm_num) _)
  · rw [h2, show (n1 ^ 2 + 2 * n1 + 1) ^ 2 = (n1 + 1) ^ 4 by ring]
    exact (Nat.le_succ n1).trans (Nat.le_self_pow (by norm_num) _)
  · calc (shift_two_2 + 2) ^ 2 ≤ ((g + 2) ^ 38) ^ 2 := Nat.pow_le_pow_left main_theorem_chain_2_main_implication_chains 2
      _ = (g + 2) ^ 76 := by rw [← pow_mul]
      _ ≤ (g + 2) ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem main_theorem_chain_1_instance : transcendence_degree_height_bounds.main_theorem_chain_transcendence_degree_height_bounds := by
  intro h_main_14 h_intro_115 hC hM poincare_modular_map E g a b ha hb
  beta_reduce
  set n0 := g * g + 1 with quadratic_form_real_part_nonnegativity
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set shift_two_2 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  obtain ⟨h_good_seq_bound, hg0, hg1, height_zero_one_bound, h12, hT, h_ideal_gen_prop⟩ := tower_inequalities quadratic_form_real_part_nonnegativity hn1 hn2
  generalize (g + 2) ^ 200 = top at h_ideal_gen_prop ⊢
  obtain ⟨hia, hy, hm⟩ := h_main_14 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, evaluation_divisibility_monotone (by omega) hia.1, evaluation_divisibility_monotone (by omega) hia.2,
    fun i => evaluation_divisibility_monotone (by omega) (hy i), fun m hm' => evaluation_divisibility_monotone (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨mv_poly_add_coeff, h_cubic_bound_12, hca, mul_eq_zero_2, applied_3, coeff_bound, poly_add_coeff_prop⟩ := h_intro_115 E g a ha
    obtain ⟨tuple_x, weight_bracket_coefficients, hcb, h_analytic_cont_3, h_bound_99, h_7, h_continuation⟩ := h_intro_115 E g b hb
    have h_bounded_poly_2 : bounded_univariate_poly_of_mv n0 h_cubic_bound_12 := poly_height_le_mono (by omega) coeff_bound
    have poly_height_mono : bounded_univariate_poly_of_mv n0 weight_bracket_coefficients := poly_height_le_mono (by omega) h_7
    have hc : bounded_height_number_field_structure shift_two_2 (mv_poly_add_coeff * tuple_x) := poly_degree_monotone_algebraic_independence_bounding (by omega) (valuation_mul_ball_containment_transcendence hca hcb)
    have hc0 : aeval E.y (mv_poly_add_coeff * tuple_x) ≠ 0 := by rw [map_mul]; exact mul_ne_zero mul_eq_zero_2 h_analytic_cont_3
  ·
    have bounded_integral_power_and_root : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, independent_set_extension_defect_element, extension_defect, term_jdudkk, h_degree_bound_46⟩ := height_bound_sum_product hM hC E.y n0 h_cubic_bound_12 _ _ _ applied_3 (Polynomial.monic_X_sub_C tuple_x)
      h_bounded_poly_2 (linear_poly_height_bound h_good_seq_bound (poly_degree_monotone_algebraic_independence_bounding (by omega) hcb)) poly_add_coeff_prop (bounded_integral_power_and_root tuple_x)
    obtain ⟨-, derivation_integrality, threshold_bound_indexing_construction, h_root_degree_bound, h_root_degree_bound_2⟩ := height_bound_sum_product hM hC E.y n0 weight_bracket_coefficients _ _ _ h_bound_99 (Polynomial.monic_X_sub_C mv_poly_add_coeff)
      poly_height_mono (linear_poly_height_bound h_good_seq_bound (poly_degree_monotone_algebraic_independence_bounding (by omega) hca)) h_continuation (bounded_integral_power_and_root mv_poly_add_coeff)
    obtain ⟨⟨U, hU, b_in_k0, h_mem_nhds_3⟩, -⟩ := height_bound_sum_product hM hC E.y n1 independent_set_extension_defect_element derivation_integrality _ _ extension_defect threshold_bound_indexing_construction term_jdudkk h_root_degree_bound h_degree_bound_46 h_root_degree_bound_2
    refine evaluation_divisibility_monotone h_ideal_gen_prop (poincare_modular_map E.y shift_two_2 (mv_poly_add_coeff * tuple_x) U (a + b) hc hc0 hU b_in_k0 ?_)
    rw [← h_mem_nhds_3, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, b_in_k0, h_mem_nhds_3⟩ := height_bound_sum_product hM hC E.y n0 h_cubic_bound_12 weight_bracket_coefficients _ _ applied_3 h_bound_99 h_bounded_poly_2 poly_height_mono poly_add_coeff_prop h_continuation
    refine evaluation_divisibility_monotone h_ideal_gen_prop (poincare_modular_map E.y shift_two_2 (mv_poly_add_coeff * tuple_x) U (a * b) hc hc0 hU (poly_height_le_mono h12 b_in_k0) ?_)
    rw [← h_mem_nhds_3, map_mul]; ring_nf

end bounded_height_framework.transcendence_degree_height_bounds
