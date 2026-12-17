module
public import Proofs.algebraic_element_closure

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private def sum_nat_abs_coeffs_schanuel_height_main {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_nat_abs_coeffs_extend_support {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : sum_nat_abs_coeffs_schanuel_height_main P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem nat_abs_sum_subadditive_mv_poly_content {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_schanuel_height_main (P + Q) ≤ sum_nat_abs_coeffs_schanuel_height_main P + sum_nat_abs_coeffs_schanuel_height_main Q := by
  classical
  rw [sum_nat_abs_coeffs_extend_support (P + Q) support_add, sum_nat_abs_coeffs_extend_support P Finset.subset_union_left,
    sum_nat_abs_coeffs_extend_support Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem height_monomial_bound {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeffs_schanuel_height_main (monomial m c) ≤ c.natAbs := by
  classical
  rw [sum_nat_abs_coeffs_extend_support _ support_monomial_subset]
  simp [coeff_monomial]

private theorem content_mul_le_mv_poly_content {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_schanuel_height_main (P * Q) ≤ sum_nat_abs_coeffs_schanuel_height_main P * sum_nat_abs_coeffs_schanuel_height_main Q := by
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  have house_zero_eq_zero_house_function_and_theta_polynomials : sum_nat_abs_coeffs_schanuel_height_main (0 : MvPolynomial σ ℤ) = 0 := by simp [sum_nat_abs_coeffs_schanuel_height_main]
  rw [hPQ]
  calc _ ≤ ∑ a ∈ P.support, sum_nat_abs_coeffs_schanuel_height_main (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.le_sum_of_subadditive sum_nat_abs_coeffs_schanuel_height_main house_zero_eq_zero_house_function_and_theta_polynomials.le nat_abs_sum_subadditive_mv_poly_content _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (Finset.le_sum_of_subadditive sum_nat_abs_coeffs_schanuel_height_main house_zero_eq_zero_house_function_and_theta_polynomials.le nat_abs_sum_subadditive_mv_poly_content _ _).trans
          (Finset.sum_le_sum fun b _ => (height_monomial_bound _ _).trans (Int.natAbs_mul _ _).le)
    _ = sum_nat_abs_coeffs_schanuel_height_main P * sum_nat_abs_coeffs_schanuel_height_main Q := by rw [sum_nat_abs_coeffs_schanuel_height_main, sum_nat_abs_coeffs_schanuel_height_main, Finset.sum_mul_sum]

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem property_monotone_in_degree_mv_poly_degree_monotonicity {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => integrality_degree_monotone_polynomial_homogenization_lift h (hq.2 k)⟩

private theorem property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} (h : g ≤ g') {x : K}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem product_degree_bound_homogenization_degree_bounds_2 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (content_mul_le_mv_poly_content P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem vgt_constant {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : main_estimates_and_descent g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change sum_nat_abs_coeffs_schanuel_height_main (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [sum_nat_abs_coeffs_extend_support _ (s := {0}) (by rw [C_apply]; exact support_monomial_subset), Finset.sum_singleton,
    coeff_zero_C]
  exact hm

private theorem linear_poly_height_bound {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : main_estimates_and_descent n c) :
    bounded_univariate_poly_of_mv n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [main_estimates_and_descent] using hc
  · simpa using vgt_constant (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using vgt_constant (σ := σ) (g := n) (m := 0) (by simp)

private theorem height_bound_sum_product (hM : algebraic_sum_product_matrix) (hC : charpoly_degree_bound_bounded_complexity_framework) {τ K : Type} [Field K] (y : τ → K)
    (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic) (h_decomp_component : bounded_univariate_poly_of_mv n V)
    (h_bound_58 : bounded_univariate_poly_of_mv n W) (hα : V.eval₂ (aeval y).toRingHom α = 0) (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ bounded_univariate_poly_of_mv ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ bounded_univariate_poly_of_mv ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW h_decomp_component h_bound_58 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, property_monotone_in_degree_mv_poly_degree_monotonicity hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, property_monotone_in_degree_mv_poly_degree_monotonicity hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem iterate_99_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (growth_function_lower_bound_b hG _))

private theorem chain_antitone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) :
    (m ^ 2 + 2 * m + 1) ^ 2 ≤ G x := by
  have h1 : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [h1]
  exact ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 2) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 x)

theorem main_theorem_hypotheses_implication_bounded_complexity_framework_3 : main_theorem_hypotheses_implication_bounded_complexity_framework_2 := by
  intro h_main_7 h_intro_75 hC hM poincare_modular_map G G' hL E g a b ha hb
  have hG := hL.1
  set n0 := g * g + 1 with quadratic_form_real_part_nonnegativity
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set shift_two := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  have h_n0_le_g : n0 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc n0 ≤ (g + 2) ^ 2 := by rw [quadratic_form_real_part_nonnegativity]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_chain_antitone : n1 ≤ G (G g) := chain_antitone hG h_n0_le_g (by have := growth_function_lower_bound_b hG g; omega)
  have h_shift_two_le_iterated : shift_two ≤ G (G (G g)) := chain_antitone hG h_chain_antitone (by have := growth_function_lower_bound_b hG (G g); omega)
  have h_ideal_gen_prop : (shift_two + 2) ^ 2 ≤ G' g := by
    have h4 : (shift_two + 2) ^ 2 ≤ G (G (G (G g))) := by
      have h3 := growth_function_lower_bound_b hG (G (G g))
      exact ((Nat.pow_le_pow_left (by omega : shift_two + 2 ≤ G (G (G g)) + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
    have h_iterate_bound_15 : G (G (G (G g))) ≤ G^[99] g := by
      rw [show 99 = 95 + 4 from rfl, Function.iterate_add_apply]
      exact iterate_99_bound hG 95 _
    exact h4.trans (h_iterate_bound_15.trans (hL.2 g))
  have hg0 : 2 * g ≤ n0 := by rw [quadratic_form_real_part_nonnegativity]; nlinarith
  have height_zero_one_bound : n0 ≤ n1 := by rw [hn1]; nlinarith
  have h12 : n1 ≤ shift_two := by rw [hn2]; nlinarith
  have hT : shift_two ≤ (shift_two + 2) ^ 2 := by nlinarith
  have h_good_seq_bound : 1 ≤ n0 := by omega
  obtain ⟨hia, hy, hm⟩ := h_main_7 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hia.1, property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hia.2,
    fun i => property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (hy i), fun m hm' => property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨mv_poly_add_coeff, h_cubic_bound_8, hca, mul_eq_zero_2, applied, coeff_bound, poly_add_coeff_prop⟩ := h_intro_75 E g a ha
    obtain ⟨tuple_x, weight_bracket_coefficients, hcb, h_analytic_cont, h_bound_58, h_5, h_continuation⟩ := h_intro_75 E g b hb
    have h_bounded_poly_2 : bounded_univariate_poly_of_mv n0 h_cubic_bound_8 := property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) coeff_bound
    have poly_height_mono : bounded_univariate_poly_of_mv n0 weight_bracket_coefficients := property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) h_5
    have hc : main_estimates_and_descent shift_two (mv_poly_add_coeff * tuple_x) := integrality_degree_monotone_polynomial_homogenization_lift (by omega) (product_degree_bound_homogenization_degree_bounds_2 hca hcb)
    have hc0 : aeval E.y (mv_poly_add_coeff * tuple_x) ≠ 0 := by rw [map_mul]; exact mul_ne_zero mul_eq_zero_2 h_analytic_cont
  ·
    have bounded_integral_power_and_root : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, independent_set_extension_defect_element, extension_defect, term_juycyd, h_degree_bound_31⟩ := height_bound_sum_product hM hC E.y n0 h_cubic_bound_8 _ _ _ applied (Polynomial.monic_X_sub_C tuple_x)
      h_bounded_poly_2 (linear_poly_height_bound h_good_seq_bound (integrality_degree_monotone_polynomial_homogenization_lift (by omega) hcb)) poly_add_coeff_prop (bounded_integral_power_and_root tuple_x)
    obtain ⟨-, derivation_integrality, threshold_bound_indexing_construction, h_root_degree_bound, h_root_degree_bound_2⟩ := height_bound_sum_product hM hC E.y n0 weight_bracket_coefficients _ _ _ h_bound_58 (Polynomial.monic_X_sub_C mv_poly_add_coeff)
      poly_height_mono (linear_poly_height_bound h_good_seq_bound (integrality_degree_monotone_polynomial_homogenization_lift (by omega) hca)) h_continuation (bounded_integral_power_and_root mv_poly_add_coeff)
    obtain ⟨⟨U, hU, b_in_k0, h_mem_nhds_2⟩, -⟩ := height_bound_sum_product hM hC E.y n1 independent_set_extension_defect_element derivation_integrality _ _ extension_defect threshold_bound_indexing_construction term_juycyd h_root_degree_bound h_degree_bound_31 h_root_degree_bound_2
    refine property_monotone_degree_transcendence_basis_existence_3_3 h_ideal_gen_prop (poincare_modular_map E.y shift_two (mv_poly_add_coeff * tuple_x) U (a + b) hc hc0 hU b_in_k0 ?_)
    rw [← h_mem_nhds_2, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, b_in_k0, h_mem_nhds_2⟩ := height_bound_sum_product hM hC E.y n0 h_cubic_bound_8 weight_bracket_coefficients _ _ applied h_bound_58 h_bounded_poly_2 poly_height_mono poly_add_coeff_prop h_continuation
    refine property_monotone_degree_transcendence_basis_existence_3_3 h_ideal_gen_prop (poincare_modular_map E.y shift_two (mv_poly_add_coeff * tuple_x) U (a * b) hc hc0 hU (property_monotone_in_degree_mv_poly_degree_monotonicity h12 b_in_k0) ?_)
    rw [← h_mem_nhds_2, map_mul]; ring_nf

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
