import Proofs.flat_approximation
import Proofs.house_height_bounds_2
import Proofs.minkowski_discriminant_bound
import Proofs.height_valuation_number_field

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace flat_degree_bounds

theorem card_subset_bound (r : ℕ) : Fintype.card (combinatorial_data_structure r) ≤ Fintype.card (move_type r) := by
  simp only [move_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem chain_antitone (r : ℕ) (hr : 1 ≤ r) : 8 * (r + 1) ^ 3 ≤ omega_tprod r * flat_degree_bound r + 1 := by
  simp only [omega_tprod, flat_degree_bound]
  have h : 1 ≤ 10 ^ 5 * r := by omega
  calc 8 * (r + 1) ^ 3 = 1 * (8 * (r + 1) ^ 3) := by ring
    _ ≤ 10 ^ 5 * r * (8 * (r + 1) ^ 3) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_succ _

theorem card_upper_bound_flat_degree_bounds (r : ℕ) (hr : 1 ≤ r) : Fintype.card (move_type r) ≤ flat_polynomial_degree r := by
  have hq := chain_antitone r hr
  have reduction_coordinate_height_dichotomy : (omega_tprod r * flat_degree_bound r + 1) ^ 2 ≤ flat_polynomial_degree r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (8 * (r + 1) ^ 3) ^ 2 ≤ (omega_tprod r * flat_degree_bound r + 1) ^ 2 := Nat.pow_le_pow_left hq 2
  have hc : Fintype.card (move_type r) ≤ (8 * (r + 1) ^ 3) ^ 2 := by
    simp only [move_type, combinatorial_data_structure, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring_nf
    nlinarith [Nat.zero_le (r ^ 6), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 3), Nat.zero_le r]
  omega

theorem lower_bound_at_least_three (r : ℕ) (hr : 1 ≤ r) : 3 ≤ flat_polynomial_degree r := by
  have hq := chain_antitone r hr
  have h1 : (omega_tprod r * flat_degree_bound r + 1) ^ 1 ≤ flat_polynomial_degree r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at h1
  omega

theorem log_height_triple_product_bound {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : transcendental_extension_setup x θ a b) :
    cone_height (a * b * (a + b)) ≤ 3 * θ := by
  have h1 := (quotient_etale_pderiv_vanishing.height_submultiplicative_main F (a * b * (a + b)) 1).2
  have h2 := (quotient_etale_pderiv_vanishing.height_submultiplicative_main F (a * b) (a + b)).1
  have h3 := (quotient_etale_pderiv_vanishing.height_submultiplicative_main F a b).1
  obtain ⟨ha, hb', hab, -⟩ := hb.le
  linarith

theorem theta_nonneg_flat_degree_bounds {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : transcendental_extension_setup x θ a b) :
    0 ≤ θ :=
  le_trans (Real.log_nonneg (le_max_left _ _)) hb.le.1


theorem linear_function_identity (t : ℕ) : ((digit_weight t : ℕ) : ℝ) = 30 * ((t : ℝ) + 1) := by
  simp [digit_weight]

theorem parameter_inequality_chain_flat_degree_bounds (t : ℕ) (h N L l X c : ℝ) (hN : 0 ≤ N) (hL : 0 ≤ L) (hl : 1 ≤ l) (hX : l ^ 2 ≤ X) (hc : 0 ≤ c)
    (hlt : (2 + 1 / ((t : ℝ) + 1)) * N + (2 + 1 / ((t : ℝ) + 1)) * L + (c + 40 * ((digit_weight t : ℕ) : ℝ) ^ 2) * X < h) :
    h + 320 * (l ^ 2 + L) ≤ 500 * h ∧ 40 * ((digit_weight t : ℕ) : ℝ) ^ 2 ≤ h ∧
    N + (1 + 2 / ((digit_weight t : ℕ) : ℝ)) * L ≤ (1 / 2 - 4 / ((digit_weight t : ℕ) : ℝ)) * h ∧ c * X ≤ h := by
  rw [linear_function_identity] at hlt ⊢
  set s : ℝ := 1 / ((t : ℝ) + 1) with hs
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact height_eq_one_when_in_ring
  have e2 : 2 / (30 * ((t : ℝ) + 1)) = s / 15 := by rw [hs]; field_simp; ring
  have eval_one_plus_three_sum_twelve : 4 / (30 * ((t : ℝ) + 1)) = 2 * s / 15 := by rw [hs]; field_simp; ring
  rw [e2, eval_one_plus_three_sum_twelve]
  have hm : (36000 : ℝ) ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 := by nlinarith
  have linear_le_tower : (1 : ℝ) ≤ l ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ X := le_trans linear_le_tower hX
  have c_le_x : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have h_dvd_count : 36000 * l ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hm1 : 40 * (30 * ((t : ℝ) + 1)) ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have h_family_bound : 0 ≤ (2 + s) * N := mul_nonneg (by linarith) hN
  have h_decomposition : 0 ≤ (2 + s) * L := mul_nonneg (by linarith) hL
  have hsum : (c + 40 * (30 * ((t : ℝ) + 1)) ^ 2) * X = c * X + 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by ring
  rw [hsum] at hlt
  refine ⟨by nlinarith, by linarith, ?_, by linarith⟩
  have hH : 0 ≤ h - (2 + s) * N - (2 + s) * L := by linarith
  have ha : 0 ≤ 1 / 2 - 2 * s / 15 := by linarith
  have ceiling_quotient_formula := mul_nonneg ha hH
  have degree_formula_local_embedding_approximation := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 7 - 4 * s)) hN
  have unit_shift_lemma := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 5 - 4 * s)) hL
  nlinarith

theorem symbol_p2_decomposition (p : ℕ) [Fact p.Prime] {r : ℕ} (f : combinatorial_data_structure r) :
    symbol p 2 f.fst_3 = ![symbol p 2 (X (.inl 0) : MvPolynomial (move_type r) ℤ), symbol p 2 (X (.inl 1)),
      symbol p 2 (X (.inl 0) : MvPolynomial (move_type r) ℤ) + symbol p 2 (X (.inl 1))] f.build_frame ∧
    symbol p 2 f.snd = ![symbol p 2 (X (.inl 1) : MvPolynomial (move_type r) ℤ), symbol p 2 (X (.inl 0)),
      symbol p 2 (X (.inl 0))] f.build_frame := by
  simp only [combinatorial_data_structure.fst_3, combinatorial_data_structure.snd]
  generalize f.build_frame = j
  fin_cases j <;> simp [symbol]

theorem evaluation_symbol_compatibility (scaled_eval_bound_2 : witt_poly_evaluation) {p : ℕ} [Fact p.Prime] {ι : Type} (B A : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (z : ι → witt_vector_over_Zp p) (i j : ι) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z (witt_bilinear_form B A (symbol p 2 (X i : MvPolynomial ι ℤ)) (symbol p 2 (X j))) =
      witt_bilinear_form B A (z i) (z j) := by
  have frame_derivative_formula := (scaled_eval_bound_2 p 2 0 ι Empty (fun e => e.elim) z (by norm_num)).2.1
  have c0 : ∀ l, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0) = (z l).coeff 0 :=
    fun l => by simpa using frame_derivative_formula (X l) 0 (by norm_num)
  have c1 : ∀ l, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1) = (z l).coeff 1 :=
    fun l => by simpa using frame_derivative_formula (X l) 1 (by norm_num)
  have hae : ∀ (Q : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (x y : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι),
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z (aeval ![x, y] Q) =
        aeval ![ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z x, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z y] Q := by
    intro Q x y
    have hf : (fun k => ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z (![x, y] k)) =
        ![ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z x, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) z y] := by
      funext k
      fin_cases k <;> rfl
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
  simp only [witt_bilinear_form, witt_cross_product, map_add, map_mul, map_sub, map_pow, hae, c0, c1]

end flat_degree_bounds

open flat_degree_bounds in
theorem flat_section_computability_result : flat_degree_bounds := by
  intro scaled_eval_bound_2 hbase hcov h_analytic_at_7 E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hr : 10 ≤ digit_weight t := by simp only [digit_weight]; omega
  have h_one_le_pow : 3 ≤ flat_polynomial_degree (digit_weight t) := lower_bound_at_least_three _ (by omega)
  obtain ⟨a, b, hb⟩ := hbase F x hx0 hx1
  have hN := nonneg_bounded_height_framework x
  have hL := house_degree_nonneg F
  have hd : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (1 + Real.log (finrank ℚ F)) ^ E := pow_le_pow_right₀ hd hE
  have hcast : ((flat_iteration_degree_bound C t : ℕ) : ℝ) =
      (C (flat_polynomial_degree (digit_weight t)) (flat_polynomial_degree (digit_weight t)) : ℝ) + 40 * ((digit_weight t : ℕ) : ℝ) ^ 2 := by
    simp [flat_iteration_degree_bound]
  rw [hcast] at hlt
  obtain ⟨h1, h2, h3, h4⟩ := parameter_inequality_chain_flat_degree_bounds t (diophantine_approximation_height_bounds.ht x) (diophantine_approximation_height_bounds.normalized_varying_places_height x) (normalized_log_discriminant_algebraic_number_theory_minkowski F) _ _ _ hN hL hd hX
    (Nat.cast_nonneg _) hlt
  have homogeneous_lift_valuation_coefficient_matrix_encoding : m3_bound_coefficient 2 F = 320 * ((1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    simp only [m3_bound_coefficient]; norm_num
  have h_spec_flat : 0 ≤ m3_bound_coefficient 2 F := by rw [homogeneous_lift_valuation_coefficient_matrix_encoding]; positivity
  obtain ⟨c, h_cont_diff_8, hcz, hadm⟩ := hcov F x _ a b (digit_weight t) hr hb (by rw [homogeneous_lift_valuation_coefficient_matrix_encoding]; linarith) h2 h3
  have h_siegel_exists := theta_nonneg_flat_degree_bounds hb
  obtain ⟨p, hp, σ, u, hu, h_fixes_mem, h_eta, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hC _ h_one_le_pow F (move_type (digit_weight t)) (combinatorial_data_structure (digit_weight t)) (combinatorial_data_structure (digit_weight t))
    (Fin 6 → Fin (omega_tprod (digit_weight t) * flat_degree_bound (digit_weight t) + 1)) _ c (a * b * (a + b))
    (card_upper_bound_flat_degree_bounds _ (by omega)) (le_trans (card_subset_bound _) (card_upper_bound_flat_degree_bounds _ (by omega)))
    (le_trans (card_subset_bound _) (card_upper_bound_flat_degree_bounds _ (by omega)))
    (by simp [Fintype.card_fun, flat_polynomial_degree]) le_rfl hb.eq.2
    (by
      rw [h_cont_diff_8]
      have hK : (3 : ℝ) ≤ flat_polynomial_degree (digit_weight t) := by exact_mod_cast h_one_le_pow
      nlinarith [log_height_triple_product_bound hb])
    (by rw [h_cont_diff_8]; linarith)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨B, A, half_r_s_eq, hframe, hnz⟩ := h_analytic_at_7 p hp2
  have hz : ∀ i : Fin 2, u ^ c.w (.inl i) * σ (c.z (.inl i)) = u * σ (![a, b] i) := fun i => by
    rw [(hcz i).1, (hcz i).2, pow_one]
  have hunit : IsUnit (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) * (u ^ c.w (.inl 1) * σ (c.z (.inl 1))) *
      (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) + u ^ c.w (.inl 1) * σ (c.z (.inl 1)))) := by
    rw [hz 0, hz 1]
    have e : u * σ (![a, b] 0) * (u * σ (![a, b] 1)) * (u * σ (![a, b] 0) + u * σ (![a, b] 1)) =
        u ^ 3 * σ (a * b * (a + b)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_add]; ring
    rw [e]
    exact (hu.pow 3).mul h_fixes_mem
  obtain ⟨i, hi⟩ := hnz _ _ hunit
  have hP : ∀ f : combinatorial_data_structure (digit_weight t), witt_bilinear_form (B i f.build_frame) (A i f.build_frame) (symbol p 2 f.fst_3) (symbol p 2 f.snd) =
      witt_bilinear_form (B i 0) (A i 0) (symbol p 2 (X (.inl 0) : MvPolynomial (move_type (digit_weight t)) ℤ))
        (symbol p 2 (X (.inl 1))) := fun f => by
    obtain ⟨e1, e2⟩ := symbol_p2_decomposition p f
    rw [e1, e2]
    exact hframe _ _ _ i f.build_frame
  have house_zero_eq_zero_house_function_and_theta_polynomials := homogeneous_form_eval_diophantine_approximation_main_2 _ (hadm p h_eta (B i) (A i) _ (fun v => half_r_s_eq i v) hP)
  rw [map_pow, evaluation_symbol_compatibility scaled_eval_bound_2] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact hi (pow_eq_zero_iff (by simp [omega_tprod]; omega) |>.mp house_zero_eq_zero_house_function_and_theta_polynomials)

end bounded_height_framework.Flat.paired_orthogonality
