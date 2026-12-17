import Proofs.eight_fold_decomposition_transfer
import Proofs.scale_bounded_quadratic_form

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace scaling_relations_and_height_bounds

theorem multiples_of_relation {c : algebraic_closure_Q_galois_stabilizer_arithmetic} {n : ℕ} (h : is_integral_multiple c n) (a : ℕ) : is_integral_multiple c (a * n) := by
  obtain ⟨c', hc', e⟩ := h
  exact ⟨a * c', (isIntegral_natCast a).mul hc', by rw [Nat.cast_mul, ← e]; ring⟩

theorem complex_multiples_of_relation [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] {W ι : Type} [Add W] [Fintype ι] {p : W → ι → ℂ} {n : ℕ}
    (h : multiplication_closure_property p n) (k : ℕ) : multiplication_closure_property p (n * k) := by
  obtain ⟨S, T, hS, hT, h⟩ := h
  refine ⟨S, fun t a => k * T t a, hS, fun t a => (isIntegral_natCast k).mul (hT t a), fun b c => ?_⟩
  obtain ⟨y, h1, h2⟩ := h b c
  refine ⟨y, h1, fun t => ?_⟩
  rw [Nat.cast_mul, mul_comm (n : ℂ), mul_assoc, h2 t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem multivariate_multiples_invariant [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] {W ι : Type} {G : ℕ} {p : W → ι → ℂ} {f : Option (Fin G) → ι}
    {L : field_structure_def} {δ n : ℕ} {u₀ : Fin G → ℤ} {l : ι → MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic}
    {Φ : ι → (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic)[X]}
    (h : bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.spec_map_vanishing p f L δ n u₀ l Φ) (a : ℕ) :
    bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.spec_map_vanishing p f L δ (a * n) u₀ l Φ := by
  intro i
  obtain ⟨⟨equiv_fin_to_finsupp, de, one_point_to_flag, le, r, s, q, hrs, e, adjugate_times_eval⟩, ev⟩ := h i
  exact ⟨⟨equiv_fin_to_finsupp, de, one_point_to_flag, multiples_of_relation le a, r, s, q, hrs, e, multiples_of_relation adjugate_times_eval a⟩, ev⟩

theorem matrix_symm_identity {G M c : ℕ} (c₀ : 0 < c) (h : c * 4 = M) {Ω : Matrix (Fin G) (Fin G) ℂ} (sym_implies : Ω.IsSymm)
    (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4) : evaluation_2 4 Ω 0 b = evaluate_quadratic_form M Ω (period_domain_height_bound.scale_bounded_vector c₀ h b) := by
  simp [evaluate_quadratic_form, evaluation_2, extend_derivations_to_adjoin, period_domain_height_bound.scale_preserves_opaque_invariant, sym, theta_at_none_equals_base sym_implies, approximation_hypotheses_valuation_definitions.ex_zero]

theorem card_eq_ncard_of_weighted_sum (G : ℕ) : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4) = 16 ^ G := by
  simp [Fintype.card_prod, ← mul_pow]

theorem polynomial_lift_with_degree (hC : generic_point_condition_nash_blowing_up_tower) {L : field_structure_def} [NumberField L] {κ : Type} [Finite κ] (y : κ → L) :
    ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y) := by
  have := Fintype.ofFinite κ
  by_cases hy : y = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    simp only [hy, Pi.zero_apply, mul_zero]
    exact ⟨isIntegral_zero, by simp [house]⟩
  · exact (hC L κ y).1 hy

theorem exists_m_with_log_bound_and_divisibility [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] (hA : period_matrix_algebraicity_bound) (hC : generic_point_condition_nash_blowing_up_tower) {G M : ℕ} {L : field_structure_def} [NumberField L]
    (z : theta_data_structure G M L) (hz : z.i = lift_to_extended_index L) (hM : 4 ∣ M) (M₀ : M ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ Real.log m ≤ 16 ^ G * (finrank ℚ L * (2 * logHeight z.y)) ∧
      multiplication_closure_property (evaluate_period_matrix z.Ω) (4 ^ G * m ^ 2) := by
  obtain ⟨c, rfl⟩ := hM
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => M₀ (by rw [h])
  have e : c * 4 = 4 * c := mul_comm _ _
  obtain ⟨d, d₀, hd⟩ := polynomial_lift_with_degree hC z.y
  let y : extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4 → L := fun b => d * z.y (period_domain_height_bound.scale_bounded_vector c₀ e b)
  have hy : ∀ b, IsIntegral ℤ (y b) ∧ house (y b) ≤ Real.exp (2 * logHeight z.y) := fun b => hd _
  obtain ⟨m, m₀, hm, log_height_division_bound⟩ := (hC L _ y).2 _ (by have := logHeight_nonneg z.y; positivity) hy
  refine ⟨m, m₀, by rw [card_eq_ncard_of_weighted_sum] at hm; exact_mod_cast hm, hA G z.Ω (fun b => (y b : algebraic_closure_Q_galois_stabilizer_arithmetic)) m z.symm_implies ?_ fun b =>
    ⟨by simpa using (hy b).1.algebraMap (B := algebraic_closure_Q_galois_stabilizer_arithmetic), fun h => log_height_division_bound b fun h' => h (by simp [h'])⟩⟩
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  refine ⟨κ / z.i d, div_ne_zero infinite_place_coefficient_data ((map_ne_zero z.i).2 d₀), funext fun b => ?_⟩
  rw [matrix_symm_identity c₀ e z.symm_implies.1, hκ]
  have : z.i d ≠ 0 := (map_ne_zero z.i).2 d₀
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, y]
  rw [hz] at this ⊢
  simp only [lift_to_extended_index, RingHom.comp_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
    map_mul] at this ⊢
  field_simp

theorem mul_scalar_scaling_relations_and_height_bounds {L : field_structure_def} {G δ : ℕ} (d : L) (v : (Fin δ → Option (Option (Fin G))) → L) :
    constraint_vector (fun m => d * v m) = .C (.C (d : algebraic_closure_Q_galois_stabilizer_arithmetic)) * constraint_vector v := by
  simp only [constraint_vector, Finset.mul_sum, IntermediateField.coe_mul, map_mul, mul_assoc]

theorem preserved_under_scalar_mult {L : field_structure_def} {G δ : ℕ} {d : L} (d₀ : d ≠ 0)
    {v : (Fin δ → Option (Option (Fin G))) → L}
    (h : separable_nonconstant_poly (constraint_vector v)) : separable_nonconstant_poly (constraint_vector fun m => d * v m) := by
  have c₀ : (MvPolynomial.C (d : algebraic_closure_Q_galois_stabilizer_arithmetic) : MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic) ≠ 0 := by simpa using d₀
  rw [mul_scalar_scaling_relations_and_height_bounds]
  refine ⟨by rw [Polynomial.natDegree_C_mul c₀]; exact h.1, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 (Ne.isUnit ?_)) h.2
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 c₀

theorem exists_k_with_log_bound_and_factorization [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] (hC : generic_point_condition_nash_blowing_up_tower) (hR : polynomial_construction_with_height_bound) (hM : leading_coefficient_divisibility) {G M : ℕ}
    {L : field_structure_def} [NumberField L] (z : theta_data_structure G M L) (hz : z.i = lift_to_extended_index L) (M₀ : M ≠ 0)
    (hdvd : 4 * (tower_exponent_bound_matrix_quadratic_forms G 4).factorial ∣ M) {f : Option (Fin G) → extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4} (hf : vertical_independent z.Ω f)
    {D : ℕ}
    (hD : finrank ℚ L ≤ D) : ∃ k : ℕ, k ≠ 0 ∧
      Real.log k ≤ ((G + tower_exponent_bound_matrix_quadratic_forms G 4 + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
        (1 + 2 * ((G + 2 : ℝ) ^ tower_exponent_bound_matrix_quadratic_forms G 4 *
          ((G + 2 : ℝ) ^ tower_exponent_bound_matrix_quadratic_forms G 4 * D + tower_exponent_bound_matrix_quadratic_forms G 4 * logHeight z.y))) ∧
      ∃ u₀ l Φ, bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.spec_map_vanishing (evaluate_period_matrix z.Ω) f L (tower_exponent_bound_matrix_quadratic_forms G 4) k u₀ l Φ := by
  set δ := tower_exponent_bound_matrix_quadratic_forms G 4
  set A : ℝ := (G + 2 : ℝ) ^ δ
  set H : ℝ := 2 * (A * (A * D + δ * logHeight z.y))
  have h₀ := logHeight_nonneg z.y
  have A₀ : 0 ≤ A := by positivity
  have ratio_le_sum_cross : ∀ i, ∃ v : (Fin δ → Option (Option (Fin G))) → L, separable_nonconstant_poly (constraint_vector v) ∧
      (∀ m, IsIntegral ℤ (v m) ∧ house (v m) ≤ Real.exp H) ∧ ∀ b, evaluate_period_matrix z.Ω b (f none) ≠ 0 →
        (constraint_vector v).eval₂ (MvPolynomial.aeval (image_of_e_as_finset (evaluate_period_matrix z.Ω) f b)).toRingHom
          (boltzmann_factor (evaluate_period_matrix z.Ω) f b i) = 0 := by
    intro i
    obtain ⟨v, sep, ht, ev⟩ := hR G M L z hz M₀ hdvd f i hf
    have v₀ : v ≠ 0 := by
      rintro rfl
      simp [constraint_vector, separable_nonconstant_poly] at sep
    obtain ⟨d, d₀, hd⟩ := (hC L _ v).1 v₀
    refine ⟨fun m => d * v m, preserved_under_scalar_mult d₀ sep, fun m => ⟨(hd m).1, (hd m).2.trans ?_⟩, fun b hb => ?_⟩
    · have hF : (finrank ℚ L : ℝ) ≤ D := by exact_mod_cast hD
      simp only [H]
      gcongr
      calc logHeight v ≤ A * (A * finrank ℚ L + δ * logHeight z.y) := ht
        _ ≤ A * (A * D + δ * logHeight z.y) := by gcongr
    · rw [mul_scalar_scaling_relations_and_height_bounds, Polynomial.eval₂_mul, ev b hb, mul_zero]
  choose v ratio_le_sum_cross using ratio_le_sum_cross
  obtain ⟨u₀, k, k₀, hk, heq⟩ := hM L (extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4) G δ (G + δ + 16 ^ G + D) H v
    (by rw [card_eq_ncard_of_weighted_sum]; linarith) (by positivity) fun i => ⟨(ratio_le_sum_cross i).1, (ratio_le_sum_cross i).2.1⟩
  refine ⟨k, k₀, by exact_mod_cast hk, u₀, fun i => (constraint_vector (v i)).leadingCoeff,
    fun i => (constraint_vector (v i)).integralNormalization, fun i => ⟨heq i, fun b hb => ?_⟩⟩
  rw [show MvPolynomial.aeval (image_of_e_as_finset (evaluate_period_matrix z.Ω) f b) (constraint_vector (v i)).leadingCoeff =
      (MvPolynomial.aeval (image_of_e_as_finset (evaluate_period_matrix z.Ω) f b)).toRingHom (constraint_vector (v i)).leadingCoeff from rfl,
    Polynomial.integralNormalization_eval₂_leadingCoeff_mul (ratio_le_sum_cross i).1.1, (ratio_le_sum_cross i).2.2 b hb, mul_zero]

theorem log_inequality_bound_scaling_relations_and_height_bounds {G D δ : ℕ} {F h lm anticommuting_kernel_product : ℝ} (hF : F ≤ D) (hF0 : 0 ≤ F) (h₀ : 0 ≤ h)
    (hm : lm ≤ 16 ^ G * (F * (2 * h)))
    (hk : anticommuting_kernel_product ≤ ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
      (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))) :
    G * Real.log 4 + 2 * lm + anticommuting_kernel_product ≤
      ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ (2 * (G + δ + 16 ^ G + D) + 14) * (1 + h) := by
  set t := G + δ + 16 ^ G + D with ht
  set T : ℝ := (t : ℝ) + 2 with hT
  have zero_label : (t : ℝ) ≤ T := by linarith
  have iterated_tower_bounds : 2 ≤ T := by have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
  have spec_condition_a : 0 ≤ T := by linarith
  have h_aeval_ne_zero : (G : ℝ) ≤ t := by exact_mod_cast (le_add_right (le_add_right (le_add_right le_rfl)) : G ≤ t)
  have hG : (G : ℝ) ≤ T := h_aeval_ne_zero.trans zero_label
  have hD : (D : ℝ) ≤ T := le_trans (by exact_mod_cast (le_add_left le_rfl : D ≤ t)) zero_label
  have h_delta_le_t_2 : δ ≤ t := le_add_right (le_add_right (le_add_left le_rfl))
  have hδ : (δ : ℝ) ≤ T := le_trans (by exact_mod_cast h_delta_le_t_2) zero_label
  have pow_k_eq_16 : (16 : ℝ) ^ G ≤ T := le_trans (by exact_mod_cast (le_add_right (le_add_left le_rfl) : 16 ^ G ≤ t)) zero_label
  have diophantine_approximation_and_covering : 4 ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) iterated_tower_bounds 2
    norm_num at this
    exact this
  set X : ℝ := 1 + h with hX
  have torsion_bound_explicit : 1 ≤ X := by linarith
  set P : ℝ := T ^ t with hP
  have poly_q : 1 ≤ P := one_le_pow₀ (by linarith)
  have lie_adjoint_and_bilinear_forms : 1 ≤ P ^ 2 := one_le_pow₀ poly_q
  have hA : (G + 2 : ℝ) ^ δ ≤ P :=
    (pow_le_pow_left₀ (by positivity) (by linarith) δ).trans (pow_le_pow_right₀ (by linarith) h_delta_le_t_2)
  have h_poly_coeff_nonneg : 0 ≤ (G + 2 : ℝ) ^ δ := by positivity
  have norm_quotient_bound : (0 : ℝ) ≤ D := D.cast_nonneg
  have opaque_X_property_from_group_data : (G + 2 : ℝ) ^ δ * D + δ * h ≤ P * T * X := by
    have e1 : (G + 2 : ℝ) ^ δ * D ≤ P * T := mul_le_mul hA hD norm_quotient_bound (by linarith)
    have e2 : (δ : ℝ) * h ≤ P * T * h := by
      have : (δ : ℝ) ≤ P * T := hδ.trans (le_mul_of_one_le_left spec_condition_a poly_q)
      exact mul_le_mul_of_nonneg_right this h₀
    have phi_preserves_sum_condition : P * T * X = P * T + P * T * h := by rw [hX]; ring
    linarith
  have hH : 1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)) ≤ T ^ 3 * P ^ 2 * X := by
    have e1 : (G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h) ≤ P * (P * T * X) :=
      mul_le_mul hA opaque_X_property_from_group_data (by positivity) (by linarith)
    have e2 : (1 : ℝ) ≤ P ^ 2 * (T * X) := by
      have : (1 : ℝ) ≤ T * X := by
        have := mul_le_mul iterated_tower_bounds torsion_bound_explicit zero_le_one spec_condition_a
        linarith
      have := mul_le_mul lie_adjoint_and_bilinear_forms this zero_le_one (by positivity)
      linarith
    have phi_preserves_sum_condition : 3 * T ≤ T ^ 3 := by
      have := mul_le_mul_of_nonneg_left diophantine_approximation_and_covering spec_condition_a
      have e : T ^ 3 = T * T ^ 2 := by ring
      linarith
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right phi_preserves_sum_condition (by positivity : (0 : ℝ) ≤ P ^ 2 * X)
    have bounded_height_and_index_main_implication : P * (P * T * X) = P ^ 2 * (T * X) := by ring
    have nonzero_weight_existence_main_implication_chains_2 : 3 * T * (P ^ 2 * X) = 3 * (P ^ 2 * (T * X)) := by ring
    have h_weight_3 : T ^ 3 * (P ^ 2 * X) = T ^ 3 * P ^ 2 * X := by ring
    linarith
  have hlk : anticommuting_kernel_product ≤ T ^ 12 * P ^ 2 * X := by
    refine hk.trans ?_
    calc T ^ 9 * (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))
        ≤ T ^ 9 * (T ^ 3 * P ^ 2 * X) := by gcongr
      _ = T ^ 12 * P ^ 2 * X := by ring
  have hlm : 2 * lm ≤ 4 * T ^ 2 * X := by
    have e1 : (16 : ℝ) ^ G * (F * (2 * h)) ≤ T * (T * (2 * h)) := by
      gcongr
      exact hF.trans hD
    have e2 : 4 * T ^ 2 * h ≤ 4 * T ^ 2 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have phi_preserves_sum_condition : T * (T * (2 * h)) = 2 * T ^ 2 * h := by ring
    linarith
  have log_4_le_3 : G * Real.log 4 ≤ 3 * T ^ 2 * X := by
    have e1 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e2 : (G : ℝ) * Real.log 4 ≤ T * 3 := mul_le_mul hG e1 (Real.log_nonneg (by norm_num)) spec_condition_a
    have phi_preserves_sum_condition : T ≤ T ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T) spec_condition_a
      have e : T ^ 2 = T * T := by ring
      linarith
    have bounded_rational_projection_from_linear_map : 3 * T ^ 2 ≤ 3 * T ^ 2 * X := le_mul_of_one_le_right (by positivity) torsion_bound_explicit
    linarith
  have key : 7 * T ^ 2 ≤ T ^ 12 * P ^ 2 := by
    have a2 : (7 : ℝ) ≤ T ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) iterated_tower_bounds 10)
    calc 7 * T ^ 2 ≤ T ^ 10 * T ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ T ^ 10 * T ^ 2 * P ^ 2 := le_mul_of_one_le_right (by positivity) lie_adjoint_and_bilinear_forms
      _ = T ^ 12 * P ^ 2 := by ring
  have box_power : 2 * (T ^ 12 * P ^ 2) ≤ T ^ 14 * P ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ T ^ 2)
      (by positivity : (0 : ℝ) ≤ T ^ 12 * P ^ 2)
    have e : T ^ 14 * P ^ 2 = T ^ 2 * (T ^ 12 * P ^ 2) := by ring
    linarith
  have fin : T ^ (2 * t + 14) = T ^ 14 * P ^ 2 := by rw [pow_add, pow_mul', ← hP, mul_comm]
  rw [fin]
  have nat_index_eq := mul_le_mul_of_nonneg_right key (by linarith : (0 : ℝ) ≤ X)
  have pair_two_eq_add := mul_le_mul_of_nonneg_right box_power (by linarith : (0 : ℝ) ≤ X)
  have e1 : 3 * T ^ 2 * X + 4 * T ^ 2 * X = 7 * T ^ 2 * X := by ring
  have e2 : 2 * (T ^ 12 * P ^ 2) * X = 2 * (T ^ 12 * P ^ 2 * X) := by ring
  linarith

end scaling_relations_and_height_bounds

open scaling_relations_and_height_bounds in
theorem mk_n_pair : period_matrix_algebraicity_bound → generic_point_condition_nash_blowing_up_tower → polynomial_construction_with_height_bound → leading_coefficient_divisibility → norm_degree_bound := by
  intro hA hC hR hM _ G M L _ z hz M₀ hdvd f D hf hD
  obtain ⟨m, m₀, hm, height_sum_bound_root_of_unity_height⟩ := exists_m_with_log_bound_and_divisibility hA hC z hz (dvd_trans (dvd_mul_right 4 _) hdvd) M₀
  obtain ⟨k, k₀, hk, u₀, l, Φ, heq⟩ := exists_k_with_log_bound_and_factorization hC hR hM z hz M₀ hdvd hf hD
  refine ⟨4 ^ G * m ^ 2 * k, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m₀)) k₀, ?_,
    complex_multiples_of_relation height_sum_bound_root_of_unity_height k, u₀, l, Φ, multivariate_multiples_invariant heq _⟩
  have e : Real.log ((4 ^ G * m ^ 2 * k : ℕ) : ℝ) = G * Real.log 4 + 2 * Real.log m + Real.log k := by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast k₀), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have key := log_inequality_bound_scaling_relations_and_height_bounds (δ := tower_exponent_bound_matrix_quadratic_forms G 4) (by exact_mod_cast hD) (Nat.cast_nonneg _)
    (logHeight_nonneg z.y) hm hk
  rw [e, degree_bound_formula_eight_fold_decomposition_main]
  push_cast at key ⊢
  exact key

end matrix_quadratic_forms_2.field_jacobian_criterion_main
