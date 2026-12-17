module

public import Proofs.lwe_rounding_error
public import Proofs.sieve_domination_bounds
public import Proofs.free_lattice_independence
public import Proofs.uniform_independence_norm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.scalar_sum_integral_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

section Box

theorem scalar_mul_distributes_over_fold (c : ℝ≥0) (l : List w.A.M.F) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, smul_dist_add, ih]

theorem scalar_mul_sum_commutes {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) (c : ℝ≥0) :
    c • span_of_finset_pairwise s u = span_of_finset_pairwise s fun α => c • u α := by
  unfold span_of_finset_pairwise
  rw [scalar_mul_distributes_over_fold, List.map_map]
  rfl

theorem foldr_distance_bound {σ : Type} (l : List σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    push_cast
    linarith [op_lipschitz (u x) ((l.map u).foldr (· ⊞₂ ·) 0) (v x) ((l.map v).foldr (· ⊞₂ ·) 0), hd x]

theorem finset_sum_distance_triangle_inequality {σ : Type} (s : Finset σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ s.card * d := by
  unfold span_of_finset_pairwise
  rw [← Finset.length_toList]
  exact foldr_distance_bound _ u v hd

end Box

section zeta_distance_bilinear_bounds

theorem integral_operator_scalar_left (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n (c • a) b = c * weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem symmetric_in_b (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : weighted_integral_sum_additive_combinatorics_sieve n a b = weighted_integral_sum_additive_combinatorics_sieve n b a := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem integral_operator_scalar_right (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n a (c • b) = c * weighted_integral_sum_additive_combinatorics_sieve n a b := by
  rw [symmetric_in_b, integral_operator_scalar_left, symmetric_in_b]

theorem integrability_of_product_over_mu {a b : ℕ → ℝ → ℝ≥0} {lo : ℝ} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hf : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ :=
    (((ha m).coe_nnreal_real).mul (hb m).coe_nnreal_real).div measurable_id
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioo 1 lo) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ1 : (1 : ℝ) < μ := hμ.1
    have h0 : 0 ≤ (a m μ : ℝ) * b m μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
    have h2 : (a m μ : ℝ) * b m μ ≤ 1 * 1 :=
      mul_le_mul (by exact_mod_cast imaginary_part_inequality m μ) (by exact_mod_cast hb1 m μ) (NNReal.coe_nonneg _) zero_le_one
    linarith
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have h0 : a m μ = 0 := by
    by_contra h
    exact hμ.2 (hs m μ h)
  simp [h0]

theorem integral_operator_additive_first_arg (n : ℕ) (a a' b : ℕ → ℝ → ℝ≥0)
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0))
    (ha' : ∀ m, IntegrableOn (fun μ => (a' m μ : ℝ) * b m μ / μ) (Set.Ioi 0)) :
    weighted_integral_sum_additive_combinatorics_sieve n (a + a') b = weighted_integral_sum_additive_combinatorics_sieve n a b + weighted_integral_sum_additive_combinatorics_sieve n a' b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (ha m) (ha' m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end zeta_distance_bilinear_bounds

section combinatorial_structure_probabilistic_independence_bounds_3

variable {sc : sieve_parameter_context}

theorem dist_scaled_Y_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (c : ℝ≥0) (J : w.field_sieve_data sc q a)
    (J' : w.field_sieve_data sc q (c • a)) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    dist (c • J.Y X) (J'.Y X) ≤ (1 + c) * (10 * √(sc.e * sc.T)) := by
  have h1 := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w J hX)
  have h2 := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w J' hX)
  have h3 := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.cross_inner_product_approx w J J' hX)
  rw [integral_operator_scalar_left, integral_operator_scalar_right] at h2
  rw [integral_operator_scalar_right] at h3
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hc : (0 : ℝ) ≤ c := c.2
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ (1 + (c : ℝ)) * (10 * √(sc.e * sc.T)) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_left_nnreal, mul_pow, mul_pow, mul_pow, hs]
  set G := weighted_integral_sum_additive_combinatorics_sieve sc.n a a
  set n1 := norm_from_origin (J.Y X) ^ 2
  set composite_ceil := norm_from_origin (J'.Y X) ^ 2
  set i := inner_product_form (J.Y X) (J'.Y X)
  have ceiling_quotient_formula : (c : ℝ) ^ 2 * n1 ≤ (c : ℝ) ^ 2 * (G + 100 * sc.e * sc.T) :=
    mul_le_mul_of_nonneg_left (by linarith [h1.2]) (sq_nonneg _)
  have unit_shift_lemma : (c : ℝ) * ((c : ℝ) * G - 100 * sc.e * sc.T) ≤ (c : ℝ) * i :=
    mul_le_mul_of_nonneg_left (by linarith [h3.1]) hc
  nlinarith [ceiling_quotient_formula, unit_shift_lemma, h2.2]

theorem additive_in_third_arg (n : ℕ) (a b b' : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * a m μ / μ) (Set.Ioi 0))
    (hb' : ∀ m, IntegrableOn (fun μ => (b' m μ : ℝ) * a m μ / μ) (Set.Ioi 0)) :
    weighted_integral_sum_additive_combinatorics_sieve n a (b + b') = weighted_integral_sum_additive_combinatorics_sieve n a b + weighted_integral_sum_additive_combinatorics_sieve n a b' := by
  rw [symmetric_in_b, integral_operator_additive_first_arg n b b' a hb hb', symmetric_in_b n b a, symmetric_in_b n b' a]

theorem jacobian_sum_distance_bound {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (torsion_character_quotient_representation : w.field_sieve_data sc q a) (six_condition_conjunction_structure : w.field_sieve_data sc q b)
    (J : w.field_sieve_data sc q (a + b)) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    dist (torsion_character_quotient_representation.Y X ⊞₂ six_condition_conjunction_structure.Y X) (J.Y X) ≤ 30 * √(sc.e * sc.T) := by
  have ia := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrability_of_product_over_mu (a := a) (b := c) torsion_character_quotient_representation.iterative_join.1 hc torsion_character_quotient_representation.le_one hc1 torsion_character_quotient_representation.supp
  have ib := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrability_of_product_over_mu (a := b) (b := c) six_condition_conjunction_structure.iterative_join.1 hc six_condition_conjunction_structure.le_one hc1 six_condition_conjunction_structure.supp
  have C_implies : weighted_integral_sum_additive_combinatorics_sieve sc.n (a + b) (a + b) =
      weighted_integral_sum_additive_combinatorics_sieve sc.n a a + weighted_integral_sum_additive_combinatorics_sieve sc.n a b + (weighted_integral_sum_additive_combinatorics_sieve sc.n b a + weighted_integral_sum_additive_combinatorics_sieve sc.n b b) := by
    rw [integral_operator_additive_first_arg _ _ _ _ (ia _ J.iterative_join.1 J.le_one) (ib _ J.iterative_join.1 J.le_one),
      additive_in_third_arg _ _ _ _ (ia _ torsion_character_quotient_representation.iterative_join.1 torsion_character_quotient_representation.le_one) (ib _ torsion_character_quotient_representation.iterative_join.1 torsion_character_quotient_representation.le_one),
      additive_in_third_arg _ _ _ _ (ia _ six_condition_conjunction_structure.iterative_join.1 six_condition_conjunction_structure.le_one) (ib _ six_condition_conjunction_structure.iterative_join.1 six_condition_conjunction_structure.le_one)]
  have h_sum_additive : weighted_integral_sum_additive_combinatorics_sieve sc.n (a + b) a = weighted_integral_sum_additive_combinatorics_sieve sc.n a a + weighted_integral_sum_additive_combinatorics_sieve sc.n b a :=
    integral_operator_additive_first_arg _ _ _ _ (ia _ torsion_character_quotient_representation.iterative_join.1 torsion_character_quotient_representation.le_one) (ib _ torsion_character_quotient_representation.iterative_join.1 torsion_character_quotient_representation.le_one)
  have weighted_sum_add : weighted_integral_sum_additive_combinatorics_sieve sc.n (a + b) b = weighted_integral_sum_additive_combinatorics_sieve sc.n a b + weighted_integral_sum_additive_combinatorics_sieve sc.n b b :=
    integral_operator_additive_first_arg _ _ _ _ (ia _ six_condition_conjunction_structure.iterative_join.1 six_condition_conjunction_structure.le_one) (ib _ six_condition_conjunction_structure.iterative_join.1 six_condition_conjunction_structure.le_one)
  have auxiliary_hypotheses_bundle_implies_opaque_prop := symmetric_in_b sc.n a b
  have n1 := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w torsion_character_quotient_representation hX)
  have composite_ceil := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w six_condition_conjunction_structure hX)
  have degree_triple := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w J hX)
  have y2_lower_bound_by_one := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.cross_inner_product_approx w torsion_character_quotient_representation six_condition_conjunction_structure hX)
  have h_bregman_lipschitz := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.cross_inner_product_approx w J torsion_character_quotient_representation hX)
  have bregman_abs_bound := abs_le.1 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.cross_inner_product_approx w J six_condition_conjunction_structure hX)
  have height_product_bound_height_invariance_and_dependence := additive_pairing (J.Y X) (torsion_character_quotient_representation.Y X) (six_condition_conjunction_structure.Y X)
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ 30 * √(sc.e * sc.T) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_sq_expansion_normed_cone_structure, norm_sq_expansion, inner_symm_normed_cone_structure (torsion_character_quotient_representation.Y X ⊞₂ six_condition_conjunction_structure.Y X), mul_pow, hs]
  linarith [n1.2, composite_ceil.2, degree_triple.2, y2_lower_bound_by_one.2, h_bregman_lipschitz.1, bregman_abs_bound.1]

theorem sieve_lower_bound_sixty_n_sqrt (hT : sieve_condition sc) {n : ℝ} (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ sc.T ^ (1 / 1000 : ℝ)) :
    60 * n * √(sc.e * sc.T) ≤ sieve_decay_power sc 1 * √n := by
  have analytic_approx : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have norm_eq_self_2 : n ≤ sc.T := by
    refine hn.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_e2_nonneg : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hT.2.2
    rw [Real.rpow_neg h_t_pos_2.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hp : 0 < sc.T ^ 20 := by positivity
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have field_descent_to_polynomial : sc.T ^ 5 ≤ sc.T ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_e_sq_le_iterate : sc.e * sc.T ^ 5 ≤ 1 := (mul_le_mul_of_nonneg_left field_descent_to_polynomial he.le).trans h_e2_nonneg
  have v_le_bound_expr : (60 * √n * √(sc.e * sc.T)) ^ 2 ≤ (32 / sc.T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt quadratic_form_real_part_nonnegativity, Real.sq_sqrt (by positivity), div_pow]
    rw [le_div_iff₀ (by positivity)]
    have h1 : n * (sc.e * sc.T) * sc.T ^ 2 ≤ sc.e * sc.T ^ 4 := by
      have : n * (sc.e * sc.T) * sc.T ^ 2 = n * (sc.e * sc.T ^ 3) := by ring
      rw [this, show sc.e * sc.T ^ 4 = sc.T * (sc.e * sc.T ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right norm_eq_self_2 (by positivity)
    have h2 : sc.e * sc.T ^ 4 * 100 ≤ 1 := by
      have : sc.e * sc.T ^ 4 * 100 ≤ sc.e * sc.T ^ 4 * sc.T := mul_le_mul_of_nonneg_left analytic_approx (by positivity)
      have e' : sc.e * sc.T ^ 4 * sc.T = sc.e * sc.T ^ 5 := by ring
      linarith
    nlinarith [h1, h2]
  have hle : 60 * √n * √(sc.e * sc.T) ≤ 32 / sc.T :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 v_le_bound_expr
  have h_sum_bound_3 := pointwise_domination_bounds.lower_bound_on_pointwise_domination_bounds hT
  have hsn : 0 ≤ √n := Real.sqrt_nonneg n
  calc 60 * n * √(sc.e * sc.T) = √n * (60 * √n * √(sc.e * sc.T)) := by
        linear_combination (-60 * √(sc.e * sc.T)) * Real.mul_self_sqrt quadratic_form_real_part_nonnegativity
    _ ≤ √n * sieve_decay_power sc 1 := mul_le_mul_of_nonneg_left (hle.trans h_sum_bound_3) hsn
    _ = sieve_decay_power sc 1 * √n := mul_comm _ _

end combinatorial_structure_probabilistic_independence_bounds_3

end spectral_character_approximation.zmod_equidistribution_main.scalar_sum_integral_bounds
