import Proofs.approximation_data_algebra
import Proofs.bounded_predicate_tower
import Proofs.homogeneous_linear_substitution
import Proofs.diophantine_lie_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.matrix_inverse_entry_bounds
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter
open approximation_data_main (monotone_lower_bound_preservation monotone_lower_bound_preservation_D monotone_bound_preservation_F monotone_in_first_arg_approximation_data_main exists_finite_set_bounded_card_compatibility)
open matrix_quadratic_form_bounds (matrix_eq_entrywise int_matrix_to_real_matrix_quadratic_form_bounds)
open tower_exp_and_integral_bounds renaming nat_poly_bound_growth_bound_predicates → q

section
variable {n x : ℕ} {M N Y : sq_matrix n ℤ} (l : n ≤ x)
include l
theorem dot_product_eval (h : ∀ i j, |M i j| ≤ x) : |M.det| ≤ (q (q x) : ℕ) := by
  refine (det_le (abv := AbsoluteValue.abs) h).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast tower_exp_and_integral_bounds.matrix_mul_span_mem ((Nat.factorial_le l).trans (tower_exp_and_integral_bounds.factorial_le_tower_exp x)) (tower_exp_and_integral_bounds.two_pow_q_leq_C (by omega) (by omega))
theorem weight_div_mul_left (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |(M * N) i j| ≤ (q (q x) : ℕ) :=
  (approximation_data_main.matrix_mul_span_mem u v i j).trans (Nat.cast_le.2 (tower_exp_and_integral_bounds.matrix_mul_span_mem (l.trans (tower_exp_and_integral_bounds.power_ge_self x)) (tower_exp_and_integral_bounds.matrix_mul_span_mem le_rfl le_rfl)))
theorem matrix_entry_bound_conjTranspose : (2 * x + 1) ^ (n * n) ≤ q (q x) := tower_exp_and_integral_bounds.two_pow_q_leq_C (by nlinarith [tower_exp_and_integral_bounds.sq_le_pow_three x]) ((tower_exp_and_integral_bounds.matrix_mul_span_mem l l).trans (by omega))
theorem on (i j) : |(1 : sq_matrix n ℤ) i j| ≤ x := by
  have := i.pos
  rw [one_apply]
  split_ifs <;> simp <;> omega
theorem unique_solution_bound (e : Y * N = M) (d : N.det ≠ 0) (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |Y i j| ≤ (q^[4] x : ℕ) := by
  have a : ∀ i j, |N.adjugate i j| ≤ (q (q x) : ℕ) := fun i j => by
    rw [adjugate_apply]
    refine dot_product_eval l fun r s => ?_
    rw [updateRow_apply]
    split_ifs
    · simpa only [one_apply, Pi.single_apply] using on l s i
    · exact v r s
  have := weight_div_mul_left (l.trans (tower_exp_and_integral_bounds.R_le_iterated_F 2 x)) (fun i j => (u i j).trans (Nat.cast_le.2 (tower_exp_and_integral_bounds.R_le_iterated_F 2 x))) a i j
  rw [← e, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans this
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n}
theorem make_tuple (γ : gl_int D.n) (y) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
theorem inj (γ : gl_int D.n) : Function.Injective (multiplicative_action_instance γ) := Function.LeftInverse.injective (make_tuple γ)
theorem small (sg : congruence_entry_bound) {R : ℕ} {P y} (b : growth_param_conditions R) (n : D.n ≤ R) (p : pure_shimura_bounds_composite_structure R P) (a : preserves_structure D.L D.y₀ γ) (h : D.approximable_by_witness P (1 / R) y)
    (k : point_satisfies_conditions R (multiplicative_action_instance γ y)) : pure_shimura_bounds_composite_structure (q^[10] (A 2 R)) γ := by
  obtain ⟨-, P₀, d, s, χ', w'⟩ := k
  obtain ⟨-, χ, w⟩ := fast_growing_bounds_algebraic.F.rational_polynomial_bounds.scaled_polynomial_bound a h
  have un : ∀ g : gl_int D.n, |g.1.det| = 1 := fun g => Int.isUnit_iff_abs_eq.1 (isUnits_det_units g)
  obtain ⟨U, hU⟩ : ∃ U, U = (γ * P)⁻¹.1 * P₀ := ⟨_, rfl⟩
  have e : (γ * P).1 * U = P₀ := by rw [hU, ← mul_assoc, Units.mul_inv, one_mul]
  have entrywise_differentiability_quadratic_form_factorization : |U.det| = |P₀.det| := by rw [hU, det_mul, abs_mul, un, one_mul]
  have r : R ≤ A 1 R := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl
  have r2 : R ≤ A 2 R := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl
  have c : 1 / (A 1 R : ℝ) ≤ 1 / R := one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) b)) (Nat.cast_le.2 r)
  have u := sg _ (A 1 R) _ U χ χ' (b.trans r) (n.trans r) (abs_ne_zero.1 (entrywise_differentiability_quadratic_form_factorization ▸ abs_ne_zero.2 d))
    (entrywise_differentiability_quadratic_form_factorization ▸ (dot_product_eval n s).trans (Nat.cast_le.2 (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (k := 2) b))) (monotone_lower_bound_preservation w c) (by
      have : int_matrix_to_real_matrix_quadratic_form_bounds P₀ = gl_int_to_matrix_R ℝ (γ * P) * int_matrix_to_real_matrix_quadratic_form_bounds U := e ▸ Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [this, transpose_mul] at w'
      simpa only [mul_assoc] using monotone_lower_bound_preservation w' c)
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at u
  have shift_two := n.trans r2
  have i := unique_solution_bound (Y := γ⁻¹.1) (shift_two.trans (tower_exp_and_integral_bounds.R_le_iterated_F 2 _)) (by rw [← e, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]) d
    (weight_div_mul_left shift_two (fun i j => (p i j).1.trans (Nat.cast_le.2 r2)) u) fun i j => (s i j).trans (Nat.cast_le.2 (r2.trans (tower_exp_and_integral_bounds.R_le_iterated_F 2 _)))
  have degree_triple := shift_two.trans (tower_exp_and_integral_bounds.R_le_iterated_F 6 _)
  exact fun r s => ⟨unique_solution_bound degree_triple γ.mul_inv (abs_ne_zero.1 (un _ ▸ one_ne_zero)) (on degree_triple) i r s, (i r s).trans (Nat.cast_le.2 (tower_exp_and_integral_bounds.R_le_iterated_F 4 _))⟩

theorem transitive_via (a : preserves_structure D.L D.y₀ γ) {v y} (h : D.good_matrix_predicate v y) : D.good_matrix_predicate (gl_int_to_matrix_R ℂ γ * v * gl_int_to_matrix_R ℂ γ⁻¹) (multiplicative_action_instance γ y) := by
  have e : D.embed_right_real (multiplicative_action_instance γ y) = gl_int_to_matrix_R ℂ γ * D.embed_right_real y * gl_int_to_matrix_R ℂ γ⁻¹ :=
    (congrArg (ad D.L ℂ) (funext fun i => by simp [unit_conjugate, multiplicative_action_instance, mulVec, dotProduct])).trans (ad_conjugation_by_int a (unit_conjugate y))
  have m : ∀ x y, gl_int_to_matrix_R ℂ γ * x * gl_int_to_matrix_R ℂ γ⁻¹ * (gl_int_to_matrix_R ℂ γ * y * gl_int_to_matrix_R ℂ γ⁻¹) = gl_int_to_matrix_R ℂ γ * (x * y) * gl_int_to_matrix_R ℂ γ⁻¹ := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc (gl_int_to_matrix_R ℂ γ⁻¹), (gl_int_to_matrix_R_inv γ).2, one_mul]
  have o : ∀ x, 1 - gl_int_to_matrix_R ℂ γ * x * gl_int_to_matrix_R ℂ γ⁻¹ = gl_int_to_matrix_R ℂ γ * (1 - x) * gl_int_to_matrix_R ℂ γ⁻¹ := fun x => by rw [mul_sub, sub_mul, mul_one, (gl_int_to_matrix_R_inv γ).1]
  have p : D.pm (multiplicative_action_instance γ y) = gl_int_to_matrix_R ℂ γ * D.pm y * gl_int_to_matrix_R ℂ γ⁻¹ := by
    rw [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.pm, e, sq, sq, m]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have l : D.filter_add_step (multiplicative_action_instance γ y) = gl_int_to_matrix_R ℂ γ * D.filter_add_step y * gl_int_to_matrix_R ℂ γ⁻¹ := by
    rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.filter_add_step, e, sq, sq, m]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨by rw [p, o, m, m, h.1, mul_zero, zero_mul], by rw [l, o, m, m, h.2, mul_zero, zero_mul]⟩
theorem perturbed_matrix (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (a : preserves_structure D.L D.y₀ γ) {y} (h : D.is_good_embedding_p_adic_galois_framework y) : D.is_good_embedding_p_adic_galois_framework fun t => multiplicative_action_instance γ (y t) := by
  refine ⟨fun i => ?_, fun t m => a.2.le ⟨_, h.2.1 t m, rfl⟩, h.2.2.imp fun t m => ⟨m.1, (inj γ).ne m.2⟩⟩
  obtain ⟨φ, d, e⟩ := ((ho D).2.1 (fun y => D.co D.y₀ y i) ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 γ a
  exact (d.comp (differentiableOn_pi.2 h.1) fun t m => ⟨_, h.2.1 t m, rfl⟩).congr fun t m => e _ (h.2.1 t m)
theorem rank_in_subset (tb : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) {n r : ℕ} (g g' : sq_matrix n ℂ) {w : ℂ → sq_matrix n ℂ} (h : matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise w)) (k : matrix_quadratic_form_bounds.is_algebraically_dependent r (matrix_eq_entrywise w)) :
    matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise fun t => g * w t * g') ∧ matrix_quadratic_form_bounds.is_algebraically_dependent r (matrix_eq_entrywise fun t => g * w t * g') := by
  have h' : ∀ i j, DifferentiableOn ℂ (fun t => w t i j) (Metric.ball 0 1) := fun i j => h (i, j)
  have e : ∀ t p, matrix_eq_entrywise (fun t => g * w t * g') t p = ∑ j, (∑ i, g p.1 i * w t i j) * g' j p.2 := fun _ _ => rfl
  have u : matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise fun t => g * w t * g') := fun p => by
    simp only [e]
    exact .fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ => (h' i j).const_mul (g p.1 i)).mul_const (g' j p.2)
  refine ⟨u, (tb _ _ r _ _ h u k).2 fun p => ?_⟩
  obtain ⟨Q, a⟩ : ∃ Q, ∀ t, matrix_eq_entrywise (fun t => g * w t * g') t p = MvPolynomial.eval (matrix_eq_entrywise w t) Q :=
    ⟨∑ j, (∑ i, MvPolynomial.C (g p.1 i) * MvPolynomial.X (i, j)) * MvPolynomial.C (g' j p.2), fun t => by
      simp only [e, map_sum, _root_.map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rfl⟩
  exact ⟨Polynomial.X - Polynomial.C Q, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C Q).map _).ne_zero⟩,
    fun t _ => by rw [a]; simp⟩
theorem replace_form {N K Z c : ℕ} {T ε : ℝ} (u : N * K ≤ Z) (k : (1 : ℝ) ≤ K) (t : 0 ≤ T) (e : ε ≤ 1) :
    N • (c * (K * T) ^ ε) ≤ (Z * c : ℕ) * T ^ ε := by
  have w := (Real.rpow_le_rpow_of_exponent_le k e).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (zero_le_one.trans k) t, nsmul_eq_mul, Nat.cast_mul, mul_left_comm (c : ℝ), ← mul_assoc, mul_assoc (Z : ℝ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w N.cast_nonneg).trans (by exact_mod_cast u)) (by positivity)

theorem fiberwise_approximation_from_scaling_hypotheses (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (tb : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) (sg : congruence_entry_bound) : fiberwise_approximation_with_scaling := by
  intro D M κ _ θ 𝒯 _ _ B R 𝔉 c P b n p h cn δ e W e0 W_divisibility_four T S v T1 hS hc
  classical
  have property_N : ∀ {γ}, γ ∈ D.tag_of M → preserves_structure D.L D.y₀ γ := fun m => (((lv D M).1 _).1 m).1
  have ring_homomorphism_composition_special_vectors_and_weights : ∀ γ ∈ D.tag_of M, ∀ y ∈ W, multiplicative_action_instance γ y ∈ W := by
    obtain ⟨𝒢, f, rfl⟩ := W_divisibility_four
    intro γ m y u
    have x : multiplicative_action_instance γ y ∈ D.X := (property_N m).2.le ⟨_, u.1, rfl⟩
    obtain ⟨s, -, z⟩ := (B.sep y u.1 _ x).2 ⟨γ, m, rfl⟩
    exact ⟨x, fun Q k => let ⟨⟨_, _, j⟩, _⟩ := f Q k; by rw [z, fast_growing_bounds_algebraic.B.p_adic_field_data.idempotent_trace_decomposition j, u.2 Q k, mul_zero]⟩
  obtain ⟨a, le_add_dup, a3, k⟩ : ∃ a, D.n ≤ a ∧ q^[3] a ≤ A 3 R ∧ ∀ y, D.approximable_by_witness P (1 / R) y → ∃ γ ∈ D.tag_of M, 𝔉 (multiplicative_action_instance γ y) ∧ pure_shimura_bounds_composite_structure a γ :=
    ⟨_, (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n).trans (tower_exp_and_integral_bounds.R_le_iterated_F 10 _), (Function.iterate_add_apply q 3 10 _).ge.trans
      ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (b.trans (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (by decide)).trans_eq gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence),
      fun y r => (h y r.1).imp fun γ u => ⟨u.1, u.2.1, small sg b n p (property_N u.1) r u.2.2⟩⟩
  choose! γ g1 g2 eta2_over_eta3_cubed using k
  obtain ⟨G, h_main_conjunction, G2⟩ := exists_finite_set_bounded_card_compatibility D.n a
  have K1 : (1 : ℝ) ≤ (q (q a) : ℕ) := Nat.one_le_cast.2 (tower_exp_and_integral_bounds.two_pow_q_leq_C (a := 1) (b := 0) (Nat.le_add_left 1 _) (Nat.zero_le _))
  have spec_condition_a := zero_le_one.trans T1
  obtain ⟨g, entropy_bound_m, hg⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := G.filter (· ∈ D.tag_of M)) (f := γ)
    (b := c δ e * ((q (q a) : ℕ) * T) ^ (1 / (e : ℝ)))
    (fun p m => Finset.mem_filter.2 ⟨(G2 _).2 (eta2_over_eta3_cubed p (hS p m).2.1), g1 p (hS p m).2.1⟩) ((replace_form ((tower_exp_and_integral_bounds.matrix_mul_span_mem ((G.card_filter_le _).trans (h_main_conjunction.trans (matrix_entry_bound_conjTranspose le_add_dup))) le_rfl).trans a3) K1 spec_condition_a
      ((div_le_one (Nat.cast_pos.2 e0)).2 (Nat.one_le_cast.2 e0))).trans_lt hc)
  obtain ⟨s, m⟩ := Finset.mem_filter.1 entropy_bound_m
  rw [G2] at s
  have mp : ∀ u : sq_matrix D.n ℤ, (g.1 * u * g⁻¹.1).map (Int.cast : ℤ → ℂ) = gl_int_to_matrix_R ℂ g * u.map Int.cast * gl_int_to_matrix_R ℂ g⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℂ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℂ)))
  obtain ⟨_, m1, _, double_poly_map, y, w, ar, hw, y0_in_domain_X, w_is_grade_zero, r1, iterate_f_bound⟩ := cn δ e W e0 W_divisibility_four _ ((S.filter (γ · = g)).image (multiplicative_action_instance g))
    (fun z => g.1 * v (multiplicative_action_instance g⁻¹ z) * g⁻¹.1) (one_le_mul_of_one_le_of_one_le K1 T1) (fun z u => by
      obtain ⟨z, u', rfl⟩ := Finset.mem_image.1 u
      obtain ⟨o, o'⟩ := Finset.mem_filter.1 u'
      obtain ⟨h1, h2, h3, h4⟩ := hS z o
      rw [make_tuple, mp]
      refine ⟨ring_homomorphism_composition_special_vectors_and_weights _ m z h1, o' ▸ g2 z h2, transitive_via (property_N m) h3, fun i j => ?_⟩
      have := approximation_data_main.matrix_mul_span_mem (approximation_data_main.matrix_mul_span_mem (fun i j => (s i j).1) (N := v z) (b := ⌊T⌋₊) fun i j => by
        rw [Int.natCast_floor_eq_floor spec_condition_a, Int.le_floor]
        exact_mod_cast h4 i j) (fun i j => (s i j).2) i j
      have x : D.n * (D.n * (a * ⌊T⌋₊) * a) ≤ q (q a) * ⌊T⌋₊ :=
        le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (tower_exp_and_integral_bounds.matrix_mul_span_mem (tower_exp_and_integral_bounds.matrix_mul_span_mem le_add_dup le_rfl) (tower_exp_and_integral_bounds.matrix_mul_span_mem le_add_dup le_rfl)))
      exact le_trans (by exact_mod_cast this.trans (Nat.cast_le.2 x)) (mul_le_mul_of_nonneg_left (Nat.floor_le spec_condition_a) (Nat.cast_nonneg _)))
    (by rwa [Finset.card_image_of_injective _ (inj g)])
  obtain ⟨z, u, rfl⟩ := Finset.mem_image.1 m1
  obtain ⟨z', u', rfl⟩ := Finset.mem_image.1 double_poly_map
  have r := rank_in_subset tb (gl_int_to_matrix_R ℂ g⁻¹) (gl_int_to_matrix_R ℂ g⁻¹⁻¹) hw r1
  refine ⟨z, (Finset.mem_filter.1 u).1, z', (Finset.mem_filter.1 u').1, _, _, perturbed_matrix ho (property_N (inv_mem m)) ar, r.1, by rw [y0_in_domain_X, make_tuple], ?_, r.2,
    fun t o => ⟨ring_homomorphism_composition_special_vectors_and_weights _ (inv_mem m) _ (iterate_f_bound t o).1, transitive_via (property_N (inv_mem m)) (iterate_f_bound t o).2⟩⟩
  rw [w_is_grade_zero, make_tuple, mp, ← mul_assoc, ← mul_assoc, (gl_int_to_matrix_R_inv g).2, one_mul, mul_assoc, (gl_int_to_matrix_R_inv g⁻¹).1, mul_one]

theorem auxiliary_conclusion_from_lv_and_index (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (idx : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) : main_implication_chain_analytic_diophantine_approximation := fun top_level_sigma_equals_base li ge a0 re monomial_inverse_map D C M M0 block_matrix_type => by
  obtain ⟨s, ζ, i⟩ := a0 D M _ _ _ M0 block_matrix_type (C.base M M0 block_matrix_type).1
  obtain ⟨c, PP, c0, r⟩ := fast_growing_bounds_algebraic.F.rational_polynomial_bounds.existence_positive_bound_from_hypotheses lv re idx D M M0
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨_, g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨bound_iterated, -⟩, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := (g.and (i.and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, pure_shimura_bounds_composite_structure b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le card_le_two_pow_T
  choose E e using fun P => monomial_inverse_map D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (one_le_pow_2 (iterate_99 F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun _ k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (a_le_t_minus_invR_times_J_with_Q P m) (sq_nonneg _)), k.2⟩,
      monotone_bound_preservation_F (top_level_sigma_equals_base D M _ _ _ M0 block_matrix_type (C.base M M0 block_matrix_type).1 s ζ F b f bound_iterated k_leq_R_bound P (block_matrix_assembly P m)) (monotone_in_first_arg_approximation_data_main a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, monotone_lower_bound_preservation_D w ((one_div_le p c0).2 card_le_two_pow_T)⟩

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.matrix_inverse_entry_bounds
