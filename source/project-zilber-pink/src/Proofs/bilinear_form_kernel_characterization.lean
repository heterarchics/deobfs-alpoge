import Proofs.parametrized_independent_family
import Proofs.residue_existence_property
import Proofs.adjoint_trace_form
import Proofs.analytic_dependence_pigeonhole
import Proofs.analytic_weierstrass_division
import Proofs.iterated_power_tower
import Proofs.weierstrass_l_submodule

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.submodule_fiber_cardinality_bounds
open almost_complex_lattice_automorphic Matrix MvPolynomial Filter Topology
open almost_complex_lattice_automorphic.N.analytic_path_existence (of_entries bounded_power_scalar_mul jet_implies)
variable {n q a a' c : ℕ}

theorem t_is_divisible_by_p {P : complex_matrix_analytic_diophantine_approximation n a} {Q : complex_matrix_analytic_diophantine_approximation n a'} (h : ∀ u, ∃ u', Q *ᵥ u' = P *ᵥ u) {Y : complex_matrix_analytic_diophantine_approximation c n} (e : Y * Q = 0) : Y * P = 0 :=
  Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨u, k⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec, ← k, mulVec_mulVec, e, zero_mulVec, zero_mulVec]
theorem iterate_R_ge_two {κ P P' Q v : algebraic_structure_data_centralizer_adjoin_approximation n} {Y : complex_matrix_analytic_diophantine_approximation n a} {Y' : complex_matrix_analytic_diophantine_approximation n a'} (u : κ.det ≠ 0) (e : κ * P = P'ᵀ * κ)
    (h1 : ∀ Z : algebraic_structure_data_centralizer_adjoin_approximation n, Z * Q = 0 ↔ Z * Y = 0) (h2 : ∀ Z : complex_matrix_analytic_diophantine_approximation a n, Z * P' = 0 ↔ Z * Y' = 0) : (κ * v * Y)ᵀ * Y' = 0 ↔ P * v * Q = 0 := by
  have k : ((κ * v * Y)ᵀ * P')ᵀ = κ * (P * v * Y) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e]
    simp only [Matrix.mul_assoc]
  rw [h1, ← h2, ← transpose_eq_zero, k]
  exact ⟨fun h => by rw [← nonsing_inv_mul_cancel_left κ (P * v * Y) u.isUnit, h, Matrix.mul_zero], fun h => by rw [h, Matrix.mul_zero]⟩
theorem linear_combination_of_evaluations (κ : algebraic_structure_data_centralizer_adjoin_approximation n) (S : complex_matrix_analytic_diophantine_approximation q a) (i : Fin n) (j : Fin a) : ∃ P : MvPolynomial (Fin n × Fin q) ℂ, P.IsHomogeneous 1 ∧
    ∀ G : complex_matrix_analytic_diophantine_approximation n q, eval (fun p => G p.1 p.2) P = (κ * (G * S)) i j :=
  ⟨∑ p, C (κ i p.1 * S p.2 j) * X p, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun G => by
    simp only [map_sum, map_mul, eval_C, eval_X, mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
theorem bilinear_deriv_lift (κ : algebraic_structure_data_centralizer_adjoin_approximation n) (S : complex_matrix_analytic_diophantine_approximation q a) (S' : complex_matrix_analytic_diophantine_approximation q a') : ∃ k : Fin a × Fin a' → Fin n × Fin n → MvPolynomial (Fin n × Fin q) ℂ,
    (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ (G : complex_matrix_analytic_diophantine_approximation n q) d, (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔
      (κ * of_entries d * (G * S))ᵀ * (G * S') = 0 := by
  choose P p1 p2 using linear_combination_of_evaluations (1 : algebraic_structure_data_centralizer_adjoin_approximation n) S
  choose Q q_bracket_bound pm_identity using linear_combination_of_evaluations κᵀ S'
  refine ⟨fun l p => P p.2 l.1 * Q p.1 l.2, fun l p => ((p1 _ _).mul (q_bracket_bound _ _)).totalDegree_le, fun G d => ?_⟩
  rw [← Matrix.ext_iff, Prod.forall, transpose_mul, transpose_mul κ, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [map_mul, p2, pm_identity, Matrix.one_mul]
  generalize κᵀ * (G * S') = W
  generalize G * S = Y
  refine forall₂_congr fun i j => Eq.congr ?_ rfl
  simp only [mul_apply, transpose_apply, Finset.mul_sum, Fintype.sum_prod_type, of_entries, of_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem valuation_comap_le (D : data_bundle_almost_complex_lattice_automorphic) (S₀ : algebraic_structure_data_centralizer_adjoin_approximation q) (S₁ : complex_matrix_analytic_diophantine_approximation q D.n) : ∃ k : (Fin q × Fin D.n) ⊕ Fin D.n × Fin q → Fin D.n × Fin D.n →
    MvPolynomial (Fin D.n × Fin q) ℂ, (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ y ∈ D.X, ∀ G, filtration_structure_filtration_weight_decomposition D S₀ S₁ y G → ∀ d,
      (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔ D.good_matrix_predicate (of_entries d) y := by
  obtain ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, k', unit_shift_lemma, pair_four_eq_neg_2⟩ := And.intro (bilinear_deriv_lift (transpose_relation D.L ℂ) S₀ S₁) (bilinear_deriv_lift (transpose_relation D.L ℂ) S₁ S₀)
  refine ⟨Sum.elim k k', Sum.rec matrix_right_inverse unit_shift_lemma, fun y h G f d => Sum.forall.trans ?_⟩
  have mm : D.pm y * D.pm y = D.pm y := N.matrix_regularity_and_sqrt.conjugate_matrix_is_idempotent (N.matrix_regularity_and_sqrt.uniform_ball h)
  have height_of_nat_inv_le_two : D.filter_add_step y * D.filter_add_step y = D.filter_add_step y := N.matrix_regularity_and_sqrt.pos_sqrt_mul_eigen_one (N.matrix_regularity_and_sqrt.times_matrix_equals_i_times (N.matrix_regularity_and_sqrt.uniform_ball h))
  have t : (D.pm y)ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * D.filter_add_step y := N.matrix_regularity_and_sqrt.ad_L_conjugate_transpose_relation _
  have t' := congrArg transpose t
  rw [transpose_mul, transpose_mul, transpose_transpose, L.ad_trace_form_symmetric] at t'
  have height_zero_real : ∀ {c} (Z : complex_matrix_analytic_diophantine_approximation c D.n), Z * (1 - D.pm y) = 0 ↔ Z * (G * S₀) = 0 := fun Z =>
    ⟨t_is_divisible_by_p fun u => ⟨(G * S₀) *ᵥ u, by rw [sub_mulVec, one_mulVec, (f.2.2 _).2 ⟨u, rfl⟩, sub_zero]⟩,
      t_is_divisible_by_p fun u => (f.2.2 _).1 (by rw [mulVec_mulVec, mul_sub, mul_one, mm, sub_self, zero_mulVec])⟩
  have r1 : ∀ {c} (Z : complex_matrix_analytic_diophantine_approximation c D.n), Z * D.filter_add_step y = 0 ↔ Z * (G * S₁) = 0 := fun Z =>
    ⟨t_is_divisible_by_p fun u => ⟨_, (f.2.1 _).2 ⟨u, rfl⟩⟩, t_is_divisible_by_p fun u => (f.2.1 _).1 (by rw [mulVec_mulVec, height_of_nat_inv_le_two])⟩
  exact and_congr ((matrix_left_inverse G d).trans (iterate_R_ge_two (L.M_nonsingular D.mem) t' height_zero_real r1)) ((pair_four_eq_neg_2 G d).trans (iterate_R_ge_two (L.M_nonsingular D.mem)
    (by rw [transpose_sub, transpose_one, mul_sub, sub_mul, t, mul_one, one_mul]) r1 height_zero_real))
theorem unfolding_x (k x : ℕ) : iterated_power_tower_bounded_height_finiteness k x = approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (2 ^ ·) ih
theorem rational_num_bound {b : ℕ} (δ e : ℕ) (B : growth_param_conditions b) (h : n ≤ b) : ∃ x, n * n + b ≤ x ∧ 2 * (δ * b) ≤ x ∧ 1 + 2 * b + (1 + 2 * b) ≤ x ∧ e ≤ x ∧
    zero_count_main.iterated_power_tower_bounded_height_finiteness (n * n + 14 + 11) x ≤ iterated_power_tower_bounded_height_finiteness (n ^ 2 + 40) (δ + e + b) := by
  obtain ⟨x, hx⟩ : ∃ x, δ + e + b = x := ⟨_, rfl⟩
  have bound_iterated : 65536 ≤ b := B
  have h1 := Nat.mul_le_mul (show n ≤ x by omega) (show n ≤ x by omega)
  have h2 := Nat.mul_le_mul (show δ ≤ x by omega) (show b ≤ x by omega)
  have h3 := Nat.mul_le_mul_right x (show 4 ≤ x by omega)
  have h4 : approximation_growth_bounds.Le 2 x (2 * (x * x)) := .mul .rational_num_bound (.mul (.le_of_le_R le_rfl) (.le_of_le_R le_rfl))
  refine ⟨2 * (x * x), by omega, by omega, by omega, by omega, ?_⟩
  rw [hx, unfolding_x, ← approximation_growth_bounds.unfolding_x, sq]
  exact ((approximation_growth_bounds.mono_right_2 _ (h4 (show 65536 ≤ x by omega))).trans (approximation_growth_bounds.polynomial_ring_hom_composition _ 2 x).le).trans (approximation_growth_bounds.iterated_op_monotone (by omega) x)

theorem valuation_eq_one_derivations_and_valuations (h_degree_bound_3 : approximation_growth_bounds.degree_bound_closure_properties_approximation_growth_bounds) (matrix_to_complex : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2) : analytic_fiberwise_bound := by
  classical
  rintro D κ _ θ M b a m q y T g ι G S₀ S₁ B hn affine_transform component_x aG hz ⟨J, _, _, L, K, ζ, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, main_result_final⟩ δ e _ he ⟨𝒢, h_main_conjunction, rfl⟩ Y S v hT hS hc
  have al := zero_count_main.A.number_field_extension_bound_main
  obtain ⟨F, f1, f2⟩ := approximation_growth_bounds.C.finite_subset_determines_variety_analytic_weierstrass 𝒢
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := valuation_comap_le D S₀ S₁
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds⟩ := rational_num_bound δ e B hn
  have cd : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have pair_set_bounded_dependence_structure : ∀ t, ζ t ∈ bounded_strip_region a := fun t => linear_bound_coefficient.le ⟨t, rfl⟩
  have block_extract_lower_right : bounded_strip_region a ⊆ full_partition_conditions 1 a := fun z h j => lt_trans (by norm_num) (h j).2
  have op : IsOpen (bounded_strip_region a) := by
    rw [bounded_strip_region, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  choose r unit_shift_lemma pair_four_eq_neg_2 using fun P : F => (h_main_conjunction P.1 (f1 P.2)).1
  have spectral_sum_mul_e : ∀ z ∈ bounded_strip_region a, (∀ P : F, eval (fun i => g z (ι i)) P.1 = 0) ↔ ∀ P ∈ 𝒢, eval (θ (y z)) P = 0 := fun z h => by
    obtain ⟨s, s0, u⟩ := (hz z h).1
    have : ∀ P : F, eval (θ (y z)) P.1 = 0 ↔ eval (fun i => g z (ι i)) P.1 = 0 := fun P => by
      rw [show θ (y z) = _ from funext u, approximation_growth_bounds.C.hom_preserves_smul (pair_four_eq_neg_2 P), mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
    exact ⟨fun w => f2 _ fun P => (this P).2 (w P), fun w P => (this P).1 (w _ (f1 P.2))⟩
  have iterate_f_bound := fun z h => matrix_left_inverse _ (affine_transform.2.1 (block_extract_lower_right h)) _ (hz z h).2.1
  choose! tt ht using fun p hp => show ∃ t, y (ζ t) = p from let ⟨_, u, w⟩ := (hS p hp).2.1; let ⟨t, o⟩ := linear_bound_coefficient.ge u; ⟨t, (congrArg y o).trans w⟩
  obtain ⟨_, a1, _, a2, d, η, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := approximation_growth_bounds.C.floor_log_theta_inverse_over_f (φ := fun (P : F) z => eval (fun i => g z (ι i)) P.1)
    (cf := fun l p z => eval (fun r : Fin D.n × Fin q => G z r.1 r.2) (k l p)) approximation_growth_bounds.C.analytic_weierstrass_division_claim al matrix_to_complex K abs_le_one_cases main_result_step_three
    (fun P t => (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 (component_x _ (pair_set_bounded_dependence_structure t)) (ι i)))
    (fun l p t => (AnalyticOnNhd.eval_mvPolynomial (k l p) _ trivial).comp (analyticAt_pi_iff.2 fun r => aG r.1 r.2 _ (pair_set_bounded_dependence_structure t)))
    (u := ∑ P : F, fun t => ‖eval (fun i => g (ζ t) (ι i)) P.1‖ ^ 2) (sum_mem fun P _ => (al.1 J L 0 _).1 x c0_prime_bound
      ((h_degree_bound_3 J L _ 0 _ 0).2.2.1 ((h_degree_bound_3 J L b δ 0 0).2.2.2.1 _ (fun i t => g (ζ t) (ι i)) P.1 (fun i => main_result_final (.inl (ι i)))
        ((pair_four_eq_neg_2 P).totalDegree_le.trans (unit_shift_lemma P)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      exact forall_congr' fun P => by simp)
    (fun l p => (h_degree_bound_3 J L b 2 0 0).2.2.2.1 _ (fun (r : Fin D.n × Fin q) t => G (ζ t) r.1 r.2) (k l p) (fun r => main_result_final (.inr r)) (matrix_right_inverse l p)) n0_times_c0_cubed_bound
    (c2 _ .inr x (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t p => v (y (ζ t)) p.1 p.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [spectral_sum_mul_e _ (pair_set_bounded_dependence_structure _), iterate_f_bound _ (pair_set_bounded_dependence_structure _), ht p hp]
      exact ⟨(hS p hp).1.2, (hS p hp).2.2.1, fun _ => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp p' hp' h => (ht p hp).symm.trans ((congrArg (fun t => y (ζ t)) h).trans (ht p' hp')), cd]
      exact (mul_le_mul (Nat.cast_le.2 n_is_positive_choice_cardinality_bounds) (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 delta_le_v0_times_two_pow_T))) (Real.rpow_nonneg (zero_le_one.trans hT) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 a1) (Finset.mem_image.1 a2)
  choose H H0 hH using h7
  rw [← h3] at h5
  have index_three : η 0 ∈ bounded_strip_region a := h3 ▸ pair_set_bounded_dependence_structure _
  have bound_iterated : AnalyticAt ℂ (fun s => D.co D.y₀ (y (η s))) 0 :=
    AnalyticAt.comp (g := fun z => D.co D.y₀ (y z)) (f := η) (affine_transform.2.2.1 _ (block_extract_lower_right index_three)) h2
  obtain ⟨ρ, r1, r2⟩ := bounded_power_scalar_mul (bound_iterated.eventually_analyticAt.and (h1.eventually_analyticAt.and ((h2.continuousAt.eventually
    ((op.eventually_mem index_three).and (eventually_nhdsWithin_iff.1 (hz _ index_three).2.2))).and
      (reduction_coordinate_height_dichotomy.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have extended_sum_with_sigma := fun t ht => affine_transform.2.1 (block_extract_lower_right (r1 t ht).2.2.1.1)
  refine ⟨p, hp, p', hp', fun t => y (η (ρ * t)), fun t => of_entries (d (ρ * t)), ⟨jet_implies fun t ht => (r1 t ht).1, extended_sum_with_sigma,
    by_contra fun o => h5 (r2 (fun s => η s = η 0) fun t ht => by_contra fun w =>
      o ⟨t, ht, by simpa only [mul_zero] using (r1 t ht).2.2.1.2 w⟩)⟩, jet_implies (f := d) fun t ht => (r1 t ht).2.1, ?_, ?_,
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨⟨extended_sum_with_sigma t ht, (spectral_sum_mul_e _ (r1 t ht).2.2.1.1).1 (r1 t ht).2.2.2.1.1⟩,
      (iterate_f_bound _ (r1 t ht).2.2.1.1 _).1 (r1 t ht).2.2.2.1.2⟩⟩
  · change y (η (ρ * 0)) = p
    rw [mul_zero, h3, ht p hp]
  · change of_entries (d (ρ * 0)) = _
    rw [mul_zero, h4, ht p' hp']
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl
end fast_growing_bounds_algebraic.analytic_diophantine_approximation.submodule_fiber_cardinality_bounds
