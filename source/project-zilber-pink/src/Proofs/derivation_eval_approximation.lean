import Proofs.eigenprojection_rational_lift

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.auxiliary_structure_parametric_polynomial_construction_3
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.N.special_point_condition Matrix K
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (s : bounded_integral_element_bounded_integrality D R) {w : vec_2 D.n ℝ} {G : sq_matrix D.n ℤ}
include s
theorem small {P : gl_int D.n} (p : pure_shimura_bounds_composite_structure R P) {J : Set (Fin D.n)} {𝔮 : Submodule ℝ (vec_2 D.n ℝ)} (q : ∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ x) i = 0)
    (o : N.A.base_change_data 𝔮 w) {V : nat_le_mul_class D.n} (e : real_span_lie V = N.A.ev w 2) : ∃ G, multiplicative_submultiplicative (A 47 R) G (N.A.ev w 2) := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two s.1
  have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
  have : ∀ i j, sc_reaches_class (sc_from_ack_two s.1) (P⁻¹.1 i j).natAbs 0 := fun i j => .implies_X (p i j).2
  obtain ⟨π, a, b, c⟩ := existence_of_commuting_projection V
  have b' : ∀ x, map_to_real_x π *ᵥ x ∈ N.A.ev w 2 := fun x => e ▸ toR_mem_span_toR.2 fun φ => qlinear_map_matrix_vecMul_commute φ π x ▸ b _
  have c' : ∀ x ∈ N.A.ev w 2, map_to_real_x π *ᵥ x = x := fun x m => (real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x π).mulVecLin .id)).2
    (fun x m => (coe_matrix_vecMul_commute π x).trans (congrArg int_to_rat_coe (c x m))) (e.ge m)
  have d : derivation_eval_structure (A 40 R) (good_pair_structure_good_pair_approximation (gl_int_to_matrix_R ℝ P⁻¹) J) := by
    unfold good_pair_structure_good_pair_approximation ad_nilpotent_on_kernel
    exact predicate_approximation_truncation (sc_from_ack_two s.1) 40
  have h := ((cardinality_bound_real (gl_scaling_invariance.tower_one_lower_bound s.1) (count_in_set (sc_from_ack_two s.1) _ 40) d (x := map_to_real_x π) ⟨w, ⟨(q w).1 o.1, fun z m v u => N.A.J_mem_ev_J.1
    (o.2.1 z ((q z).2 m) v (N.A.J_mem_ev_J.2 u)), by rintro v _ _ _ _ rfl rfl rfl rfl; exact o.2.2 v⟩, (transpose_map ..).symm.trans (congrArg map_to_real_x a),
    fun x => N.A.J_mem_ev_J.1 (b' x), fun x m => c' x (N.A.J_mem_ev_J.2 m)⟩).2 (eigenprojections_countable _ _)).1
  replace h := fun i j => (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (K.P.algebraic_element_preserved_forward (Rat.castHom ℂ) (proportional_entries_from (h (i, j, ()))))).2.2.2.2.2.2 _ rfl
  have k : (A 45 R).factorial * A 45 R ≤ A 47 R := count_in_set (sc_from_ack_two s.1) (((sc_from_ack_two s.1).tower_10_pow_100 45).factorial * (sc_from_ack_two s.1).tower_10_pow_100 45) 47
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at h
  generalize A 45 R = r at h k
  choose f hf using fun i j => Nat.dvd_factorial (π i j).den_pos (h i j).1
  have z : int_matrix_to_real_matrix_quadratic_form_bounds (of fun i j => f i j * (π i j).num) = (r.factorial : ℝ) • map_to_real_x π := Matrix.ext fun i j => by
    simp only [int_matrix_to_real_matrix_quadratic_form_bounds, map_to_real_x, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hf i j, Rat.cast_def]
    push_cast
    field_simp
  have height_zero_real : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  refine ⟨of fun i j => f i j * (π i j).num, fun i j => ?_, fun x => ⟨fun m => ⟨(r.factorial : ℝ)⁻¹ • x, by
    rw [z, smul_mulVec, mulVec_smul, c' x m, smul_inv_smul₀ height_zero_real]⟩, ?_⟩⟩
  · rw [of_apply, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd r.factorial_pos (Dvd.intro_left _ (hf i j).symm))) (h i j).2 (abs_nonneg _)
      (Nat.cast_nonneg _)).trans (by exact_mod_cast k)
  · rintro ⟨v, rfl⟩
    rw [z, smul_mulVec]
    exact Submodule.smul_mem _ _ (b' v)

open Complex Filter Topology
theorem derivation_eval_structure_on_product_domain : derivation_eval_structure (A 99 R) fun p : ℝ × vec_2 D.n ℝ => hypothesis_structure_nonzero_weights D p.1 p.2 := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two s.1
  have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
  unfold hypothesis_structure_nonzero_weights
  exact bounded_equivalence_monotone (sc_from_ack_two s.1) 99
theorem derivation_eval_structure_combined_approximation : derivation_eval_structure (A 120 R) (analytic_path_structure D R) := fun w a w' a' e ⟨m, G, i, h⟩ => ⟨m, G, i, by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two s.1
  have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
  have : sc_reaches_class (sc_from_ack_two s.1) m 0 := ⟨i.1.trans s.2.1.1⟩
  have : ∀ j, K.algebraic_element ℝ (sc_from_ack_two s.1) (int_matrix_to_real_matrix_quadratic_form_bounds (G j)) 1 := fun j =>
    have : ∀ x y, sc_reaches_class (sc_from_ack_two s.1) (G j x y).natAbs 0 := fun x y => .implies_X ((i.2.choose_spec.2.2 j).choose_spec.2.1 x y)
    .int_matrix_cast_bounded_complex_field_properties
  have : sc_reaches_class (sc_from_ack_two s.1) (A 99 R) 99 := ⟨le_rfl⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two s.1) (derivation_eval_structure_on_product_domain s)).comp₂ (S := fun _ => hypothesis_structure_nonzero_weights D)
  have : derivation_eval_structure (A 120 R) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition G) := by
    unfold approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition
    exact bounded_equivalence_monotone (sc_from_ack_two s.1) 120
  exact this w a w' a' e h⟩
theorem diophantine_union {P : gl_int D.n} (p : pure_shimura_bounds_composite_structure R P) {c : ℝ} (c0 : 0 < c) : ∀ᶠ ρ in atTop, ∀ y, D.approximable_by_witness P c y → analytic_path_structure D (A 47 R) (ρ, y) := by
  obtain ⟨𝒞, -, fin, h⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.B.local_existence_power {y | D.approximable_by_witness P c y} Set.univ (fun ρ : ℝ => {y | analytic_path_structure D (A 47 R) (ρ, y)}) fun 𝒰 hS => by
    obtain ⟨J, 𝔮, m, w, S, C, B, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := ultrafilter_limit_decomposition P c0 𝒰 hS
    choose G hG using fun o => small s p a1 (a_le_t_minus_invR_times_J_with_Q o).1 (a_le_t_minus_invR_times_J_with_Q o).2.2.choose_spec
    choose σ hσ using fun j => ((hG (some j)).2 _).1 (ackermann_bound_by_A j).1
    choose ε ε0 hε using fun j => Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := (int_matrix_to_real_matrix_quadratic_form_bounds (G (some j))).mulVec)
      (int_matrix_to_real_matrix_quadratic_form_bounds _).mulVecLin.continuous_of_finiteDimensional _ _ (hσ j)).eventually (ackermann_bound_by_A j).2)
    obtain ⟨ρ, r1, r2⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun j => (eventually_ge_atTop ‖σ j‖).and
      (eventually_gt_atTop (ε j)⁻¹))).exists
    refine ⟨ρ, trivial, a7.mono fun y ⟨x, m, l, t, t0, tr⟩ => ⟨_, fun j => G (some j), ⟨a2, _, a3, ⟨_, hG _⟩, fun j => ⟨_, (a_le_t_minus_invR_times_J_with_Q _).2.1, hG _⟩⟩,
      x, σ, t, ⟨m, l.trans r1⟩, fun j => ⟨t0 j, fun i => (norm_le_pi_norm (σ j) i).trans (r2 j).1⟩, by simpa only [hσ] using tr,
      fun τ v k x m => (iterate_ack_four_le_ack_six _ (fun j => int_matrix_to_real_matrix_quadratic_form_bounds (G (some j.1)) *ᵥ v j) τ (fun j => hε _ ((dist_pi_lt_iff (ε0 _)).2 fun i => ?_) (((hG _).2 _).2 ⟨_, rfl⟩)) (fun j => (k j).1) x m).imp
        fun _ q => ⟨q.1, q.2.trans r1⟩⟩⟩
    have a := (k j).2 i
    have b := (inv_pos.2 (ε0 j.1)).trans (r2 _).2
    rw [abs_mul, abs_of_pos b, ← le_div_iff₀' b, one_div] at a
    exact a.trans_lt ((inv_lt_comm₀ (ε0 _) b).1 (r2 _).2)
  obtain ⟨B, hB⟩ := fin.bddAbove
  exact (eventually_ge_atTop B).mono fun ρ l y r =>
    let ⟨_, a, m, G, i, k⟩ := h y r; ⟨m, G, i, k.up ((hB a).trans l)⟩
end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.auxiliary_structure_parametric_polynomial_construction_3
