module

public import Proofs.ultrapower_scaled_sequence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data} {d : entropy_structure A} (R : (filtration_matroid d σ).Real)
  {𝔏 : Type} [valued_complete_lattice 𝔏] (𝔘 : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem asymptotic_density_limit (hl : parameter_constraints_modular_lift_approximations σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.finite_step_range_condition (y J) ∧ A.finite_step_range_condition (z J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (r' J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.cross_entropy_sum (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam y) ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).nonunit_iff_valuation_lt_one (ξ • zmod_char_group_homomorphism 𝔘 lam z)))) := by
  have hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z := admissibility_from_rank_bound fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  obtain ⟨l, hf, hU, hb⟩ := hyperfilter_limit_nonempty R 𝔘 hl
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1, (h J).2.2.2.2.2.2⟩) hx
  have boolean_component_weight : R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l) = (ξ • zmod_char_group_homomorphism 𝔘 lam z).step_mean := by
    rw [hU]
    exact (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).f_of_f_is_identity _
  have hn : ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).nonunit_iff_valuation_lt_one (ξ • zmod_char_group_homomorphism 𝔘 lam z)).pt.1 =
      R.C.nat_poly_bound_growth_bound_predicates (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l)) (R.U l) := by
    rw [boolean_component_weight, hU]
    exact (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).g_first_coord_via_T _
  refine (corrected_sum_tendsto_target_lattice_data_construction_3 R 𝔘 hl hf
    (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _ hn
    (boolean_component_weight ▸ log_scaled_norm_convergence 𝔘 hl hz hx)).congr fun J => ?_
  rw [entropy_structure.cross_entropy_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hb J _ ((h J).1.2 i)]
theorem step_sum_subadditivity_bound {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.sub_module_closure_inductive S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (successor_x : A.finite_step_range_condition y)
    (frobenius_lift_degree_bound_result : A.finite_step_range_condition z)
    (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y r) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.entropy_with_trivial_index S₀ t (y.step i) +
          ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.entropy_with_trivial_index S₀ t (z.step i) -
        d.joint_deficiency y z - 24 * entropy_bound_m r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.entropy_with_trivial_index S₀ t ((y ⊞₂ z).step i) := by
  have key := d.gray_code_list one_pos (by exact_mod_cast hr) successor_x frobenius_lift_degree_bound_result (bounded_at_one_iff.2 hy)
    (bounded_at_one_iff.2 hz)
    (fun U => d.entropy_with_trivial_index S₀ t U + d.deg U) (by simp [d.height_bottom_zero_height_and_prime_bounds_3 h₀, d.algebraic_independence_from_number_field]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι)
    (by positivity) fun S S' hS hS' => d.distance_degree_submodular_inequality h₀ ht hS hS'
  have e : (2 * (r : ℤ)) = ((r + r : ℕ) : ℤ) := by push_cast; ring
  simp only [div_one, Nat.floor_natCast, mul_one, one_mul, e, Finset.sum_add_distrib] at key
  simp only [entropy_structure.joint_deficiency, entropy_structure.D, entropy_bound_m, hy.integral_equals_finite_sum (fun U => d.deg U) d.algebraic_independence_from_number_field d.degree_top_eq_zero_height_and_prime_bounds_2,
    hz.integral_equals_finite_sum (fun U => d.deg U) d.algebraic_independence_from_number_field d.degree_top_eq_zero_height_and_prime_bounds_2,
    (hy.bounded_step_additive hz).integral_equals_finite_sum (fun U => d.deg U) d.algebraic_independence_from_number_field d.degree_top_eq_zero_height_and_prime_bounds_2]
  linarith
theorem bilinear_form_subadditivity_lattice_data_construction (hl : parameter_constraints_modular_lift_approximations σ lam) (hc : 1 ≤ c) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z)
    {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.joint_deficiency (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ morphism_group R) (h0 : R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n.pt.1 = 0) :
    (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam y) n + (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam z) n - κ ≤
      (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam y ⊞₂ zmod_char_group_homomorphism 𝔘 lam z) n := by
  obtain ⟨l, hf, hnl⟩ := hn
  have boolean_component_weight : R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l) = 0 := hnl ▸ h0
  have existence_special_eigenvector : n.pt.1 = R.C.nat_poly_bound_growth_bound_predicates (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l)) (R.U l) := by
    rw [boolean_component_weight, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem l)]
    exact hnl
  have L := fun {w : ℕ → A.M.F} {k : ℕ} (hw : A.cubic_dominated_by_u_approximate_embedding_pairing lam k w) => corrected_sum_with_scaled_a_tendsto_target R 𝔘 hl hf
    (r := fun J => k * lam J) (fun J => ⟨(hw J).1, (hw J).2, le_rfl⟩) n existence_special_eigenvector
  have l_box_apply := L (hy.box hz)
  rw [ultralimit_additive 𝔘 hl hy hz] at l_box_apply
  have hm : Tendsto (fun J => 24 * entropy_bound_m (c * lam J) * (4 * (l.m J : ℝ)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 0) := by
    refine (((divergence_data.cubic_bounded_by_u.small_scalar_mul hl.le c).add l.rank).cubic_bounded_ratio_tendsto_zero (C := 96) ?_).congr'
      (.of_forall fun J => div_div _ _ _)
    filter_upwards [hl.equiv_nonzero_T] with J left_kernel_of_one_minus_eps
    have := mul_le_mul (entropy_bound_m_is_monotone (Nat.le_add_right (c * lam J) (l.m J)))
      (Nat.cast_le.2 (Nat.le_add_left (l.m J) (c * lam J))) (Nat.cast_nonneg _) (nonneg_something _)
    have h1 : (1 : ℝ) ≤ lam J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 left_kernel_of_one_minus_eps
    have g := nonneg_something (c * lam J)
    have g_at_base := mul_nonneg g (Nat.cast_nonneg (α := ℝ) (l.m J))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (g_at_base.trans this)]
  refine le_of_tendsto_of_tendsto
    (by simpa only [boolean_component_weight, zero_mul, mul_zero, sub_zero] using
      (((L hy).add (L hz)).sub_const κ).sub hm)
    (by simpa only [boolean_component_weight, zero_mul, mul_zero, sub_zero] using l_box_apply) ?_
  filter_upwards [h, hf.eventually_map_eq_top, hl.equiv_nonzero_T, σ.n_eventually_positive] with J left_kernel_of_one_minus_eps top ne hu
  have box := step_sum_subadditivity_bound (d := d) (l.word J) top
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) ne))
    (hy J).1 (hz J).1 (hy J).2 (hz J).2
  rw [Fintype.card_fin, ← add_mul] at box
  have pos : 0 < (lam J : ℝ) * σ.u J := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ne) hu
  rw [le_div_iff₀ pos, sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ pos.ne',
    div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne']
  linarith
theorem bilinear_form_subadditivity_B (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.joint_deficiency (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).B) (h0 : (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).atom_2 n = 0) :
    (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam y) n + (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam z) n - κ ≤
      (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam y ⊞₂ zmod_char_group_homomorphism 𝔘 lam z) n := by
  have matrix_to_complex : ∀ w : step_function_structure_entropy_decomposition_determinant 𝔏, ContinuousWithinAt (fun n => (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b w n)
      {x ∈ morphism_group R | R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 x.pt.1 = 0} n := fun w =>
    ((LipschitzOnWith.of_dist_le' (s := {x | (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).atom_2 x = 0}) fun a ha a' ha' => by
      simpa only [(valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b_scales_linearly, NNReal.coe_zero, zero_mul, sub_zero, Real.dist_eq] using
        ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).g_lipschitz_and_bilinear_bound w (((0 : ℝ≥0) • w).translate_step 0)).2.2.2.2 a a' ha ha').continuousOn
      n h0).mono fun x hx => hx.2
  exact ContinuousWithinAt.closure_le (zero_coord_preserved_in_closure R hn h0)
    (((matrix_to_complex _).add (matrix_to_complex _)).sub continuousWithinAt_const) (matrix_to_complex _) fun p hp =>
      bilinear_form_subadditivity_lattice_data_construction R 𝔘 hl (Nat.le_add_left 1 c) (hy.Le_antitone c.le_succ) (hz.Le_antitone c.le_succ) h hp.1
        hp.2
end lattice_data
end entropy_decomposition_determinant
