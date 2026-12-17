module
public import Proofs.continuous_lub_selection
public import Proofs.height_limit_bound
public import Proofs.step_function_energy
public import Proofs.continuous_lub_embedding
public import Proofs.bounded_path_discretization
public import Proofs.sup_convolution_approximation
public import Proofs.coupling_measure_metric
public import Proofs.modular_lattice_metric
public import Proofs.step_function_lattice_metric

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field.field_galois_approximation.angle_step_function_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem pow_in_class {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) : v.T.o ∈ v.T.C Unit := by
  simpa [ring_like_structure_on_relation.sub_pow_unit_eq_id] using ring_like_structure_on_relation.pow_in_class (T := v.T) (ι := Unit)

theorem zero_mem_L {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) : v.T.o ∈ v.T.L Unit := by
  simpa [ring_like_structure_on_relation.sub_pow_unit_eq_id] using v.T.o_in_C_unit Unit

theorem angle_condition_implies_step_function_property {𝔏 : Type} [valued_complete_lattice 𝔏] {z : step_function_structure_entropy_decomposition_determinant 𝔏} {φ : ℝ} (hz : step_function_threshold_probabilistic_independence_bounds z φ) : z.bounded_support_step φ :=
  ⟨fun _ ha => hz.step_above_radius_is_top ha, hz.2⟩

theorem first_coord_upper_bound {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {z : step_function_structure_entropy_decomposition_determinant 𝔏} {φ : ℝ} (hz : step_function_threshold_probabilistic_independence_bounds z φ) :
    (v.step_function_map z).pt.1 ≤ v.T.nat_poly_bound_growth_bound_predicates (-φ) v.T.o := by
  refine v.sup_step_le_n (angle_condition_implies_step_function_property hz) (v.T.eval_of_le_member_in_le _ (zero_mem_L v)) fun β => ?_
  by_cases hβ : φ < β
  · rw [hz.2 β hβ, v.lattice_map_bot_is_bot, ring_like_structure_on_relation.shift_preserves_bot]
    exact bot_le
  · have hp := v.pure (z.step β)
    have ho : v.conjugate_tau (z.step β) ≤ v.T.o := by simpa [ring_like_structure_on_relation.sub_pow_unit_eq_id] using hp.2.1
    calc v.T.nat_poly_bound_growth_bound_predicates (-β) (v.conjugate_tau (z.step β)) ≤ v.T.nat_poly_bound_growth_bound_predicates (-β) v.T.o :=
          (ring_like_structure_on_relation.strict_mono_iff (-β) hp.1 (pow_in_class v)).2 ho
      _ ≤ v.T.nat_poly_bound_growth_bound_predicates (-φ) v.T.o := ring_like_structure_on_relation.antitone_in_time (by linarith) (pow_in_class v)

theorem perturbed_angle_lower_bound {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {z : step_function_structure_entropy_decomposition_determinant 𝔏} {φ δ : ℝ} (hz : step_function_threshold_probabilistic_independence_bounds z φ)
    (hδ : 0 < δ) : v.T.nat_poly_bound_growth_bound_predicates (φ + δ) v.T.o ≤ (v.step_function_map (z.quantize_step δ 0 hδ)).pt.1 := by
  have h_shift_translation := v.range_finite_2 _ (hz.step_approx_finite_range hδ)
  have htop : (z.quantize_step δ 0 hδ).step (-(φ + δ)) = ⊤ := (hz.quantize_step hδ).step_above_radius_is_top le_rfl
  have := h_shift_translation.1 ⟨-(φ + δ), rfl⟩
  simpa only [htop, v.matrix_sub_top_eq_pow, neg_neg] using this

theorem reciprocal_eventually_small {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hK.le

theorem epsilon_perturbation_bound {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {z : step_function_structure_entropy_decomposition_determinant 𝔏} {φ ε : ℝ} (hz : step_function_threshold_probabilistic_independence_bounds z φ)
    (hε : 0 < ε) : v.T.nat_poly_bound_growth_bound_predicates (φ + ε) v.T.o ≤ (v.step_function_map z).pt.1 := by
  set c : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.L Unit := ⟨v.T.nat_poly_bound_growth_bound_predicates (φ + ε) v.T.o, v.T.eval_of_le_member_in_le _ (zero_mem_L v)⟩
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let w : ℕ → step_function_structure_entropy_decomposition_determinant 𝔏 := fun k => z.quantize_step (1 / ((k : ℝ) + 1)) 0 (hδ k)
  have hlim : Tendsto (fun k : ℕ => valued_lattice.D1_lt_d (v.step_function_map (w k)).pt (v.step_function_map z).pt) atTop (𝓝 0) := by
    have inv_seq_tendsto_zero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have bound_monotone_exponent : Tendsto (fun k : ℕ => √(shifted_valued_lattice.rank (v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.L Unit)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by simpa using inv_seq_tendsto_zero.const_mul (√(shifted_valued_lattice.rank (v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.L Unit)))
    refine squeeze_zero (fun k => valued_lattice.dist_nonneg_modular_lattice_metric _ _) (fun k => ?_) bound_monotone_exponent
    refine (chain_of_boxes.map_contracting _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc dist (v.step_function_map (w k)) (v.step_function_map z) ≤ dist (w k) z := by
          simpa using v.lipschitz_one.dist_le_mul (w k) z
      _ = dist z (w k) := dist_comm _ _
      _ ≤ 1 / ((k : ℝ) + 1) * √(lift_sum_formula 𝔏) := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (hδ k) z
      _ = 1 / ((k : ℝ) + 1) := by rw [v.sub_unit_trivial, Real.sqrt_one, mul_one]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ k : ℕ in atTop, c ≤ (v.step_function_map (w k)).pt := by
    obtain ⟨K, hK⟩ := reciprocal_eventually_small hε
    filter_upwards [eventually_ge_atTop K] with k hk
    show v.T.nat_poly_bound_growth_bound_predicates (φ + ε) v.T.o ≤ (v.step_function_map (w k)).pt.1
    exact (ring_like_structure_on_relation.antitone_in_time (by linarith [hK k hk]) (pow_in_class v)).trans (perturbed_angle_lower_bound v hz (hδ k))
  exact valued_lattice.tendsto_le_of_eventually_le_modular_lattice_metric_3 (a := fun _ => c) (x := c)
    (by simpa [valued_lattice.dist_self_eq_zero_modular_lattice_metric] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    hlim homogeneous_form_eval_diophantine_approximation_main_2

theorem exact_angle_bound {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {z : step_function_structure_entropy_decomposition_determinant 𝔏} {φ : ℝ} (hz : step_function_threshold_probabilistic_independence_bounds z φ) :
    v.T.nat_poly_bound_growth_bound_predicates φ v.T.o ≤ (v.step_function_map z).pt.1 := by
  have hN := (v.step_function_map z).pt.2
  refine ring_like_structure_on_relation.le_of_le_neg_epsilon_all hN fun ε hε => ?_
  have hC : v.T.nat_poly_bound_growth_bound_predicates (φ + ε) v.T.o ∈ v.T.C Unit := v.T.power_in_span _ _ (pow_in_class v)
  have h := (ring_like_structure_on_relation.strict_mono_iff (-ε) hC (v.T.pointwise_bound Unit hN)).2 (epsilon_perturbation_bound v hz hε)
  rwa [← ring_like_structure_on_relation.add_apply_2 _ _ (pow_in_class v), show -ε + (φ + ε) = φ by ring] at h

theorem dual_angle_bound_via_base_point {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {y : step_function_structure_entropy_decomposition_determinant 𝔏} {φ : ℝ} (hφ : 0 ≤ φ)
    (hy : step_function_threshold_probabilistic_independence_bounds y.is_rat_of φ) : v.T.main_estimates_and_descent (v.nonunit_iff_valuation_lt_one y).pt.1 φ :=
  ⟨exact_angle_bound v hy, first_coord_upper_bound v hy⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.angle_step_function_bounds
