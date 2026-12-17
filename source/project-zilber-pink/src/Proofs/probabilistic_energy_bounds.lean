module

public import Proofs.rational_approximation_shadowing
public import Proofs.dense_approximation_bounds_2
import Proofs.expectation_filter_bound
import Proofs.projection_norm_lipschitz
import Proofs.rat_approximation_projection_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space matrix_reduction_relation

theorem weight_exception_sum_bound.existence_of_good_theta_probabilistic_independence_bounds {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ
    → product_dimension_structure C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 <
        ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : weight_exception_sum_bound ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ weight_exception_sum_bound (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (product_dimension_structure C₀ J)
  set good := Finset.univ.filter fun p : product_dimension_structure C₀ J => (𝔼 θ, f θ p) ≤ B
  have e₁ : (𝔼 θ, (f₀ θ + m) / τ) ≤ (B₀ + m) / τ := by
    rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    gcongr
  have e₂ : (𝔼 θ, (∑ p ∈ good, f θ p) / good.card) ≤ B := by
    rw [← Finset.expect_div, Finset.expect_sum_comm]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB0 ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    ((Finset.expect_add_distrib ..).trans_le (add_le_add e₁ e₂))
  have u₀ : 0 ≤ (f₀ θ + m) / τ := div_nonneg (by linarith [h₀ θ]) hτ.le
  have v₀ : 0 ≤ (∑ p ∈ good, f θ p) / good.card :=
    div_nonneg (Finset.sum_nonneg fun p _ => h θ p) (Nat.cast_nonneg _)
  refine ⟨θ, ?_, ?_⟩
  · have : (f₀ θ + m) / τ ≤ B + (B₀ + m) / τ := by linarith
    rw [div_le_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne'] at this
    linarith
  set M := B + (B₀ + m) / τ
  have M₀ : 0 ≤ M := by linarith
  have boolean_component_weight : ∑ p ∈ good, f θ p ≤ M / ε * (ε * good.card) := by
    rw [show M / ε * (ε * good.card) = M * good.card by field_simp]
    rcases (Nat.cast_nonneg (α := ℝ) good.card).eq_or_lt with h₁ | h₁
    · rw [← h₁, Nat.cast_eq_zero.1 h₁.symm |> Finset.card_eq_zero.1]
      simp
    · rw [← div_le_iff₀ h₁]
      linarith
  have card := sieve_parameter_context.filter_card_bound_by_ratio good (f θ) (fun p _ => h θ p) (div_nonneg M₀ hε.le)
    (by positivity) boolean_component_weight
  refine ((weight_exception_sum_bound.binary_expansion_approximation (Q := fun p => p ∈ good → f θ p ≤ M / ε) (good.filter fun p => M / ε < f
      θ p)
    (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)).tower_le_prod
        hB).mono
    le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
  gcongr
  exact product_dimension_structure.nat_exp_growth_bound good
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem approximation_bound_eventually (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), structure_rational_lift_with_offset d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) → dist G (preserves_truncation B.Y G) ≤ 3 *
        s.scaled_lambda a := by
  filter_upwards [distance_lower_bound_via_projection hA h₀ 1, eventually_X_satisfies_property n (C₀ := C₀) (by omega), parameter_size_constraints_complexity_degree_bounds.hat, eventually_positive h₀,
      aeval_bind1_substitution_eq 2 1,
    lam_pow_a_le_j_eventually 1 c, eventually_c_le_J 1, eventually_c_le_t 4, eventually_lam_one_le 1 a, g_and_w_positive_antitone] with s Z_satisfies_relation nilpotent_vector_in_span hat prime_count_in_interval hl left_kernel_of_one_minus_eps hJ₁ ht sc_inv_lam_pow_c
        ⟨_, anti, _⟩
    𝒮 j hj B G hG
  have hY := (indep_pair_iff_probabilistic_independence_bounds_3.1 (B.equiv_extension_preserves_injectivity (s.sc_field_size_at_least_two _ _ _) (s.sc_field_size_at_least_two _ _ _))).2.1
  have threshold_bound_height_bound_thue_siegel := nilpotent_vector_in_span _ B.Y ((Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)) hY
  have e₁ : s.scaled_lambda a ≤ 1 / 4 := (anti ha).trans (by rw [Sc.scaled_lambda, pow_one, inv_eq_one_div]; gcongr)
  have hR : s.t + 1 ≤ s.lam ^ 1 := by rw [pow_one] at hl ⊢; linarith
  have hB : s.lam ^ c ≤ s.J ^ 3 := by linarith [le_self_pow₀ hJ₁ (show 3 ≠ 0 by norm_num)]
  refine fixed_point_projection_bound_probabilistic_independence_bounds B.Y G fun g hg => ?_
  have keep : loc_action g (inv_apply_2 B.Y) = inv_apply_2 B.Y := by rw [show loc_action g (inv_apply_2 B.Y) = inv_apply_2 (loc_action g B.Y) from rfl, hg]
  have L := keep ▸ hG.lift.g (fun p => ((𝒮 p).T.G_satisfies_property j hj.le).eqv) (hY.1.comp fun x => (x.val :
      ℤ)) g
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((L.tower_le_prod hG.lift).tower_le_prod (Z_satisfies_relation _ _ _ _ (hG.rat.g hA g) hG.rat hR
      hB)).dense_nonempty
    (by linarith) prime_count_in_interval
  obtain ⟨E, hE⟩ := hat threshold_bound_height_bound_thue_siegel p
  linarith [dist_triangle_right (A.field_map p.1 (g • G)) (A.field_map p.1 G) ((𝒮 p).core_morphism_map ((𝒮 p).T.G j E)), h₁
      E hE,
    h₂ E hE]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem quadratic_energy_inequality_probabilistic_independence_bounds_3 {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G
    z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.step_mean = 0) (hG : G.step_mean = 0) (h_dist : dist y (preserves_truncation B.X y) ≤ κ)
    (h_nat_degree_lt : dist G (preserves_truncation B.Y G) ≤ ε) (off : ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I G ∧ trace_JAJA q B.box_dim ∉ I) (hz : dist z₀ (y ⊞₂ ϱ •
        G) ≤ κ)
    (pos : fin_sum_inclusion z₀ (preserves_truncation B.Y G) ≤ fin_sum_inclusion u (preserves_truncation B.Y G)) (hu : |u.step_mean| ≤ κ) (hκ : κ ≤ 1) (hm : p_adic_norm_formula y + ϱ *
        p_adic_norm_formula G + 1 ≤ m) :
    p_adic_norm_formula (preserves_truncation B.X u) ^ 2 ≤ p_adic_norm_formula y ^ 2 - (p_adic_norm_formula z₀ ^ 2 - p_adic_norm_formula u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  obtain ⟨-, -, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (B.equiv_extension_preserves_injectivity hq hq')
  obtain ⟨I, hI, h_le_bound⟩ := off
  have infinite_place_coefficient_data : 0 ≤ κ := (abs_nonneg _).trans hu
  have j_lower_bound : (0 : ℝ) ≤ ϱ := ϱ.2
  have variable_in_iterated_poly_has_degree_one := fixed_set_of_cocycle_nonempty_closed (X := A.M.F) B.X
  have discriminant_coeff := fixed_set_of_cocycle_nonempty_closed (X := A.M.F) B.Y
  have c₀ := special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := A.M.F)
  set g := preserves_truncation B.Y G
  have shifted_power_bound : stabilizer_of_coloring B.Y g := (projection_properties_probabilistic_independence_bounds_3 discriminant_coeff.1 discriminant_coeff.2 G).1
  have growth_subalgebra : fin_sum_inclusion G g = p_adic_norm_formula g ^ 2 := (projection_properties_probabilistic_independence_bounds_3 discriminant_coeff.1 discriminant_coeff.2 G).2.1
  have hN : is_nonpositive_on_special_set (preserves_truncation B.X y) := zero_implies_vanishing_under_hypothesis A.prod (zero_component_preserved B.X hy)
  have i₀ : fin_sum_inclusion (preserves_truncation B.X y) g = 0 := by
    simpa using (pythagorean_indep_families ind hN (x' := 0) (y := 0) (fun p _ => (zero_cone_shift_subtraction_properties p).le)
        (by simpa using hN)
      (holds_for_shifted B.X y) variable_in_iterated_poly_has_degree_one.1.zero discriminant_coeff.1.zero shifted_power_bound).2.1
  have i₁ : fin_sum_inclusion (preserves_truncation B.X y) G = 0 :=
    inner_disjoint_support_zero (Finset.disjoint_singleton_left.2 h_le_bound) hN (averaging_satisfies_support (depends_on_singleton_modular_update_probability_3 q B.box_dim) y) hI
  have split : p_adic_norm_formula (preserves_truncation B.X u) ^ 2 + p_adic_norm_formula (preserves_truncation B.Y u) ^ 2 ≤ p_adic_norm_formula u ^ 2 + p_adic_norm_formula (proj_onto_set u) ^ 2 :=
    iterate_R_ge_two c₀.1 c₀.2 variable_in_iterated_poly_has_degree_one.1 variable_in_iterated_poly_has_degree_one.2 discriminant_coeff.1 discriminant_coeff.2 (fun v boolean_component_weight => by
      change preserves_truncation B.X v ∈ _
      rw [independent_averaging_eq_base ind boolean_component_weight]
      exact (projection_properties_probabilistic_independence_bounds_3 c₀.1 c₀.2 v).1) u
  have p₀ : p_adic_norm_formula (proj_onto_set u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) ((norm_triangle_inequality_via_projection u).trans hu) 2
  have h_norm_nonneg_3 := norm_nonneg_normed_cone_structure_3 g
  have d₁ := inner_lipschitz_in_second_arg g (y ⊞₂ ϱ • G) z₀
  have d₂ := inner_lipschitz_in_second_arg g (preserves_truncation B.X y) y
  have d₃ := additive_pairing g y (ϱ • G)
  rw [inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric g G, growth_subalgebra] at d₃
  rw [dist_comm] at d₁ d₂
  have low : (ϱ : ℝ) * p_adic_norm_formula g ^ 2 - 2 * κ * p_adic_norm_formula g ≤ fin_sum_inclusion u g := by
    linarith [hermitian_trace_form_symmetric g z₀, hermitian_trace_form_symmetric g (preserves_truncation B.X y), mul_le_mul_of_nonneg_left hz h_norm_nonneg_3,
      mul_le_mul_of_nonneg_left h_dist h_norm_nonneg_3]
  have sq : (ϱ : ℝ) ^ 2 * p_adic_norm_formula g ^ 2 - 2 * (2 * κ) * ϱ * p_adic_norm_formula g ≤ p_adic_norm_formula (preserves_truncation B.Y u) ^ 2 :=
    projection_fundamental_inequality discriminant_coeff.1 discriminant_coeff.2 shifted_power_bound j_lower_bound (by linarith) low
  have coefficient_lower_bound_special_vectors_and_weights : (ϱ : ℝ) ^ 2 * p_adic_norm_formula g ^ 2 = ϱ ^ 2 * p_adic_norm_formula G ^ 2 - ϱ ^ 2 * dist G g ^ 2 := by
    rw [show p_adic_norm_formula g ^ 2 = p_adic_norm_formula G ^ 2 - dist G g ^ 2 from projection_norm_decomposition discriminant_coeff.1 discriminant_coeff.2 G]
    ring
  have perturbation_weight := norm_sq_expansion y (ϱ • G)
  rw [norm_smul_nnreal, inner_smul_right_normed_cone_structure] at perturbation_weight
  have h_inner_prod_form : fin_sum_inclusion y G ≤ κ * p_adic_norm_formula G := by
    linarith [inner_lipschitz_in_second_arg G y (preserves_truncation B.X y), hermitian_trace_form_symmetric G y, hermitian_trace_form_symmetric G (preserves_truncation B.X y),
      mul_le_mul_of_nonneg_left h_dist (norm_nonneg_normed_cone_structure_3 G)]
  have wt_mu_dot_product_bound : p_adic_norm_formula (y ⊞₂ ϱ • G) ≤ p_adic_norm_formula y + ϱ * p_adic_norm_formula G := (add_subadditive_norm y _).trans_eq (by rw [norm_smul_nnreal])
  have real_pow_mono_int := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _)
    (show p_adic_norm_formula z₀ ≤ p_adic_norm_formula (y ⊞₂ ϱ • G) + κ by linarith [triangle_ineq_x z₀ (y ⊞₂ ϱ • G)]) 2
  have gen_monotone_in_generators : (ϱ : ℝ) * p_adic_norm_formula g ≤ ϱ * p_adic_norm_formula G := mul_le_mul_of_nonneg_left (proj_norm_monotone discriminant_coeff.1 discriminant_coeff.2 G) j_lower_bound
  have m₁ : 1 ≤ m := by linarith [norm_nonneg_normed_cone_structure_3 y, mul_nonneg j_lower_bound (norm_nonneg_normed_cone_structure_3 G)]
  have t₁ : ϱ * p_adic_norm_formula G ≤ m := by linarith [norm_nonneg_normed_cone_structure_3 y]
  nlinarith [mul_le_mul_of_nonneg_left (gen_monotone_in_generators.trans t₁) infinite_place_coefficient_data, mul_le_mul_of_nonneg_left t₁ infinite_place_coefficient_data,
    mul_le_mul_of_nonneg_left (wt_mu_dot_product_bound.trans (show p_adic_norm_formula y + ϱ * p_adic_norm_formula G ≤ m by linarith)) infinite_place_coefficient_data,
        mul_le_mul_of_nonneg_left (hκ.trans m₁) infinite_place_coefficient_data,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h_nat_degree_lt 2) (sq_nonneg (ϱ : ℝ)),
    mul_le_mul_of_nonneg_left h_inner_prod_form (by positivity : (0 : ℝ) ≤ 2 * ϱ), mul_nonneg infinite_place_coefficient_data
        (zero_le_one.trans m₁)]
omit hA in
private theorem injective_selection_eventually : ∀ᶠ s : Sc in good_filter, ∀ (r : ℕ) (z : Fin (s.sc_J_pow_floor C₀ + 1) → A.M.F)
    (err : product_dimension_structure C₀ s.J → (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ), (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 →
    (∀ i, step_function_periodic_bounded (z i) (s.coefficient_true_branch 16) (r * s.coefficient_true_branch 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (fin_succ_cast_to_field ℚ ∘ σ) ∧
      p_adic_norm_formula (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0) ^ 2 -
        (𝔼 i, fin_sum_inclusion (z i) (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) ≤ 1 ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p => err p σ ≤ 1 ∧ Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) ∧
        ∀ v, fin_succ_cast_to_field (algebraic_closure_zmod p.1) (σ v) ≠ 0 := by
  filter_upwards [power_ordering_eventually h₀, eventually_c_le_lam 100, g_and_w_positive_antitone] with s sizes hl ⟨_, _, i₀, _⟩ r z err hr
      hz e₀ e₁
  obtain ⟨-, -, tower_one_lower_bound, prim⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : ∀ k : ℕ, s.lam ^ k * x ^ k = 1 := fun k => by
    rw [hx, ← mul_pow, mul_inv_cancel₀ l₀.ne', one_pow]
  have x₁ : x ≤ 1 / 100 := by rw [hx, inv_eq_one_div]; gcongr
  have coefficient_true_branch : (s.coefficient_true_branch 16 : ℝ) = x ^ 16 := by rw [hx]; exact nat_cast_eq l₀.le 16
  have h_r_x_pow_bound : (r : ℝ) * x ^ 20 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg x₀.le 4)
    rw [coefficient_true_branch, xl] at this
    linarith [show (r : ℝ) * x ^ 20 = r * x ^ 16 * x ^ 4 by ring]
  have sq₁ : ((r : ℝ) * x ^ 20) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h_r_x_pow_bound
  have x₂ := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 10 by norm_num)
  have h_pow_le_21 := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 12 by norm_num)
  have off_diag_param : x ^ 2 ≤ x / 100 := by nlinarith
  have small : (r : ℝ) * (s.coefficient_true_branch 16 : ℝ) ^ 2 ≤ x ^ 12 := by
    rw [coefficient_true_branch]; nlinarith [pow_pos x₀ 12, show (r : ℝ) * (x ^ 16) ^ 2 = r * x ^ 20 * x ^ 12 by ring]
  have r₁ : (r : ℝ) ≤ r ^ 2 ∧ (r : ℝ) ^ 2 ≤ r ^ 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h
      constructor <;> nlinarith
  have hν := injective_uniform (ν := fin_succ_cast_to_field ℚ) (ι := Fin (s.sc_J_pow_floor C₀ + 1)) fun i j h =>
    Fin.ext (by simpa [fin_succ_cast_to_field] using h)
  rw [Fintype.card_fin, Nat.cast_succ] at hν
  have N₀ : (0 : ℝ) < s.sc_J_pow_floor C₀ + 1 := by positivity
  have h_total_degree_bound_7 : 0 < s.coefficient_true_branch 16 := by rw [← NNReal.coe_pos, coefficient_true_branch]; positivity
  have lo := expected_error_bound_probabilistic_independence_bounds_3 A.mass h_total_degree_bound_7 hν (by rw [mul_one_div, div_le_one N₀]; exact tower_one_lower_bound) hz
  have extract_witness_from_existential_bounded_field_degree_framework := lattice_element_bounds_and_evaluations.expected_indicator_bound hν (r := r)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ, ∀ σ, f₀ σ =
      p_adic_norm_formula (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0) ^ 2 -
        (𝔼 i, fin_sum_inclusion (z i) (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) +
        frame_squared_weight A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ + lattice_element_bounds_and_evaluations.option_condition (fin_succ_cast_to_field ℚ) σ := ⟨_, fun _ => rfl⟩
  have lift_exists_3 : ∀ σ : Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1), 0 ≤ lattice_element_bounds_and_evaluations.option_condition (fin_succ_cast_to_field ℚ) σ := fun σ => by
    unfold lattice_element_bounds_and_evaluations.option_condition; split_ifs <;> norm_num
  have h_error_bound := fun σ => error_term_nonneg_probabilistic_independence_bounds_3 A.mass (ν := fin_succ_cast_to_field ℚ) (ϑ := s.coefficient_true_branch 16) (r := r) (z := z) σ
  have low : ∀ σ, -((r : ℝ) * s.coefficient_true_branch 16) ^ 2 ≤ f₀ σ := fun σ => by
    have : (𝔼 i, fin_sum_inclusion (z i) (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) ≤
        ((r : ℝ) * s.coefficient_true_branch 16) * ((r : ℝ) * s.coefficient_true_branch 16) :=
      Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_3 _ _).trans
        (mul_le_mul ((hz i).2.ball_bounds A.mass).1 (lattice_element_bounds_and_evaluations.norm_le_r_theta A.mass σ _) (norm_nonneg_normed_cone_structure_3 _)
            (by positivity)))
    rw [hf₀]
    nlinarith [sq_nonneg (p_adic_norm_formula (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0)), h_error_bound σ, lift_exists_3 σ]
  have h_expectation_le : (𝔼 σ, f₀ σ) ≤ 1 / 8 := by
    simp only [hf₀, Finset.expect_add_distrib] at lo ⊢
    have : 2 * (r : ℝ) ^ 2 * (1 / (s.sc_J_pow_floor C₀ + 1)) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_iff₀ N₀]; linarith [r₁.2]
    linarith [pow_le_of_le_one x₀.le (show x ≤ 1 by linarith) (show 12 ≠ 0 by norm_num)]
  have mean : weight_exception_sum_bound 0 fun p => (𝔼 σ, (err p σ + 2 * bad_subset_indicator (fin_succ_cast_to_field (algebraic_closure_zmod p.1)) σ)) ≤ 6 * x ^ 12 :=
    weight_exception_sum_bound.ramsey_of_always le_rfl fun p => by
    have P₀ : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
    have hP : 16 * (r : ℝ) ^ 2 ≤ (p.1 : ℕ) * x ^ 12 := by
      have := mul_le_mul_of_nonneg_right (prim p).1 (pow_nonneg x₀.le 52)
      rw [mul_assoc, xl] at this
      refine le_of_mul_le_mul_right ?_ (pow_pos x₀ 40)
      linarith [show (r : ℝ) ^ 2 * x ^ 40 = (r * x ^ 20) ^ 2 by ring]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    refine add_le_add (e₁ p) (mul_le_mul_of_nonneg_left ((expectation_bound (ν := fin_succ_cast_to_field (algebraic_closure_zmod p.1))
      (shifted_fin (p.1 : ℕ) p.1.2.pos (by have := (prim p).2; omega)) (2 * r)).trans
      (?_ : _ ≤ x ^ 12 / 2)) zero_le_two) |>.trans (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ P₀ two_pos]
    push_cast
    linarith [r₁.1]
  obtain ⟨σ, h_convolution, hσ⟩ := weight_exception_sum_bound.existence_of_good_theta_probabilistic_independence_bounds f₀ (fun σ p => err p σ + 2 * bad_subset_indicator (fin_succ_cast_to_field (algebraic_closure_zmod p.1)) σ) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg zero_le_two (nonneg_projection_norm_quasirandom_bounds σ))) h_expectation_le (i₀ 1)
        (pow_pos l₀ 10)
    (by positivity) mean
  rw [show s.lam ^ 10 * (6 * x ^ 12) = 6 * x ^ 2 by linear_combination (6 * x ^ 2) * xl 10] at h_convolution
  have good : Function.Injective (fin_succ_cast_to_field ℚ ∘ σ) := by
    by_contra h
    have : f₀ σ = 1 := by
      rw [hf₀]; simp [lattice_element_bounds_and_evaluations.non_injective_zero A.mass h, lattice_element_bounds_and_evaluations.collision_term_non_injective_zero A.mass h, lattice_element_bounds_and_evaluations.option_condition, h]
    linarith
  refine ⟨σ, good, by linarith [hf₀ σ, h_error_bound σ, lift_exists_3 σ], hσ.mono (add_zero _).le fun p hp => ?_⟩
  have hp' : err p σ + 2 * bad_subset_indicator (fin_succ_cast_to_field (algebraic_closure_zmod p.1)) σ ≤ 1 := hp.trans (by
    rw [show s.sc_inv_lam_pow_c 1 = x by rw [hx]; exact pow_one _, div_le_one x₀, coefficient_true_branch,
      div_eq_mul_one_div _ (s.lam ^ 10), show 1 / s.lam ^ 10 = x ^ 10 by
      rw [hx, inv_pow, one_div]]
    nlinarith [mul_le_of_le_one_left (sq_nonneg x) sq₁, show ((r : ℝ) * x ^ 16) ^ 2 * x ^ 10 =
      (r * x ^ 20) ^ 2 * x ^ 2 by ring])
  have := nonneg_projection_norm_quasirandom_bounds (ν := fin_succ_cast_to_field (algebraic_closure_zmod p.1)) σ
  exact ⟨by linarith [e₀ p σ], lt_one_implies_injective_nonzero (ν := fin_succ_cast_to_field (algebraic_closure_zmod p.1)) (by linarith [e₀ p σ])⟩
set_option maxHeartbeats 800000 in
theorem energy_decrease_step (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j :
    ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G y : A.M.F) (R D ε : ℝ), structure_rational_lift_with_offset d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) → galois_descent_data_galois_descent_heights d 𝒮
        B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → p_adic_norm_formula y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ galois_descent_data_galois_descent_heights d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.scaled_lambda
        a') ∧
      p_adic_norm_formula y' ^ 2 ≤ p_adic_norm_formula y ^ 2 - Ψ + s.scaled_lambda a' * s.lam ^ 2 ∧ row_op_closed_property B y G (s.scaled_lambda a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := additive_combination_bound hA h₀ c
  obtain ⟨C₂, proj⟩ := existence_of_good_approximant_probabilistic_independence_bounds (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 42 + 1, ?_⟩
  filter_upwards [label, proj, injective_selection_eventually h₀, box_decomposition_approximation n h₀ a', mass_distribution_injective hA h₀, approximation_bound_eventually hA h₀
      (a' + 1) c
    (by omega), power_ordering_eventually h₀, eventually_c_le_t 40, aeval_bind1_substitution_eq 200 1, lam_pow_a_le_j_eventually 1 (C₁ + C₂ + 42), eventually_c_le_J 4, eventually_lam_one_le 6 a',
    times_lam_ge_one (a' + 1), eventually_t_power_bound 40 0 a', g_and_w_positive_antitone] with s label proj nodes loc fiber_cardinality_bound_weierstrass_curve_lattice_embedding Z_satisfies_relation sizes ht
        hl left_kernel_of_one_minus_eps h_kernel_3 hti one hE
    ⟨e₀, anti, i₀, h_tuple_4⟩ 𝒮 j hj B G y R D ε hG hy hR hD hε hny
  rw [pow_one] at hl
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : x * s.lam = 1 := by rw [hx, inv_mul_cancel₀ l₀.ne']
  have real_commutation_property : ∀ k, s.sc_inv_lam_pow_c k = x ^ k := fun k => by rw [hx]; rfl
  have x₈ : x ≤ 1 / 8000 := by
    linarith [mul_le_mul_of_nonneg_left (show 8000 ≤ s.lam by linarith) x₀.le]
  have x₁ : ∀ k, k ≠ 0 → x ^ k ≤ x := fun k => pow_le_of_le_one x₀.le (by linarith)
  have x₃ : x ^ 16 ≤ x ^ 2 / 8000 := by
    linarith [pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 3 ≤ 16 by norm_num),
      mul_le_mul_of_nonneg_right x₈ (sq_nonneg x)]
  have off_diag_param := mul_le_mul_of_nonneg_left x₈ x₀.le
  have scaled_lambda_decrease : 40 * s.scaled_lambda (a' + 1) ≤ s.scaled_lambda a' := by simpa using hE
  have h_mul_le_13 := mul_le_mul_of_nonneg_right hti l₀.le
  rw [real_commutation_property, pow_one, mul_assoc, xl] at h_mul_le_13
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have lt : 160 ≤ s.lam * s.t := by nlinarith
  have h_approx_prop : (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := bound_by_lam l₀.le (by linarith)
  have t₁ : s.sc_inv_lam_pow_c 1 ≤ 1 / 8000 := by rw [real_commutation_property, pow_one]; exact x₈
  have norm_num_16 : s.sc_inv_lam_pow_c 16 ≤ s.sc_inv_lam_pow_c 1 := h_tuple_4 (by norm_num)
  have h_pow_c_mono : s.sc_inv_lam_pow_c 21 ≤ s.sc_inv_lam_pow_c 1 := h_tuple_4 (by norm_num)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have coeff_branch_bound : (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 := by
    have : s.lam ^ 3 * 5 ≤ s.lam ^ 4 := by
      rw [show s.lam ^ 4 = s.lam ^ 3 * s.lam by ring]; gcongr; linarith
    nlinarith [hz.high, one_le_pow₀ (n := 3) (show 1 ≤ s.lam by linarith), nat_poly_bound_growth_bound_predicates (show 2 ≤ 3
        by norm_num)]
  obtain ⟨b, hb, h_mu_property⟩ := (hy.shadow.tower_le_prod hG.lift).tower_le_prod hz.red
  have pick : ∀ p : product_dimension_structure C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (e : (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ e σ) ∧ (𝔼 σ, e σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ b →
      step_function_threshold_probabilistic_independence_bounds u (R + 2 * s.lam * s.t) ∧ approx_condition_A (𝒮 p).T j (ε * s.lam + s.scaled_lambda a' * s.lam) (transport_y_along_coloring B.X (preserves_truncation
          B.X u)) ∧
        ∀ σ, Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) →
          dist (scaled_frame_vector_probabilistic_independence_bounds_3 (A.res p.1).mass (fin_succ_cast_to_field _) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • A.field_map p.1 z₀)
              σ 0)
            ((𝒮 p).core_morphism_map u) ≤ √(e σ) + (ε * s.lam + epsilon_bound_v2 s.inv_sq s.lam * s.scaled_lambda (a' + 1) + 3 * s.sc_inv_lam_pow_c 16) +
                1) := fun p => by
    by_cases hp : p.1.1 ∈ b
    · exact ⟨0, 0, fun _ => le_rfl,
        by simp only [Pi.zero_apply, Finset.expect_const_zero]; positivity,
        fun h => (h hp).elim⟩
    obtain ⟨⟨⟨yo, sh, t_is_divisible_by_p, d⟩, lift⟩, red⟩ := h_mu_property p hp
    have n₁ := triangle_ineq_x ((𝒮 p).core_morphism_map (yo B.X)) (A.field_map p.1 y)
    rw [((𝒮 p).preserves_and_probabilistic_independence_bounds _).2, (map_preserves_lattice_configuration_box_element_3 p.1 y).2, dist_comm] at n₁
    obtain ⟨u, e, e₀, e₁, h⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + epsilon_bound_v2 s.inv_sq s.lam * s.scaled_lambda (a' + 1) + 3 * s.sc_inv_lam_pow_c 16) r _ sh t_is_divisible_by_p
      (by nlinarith [mul_le_mul_of_nonneg_right hε l₀.le,
            mul_nonneg (sub_nonneg.2 ht) (mul_nonneg (by linarith : (0 : ℝ) ≤ s.t) l₀.le)])
      hz.low coeff_branch_bound ((field_ext_map_preserves_and p.1).2 hz.eta_decay_rate) fun E hE => by
        rw [dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul]
        have box := shift_preserves_distance_orthogonal_shift_algebra (A.field_map p.1 y) (epsilon_bound_v2 s.inv_sq s.lam • A.field_map p.1 G) ((𝒮 p).core_morphism_map (yo B.X))
          (epsilon_bound_v2 s.inv_sq s.lam • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E))
        rw [normed_smul_metric_space.dist_smul_nnreal] at box
        exact ((dist_triangle _ _ _).trans (add_le_add red (box.trans (add_le_add d
          (mul_le_mul_of_nonneg_left (lift E hE) (NNReal.coe_nonneg _)))))).trans_eq (by ring)
    exact ⟨u, e, e₀, e₁, fun _ => h⟩
  choose u err h_fiber_stalk_iso e₁' sh using pick
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err coeff_branch_bound (fun i => (smul_preserves_truncation_and
      _).2 hz.eta_decay_rate)
    h_fiber_stalk_iso e₁'
  have hC₁ := nat_poly_bound_growth_bound_predicates (show C₁ ≤ C₁ + C₂ + 42 by omega)
  have h₄₂ := nat_poly_bound_growth_bound_predicates (show 42 ≤ C₁ + C₂ + 42 by omega)
  obtain ⟨fin, h_fiber_bound_4, fib⟩ := fiber_cardinality_bound_weierstrass_curve_lattice_embedding r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.eta_decay_rate coeff_branch_bound
      (by nlinarith [hz.ht]) inj
  have h_total_degree_bound_7 : 0 < s.coefficient_true_branch 16 := by rw [← NNReal.coe_pos, nat_cast_eq l₀.le]; exact i₀ 16
  have h_sieve_weight_2 := preserved A.mass (z := fun i : Fin (s.sc_J_pow_floor C₀ + 1) => B.g (i + 1) • z₀) h_total_degree_bound_7 inj z₀
      hz.eta_decay_rate
    (fun i a => by
      have e := congrArg step_function_structure_entropy_decomposition_determinant.step_mean (step_commutes_smul (B.g (i + 1)) z₀ a)
      rwa [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def (y := step_function_structure_entropy_decomposition_determinant.lift_equiv (z₀.step a)), admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val,
          step_function_structure_entropy_decomposition_determinant.step_mean_eq_val] at e) 0
  have hpos := step_value_lower_bound A.mass (z := fun i : Fin (s.sc_J_pow_floor C₀ + 1) => B.g (i + 1) • z₀) h_total_degree_bound_7 inj z₀ (preserves_truncation
      B.Y G)
    hz.eta_decay_rate (fun i a => by conv_lhs => rw [step_commutes_smul, ← holds_for_shifted B.Y G _ (B.shifted_power_bound (i + 1)), smul_preserves_distance]) 0
  have boolean_component_weight := IsRat.is_rat_of hA fin (approximation_in_ball A.mass σ 0)
  have approximation_bound_3 := field_infinite_lemma (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i : Fin (s.sc_J_pow_floor C₀ + 1) => B.g (i + 1)) z₀ σ
  dsimp only at approximation_bound_3
  set ξ := scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i : Fin (s.sc_J_pow_floor C₀ + 1) => B.g (i + 1) • z₀) σ
  have m₀ : |(ξ 0).step_mean| ≤ 2 * s.sc_inv_lam_pow_c 16 := by rw [h_sieve_weight_2]; exact hz.mean
  have nu : p_adic_norm_formula (ξ 0) ≤ s.lam ^ 4 := (lattice_element_bounds_and_evaluations.norm_le_r_theta A.mass σ 0).trans coeff_branch_bound
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = 𝔼 i : Fin (s.sc_J_pow_floor C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ i)) ^ 2 :=
      ⟨_, rfl⟩
  obtain ⟨w, hw, as_ideal_in_x, hwP⟩ := proj 𝒮 B.X _ _ _ u
    (indep_pair_iff_probabilistic_independence_bounds_3.1 (B.equiv_extension_preserves_injectivity (s.sc_field_size_at_least_two _ _ _) (s.sc_field_size_at_least_two _ _ _))).1.1 boolean_component_weight (by
      have : s.lam ^ 4 * 2 ≤ s.lam ^ 5 := by
        rw [show s.lam ^ 5 = s.lam ^ 4 * s.lam by ring]; gcongr; linarith
      linarith [nat_poly_bound_growth_bound_predicates (show 5 ≤ 16 by norm_num), one_le_pow₀ (n := 4) (show 1 ≤ s.lam by linarith)])
    (by nlinarith [hz.ht])
  refine ⟨w, Ψ, hΨ ▸ Finset.expect_nonneg fun i _ => sq_nonneg _, ⟨hw.mono (by linarith [hz.high])
      ?_,
    (katet_metric_space.proj_minimizes_distance_convex_geometry_busemann ((fixed_set_of_cocycle_nonempty_closed B.X).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed B.X).2) w (holds_for_shifted B.X _)).trans
      (as_ideal_in_x.trans (h_tuple_4 (by norm_num))), ?_⟩, ?_, ?_⟩
  · linarith [hz.ht, nat_poly_bound_growth_bound_predicates (show C₂ ≤ C₁ + C₂ + 42 by omega), pow_succ s.lam (C₁ + C₂ + 42),
      mul_le_mul_of_nonneg_left (show 3 ≤ s.lam by linarith) (pow_nonneg l₀.le (C₁ + C₂ + 42))]
  · refine ((weight_exception_sum_bound.tower_le_prod ⟨b, hb, sh⟩ hwP).tower_le_prod (good.tower_le_prod fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨⟨⟨t_is_divisible_by_p, regular_p_divisibility_factorization, Z_satisfies_relation⟩, hw'⟩, ⟨term_ekmrgx, nonvanishing_witness, nz⟩, h_prime_factor_3⟩ := hp
    have first_coord_increases : transport_y_along_coloring B.X (preserves_truncation B.X (u p)) B.X = preserves_truncation B.X (u p) := by
      unfold transport_y_along_coloring
      split_ifs with h
      exacts [holds_for_shifted B.X (u p) _ h.choose_spec, rfl]
    refine ⟨transport_y_along_coloring B.X (preserves_truncation B.X (u p)), by rw [add_mul]; exact regular_p_divisibility_factorization,
      by rw [first_coord_increases]; exact (step_function_threshold_probabilistic_independence_bounds.preserves_truncation B.X t_is_divisible_by_p).mono (by nlinarith), ?_⟩
    rw [first_coord_increases]
    have d₂ := h_prime_factor_3 nonvanishing_witness 0 fun v h => nz v (by rw [← h, Nat.cast_zero])
    simp only [Nat.cast_zero] at d₂
    have := (dist_triangle4 _ _ _ _).trans (add_le_add_three ((map_is_lipschitz_one_lattice_configuration_box_element p.1 (ξ 0).is_rat_of (ξ 0)).trans
      ((dist_eq_abs_val _).trans_le m₀)) d₂ (Z_satisfies_relation σ nonvanishing_witness))
    linarith [Real.sqrt_le_one.mpr term_ekmrgx, mul_le_mul_of_nonneg_right h_approx_prop (e₀ (a' + 1)).le,
      mul_le_mul_of_nonneg_left scaled_lambda_decrease l₀.le]
  ·
    have norm_squared_bound := (hG.rat.range.ball_bounds A.mass).1
    have energy_functional := quadratic_energy_inequality_probabilistic_independence_bounds_3 B (s.sc_field_size_at_least_two _ _ _) (s.sc_field_size_at_least_two _ _ _) hy.rat.mean hG.rat.mean hy.h_proj_dist_bound
      (Z_satisfies_relation 𝒮 j hj B G hG) hG.off (hz.Z_satisfies_relation.trans (by rw [real_commutation_property, real_commutation_property]; linarith [sq_nonneg x])) hpos
      (by rw [h_sieve_weight_2, real_commutation_property]; exact hz.mean.trans (by rw [real_commutation_property]; linarith [sq_nonneg x]))
          (by rw [real_commutation_property]; linarith) le_rfl
    have abs_le_metric : p_adic_norm_formula w ≤ p_adic_norm_formula (preserves_truncation B.X (ξ 0)) + 3 * s.sc_inv_lam_pow_c 16 := by
      linarith [triangle_ineq_x w (preserves_truncation B.X (ξ 0)), dist_triangle w (preserves_truncation B.X (ξ 0).is_rat_of) (preserves_truncation B.X (ξ
          0)),
        (map_is_lipschitz_projection_norm_quasirandom_bounds B.X (ξ 0).is_rat_of (ξ 0)).trans_eq (dist_eq_abs_val (ξ 0))]
    have w_field_2 : p_adic_norm_formula (preserves_truncation B.X (ξ 0)) ≤ s.lam ^ 4 := (proj_norm_monotone (fixed_set_of_cocycle_nonempty_closed B.X).1 (fixed_set_of_cocycle_nonempty_closed B.X).2
        _).trans nu
    have T₁ := mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) h_approx_prop 2)
      (show (3 * s.scaled_lambda (a' + 1)) ^ 2 ≤ s.scaled_lambda (a' + 1) / 4 by
        nlinarith [e₀ (a' + 1), anti (Nat.zero_le a'), show s.scaled_lambda 0 = 1 from pow_zero _]) (sq_nonneg
            _) (by positivity)
    have m₁ : p_adic_norm_formula y + epsilon_bound_v2 s.inv_sq s.lam * p_adic_norm_formula G + 1 ≤ 4 * s.t * s.lam + 2 * s.lam + 1 := by
      linarith [mul_le_mul h_approx_prop norm_squared_bound (norm_nonneg_normed_cone_structure_3 G) (by linarith : (0 : ℝ) ≤ 2 * s.lam)]
    have T₂ : 20 * s.sc_inv_lam_pow_c 2 * (p_adic_norm_formula y + epsilon_bound_v2 s.inv_sq s.lam * p_adic_norm_formula G + 1) ≤ 1 := by
      rw [real_commutation_property]
      have e : x ^ 2 * (4 * s.t * s.lam + 2 * s.lam + 1) = 4 * (x * s.t) + 2 * x + x ^ 2 := by
        linear_combination (4 * s.t * x + 2 * x) * xl
      linarith [mul_le_mul_of_nonneg_left m₁ (sq_nonneg x), mul_le_mul_of_nonneg_left hl x₀.le]
    have T₃ : s.sc_inv_lam_pow_c 16 * p_adic_norm_formula (preserves_truncation B.X (ξ 0)) ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left w_field_2 (pow_nonneg x₀.le 16)
      rw [show x ^ 16 * s.lam ^ 4 = x ^ 12 * (x * s.lam) ^ 4 by ring, xl, one_pow, mul_one, ← real_commutation_property]
          at this
      linarith [x₁ 12 (by norm_num)]
    have h_nilpotent_bound_2 := mul_le_mul one (show 1 ≤ s.lam by linarith) zero_le_one (by linarith)
    have inv_lam_pow_sq_le : s.sc_inv_lam_pow_c 16 ^ 2 ≤ 1 := pow_le_one₀ (by rw [real_commutation_property]; positivity) (by linarith)
    linarith [pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) abs_le_metric 2, mul_le_mul_of_nonneg_right scaled_lambda_decrease (sq_nonneg
        s.lam),
      show Ψ ≤ p_adic_norm_formula z₀ ^ 2 - p_adic_norm_formula (ξ 0) ^ 2 + 2 by rw [hΨ, approximation_bound_3]; linarith [Q₁]]
  · refine (hz.red.tower_le_prod (good.tower_le_prod fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨red, ⟨-, nonvanishing_witness, -⟩, h_prime_factor_3⟩ := hp
    obtain ⟨finsupp_of_tuple, -, -, prim⟩ := sizes r coeff_branch_bound
    have := prime_dist_bound p.1 (k := 2 * r) ((Nat.cast_le (α := ℝ)).1 (by
      push_cast; linarith [(prim p).1, nat_poly_bound_growth_bound_predicates (show 20 ≤ 52 by norm_num)])) (prim p).2 B.g_add z₀ ξ _
      (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) (h_prime_factor_3 nonvanishing_witness)
    rw [← hΨ] at this
    refine (dist_triangle4 _ (B.g p.1 • A.field_map p.1 z₀) (A.field_map p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.field_map p.1 z₀)]
    linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
