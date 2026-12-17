import Proofs.group_action_approximation_3
import Proofs.automorphic_form_integral
import Proofs.continuity_lie_algebra_maps

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.local_approximation_and_group_action
open Matrix Complex Metric Filter Topology MeasureTheory
open W (height_growth_structure p_adic_norm_formula)
open matrix_determinant_diophantine_approximation (coercion_difference real_part_of_2i_mu lie_algebra_padic_definitions domain_regular_axiom gl_n_over_l ackermann_growth_bounds_3 self_referential_bounded_existence_a measure_existence bounded_kernel_degree_bound polynomial_root_invariance bracket_structure haar_measure_properties)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component image_density_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {gp : gl_n_over_l}

theorem determinant_of_identity_is_zero : D.co D.y₀ D.y₀ = 0 := by
  have := L.co_equals_lie D.mem (L.cayley_zero_in_domain D.mem).1
  rw [← (L.cayley_zero_in_domain D.mem).2] at this
  rw [this]; ext i; simp [Lie.evaluated_family_in_kernel, Lie.commutator_x, unit_conjugate]
theorem real_inner_product_compatibility {k τ a B : ℝ} (h : k * τ ^ 2 = 1) (t : 0 < τ) (b : 0 < B) : √a < B * τ ↔ k * a < B ^ 2 := by
  rw [Real.sqrt_lt' (by positivity), mul_pow, ← mul_lt_mul_iff_left₀ (pow_pos t 2) (b := k * a), mul_right_comm, h, one_mul]
theorem det_continuity : Continuous fun p : sq_matrix D.n ℝ × vec_2 D.n ℂ => (D.filter_add_step D.y₀ * p.1.map ofReal * D.e2 p.2 * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀)).det :=
  ((((continuous_const.matrix_mul (continuous_fst.matrix_map continuous_ofReal)).matrix_mul
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.e2_continuity.comp continuous_snd)).matrix_mul continuous_const).add continuous_const).matrix_det
def smul_linear_map (gp : gl_n_over_l) (D : data_bundle_almost_complex_lattice_automorphic) (g : nonsingular_submonoid gp D) : bracket_structure D.n := g.1
theorem exists_left_invariant_measure_pushforward [MeasurableSpace (nonsingular_submonoid gp D)] [BorelSpace (nonsingular_submonoid gp D)] {ν} (h : haar_measure_properties D ν) : ∃ μ : Measure (nonsingular_submonoid gp D), μ.IsMulLeftInvariant ∧
    MeasurableEmbedding (smul_linear_map gp D) ∧ μ.map (smul_linear_map gp D) = ν := by
  have em := IsClosedEmbedding.measurableEmbedding (f := smul_linear_map gp D) (gp D).1.isClosedEmbedding_subtypeVal
  have e := (em.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (mem_of_superset (mem_ae_iff.2 h.1)
    fun g hg => ⟨⟨g, hg⟩, rfl⟩))
  refine ⟨_, ⟨fun g => em.map_injective ?_⟩, em, e⟩
  have := h.2.1 g g.2
  rw [← e] at this
  exact (Measure.map_map em.measurable (measurable_const_mul g)).trans ((Measure.map_map (Continuous.measurable
    (f := fun a : bracket_structure D.n => ((g.1 * of a : sq_matrix D.n ℝ) : bracket_structure D.n)) (continuous_const_mul g.1)) em.measurable).symm.trans this)

variable {e : ℕ} {d : Fin 2 → ℕ} {S : multiplicative_submultiplicative (nonsingular_submonoid gp D) D.X e d} {l : vec_2 D.n ℂ →L[ℂ] (Fin e → ℂ)}
theorem approx_star (cn : image_density_property) (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (J : S.derivation_basis_structure (fun g x => real_part_of_2i_mu D g x) fun x => inner_product_of_Z_up D x) (one_le_y_x : S.y.1 = D.y₀) :
    ∀ g : nonsingular_submonoid gp D, real_part_of_2i_mu D (g⁻¹).1 S.y = star (real_part_of_2i_mu D g S.y) := fun g => by
  have kappa_injective : proj_second_component D S.y = 1 := by simp [proj_second_component, one_le_y_x, determinant_of_identity_is_zero, data_bundle_almost_complex_lattice_automorphic.e2, L.ad_zero_simultaneous_diagonalization_lie]
  have a := ((trace_norm_lt_one_implies_x_small D _ S.y.2).2.2.1 _ (g⁻¹ • S.y).2).2.2.2 _ (submonoid_element_is_nonsingular g)
  have b := J.action_preserves_membership g (g⁻¹ • S.y)
  rw [show g.1 *ᵥ (g⁻¹ • S.y).1 = S.y.1 from congrArg Subtype.val (smul_inv_smul g S.y),
    ((trace_norm_lt_one_implies_x_small D (g.1 *ᵥ S.y.1) (g • S.y).2).2.2.1 _ S.y.2).1, kappa_injective, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn (y := g.1 *ᵥ S.y.1) (g • S.y).2,
    matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn (g⁻¹ • S.y).2, star_one, one_mul] at a
  rw [smul_inv_smul] at b
  exact b.trans (inv_eq_of_mul_eq_one_right a)
theorem three_p_pow_j_pos [MeasurableSpace (nonsingular_submonoid gp D)] (em : MeasurableEmbedding (smul_linear_map gp D)) :
    ∀ x : D.X, Measurable fun g : nonsingular_submonoid gp D => real_part_of_2i_mu D (g⁻¹).1 x := fun x => by
  have i_e_anticommutation : (fun (g : bracket_structure D.n) i j => (of g)⁻¹ i j) ∘ smul_linear_map gp D = fun g => smul_linear_map gp D g⁻¹ := rfl
  have m : Measurable fun g : nonsingular_submonoid gp D => smul_linear_map gp D g⁻¹ := by rw [← i_e_anticommutation]; exact matrix_inv.comp em.measurable
  have c : Continuous fun a : sq_matrix D.n ℝ => real_part_of_2i_mu D a x := (det_continuity.comp (Continuous.prodMk_left (D.co D.y₀ x)) :)
  have c' : Continuous fun a : bracket_structure D.n => real_part_of_2i_mu D a x := c
  exact (c'.measurable.comp m :)
theorem combined_param (hA : ∀ x, S.A x = l (D.co D.y₀ x)) : Continuous fun g : nonsingular_submonoid gp D => S.A (g • S.y) := by
  simp only [hA]
  exact l.continuous.comp (((L.arc_relation_property_instance D).1 D.y₀ (y0_in_domain_X D).2).1.comp_continuous
    (continuous_subtype_val.matrix_mulVec continuous_const) fun g => (g • S.y).2)
theorem commutator_maps_B_to_L (cn : image_density_property) (hq : ∀ x z, S.q x z = √(coercion_difference D x z)) :
    ∀ R, ∃ M, ∀ (s : nonsingular_submonoid gp D) (z : D.X), S.q S.y (s • S.y) ≤ R → ‖real_part_of_2i_mu D s z‖ ≤ M := fun R => by
  obtain ⟨B, _, b, -⟩ := (cn D).2.2.2.2
  obtain ⟨M, hM⟩ := ((((gp D).2.2.2.2 _ S.y.2).1 (R ^ 2)).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn
    det_continuity.continuousOn
  exact ⟨M, fun s z h => hM (s, D.co D.y₀ z) ⟨⟨s.2, (Real.sqrt_le_iff.1 ((hq _ _).ge.trans h)).2⟩,
    mem_closedBall_zero_iff.2 (b _ z.2).2.2.2.2⟩⟩
theorem compose_power_map (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (hA : ∀ x, S.A x = l (D.co D.y₀ x)) (one_le_y_x : S.y.1 = D.y₀) :
    ∀ a : ℂ, ‖a‖ = 1 → ∃ r : nonsingular_submonoid gp D, r • S.y = S.y ∧ ∀ x, S.A (r • x) = a • S.A x := fun a h => by
  have b := (trace_norm_lt_one_implies_x_small D D.y₀ (y0_in_domain_X D).2).2.2.2 (-a.arg)
  rw [← L.ad_smul_linear_bilinear_symplectic_bounds, show exp (-((-a.arg : ℝ) * I)) = a by simpa [h] using norm_mul_exp_arg_mul_I a] at b
  exact ⟨⟨_, (gp D).2.1 _⟩, inj_on_cayley_transform ((b _ S.y.2).trans (by rw [one_le_y_x, determinant_of_identity_is_zero, smul_zero])), fun x => by
    rw [hA, hA, ← map_smul]; exact congrArg l (b _ x.2)⟩

theorem proj (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (tr : lie_algebra_padic_definitions) (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (gp : gl_n_over_l) (nu : ackermann_growth_bounds_3) (cl : self_referential_bounded_existence_a) (ha : measure_existence) (ke : bounded_kernel_degree_bound) : polynomial_root_invariance :=
    fun D => by
  obtain ⟨e, d, S, l, hy, hq, -, -, hA, -, J, hχ⟩ := closure_transfer_across_spans tr trace_norm_lt_one_implies_x_small gp nu cl (D := D) (t := fun _ => 1)
    ⟨fun _ => ⟨submonoid_element_is_nonsingular (1 : nonsingular_submonoid gp D), mul_one _, one_mulVec _, (y0_in_domain_X D).2⟩, fun v _ h => L.unit_factor_two ((one_mulVec v).symm.trans (h 0))⟩
  replace J := J cn
  obtain ⟨ch, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨C, hC⟩ := ke D ν hν
  let _ : MeasurableSpace (nonsingular_submonoid gp D) := borel _
  have : BorelSpace (nonsingular_submonoid gp D) := ⟨rfl⟩
  obtain ⟨μ, _, em, rfl⟩ := exists_left_invariant_measure_pushforward (gp := gp) hν
  have c0 := S.c_i_nonzero
  have one_le_y_x : S.y.1 = D.y₀ := congrArg _ hy
  have tail_2 : ∀ g : nonsingular_submonoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨R, c, hR⟩ := hC ε hε
  obtain ⟨B, e_base_sequence, germ_valuation_axioms⟩ : ∃ B : ℝ, 0 < B ∧ R ≤ B ^ 2 := ⟨|R| + 1, by positivity, by nlinarith [le_abs_self R, abs_nonneg R]⟩
  obtain ⟨c₂, h₂⟩ := eventually_near_zero_gives_reciprocal_squares (small (3 * (S.c * B)) one_pos)
  refine ⟨(3 * (S.c * B)) ^ 2, max c c₂, fun k hk Φ m b => ?_⟩
  obtain ⟨τ, t0, t1, t2, -⟩ := h₂ k (le_of_max_le_right hk)
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := hR k (le_of_max_le_left hk)
  have p0 : 0 < S.c * (B * τ) := by positivity
  clear hC hR hν h₂
  rw [em.integrable_map_iff] at matrix_right_inverse
  simp only [em.setIntegral_map, em.integral_map] at matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2
  rw [← one_le_y_x] at matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2
  obtain ⟨u, u1, double_submodule_via_product⟩ := J.proj (approx_star cn trace_norm_lt_one_implies_x_small J one_le_y_x) (three_p_pow_j_pos em) (combined_param hA) (commutator_maps_B_to_L cn hq) (compose_power_map trace_norm_lt_one_implies_x_small hA one_le_y_x) (k := k) (μ := μ)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) p0 (by linarith)
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos e_base_sequence t0) matrix_right_inverse matrix_left_inverse unit_shift_lemma (le_trans (setIntegral_mono_set matrix_right_inverse.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => germ_valuation_axioms.trans (le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((real_inner_product_compatibility t2 t0 e_base_sequence).2 o))))) pair_four_eq_neg_2) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff ch).2 fun v boolean_component_weight => ?_, fun h mul_height_exp_bound_algebraic_dependence_transfer_3 => ?_⟩
  · obtain ⟨r, height_zero_real, r1, K, K1, K2, base_case_prop⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.Z_satisfies_relation ch boolean_component_weight
    obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(coercion_difference D S.y x)) ((continuous_sub_right _).dotProduct
      (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
    have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
      by_cases ha : a ∈ ball v r
      exacts [⟨⟨_, K1 (base_case_prop ha)⟩, fun _ => rfl⟩, ⟨y0_in_domain_X D, fun n => (ha n).elim⟩]
    choose p hp using this
    exact ((u1 _ p v r T height_zero_real (fun g => (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff ch).1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
      congrArg (real_part_of_2i_mu D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, base_case_prop ha, rfl⟩).congr_of_eventuallyEq
      (mem_of_superset (ball_mem_nhds v height_zero_real) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt
  obtain ⟨v1, v2, v3⟩ := double_submodule_via_product ⟨h, mul_height_exp_bound_algebraic_dependence_transfer_3⟩
  rw [← ex] at v1 v3
  clear u1 double_submodule_via_product matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2
  refine ⟨(congrArg (p_adic_norm_formula D k U) (tail_2 ⟨h, mul_height_exp_bound_algebraic_dependence_transfer_3⟩)).ge.trans ((J.p_adic_norm_formula ⟨h, mul_height_exp_bound_algebraic_dependence_transfer_3⟩ _ k).trans_le v1),
    fun i y my => (ex ((⟨h, mul_height_exp_bound_algebraic_dependence_transfer_3⟩ : nonsingular_submonoid gp D) • ⟨y, my⟩)).trans
    ((v2 (fun g => i g g.2) _).trans (congrArg _ (ex ⟨y, my⟩).symm)), fun φ δ ⟨ψ, p1, p2⟩ two_pow_le_ack_three => ?_⟩
  have sub : ball (0 : Fin e → ℂ) (3 * (S.c * (B * τ))) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have lt : ∀ x : D.X, S.q S.y x < 3 * (S.c * (B * τ)) → k * coercion_difference D D.y₀ x < (3 * (S.c * B)) ^ 2 := fun x o =>
    (real_inner_product_compatibility t2 t0 (by positivity)).1 (by rw [← one_le_y_x, ← hq]; linarith)
  have mp := fun a ha => lt _ ((S.chart_distance_bound (sub ha)).trans_lt (mem_ball_zero_iff.1 (show a ∈ _ from ha)))
  have := v3 (fun a => φ (S.χ a)) δ ((p1.comp ((differentiableOn_pi.2 fun i => hχ (fun y => D.co D.y₀ y i)
    ⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).mono sub) fun a ha =>
      ⟨_, ⟨(S.χ a).2, mp a ha⟩, rfl⟩).congr fun a ha => p2 _ ⟨(S.χ a).2, mp a ha⟩) fun g o => by
    replace o := Set.mem_Iio.1 o
    have o' := mul_lt_mul_of_pos_left o c0
    have one_le_two_pow_nat := (S.action_preserves_membership (x := g • S.y) (by linarith)).2
    simp only [one_le_two_pow_nat]
    rw [tail_2, one_le_y_x]
    exact two_pow_le_ack_three g g.2 (by rw [← tail_2]; exact lt _ (by nlinarith [S.c1, mul_pos e_base_sequence t0]))
  rwa [S.chi_zero_eq_y, tail_2, one_le_y_x] at this
end almost_complex_lattice_automorphic.local_approximation_and_group_action
