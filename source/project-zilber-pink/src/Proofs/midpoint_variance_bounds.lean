module

public import Proofs.bracket_convexity_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem dist_midpoint_left_bound (y u : step_function_structure_entropy_decomposition_determinant 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h1 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure (t • (y ⊞₂ u)) ((2 * t) • y)
  rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.bracket_group_invariant, mul_pow, mul_pow, normed_smul_metric_space.norm_sq_expansion] at h1
  have h2 := normed_smul_metric_space.additive_pairing y y u
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h2
  have h3 : fin_sum_inclusion (y ⊞₂ u) y = fin_sum_inclusion y (y ⊞₂ u) := normed_smul_metric_space.hermitian_trace_form_symmetric _ _
  have h4 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure y u
  have ht : (0 : ℝ) ≤ t := t.2
  push_cast at h1
  rw [h1, h4, h3]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h2)]

theorem dist_midpoint_right_bound (y u : step_function_structure_entropy_decomposition_determinant 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • u) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h := dist_midpoint_left_bound u y t
  rwa [normed_smul_metric_space.op_commutativity u y, dist_comm u y] at h

theorem convex_combination_nonpositive {X P Q T D : ℝ} (h : X ≤ (1 - 1 / 2) * P + 1 / 2 * Q - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (hP : P ≤ T ^ 2 * D ^ 2) (hQ : Q ≤ T ^ 2 * D ^ 2) : X ≤ 0 := by
  nlinarith

theorem midpoint_variance_bound {M A₁ A₂ N T a b c D w b₁ b₂ : ℝ}
    (hnp : M ≤ (1 - 1 / 2) * A₁ + 1 / 2 * A₂ - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (h₁ : A₁ ≤ N + (2 * T * a) ^ 2 - 2 * (2 * T * b₁)) (h₂ : A₂ ≤ N + (2 * T * b) ^ 2 - 2 * (2 * T * b₂))
    (hD : D ^ 2 = a ^ 2 + b ^ 2 - 2 * c) (hW : w ^ 2 = a ^ 2 + b ^ 2 + 2 * c) :
    M ≤ N + T ^ 2 * w ^ 2 - 2 * T * (b₁ + b₂) := by
  nlinarith

theorem quadratic_bound_implies_linear_additive_combinatorics_sieve {r d N t B S : ℝ} (hr : 0 < r) (h1 : (t * r ^ 2 - B) ^ 2 ≤ (r * d) ^ 2)
    (solve_linear_system : d ^ 2 ≤ N ^ 2 + t ^ 2 * r ^ 2 - 2 * t * S) : 2 * t * (S - B) ≤ N ^ 2 := by
  have good_tuple_reindex := mul_le_mul_of_nonneg_left solve_linear_system (sq_nonneg r)
  have h2 : r ^ 2 * (2 * t * (S - B)) ≤ r ^ 2 * N ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem bilinear_form_bound_additive_combinatorics_sieve_2 {y u : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hu : u.step_mean = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.nonunit_iff_valuation_lt_one (t • y)) (v.nonunit_iff_valuation_lt_one (t • u)) = t * dist y u) {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : v.atom_2 n = 0) (t : ℝ≥0) (ht : 0 < t)
    (hA : p_adic_norm_formula (y ⊞₂ u) * dist n chain_of_boxes.o ≤ t * p_adic_norm_formula (y ⊞₂ u) ^ 2) :
    2 * t * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n chain_of_boxes.o ^ 2 := by
  set w := y ⊞₂ u with h_w_def_2
  have hw : w.step_mean = 0 := by rw [h_w_def_2, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy, hu, add_zero]
  have hm : (t • w).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hw, mul_zero]
  have ha : ((2 * t) • y).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hy, mul_zero]
  have ha' : ((2 * t) • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hu, mul_zero]
  have pred_trace : (0 : ℝ) < t := ht
  set zero_pos_def := dist y u
  set a := v.nonunit_iff_valuation_lt_one ((2 * t) • y)
  set a' := v.nonunit_iff_valuation_lt_one ((2 * t) • u)
  set m := v.nonunit_iff_valuation_lt_one (t • w)
  have integrality_from_condition : dist m a ^ 2 ≤ (t : ℝ) ^ 2 * zero_pos_def ^ 2 := by
    have h := (v.g_lipschitz_and_bilinear_bound (t • w) ((2 * t) • y)).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve hm, zero_component_implies_identity_additive_combinatorics_sieve ha] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (dist_midpoint_left_bound y u t)
  have h_m_leq : dist m a' ^ 2 ≤ (t : ℝ) ^ 2 * zero_pos_def ^ 2 := by
    have h := (v.g_lipschitz_and_bilinear_bound (t • w) ((2 * t) • u)).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve hm, zero_component_implies_identity_additive_combinatorics_sieve ha'] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (dist_midpoint_right_bound y u t)
  have h_idempotent_11 : dist a a' = 2 * t * zero_pos_def := by
    have h := hiso (2 * t)
    push_cast at h
    exact h
  have half_r_s_eq : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := to_transfer_data a a' (1 / 2)
  have hmp : dist m p = 0 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 a a' m half_r_s_eq
    rw [h_idempotent_11] at h
    have h0 : dist m p ^ 2 ≤ 0 := convex_combination_nonpositive h integrality_from_condition h_m_leq
    have hsq : dist m p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have h_prod_pos_2 : m = p := dist_eq_zero.mp hmp
  have hnp := convex_combination_distance_bound_convex_geometry_busemann_2 a a' n half_r_s_eq
  rw [show to_transfer_data a a' (1 / 2) = m from h_prod_pos_2.symm, h_idempotent_11] at hnp
  have hba := (v.inner_product_and_distance_inequality ((2 * t) • y) ((2 * t) • y)).2 n hn
  have h_mul_inv_eq_one_3 := (v.inner_product_and_distance_inequality ((2 * t) • u) ((2 * t) • u)).2 n hn
  have hby : v.b ((2 * t) • y) n = (2 * t : ℝ≥0) * v.b y n := by
    have := v.b_scales_linearly (2 * t) 0 y n
    rwa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at this
  have hbu : v.b ((2 * t) • u) n = (2 * t : ℝ≥0) * v.b u n := by
    have := v.b_scales_linearly (2 * t) 0 u n
    rwa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at this
  rw [zero_component_implies_identity_additive_combinatorics_sieve ha, normed_smul_metric_space.norm_smul_nnreal, hby] at hba
  rw [zero_component_implies_identity_additive_combinatorics_sieve ha', normed_smul_metric_space.norm_smul_nnreal, hbu] at h_mul_inv_eq_one_3
  push_cast at hba h_mul_inv_eq_one_3
  have hD0 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure y u
  have hW := normed_smul_metric_space.norm_sq_expansion y u
  rw [← h_w_def_2] at hW
  have solve_linear_system : dist n m ^ 2 ≤ dist n chain_of_boxes.o ^ 2 + (t : ℝ) ^ 2 * p_adic_norm_formula w ^ 2 -
      2 * t * (v.b y n + v.b u n) := midpoint_variance_bound hnp hba h_mul_inv_eq_one_3 hD0 hW
  have hvm : v.atom_2 m = 0 := (v.g_lipschitz_and_bilinear_bound (t • w) (t • w)).2.1
  have h_lipschitz := b_lipschitz_in_n_additive_combinatorics_sieve v hw hn hvm
  have main_theorem_chain_2_elliptic_curve_torsion_height_bounds := (v.inner_product_and_distance_inequality w (t • w)).1
  rw [zero_component_implies_identity_additive_combinatorics_sieve hw, zero_component_implies_identity_additive_combinatorics_sieve hm, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.norm_sq_eq_sq_norm] at main_theorem_chain_2_elliptic_curve_torsion_height_bounds
  have zmod_two : (t : ℝ) * p_adic_norm_formula w ^ 2 - v.b w n ≤ p_adic_norm_formula w * dist n m := by
    have := (abs_le.mp h_lipschitz).1
    linarith
  have uniform_scaling_bound := v.bilinear_form_bounded_by_norm_times_distance w n
  rw [zero_component_implies_identity_additive_combinatorics_sieve hw] at uniform_scaling_bound
  have hr0 := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 w
  have moller_character_formula : 0 ≤ dist n m := dist_nonneg
  rcases hr0.lt_or_eq with hr | hr
  · have h_poly_coeff_nonneg : 0 ≤ (t : ℝ) * p_adic_norm_formula w ^ 2 - v.b w n := by
      have := (abs_le.mp uniform_scaling_bound).2
      linarith
    have h1 : ((t : ℝ) * p_adic_norm_formula w ^ 2 - v.b w n) ^ 2 ≤ (p_adic_norm_formula w * dist n m) ^ 2 := pow_le_pow_left₀ h_poly_coeff_nonneg zmod_two 2
    exact quadratic_bound_implies_linear_additive_combinatorics_sieve hr h1 solve_linear_system
  · have hB : v.b w n = 0 := by
      rw [← hr, zero_mul] at uniform_scaling_bound
      exact abs_nonpos_iff.mp uniform_scaling_bound
    rw [← hr] at solve_linear_system
    rw [hB]
    nlinarith [sq_nonneg (dist n m)]

theorem bilinear_subadditivity_additive_combinatorics_sieve {y u : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hu : u.step_mean = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.nonunit_iff_valuation_lt_one (t • y)) (v.nonunit_iff_valuation_lt_one (t • u)) = t * dist y u) {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : v.atom_2 n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  by_contra hlt
  push_neg at hlt
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hδ
  have h_delta_nonneg_3 : 0 < δ := by rw [hδ]; linarith
  set N := dist n chain_of_boxes.o
  set r := p_adic_norm_formula (y ⊞₂ u)
  have valuation_bound_submodule_2 : 0 ≤ N := dist_nonneg
  have hr0 : 0 ≤ r := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
  set T : ℝ := N / r + N ^ 2 / δ + 1
  have analytic_approx_3 : 1 ≤ T := by
    have : 0 ≤ N / r := div_nonneg valuation_bound_submodule_2 hr0
    have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) h_delta_nonneg_3.le
    linarith
  have valuation_subring_integral : (0 : ℝ) ≤ T := by linarith
  have hA : r * N ≤ T * r ^ 2 := by
    rcases hr0.lt_or_eq with hr | hr
    · have h1 : N / r * r ^ 2 = r * N := by field_simp
      have h2 : 0 ≤ (N ^ 2 / δ + 1) * r ^ 2 := by
        have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) h_delta_nonneg_3.le
        positivity
      nlinarith
    · rw [← hr]; simp
  have reduce_polynomial_identity_to_S := bilinear_form_bound_additive_combinatorics_sieve_2 v hy hu hiso hn ⟨T, valuation_subring_integral⟩ (by show (0 : ℝ) < T; linarith) hA
  change 2 * T * δ ≤ N ^ 2 at reduce_polynomial_identity_to_S
  have delta_times_t_eq_zero : N ^ 2 / δ * δ = N ^ 2 := by field_simp
  have : 2 * T * δ ≥ 2 * (N ^ 2 / δ + 1) * δ := by
    have : N / r * δ ≥ 0 := mul_nonneg (div_nonneg valuation_bound_submodule_2 hr0) h_delta_nonneg_3.le
    nlinarith
  nlinarith [sq_nonneg N]

theorem orthogonal_pair_isometry_single {x u u' : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hu : u.step_mean = 0) (hu' : u'.step_mean = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.nonunit_iff_valuation_lt_one u) (v.nonunit_iff_valuation_lt_one u') = dist u u') (hip : fin_sum_inclusion x u + fin_sum_inclusion x u' = 0) :
    codimension_irreducible_component_dimension_3 v u x = 0 ∧ dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one u) = dist x u := by
  have e1 := normed_smul_metric_space.additive_pairing u u u'
  have e2 := normed_smul_metric_space.additive_pairing u' u u'
  have g_inverse_lipschitz := normed_smul_metric_space.norm_sq_expansion u u'
  rw [hsum, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3] at e1 e2
  rw [hsum, normed_smul_metric_space.norm_zero_normed_cone_structure_3] at g_inverse_lipschitz
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at e1
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.hermitian_trace_form_symmetric u' u] at e2
  have r1 : p_adic_norm_formula u ^ 2 = - fin_sum_inclusion u u' := by nlinarith
  have r2 : p_adic_norm_formula u' ^ 2 = - fin_sum_inclusion u u' := by nlinarith
  have hD := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure u u'
  have half_r_s_eq : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := to_transfer_data (v.nonunit_iff_valuation_lt_one u) (v.nonunit_iff_valuation_lt_one u') (1 / 2)
  have base_result_concludes_main_package : dist chain_of_boxes.o p = 0 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 (v.nonunit_iff_valuation_lt_one u) (v.nonunit_iff_valuation_lt_one u') chain_of_boxes.o half_r_s_eq
    rw [dist_comm chain_of_boxes.o (v.nonunit_iff_valuation_lt_one u), dist_comm chain_of_boxes.o (v.nonunit_iff_valuation_lt_one u'), v.dist_projection_to_origin_eq_norm, v.dist_projection_to_origin_eq_norm,
      zero_component_implies_identity_additive_combinatorics_sieve hu, zero_component_implies_identity_additive_combinatorics_sieve hu', hiso] at h
    have h0 : dist chain_of_boxes.o p ^ 2 ≤ 0 := by nlinarith
    have hsq : dist chain_of_boxes.o p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hpo : p = chain_of_boxes.o := (dist_eq_zero.mp base_result_concludes_main_package).symm
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (v.nonunit_iff_valuation_lt_one u) (v.nonunit_iff_valuation_lt_one u') (v.nonunit_iff_valuation_lt_one x) half_r_s_eq
  rw [show to_transfer_data (v.nonunit_iff_valuation_lt_one u) (v.nonunit_iff_valuation_lt_one u') (1 / 2) = chain_of_boxes.o from hpo, v.dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve hx, hiso] at derivation_valuation_transfer_from_hypotheses
  have hs' : dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one u') ^ 2 ≤ dist x u' ^ 2 := by
    have h := (v.g_lipschitz_and_bilinear_bound x u').1
    rw [zero_component_implies_identity_additive_combinatorics_sieve hx, zero_component_implies_identity_additive_combinatorics_sieve hu'] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hs : dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one u) ≤ dist x u := by
    have h := (v.g_lipschitz_and_bilinear_bound x u).1
    rwa [zero_component_implies_identity_additive_combinatorics_sieve hx, zero_component_implies_identity_additive_combinatorics_sieve hu] at h
  have hxu := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure x u
  have h_val_eq := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure x u'
  have diag_conjugator_low_eigenvalue : dist x u ^ 2 ≤ dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one u) ^ 2 := by nlinarith
  have heq : dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one u) = dist x u := by
    have h0 : 0 ≤ dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one u) := dist_nonneg
    have h1 : 0 ≤ dist x u := dist_nonneg
    nlinarith [sq_nonneg (dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one u) - dist x u)]
  refine ⟨?_, heq⟩
  have hb := (v.inner_product_and_distance_inequality u u).2 (v.nonunit_iff_valuation_lt_one x) (v.g_lipschitz_and_bilinear_bound x x).2.1
  rw [v.dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve hx, zero_component_implies_identity_additive_combinatorics_sieve hu, heq] at hb
  have hnn := difference_nonneg v hu hx
  have hc := normed_smul_metric_space.hermitian_trace_form_symmetric x u
  unfold codimension_irreducible_component_dimension_3 at hnn ⊢
  apply le_antisymm _ hnn
  nlinarith

theorem orthogonal_pair_isometry_scaled {x u u' : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hu : u.step_mean = 0) (hu' : u'.step_mean = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nonunit_iff_valuation_lt_one (t • u)) (v.nonunit_iff_valuation_lt_one (t • u')) = t * dist u u')
    (hip : fin_sum_inclusion x u + fin_sum_inclusion x u' = 0) :
    codimension_irreducible_component_dimension_3 v u x = 0 ∧ dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one u) = dist x u := by
  have h1 := hiso 1
  simp only [one_smul, NNReal.coe_one, one_mul] at h1
  exact orthogonal_pair_isometry_single v hx hu hu' hsum h1 hip

theorem bilinear_subadditivity_from_orthogonality {x u u' : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hu : u.step_mean = 0) (hu' : u'.step_mean = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nonunit_iff_valuation_lt_one (t • u)) (v.nonunit_iff_valuation_lt_one (t • u')) = t * dist u u')
    (hip : fin_sum_inclusion x u + fin_sum_inclusion x u' = 0) {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : v.atom_2 n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine bilinear_subadditivity_additive_combinatorics_sieve v hx hu (fun t => ?_) hn
  have htx : (t • x).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hx, mul_zero]
  have htu : (t • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hu, mul_zero]
  have h_exists_t_prime : (t • u').step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hu', mul_zero]
  have hs : t • u ⊞₂ t • u' = 0 := by rw [← normed_smul_metric_space.box_equivariant, hsum, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  have hi : dist (v.nonunit_iff_valuation_lt_one (t • u)) (v.nonunit_iff_valuation_lt_one (t • u')) = dist (t • u) (t • u') := by
    rw [hiso t, normed_smul_metric_space.dist_smul_nnreal]
  have hp : fin_sum_inclusion (t • x) (t • u) + fin_sum_inclusion (t • x) (t • u') = 0 := by
    rw [normed_smul_metric_space.bracket_group_invariant, normed_smul_metric_space.bracket_group_invariant, ← mul_add, hip, mul_zero]
  rw [(orthogonal_pair_isometry_single v htx htu h_exists_t_prime hs hi hp).2, normed_smul_metric_space.dist_smul_nnreal]

theorem bilinear_inequality_via_isometry {x u u' y : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hu : u.step_mean = 0) (hu' : u'.step_mean = 0) (hy : y.step_mean = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nonunit_iff_valuation_lt_one (t • u)) (v.nonunit_iff_valuation_lt_one (t • u')) = t * dist u u')
    (hip : fin_sum_inclusion x u + fin_sum_inclusion x u' = 0) :
    v.b y (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y u ≤ v.b y (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) := by
  have h0 := (orthogonal_pair_isometry_scaled v hx hu hu' hsum hiso hip).1
  have h := bump_function_inequality v hy hx hu
  rw [h0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end additive_combinatorics_sieve
