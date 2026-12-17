module

public import Proofs.lift_matrix_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (neg_2)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (entropy_deterministic_map eq_G_minus c_lam_pow_b_w_succ_le_w binary_sum_rational_existence eventually_rational_approximation_finite_set projection_commutes_with_finset_section)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (satisfies_with_energy indep_finset_family)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc (inv_sq)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem H_of_I_equals_log_q_plus_log_q_prime : H (coordinate_projection_probabilistic_independence_bounds B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have u := B.equiv_extension_preserves_injectivity h h'
  have e : H (coordinate_projection_probabilistic_independence_bounds B.I) = H (pair_height_add B.X B.Y) :=
    le_antisymm (entropy_deterministic_map u.1 (B.depends_on_implies_membership h h').2) (entropy_deterministic_map (indep_finset_family _).1 (B.depends_on_implies_membership h h').1)
  rw [e, u.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]
theorem lift_decomposition_lift_construction_approximation_2 (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : stabilizer_of_coloring (pair_height_add B.X B.Y) z) : box_theta_transform θ B z =
    preserves_truncation (coordinate_projection_probabilistic_independence_bounds B.I) (one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) (fun v => B.g (degree_triple v) • z) 6 ⊞₂ θ • indexed_module_construction W B.I) := by
  have fix : ∀ v, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds B.I) (B.g (degree_triple v) • z) := fun v => (hz.smul _).mono fun ω ω' e => by
    obtain ⟨ex, eval_mv_poly_map⟩ := Prod.ext_iff.1 ((B.depends_on_implies_membership h h').1 ω ω' e)
    change (loc_action _ B.X ω, loc_action _ B.Y ω) = (loc_action _ B.X ω', loc_action _ B.Y ω')
    rw [B.variable_inl, B.shifted_power_bound]
    simp only [coprimality_of_Z_up, inv_apply_2, show submodule_finite_support_basis q B.box_dim ω = _ from ex, show submodule_finite_support_basis q' B.box_nat ω = _ from eval_mv_poly_map]
  rw [box_theta_transform, eq_G_minus (B := partition_block.image_finset_under_embedding_dense_module_evaluation B.I) (ker_indicator_eq_partition _) (weighted_sum_preserves_independence (coefficients_injective_mod_p hp) fix 6), partition_block.neg_2, partition_block.image_finset_under_embedding_dense_module_evaluation,
    one_smul]

end Shadow

theorem entropy_inequality_via_independence {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} (Z : saturation_set → Γ) (u : W.M.F) :
    p_adic_norm_formula (preserves_truncation Z u) ≤ p_adic_norm_formula u := by
  have cc := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2
  have z0 : preserves_truncation Z (0 : W.M.F) = 0 := katet_metric_space.proj_of_mem_eq_self cc fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  have := (katet_metric_space.proj_is_lipschitz_one cc).dist_le_mul u 0
  rw [NNReal.coe_one, one_mul] at this
  change dist (preserves_truncation Z u) (preserves_truncation Z 0) ≤ dist u 0 at this
  simpa [p_adic_norm_formula, z0] using this

theorem epsilon_bound_le_two_lam {s : Sc} (h : 0 ≤ s.lam) : (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.inv_sq := by unfold Sc.inv_sq; positivity
  rw [epsilon_bound_probabilistic_independence_bounds, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by linarith)

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}

theorem lift_main_approximation_lift_construction_approximation_2_2 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset pair_index_type_entropy_decomposition_determinant) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) →
    R ≤ s.lam ^ c → D ≤ s.J → H (coordinate_projection_probabilistic_independence_bounds I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      p_adic_norm_formula w ≤ ∑ v, p_adic_norm_formula (y v) + 2 * s.lam * √(H (coordinate_projection_probabilistic_independence_bounds I)) + 8 ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.field_map p.1 w) (one_point_weighted_sum_probabilistic_independence_bounds (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (degree_triple v : ℤ)) yb 6 ⊞₂
          θ • indexed_module_construction (A.res p.1) I) ≤ ∑ v, dist (A.field_map p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, scaled_matrix_entry_expansion⟩ := lift_main_approximation_lift_construction_approximation_2_3 hA h₀ (c + 1)
  obtain ⟨C₂, neg⟩ := eventually_rational_approximation_finite_set hA (c + 2)
  obtain ⟨C₃, box⟩ := binary_sum_rational_existence hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  filter_upwards [scaled_matrix_entry_expansion, neg, box, eventually_t_le_lam_le_J, eventually_c_le_lam 18, lam_pow_a_le_j_eventually 2 (C₁ + C₂ + 1), c_lam_pow_b_w_succ_le_w 2 0 c,
    c_lam_pow_b_w_succ_le_w 2 1 c, g_and_w_positive_antitone] with s scaled_matrix_entry_expansion neg box ⟨t2, drop_prefix_x, h_ideal_le_bound⟩ ideal_vanishing ideal_of_vanishing_below ti1 ti2 ⟨_, _, tpos, ideal_vanishing_3⟩
    y R D I θ hy hR hD hH hθ
  replace ti1 : 2 * s.sc_inv_lam_pow_c (c + 1) ≤ s.sc_inv_lam_pow_c c := by simpa using ti1
  replace ti2 : 2 * s.lam * s.sc_inv_lam_pow_c (c + 2) ≤ s.sc_inv_lam_pow_c c := by simpa using ti2
  have nat_poly_bound_growth_bound_predicates : ∀ a b, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun a b => pow_le_pow_right₀ (by linarith)
  have r_le_f_r : s.sc_inv_lam_pow_c c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have lc := nat_poly_bound_growth_bound_predicates 0 c c.zero_le
  have theta_nonvanishing_teichmuller_lift_congruence : (0 : ℝ) ≤ θ := θ.2
  have theta_eq_t : (θ : ℝ) * s.t ^ 2 ≤ 2 * s.lam * s.t ^ 2 := by gcongr
  have choice_cp_log_q_bound : 2 * s.lam * s.t ^ 2 ≤ s.lam ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) drop_prefix_x 2) (by positivity :
      (0 : ℝ) ≤ 2 * s.lam), mul_le_mul_of_nonneg_right ideal_vanishing (by positivity : (0 : ℝ) ≤ s.lam ^ 3)]
  have h_lam_pow_bound : 18 ≤ s.lam ^ 4 := ideal_vanishing.trans (le_self_pow₀ (by linarith) (by norm_num))
  have conjecture_main : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul h_ideal_le_bound h_ideal_le_bound (by linarith) (by linarith)]
  obtain ⟨w₁, r₁, n₁, m₁⟩ := scaled_matrix_entry_expansion y R D hy (hR.trans (nat_poly_bound_growth_bound_predicates _ _ (by omega))) hD
  obtain ⟨w₂, r₂, d₂⟩ := neg I hH
  have h_card_bound_36 : (θ : ℝ) * s.lam ^ C₂ ≤ 2 * s.lam ^ (C₂ + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < s.lam) C₂]
  obtain ⟨w, r, downward_map, m⟩ := box w₁ (θ • w₂) _ _ _ _ r₁ (r₂.smul hA θ)
    (by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left h_lam_pow_bound (by linarith : 0 ≤ s.lam ^ c)])
    (by rw [pow_add]; nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s.lam ^ 4) lc])
    (by nlinarith [nat_poly_bound_growth_bound_predicates C₁ (C₁ + C₂ + 1) (by omega)])
    (by nlinarith [nat_poly_bound_growth_bound_predicates (C₂ + 1) (C₁ + C₂ + 1) (by omega)])
  have nn : p_adic_norm_formula (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) = √(H (coordinate_projection_probabilistic_independence_bounds I)) := by
    rw [← (satisfies_with_energy (W := A.toadmissible_structure_entropy_decomposition_determinant) I).2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  have nb := dist_triangle_left (w₁ ⊞₂ θ • w₂) 0 w₁
  have n₂ := dist_triangle w₂ (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) 0
  have n₀ := dist_triangle w (w₁ ⊞₂ θ • w₂) 0
  rw [dist_op_right] at nb
  change p_adic_norm_formula _ ≤ p_adic_norm_formula (θ • w₂) + p_adic_norm_formula _ at nb
  change p_adic_norm_formula w₂ ≤ _ + p_adic_norm_formula _ at n₂
  change p_adic_norm_formula w ≤ _ + p_adic_norm_formula _ at n₀
  rw [norm_smul_nnreal] at nb
  have e2 := mul_le_mul_of_nonneg_right hθ (tpos (c + 2)).le
  have opaque_implication_3 : s.sc_inv_lam_pow_c (c + 4) ≤ s.sc_inv_lam_pow_c (c + 1) := ideal_vanishing_3 (by omega)
  refine ⟨w, r.mono (by linarith) ?_, ?_, (m₁.tower_le_prod m).mono (by linarith) fun p ⟨h1, h2⟩ yb => ?_⟩
  · rw [show C₁ + C₂ + C₃ + 5 = C₁ + C₂ + C₃ + 1 + 4 by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ s.lam ^ 4)
      (by positivity : (0 : ℝ) ≤ s.lam ^ (C₁ + C₂ + C₃ + 1)),
      nat_poly_bound_growth_bound_predicates C₁ (C₁ + C₂ + C₃ + 1) (by omega), nat_poly_bound_growth_bound_predicates (C₂ + 1) (C₁ + C₂ + C₃ + 1) (by omega),
      nat_poly_bound_growth_bound_predicates C₃ (C₁ + C₂ + C₃ + 1) (by omega)]
  · have h_norm_bound_29 := mul_le_mul_of_nonneg_left (n₂.trans (add_le_add d₂ nn.le)) theta_nonvanishing_teichmuller_lift_congruence
    rw [mul_add] at h_norm_bound_29
    linarith [mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg (H (coordinate_projection_probabilistic_independence_bounds I)))]
  · have e1 : dist (A.field_map p.1 (θ • w₂)) (θ • indexed_module_construction (A.res p.1) I) ≤ θ * s.sc_inv_lam_pow_c (c + 2) := by
      rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, ← projection_commutes_with_finset_section]
      exact mul_le_mul_of_nonneg_left ((map_is_lipschitz_one_lattice_configuration_box_element _ _ _).trans d₂) theta_nonvanishing_teichmuller_lift_congruence
    have k := add_le_add (h1 yb) e1
    refine (dist_triangle _ _ _).trans ((add_le_add h2 (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)).trans ?_)
    linarith only [k, opaque_implication_3, ti1, ti2, e2, r_le_f_r]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
