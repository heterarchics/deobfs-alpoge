import Proofs.matrix_mixing_variance

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation

namespace box_combining_step

section Word
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem product_eval (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)]
    (h_shift_bound_3 : 36 * c + 183 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter,
    ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ) (cross_block_apply : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, stabilizer_of_coloring (pair_height_add B.X B.Y) (cross_block_apply p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2) (3 * D + s.lam ^ C') ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p =>
      dist (B.g 6 • A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation B.Box_g6_eval (box_theta_transform θ B (cross_block_apply p)))) ≤
          3 * dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) + 20 ∧
        p_adic_norm_formula (proj_onto_set (box_theta_transform θ B (cross_block_apply p))) ≤ 3 * dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) + 20) := by
  obtain ⟨C₁, normalized_approx, pre⟩ := bounded_height_framework.schanuel_constants_2.lift_main_approximation_lift_construction_approximation_2_2 hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₂, h_m, proj⟩ := bounded_height_framework.schanuel_constants_2.existence_of_good_approximant_probabilistic_independence_bounds (n := n) hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    bounded_height_framework.schanuel_constants_2.distance_bound_for_approximants_probabilistic_independence_bounds (n := n) hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_primes_geq_seven h₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 18 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 3 m (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 5 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone]
    with s pre proj distance_bound_for_approximants_probabilistic_independence_bounds valuation_bound_abs_norm_power hl drop_prefix_x ht hm left_kernel_of_one_minus_eps small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D cross_block_apply θ hq hq' matrix_eq_entrywise hz hR hD fix hθ
  clear h_shift_bound_3 normalized_approx h_m
  have h1 : 1 ≤ s.lam := by linarith
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have sc_inv_lam_pow_le_one : s.sc_inv_lam_pow_c (c + 3) ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le (c + 3))
  have h_inv_lam_pow_ineq : 5 * s.sc_inv_lam_pow_c (c + 3) ≤ s.sc_inv_lam_pow_c c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨nat_poly_bound_growth_bound_predicates (by omega), nat_poly_bound_growth_bound_predicates (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), nat_poly_bound_growth_bound_predicates (show c + 1 ≤ c + 2 by omega), nat_poly_bound_growth_bound_predicates (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left drop_prefix_x (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.H_of_I_equals_log_q_plus_log_q_prime B hq hq'] at matrix_eq_entrywise
  obtain ⟨v, h_pre_condition, -, h_pre_image⟩ := pre (fun i => B.g (degree_triple i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (nat_poly_bound_growth_bound_predicates (by omega))) hD matrix_eq_entrywise hθ
  obtain ⟨u, h_projection_bound, -, proj_result⟩ := proj 𝒮 (coordinate_projection_probabilistic_independence_bounds B.I) v _ _ (fun p => one_point_weighted_sum_probabilistic_independence_bounds p.1 (fun i => (degree_triple i : ℤ))
    (fun i => B.g (degree_triple i) • cross_block_apply p) 6 ⊞₂ θ • indexed_module_construction (𝒮 p).W B.I) (indep_finset_family _).1 h_pre_condition (by linarith) (by linarith)
  have h_loc_reindexed : Loc B.Box_g6_eval := Loc.loc_action ⟨_, depends_on_singleton_modular_update_probability_3 q B.box_dim⟩ _
  obtain ⟨w, term_cakrhr, -, h_fourth_component_12⟩ := proj 𝒮 B.Box_g6_eval u _ _ (fun p => box_theta_transform θ B (cross_block_apply p)) h_loc_reindexed h_projection_bound (by linarith) (by linarith)
  have h_frobenius_2 := distance_bound_for_approximants_probabilistic_independence_bounds 𝒮 u _ _ (fun p => box_theta_transform θ B (cross_block_apply p)) h_projection_bound (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (term_cakrhr.g hA _).mono (by linarith) (by linarith [step m]),
    (((h_pre_image.tower_le_prod proj_result).tower_le_prod h_fourth_component_12).tower_le_prod h_frobenius_2).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).core_morphism_map (B.g (degree_triple i) • cross_block_apply p)
  rw [← Lift.lift_decomposition_lift_construction_approximation_2 B hq hq' (valuation_bound_abs_norm_power p) _ (fix p), dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dense_embedding_data.finset_construction,
    dense_embedding_data.map_commutes_with_construction_probabilistic_independence_bounds _ (coefficients_injective_mod_p (valuation_bound_abs_norm_power p))] at h₂
  have scaled_ker_projection : ∀ g : equiv_relabeling_as_monodromy_matrix, dist (A.field_map p.1 (g • z)) ((𝒮 p).core_morphism_map (g • cross_block_apply p)) = dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) :=
    fun g => by rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, dense_embedding_data.group_smul_x, _root_.dist_smul]
  simp only [scaled_ker_projection, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem trunc_commutes_with_shift {m : ℕ} (h : m ≤ n) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (c : ℤ) :
    truncated_composition_in_kernel p m ∘ height_inv_real_le_two E₁ E₂ c = height_inv_real_le_two (truncated_composition_in_kernel p m ∘ E₁) (truncated_composition_in_kernel p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), truncated_composition_in_kernel p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, truncated_composition_in_kernel]
  funext ω
  simp only [Function.comp, height_inv_real_le_two, hr, map_add, map_mul, map_intCast]

theorem locality_invariant_under_gal_action_galois_equivariance_and_approximation_existence_2 {m : ℕ} [NeZero m] {E : saturation_set → ZMod m} {V : saturation_set → ℤ} (hE : Loc E) (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    probability_x (fun ω => loc_action g E ω ≠ real_span_lie m (loc_action g V) ω) = probability_x (fun ω => E ω ≠ real_span_lie m V ω) :=
  prob_action_invariant g (modular_update_probability.loc_pair_fst_snd hE hV fun e v => e ≠ (v : ZMod m))

theorem exists_close_point_for_pair_of_subsets (h_ball_def : ball_measurable) {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {lam η : ℝ} (S : dense_embedding_data analytic_continuation_data n lam η) {m : ℕ}
    [NeZero m] {X : saturation_set → ZMod m} (hX : proper_analytic_action_data X) {i : ℕ} (hi : i ≤ n) {x : divisibility_structure S.W i} (hx : Eqv x)
    {E₀ : saturation_set → ZMod (p ^ n)} (h₀ : zmod_equidistribution_main s E₀ (inv_apply_2 X)) (r : analytic_continuation_data.M.F) (e : ℝ) : ∃ a : S.W.M.F, stabilizer_of_coloring X a ∧
      ((∀ E, zmod_equidistribution_main s E (inv_apply_2 X) → dist r (S.core_morphism_map (x.up n E)) ≤ e) → dist r (S.core_morphism_map a) ≤ e) := by
  have ex : Eqv fun F : saturation_set → ZMod (p ^ n) => x (truncated_composition_in_kernel p i ∘ F) := hx.comp (reduction_injective_probabilistic_independence_bounds hi)
  refine ⟨preserves_truncation X (x.up n E₀), holds_for_shifted _ _, fun H => h_ball_def S hX.1 h₀.1.1 (ex.span_implies h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (group_action_preserves_lift h₀ hX.1 (projection_preserves_relation_weighted_triple_approximation X) hg)

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem goodness_of_shifted_pair {j : ℕ} {y : divisibility_structure W (j + 1)} {y' : divisibility_structure W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E E₂)) (v : Fin 3) :
    stabilizer_of_coloring (pair_height_add E E₂) (y (height_inv_real_le_two E E₂ ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  predicate_closed_under_addition_sieve_projection_bounds ((hy.span_implies (uniformity_scaled_pair hE _).prod_fst_x).mono fun ω ω' h => by
      simp only [height_inv_real_le_two, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j))).span_implies hE.snd).mono (sieve_projection_bounds.Z_satisfies_property_with_shift _ _))

theorem galois_equivariance_of_galois_equivariance_and_approximation_existence_2 (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : divisibility_structure W (j + 1)} {y' : divisibility_structure W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E E₂)) (g : equiv_relabeling_as_monodromy_matrix) :
    g • theta_weighted_combination θ y y' E E₂ = theta_weighted_combination θ y y' (loc_action g E) (loc_action g E₂) := by
  rw [theta_weighted_combination, theta_weighted_combination, scaled_family_group_equivariance hp hE.1 (goodness_of_shifted_pair hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_add_distributive, hy g _ (uniformity_scaled_pair hE _).prod_fst_x, (hy'.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem approximation_by_reals (h_indep_transform : indep_loc_exists_transform) (B : Box q q') (hs : lifting_structure_weighted_triple_approximation s (p ^ n) q q') (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : divisibility_structure W (j + 1)} {y' : divisibility_structure W j} (hy : Eqv y) (hy' : Eqv y') {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.X) → dist a (y.up n E) ≤ 2 * e) (ha' : ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : stabilizer_of_coloring B.X a) (hfa' : stabilizer_of_coloring B.Y a') {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E)
    (h_eval_ne_prob : probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 B.Box_g6_eval) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (E₂ : saturation_set → ZMod (p ^ n)), loc_action g B.Box_g6_eval = B.Box_g6_eval ∧ proper_analytic_action_data (pair_height_add (loc_action g E) E₂) ∧
      Indep B.Y (pair_height_add (loc_action g E) B.Box_g6_eval) ∧ Indep E₂ (pair_height_add (loc_action g E) B.Box_g6_eval) ∧
      dist (box_theta_transform θ B (a ⊞₂ a')) (theta_weighted_combination θ y y' (truncated_composition_in_kernel p (j + 1) ∘ loc_action g E) (truncated_composition_in_kernel p (j + 1) ∘ E₂)) ≤ 12 * e := by
  have h_inv_pow6_lower := hs.polynomial_y_is_valid B 6
  obtain ⟨g, hg, hi₁⟩ := h_indep_transform (T := def_height_bounds_and_constructions_4 B 6) (Z := B.Y) (E := E) h_inv_pow6_lower.indep_2 hE.1
  obtain ⟨H, hH, h_third_component_3⟩ := hs.invariant_submodule_complement B.Y h_inv_pow6_lower.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := h_indep_transform (T := B.Y) (Z := pair_height_add (loc_action g E) (def_height_bounds_and_constructions_4 B 6)) (E := H) hi₁.symm hH.1
  set E₁ := loc_action g E
  set E₂ := loc_action g₂ H
  have indep_shifted_pair_9 : Indep E₂ (pair_height_add E₁ (def_height_bounds_and_constructions_4 B 6)) := sieve_projection_bounds.indep_of_measurable_right hi₂ (sieve_projection_bounds.array_satisfies_property_with_shift _ _)
  have proper_analytic_shifted : proper_analytic_action_data (pair_height_add E₁ E₂) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE.loc_action g, hH.loc_action g₂, (sieve_projection_bounds.indep_of_measurable_left indep_shifted_pair_9 (sieve_projection_bounds.array_satisfies_property_with_shift _ _)).symm⟩
  have loc_y := hs.y_is_locally_constant B
  have h_loc_reindexed : Loc (inv_apply_2 (def_height_bounds_and_constructions_4 B 6)) := h_inv_pow6_lower.prod_fst_x.1.pair_relation_base (projection_preserves_relation_weighted_triple_approximation _)
  have h₁ : probability_x (fun ω => E₁ ω ≠ real_span_lie _ (inv_apply_2 (def_height_bounds_and_constructions_4 B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := locality_invariant_under_gal_action_galois_equivariance_and_approximation_existence_2 hE.1 h_loc_reindexed g
    rw [show loc_action g (inv_apply_2 (def_height_bounds_and_constructions_4 B 6)) = inv_apply_2 (loc_action g (def_height_bounds_and_constructions_4 B 6)) from rfl, show loc_action g (def_height_bounds_and_constructions_4 B 6) = def_height_bounds_and_constructions_4 B 6 from hg] at this
    exact this.trans_le h_eval_ne_prob
  have h₂ : probability_x (fun ω => E₂ ω ≠ real_span_lie _ (inv_apply_2 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := locality_invariant_under_gal_action_galois_equivariance_and_approximation_existence_2 hH.1 loc_y g₂
    rw [show loc_action g₂ (inv_apply_2 B.Y) = inv_apply_2 (loc_action g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le h_third_component_3
  have share := hs.share
  have ring_int_embedding : 0 ≤ s.J⁻¹ ^ 5 := hs.inverse_j_fifth_nonneg
  have h_equidistribution_2 : zmod_equidistribution_main s E₂ (inv_apply_2 B.Y) := ⟨hH.loc_action g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have eval_mv_poly_map : Eqv fun F : saturation_set → ZMod (p ^ n) => y (truncated_composition_in_kernel p (j + 1) ∘ F) := hy.comp (reduction_injective_probabilistic_independence_bounds hjn)
  have label : ∀ v : Fin 3, dist (B.g (degree_triple v) • (a ⊞₂ a'))
      (y (height_inv_real_le_two (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂) ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) (truncated_composition_in_kernel p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := height_inv_real_le_two E₁ E₂ ((degree_triple v : ℤ) - 6)
    have hF : zmod_equidistribution_main s F (inv_apply_2 (def_height_bounds_and_constructions_4 B (degree_triple v))) := by
      refine ⟨(uniformity_scaled_pair proper_analytic_shifted _).prod_fst_x, ?_⟩
      refine (sieve_projection_bounds.measure_subadditivity_union (sieve_projection_bounds.outer_measure_subadditive_zmod_encode_decode (sieve_projection_bounds.outer_measure_subadditive_zmod_encode_decode h₁ h₂) (hs.exceptional_set_degree_bound B le_rfl))
        (hs.exceptional_set_degree_bound B (fin_three_bounded_by_six v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, real_span_lie] at e₁ e₂ ⊢
      simp only [F, height_inv_real_le_two, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.group_action_preserves_approximation_x B hF)
    have hu : proper_analytic_action_data (loc_action (B.g (degree_triple v))⁻¹ F) := hF.1.loc_action _
    rw [← _root_.dist_smul (B.g (degree_triple v)), eval_mv_poly_map _ _ hu, stabilizer_double_action_identity] at back
    rw [smul_add_distributive, hfa' _ (B.shifted_power_bound _), ← trunc_commutes_with_shift hjn]
    have up' : y'.up (j + 1) (truncated_composition_in_kernel p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [divisibility_structure.up]
      congr 1
      funext ω
      exact reduction_transitive_probabilistic_independence_bounds (Nat.le_succ j) hjn _
    rw [up']
    exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (by linarith [ha' E₂ h_equidistribution_2])
  have h_proper_analytic_9 : proper_analytic_action_data (pair_height_add (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂)) := lift_reduction_interpolation.zmod_reduction_pair_property hjn hjn proper_analytic_shifted
  have galois_fixes_algebraic_image : ∀ v : Fin 3, stabilizer_of_coloring (pair_height_add B.X B.Y) (B.g (degree_triple v) • (a ⊞₂ a')) := fun v =>
    group_action_stabilizer_invariance B (predicate_closed_under_addition_sieve_projection_bounds (bilinear_form_add_left_pointwise_product_bilinear_shift.mono (sieve_projection_bounds.array_satisfies_property_with_shift _ _)) (hfa'.mono (sieve_projection_bounds.Z_satisfies_property_with_shift _ _))) _
  refine ⟨g, E₂, hg, proper_analytic_shifted, hi₁.symm, indep_shifted_pair_9, ?_⟩
  have minimizer_stability := scaled_family_lipschitz_bound hp (B.equiv_extension_preserves_injectivity hs.two hs.exists_equiv_pair_condition).1 h_proper_analytic_9.1 galois_fixes_algebraic_image (goodness_of_shifted_pair hy hy' h_proper_analytic_9) θ
  simp only [Fin.sum_univ_three] at minimizer_stability
  exact minimizer_stability.trans (by linarith [label 0, label 1, label 2])

end Prime
end box_combining_step
open box_combining_step

theorem main_result_assembly_lattice_approximation_construction (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints_5 : parameter_constraints_lattice_approximation_construction) (h_indep_transform_2 : indep_loc_exists_transform)
    (h_ball_measurable : ball_measurable) : box_combining_step := by
  intro K A d C n acc s hn eval_sum_result hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ boolean_component_weight hv' hR hD he heqv h_k_g_snd
    hX hY
  obtain ⟨C₁, rfl, box⟩ := bounded_height_framework.schanuel_constants_2.binary_sum_rational_existence (C₀ := 10) hA le_rfl 2 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₂, rfl, adjoin_element_in_span_of_bounded_products⟩ := product_eval (n := n) (C₀ := 10) hA le_rfl 2 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨box, adjoin_element_in_span_of_bounded_products, sizes, valuation_bound_abs_norm_power, hl, ht, left_kernel_of_one_minus_eps, small, -, -, pos, anti⟩ := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1
    (box.and <| adjoin_element_in_span_of_bounded_products.and <| (bounded_height_framework.schanuel_constants_2.eventually_monotone_sequence n le_rfl).and <| (bounded_height_framework.schanuel_constants_2.eventually_primes_geq_seven le_rfl).and <|
      (bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 3 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))).and <|
      (bounded_height_framework.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))).and <|
      (bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 3 8 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))).and <|
      (bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))).and bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone) s adm.ok
  obtain ⟨-, -, -, -, -, -, degree_bound_via_growth, nonvanishing_log_representation⟩ := h_param_constraints_5 adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : product_dimension_structure 10 s.J, lifting_structure_weighted_triple_approximation s (((p.1 : ℕ)) ^ n) (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) (s.weight_function_sieve_bilinear_intersection_axioms n 10 1) := fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.sc_field_size_at_least_two s n 10 k
  have exists_equiv_pair_condition := Sc.sc_field_size_at_least_two s n 10 1
  have uXY := B.equiv_extension_preserves_injectivity two exists_equiv_pair_condition
  have hat : ∀ p : product_dimension_structure 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).inverse_j_fifth_nonneg]
  have mono : Monotone fun i => (s.weight_function_sieve_bilinear_intersection_axioms n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := degree_bound_via_growth i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.weight_function_sieve_bilinear_intersection_axioms n 10 i).cast_nonneg (α := ℝ)]
  have h_log_nonneg_29 : 0 ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (Sc.sc_field_size_at_least_two s n 10 _).trans' one_le_two)
  have matrix_eq_entrywise : Real.log (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) + Real.log (s.weight_function_sieve_bilinear_intersection_axioms n 10 1) ≤ bounded_height_framework.schanuel_constants_2.trace_norm_weight s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.weight_function_sieve_bilinear_intersection_axioms n 10 k; exact_mod_cast (show 0 < s.weight_function_sieve_bilinear_intersection_axioms n 10 k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.weight_function_sieve_bilinear_intersection_axioms n 10 1; exact_mod_cast (show 0 < s.weight_function_sieve_bilinear_intersection_axioms n 10 1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have exists_commute : ∀ p : product_dimension_structure 10 s.J, ∃ a : (𝒮 p).W.M.F, stabilizer_of_coloring B.X a ∧ ((∀ E, zmod_equidistribution_main s E (inv_apply_2 B.X) →
      dist (A.field_map p.1 v) ((𝒮 p).core_morphism_map ((y p).up n E)) ≤ e) → dist (A.field_map p.1 v) ((𝒮 p).core_morphism_map a) ≤ e) := fun p => by
    obtain ⟨E₀, h_disjoint_surj_3, hpr⟩ := (sz p).nilpotent_vector_in_span B.X uXY.prod_fst_x
    exact exists_close_point_for_pair_of_subsets h_ball_measurable (𝒮 p) uXY.prod_fst_x hjn (heqv p).1 ⟨h_disjoint_surj_3, hpr.trans (by linarith [(sz p).share, (sz p).inverse_j_fifth_nonneg])⟩ _ e
  have ad_projection : ∀ p : product_dimension_structure 10 s.J, ∃ a : (𝒮 p).W.M.F, stabilizer_of_coloring B.Y a ∧ ((∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) →
      dist (A.field_map p.1 v') ((𝒮 p).core_morphism_map ((y' p).up n E)) ≤ e) → dist (A.field_map p.1 v') ((𝒮 p).core_morphism_map a) ≤ e) := fun p => by
    obtain ⟨E₀, h_disjoint_surj_3, hpr⟩ := (sz p).invariant_submodule_complement B.Y uXY.snd
    exact exists_close_point_for_pair_of_subsets h_ball_measurable (𝒮 p) uXY.snd hj.le (heqv p).2 ⟨h_disjoint_surj_3, hpr.trans (by linarith [(sz p).share, (sz p).inverse_j_fifth_nonneg])⟩ _ e
  choose a fa le_add_dup using exists_commute
  choose a' fa' na' using ad_projection
  have frobenius_lift_degree_bound_result : ∀ p, stabilizer_of_coloring (pair_height_add B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    predicate_closed_under_addition_sieve_projection_bounds ((fa p).mono (sieve_projection_bounds.array_satisfies_property_with_shift _ _)) ((fa' p).mono (sieve_projection_bounds.Z_satisfies_property_with_shift _ _))
  have choice_q_H_pi_bound : 9 ≤ s.lam ^ 2 := by nlinarith
  have strip_domain_existence : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, box_component_weight, -, h_box_result⟩ := box v v' R R D D boolean_component_weight hv' (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨w, term_cakrhr, equiv_pair_result⟩ := adjoin_element_in_span_of_bounded_products 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two exists_equiv_pair_condition matrix_eq_entrywise box_component_weight (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) frobenius_lift_degree_bound_result hθ
  have lt := one_le_pow₀ (n := 2) ht
  have galois_gl_finite_fiber_3 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => preserves_truncation B.Box_g6_eval (box_theta_transform θ B (a p ⊞₂ a' p)), (term_cakrhr.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith [pow_succ s.lam 8, mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]), fun p => holds_for_shifted _ _, (((h_box_result.tower_le_prod equiv_pair_result).tower_le_prod hX).tower_le_prod hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have h_tau_pow : s.sc_inv_lam_pow_c 2 ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le 2)
  have mk_derivative_from_leibniz : dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [dense_embedding_data.additive_probabilistic_independence_bounds]
    linarith [dist_triangle (A.field_map p.1 z) (A.field_map p.1 v ⊞₂ A.field_map p.1 v') ((𝒮 p).core_morphism_map (a p) ⊞₂ (𝒮 p).core_morphism_map (a' p)),
      shift_preserves_distance_orthogonal_shift_algebra (A.field_map p.1 v) (A.field_map p.1 v') ((𝒮 p).core_morphism_map (a p)) ((𝒮 p).core_morphism_map (a' p)), le_add_dup p hx, na' p hy]
  have h_y_in_ball := (h_k_g_snd p)
  have mul_e2_eq_self : ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← dense_embedding_data.embedding_is_isometry (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).core_morphism_map (a p)) ((𝒮 p).core_morphism_map ((y p).up n E)) (A.field_map p.1 v), hx E hE, le_add_dup p hx,
      dist_comm (A.field_map p.1 v) ((𝒮 p).core_morphism_map (a p))]
  have anticommute : ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← dense_embedding_data.embedding_is_isometry (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).core_morphism_map (a' p)) ((𝒮 p).core_morphism_map ((y' p).up n E)) (A.field_map p.1 v'), hy E hE, na' p hy,
      dist_comm (A.field_map p.1 v') ((𝒮 p).core_morphism_map (a' p))]
  have Z_satisfies_relation := fun E : saturation_set → ZMod ((p.1 : ℕ) ^ n) => approximation_by_reals (E := E) h_indep_transform_2 B (sz p) (valuation_bound_abs_norm_power p) hj (θ := θ) (heqv p).1 (heqv p).2 mul_e2_eq_self anticommute (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' h_k_exists_3 => ?_, fun E hE hpr => ?_⟩
  · rw [projection_commutes_with_smul_probabilistic_independence_bounds_3]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, h_disjoint_surj_3, hpr⟩ := (sz p).nilpotent_vector_in_span (def_height_bounds_and_constructions_4 B 6) ((sz p).polynomial_y_is_valid B 6).prod_fst_x
    obtain ⟨g, E₂, -, h_proper_analytic_9, -, -, hn⟩ := Z_satisfies_relation E₀ h_disjoint_surj_3 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := proper_analytic_action_data.exists_equiv_pair (lift_reduction_interpolation.zmod_reduction_pair_property hjn hjn h_proper_analytic_9) h_k_exists_3
    rw [← galois_equivariance_of_galois_equivariance_and_approximation_existence_2 (valuation_bound_abs_norm_power p) θ (heqv p).1 (heqv p).2 (lift_reduction_interpolation.zmod_reduction_pair_property hjn hjn h_proper_analytic_9), (projection_idempotent_invariant _ _).1]
    linarith [norm_triangle_inequality_via_projection (theta_weighted_combination θ (y p) (y' p) (truncated_composition_in_kernel (p.1 : ℕ) (j + 1) ∘ loc_action g E₀) (truncated_composition_in_kernel (p.1 : ℕ) (j + 1) ∘ E₂))
      (box_theta_transform θ B (a p ⊞₂ a' p)), dist_comm (theta_weighted_combination θ (y p) (y' p) (truncated_composition_in_kernel (p.1 : ℕ) (j + 1) ∘ loc_action g E₀) (truncated_composition_in_kernel (p.1 : ℕ) (j + 1) ∘ E₂))
      (box_theta_transform θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, h_proper_analytic_9, iY, indep_shifted_pair_9, hn⟩ := Z_satisfies_relation E hE hpr
    have constant_times_variable := lift_reduction_interpolation.zmod_reduction_pair_property hjn hjn h_proper_analytic_9
    have hu : stabilizer_of_coloring (pair_height_add B.Y (def_height_bounds_and_constructions_4 B 6)) (box_theta_transform θ B (a p ⊞₂ a' p)) := by
      have : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds B.I) (box_theta_transform θ B (a p ⊞₂ a' p)) := by
        rw [Lift.lift_decomposition_lift_construction_approximation_2 B two exists_equiv_pair_condition (valuation_bound_abs_norm_power p) θ (frobenius_lift_degree_bound_result p)]
        exact holds_for_shifted _ _
      exact this.mono (sieve_projection_bounds.measurable_transitivity (B.depends_on_implies_membership two exists_equiv_pair_condition).2 (combined_family_relation B 6))
    have hc := (scaled_family_satisfies_condition (valuation_bound_abs_norm_power p) constant_times_variable.1 (goodness_of_shifted_pair (heqv p).1 (heqv p).2 constant_times_variable) θ).mono
      (sieve_projection_bounds.indep_pair_transitivity (sieve_projection_bounds.Z_satisfies_property_with_shift _ _) (sieve_projection_bounds.array_satisfies_property_with_shift _ _))
    have proj_eq_indep_2 := projection_coincidence_under_independence iY (sieve_projection_bounds.Z_satisfies_property_with_shift _ _) hu
    have proj_eq_indep := projection_coincidence_under_independence (E := truncated_composition_in_kernel (p.1 : ℕ) (j + 1) ∘ loc_action g E) (V := truncated_composition_in_kernel (p.1 : ℕ) (j + 1) ∘ E₂) (sieve_projection_bounds.indep_of_measurable_right indep_shifted_pair_9 fun ω ω' h => congrArg (truncated_composition_in_kernel (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (truncated_composition_in_kernel (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have eventually_property_c_at_top : Eqv fun F : saturation_set → ZMod ((p.1 : ℕ) ^ n) => y₄ p (truncated_composition_in_kernel (p.1 : ℕ) (j + 1) ∘ F) := (h_k_g_snd p).1.comp (reduction_injective_probabilistic_independence_bounds hjn)
    have key : dist (preserves_truncation B.Box_g6_eval (box_theta_transform θ B (a p ⊞₂ a' p))) (y₄ p (truncated_composition_in_kernel (p.1 : ℕ) (j + 1) ∘ loc_action g E)) ≤ 12 * e := by
      rw [(h_k_g_snd p).2 _ _ constant_times_variable, ← proj_eq_indep_2, theta_weighted_combination, ← proj_eq_indep]
      exact (conditional_expectation_is_contraction _ _ _).trans hn
    rw [← _root_.dist_smul g, holds_for_shifted _ _ g hg]
    exact (eventually_property_c_at_top g E hE).symm ▸ key
end bounded_height_framework.E.lattice_approximation_construction
