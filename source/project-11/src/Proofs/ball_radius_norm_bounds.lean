module

public import Proofs.sc_growth_conditions
public import Proofs.valuation_step_function_energy
public import Proofs.finset_measure_support
import Proofs.step_function_infimum
import Proofs.orthogonal_pair_projection
import Proofs.telescoping_integral_bounds
import Proofs.gaussian_moment_bounds_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

section Exact
variable {L : Type*} [valued_complete_lattice L]
private theorem step_function_approx_iff_ideal_enumeration {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} : step_function_bounded_support_probabilistic_independence_bounds z R ↔ z.bounded_support_step R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem step_function_bounded_support_probabilistic_independence_bounds.mono {z : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (h : step_function_bounded_support_probabilistic_independence_bounds z R) (hR : R ≤ R') : step_function_bounded_support_probabilistic_independence_bounds z R' :=
  step_function_approx_iff_ideal_enumeration.2 ((step_function_approx_iff_ideal_enumeration.1 h).mono hR)
theorem step_function_bounded_support_probabilistic_independence_bounds.ball_radius_nonneg_probabilistic_independence_bounds_2 {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_bounded_support_probabilistic_independence_bounds z R) (hL : top_val L = 1) : 0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [valued_complete_lattice.val_bot, ← top_val, hL] at e
  exact one_ne_zero e
theorem step_function_bounded_support_probabilistic_independence_bounds.bounded_z_le_R {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_bounded_support_probabilistic_independence_bounds z R) (hL : top_val L = 1) : norm_from_origin z ≤ R ∧ |z.step_mean| ≤ R :=
  have le := (step_function_approx_iff_ideal_enumeration.1 h).bounded_z_le_R (h.ball_radius_nonneg_probabilistic_independence_bounds_2 hL) hL.le
  ⟨le, (step_function_structure_entropy_decomposition_determinant.value_bounded_by_norm hL z).trans le⟩
theorem step_function_bounded_support_probabilistic_independence_bounds.smul {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_bounded_support_probabilistic_independence_bounds z R) (c : ℝ≥0) : step_function_bounded_support_probabilistic_independence_bounds (c • z) (c * R) :=
  step_function_approx_iff_ideal_enumeration.2 ((step_function_approx_iff_ideal_enumeration.1 h).smul c)
theorem step_function_bounded_support_probabilistic_independence_bounds.bounded_shift {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_bounded_support_probabilistic_independence_bounds z R) (c : ℝ) : step_function_bounded_support_probabilistic_independence_bounds (z.bounded_shift c) (R + |c|) :=
  ⟨(step_function_approx_iff_ideal_enumeration.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
theorem step_function_bounded_support_probabilistic_independence_bounds.box {y z : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (h : step_function_bounded_support_probabilistic_independence_bounds y R) (h' : step_function_bounded_support_probabilistic_independence_bounds z R') :
    step_function_bounded_support_probabilistic_independence_bounds (y ⊞₂ z) (R + R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [step_function_structure_entropy_decomposition_determinant.add_step]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
theorem ball_of_z (a : ℝ≥0) (z : step_function_structure_entropy_decomposition_determinant L) : step_function_bounded_support_probabilistic_independence_bounds (z.truncate_step a) a := step_function_approx_iff_ideal_enumeration.2 (z.truncation_has_bounded_support a)
theorem step_function_bounded_support_probabilistic_independence_bounds.scale_by_idempotent {z : step_function_structure_entropy_decomposition_determinant L} {a : ℝ≥0} (h : step_function_bounded_support_probabilistic_independence_bounds z a) : z.truncate_step a = z := (step_function_approx_iff_ideal_enumeration.1 h).scale_by_idempotent
theorem proj_distance_le_distance (hL : top_val L = 1) (y : step_function_structure_entropy_decomposition_determinant L) {x : step_function_structure_entropy_decomposition_determinant L} (hx : x.step_mean = 0) :
    dist y.shift_by_neg_mean x ≤ dist y x ∧ |y.step_mean| ≤ dist y x := by
  have e : x.shift_by_neg_mean = x := by rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, hx, neg_zero, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
  exact ⟨by simpa only [e] using step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hL y x, by simpa only [hx, sub_zero] using step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist hL y x⟩

private theorem max_deviation_bound {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
theorem moment_bound_double_factorial.dist_equiv {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} (h : moment_bound_double_factorial x) {σ : ℝ} (hσ : norm_from_origin x ≤ σ) {a : ℝ≥0} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) : dist x (x.truncate_step a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  have ha' : (0 : ℝ) < a := ha
  have fact : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * k) ^ k := by exact_mod_cast double_factorial_bound_entropy_decomposition_determinant_2 k
  have := norm_nonneg_normed_cone_structure_2 x
  calc dist x (x.truncate_step a) ^ 2 = ∫ t, max (|t| - a) 0 ^ 2 ∂x.C_measure_equals := step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq a x
    _ ≤ ∫ t, a ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.C_measure_equals :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (max_deviation_bound ha' hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * ((2 * k) ^ k * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2 * k : ℝ), ← pow_mul, ← pow_mul]; ring
private theorem ceiling_sigma_exp_bound {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem eventually_dist_bound (c : ℕ) : ∀ᶠ s : Sc in sc_filter, ∀ {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0), moment_bound_double_factorial x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * norm_from_origin x ≤ a → dist x (x.truncate_step a) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [eventually_two_le_t_le_lam_le_J, J_dominates_poly_in_lam 1 (4 * c), seqs_positive_antitone] with s ⟨ht, hl, left_kernel_of_one_minus_eps⟩ height_sum_bound_3 ⟨_, _, sc_inv_lam_pow_c, _⟩ L _ x a hx ha hσ
  have h_last_bound : 0 < s.lam := by linarith
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := norm_eq_zero_iff_normed_cone_structure.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (norm_nonneg_normed_cone_structure_2 x))
    have range : step_function_bounded_support_probabilistic_independence_bounds x (0 : ℝ≥0) := zero ▸ ⟨step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by simp), fun _ => step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt⟩
    rw [range.scale_by_idempotent, dist_self]
    exact (sc_inv_lam_pow_c c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (sc_inv_lam_pow_c c).le two_ne_zero).1 ?_
  calc dist x (x.truncate_step a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * norm_from_origin x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist_equiv le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact ceiling_sigma_exp_bound ht pos (norm_nonneg_normed_cone_structure_2 x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log j_squared_eq_neg_one]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using height_sum_bound_3
    _ = s.sc_inv_lam_pow_c c ^ 2 := by rw [Sc.sc_inv_lam_pow_c, inv_pow]; field
end Exact

section Model
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem W_map_preserves_property {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : moment_bound_double_factorial (W.F x) := fun k => by
  have law : (W.F x).C_measure_equals = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
    refine step_function_structure_entropy_decomposition_determinant.unique_by_step _ fun a => ?_
    rw [finite_strict_complete_distance.val_unfold, W.step_norm_identity h, gaussian_tail_probability_entropy_decomposition_determinant, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.f_d_valuation_zero h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment_formula]
  exact ⟨(integrable_zpow_gaussian _).const_mul _, (mul_comm _ _).le⟩
theorem top_level_finset_satisfies_property (I : Finset pair_index_type_entropy_decomposition_determinant) : (path_x.transcendence_degree ⊤ I).is_admissible_path_admissible_path_inner_product := ⟨I, path_x.renaming_preserves_support_admissible_path_inner_product le_top⟩
end Model
theorem local_section_satisfies_property {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) : moment_bound_double_factorial (kernel_quotient_path_construction W Z) :=
  W_map_preserves_property (kernel_F_is_valid_point h)
theorem finite_set_construction_property_and_height {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (I : Finset pair_index_type_entropy_decomposition_determinant) :
    moment_bound_double_factorial (indexed_module_construction W I) ∧ norm_from_origin (indexed_module_construction W I) ^ 2 = H (coordinate_projection_probabilistic_independence_bounds I) :=
  ⟨W_map_preserves_property (top_level_finset_satisfies_property I), by rw [(dist_zero_characterization (measure_outer_measure_finset_relation (W := W) I)).1, gaussian_variance_eq_entropy (image_preserves_automorphic_data I).1]⟩
theorem group_action_commutes_with_scaling {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (g : equiv_relabeling_as_monodromy_matrix) (a : ℝ≥0) (u : W.M.F) :
    g • u.truncate_step a = (g • u).truncate_step a := step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_4 _ (W.log_bound_invariant g Unit) (W.act.hom g).hom_map_top_hom_submodule_lattice_action_2 a u
theorem step_function_bounded_support_probabilistic_independence_bounds.proj_onto_config_range {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} (Z : product_finite_type → Γ) {u : W.M.F} {R : ℝ}
    (h : step_function_bounded_support_probabilistic_independence_bounds u R) : step_function_bounded_support_probabilistic_independence_bounds (proj_onto_config_range Z u) R := by
  lift R to ℝ≥0 using h.ball_radius_nonneg_probabilistic_independence_bounds_2 W.mass
  have cc := (config_range_nonempty_closed (X := W.M.F) Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2
  have fix : stabilizer_of_fixed_point Z ((probabilistic_independence_bounds.proj_onto_config_range Z u).truncate_step R) := fun g hg =>
    (group_action_commutes_with_scaling g R _).trans (congrArg _ (katet_metric_space.proj_mem cc u g hg))
  have of_target := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz R).dist_le_mul u (probabilistic_independence_bounds.proj_onto_config_range Z u)
  rw [h.scale_by_idempotent, NNReal.coe_one, one_mul] at of_target
  rw [probabilistic_independence_bounds.proj_onto_config_range, ← katet_metric_space.proj_uniqueness cc fix of_target]
  exact ball_of_z R _
theorem order_embedding_preserves_conditions {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    {u : step_function_structure_entropy_decomposition_determinant L} {δ R : ℝ} : (step_function_bounded_support_probabilistic_independence_bounds u R → step_function_bounded_support_probabilistic_independence_bounds (step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht u) R) ∧
      (step_function_periodic_bounded u δ R → step_function_periodic_bounded (step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht u) δ R) :=
  have range : step_function_bounded_support_probabilistic_independence_bounds u R → step_function_bounded_support_probabilistic_independence_bounds (step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
theorem group_action_preserves_conditions {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (g : equiv_relabeling_as_monodromy_matrix) {u : W.M.F} {δ R : ℝ} :
    (step_function_bounded_support_probabilistic_independence_bounds u R → step_function_bounded_support_probabilistic_independence_bounds (g • u) R) ∧ (step_function_periodic_bounded u δ R → step_function_periodic_bounded (g • u) δ R) :=
  order_embedding_preserves_conditions _ (W.log_bound_invariant g Unit) (W.act.hom g).hom_map_top_hom_submodule_lattice_action_2

end entropy_decomposition_determinant.probabilistic_independence_bounds
