module

public import Proofs.sc_growth_condition_bounds
public import Proofs.step_function_energy
public import Proofs.vojta_zmod_two_decomposition
import Proofs.step_function_convolution_2
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds
import Proofs.gaussian_moment_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

section Exact
variable {L : Type*} [valued_complete_lattice L]

private theorem ball_iff_norm_le_probabilistic_independence_bounds {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} : step_function_threshold_probabilistic_independence_bounds z R ↔ z.bounded_support_step R :=
  ⟨fun h => ⟨fun _ ha => top_unique (h.1.symm.le.trans (z.anti ha)), h.2⟩,
    fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem step_function_threshold_probabilistic_independence_bounds.mono {z : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (h : step_function_threshold_probabilistic_independence_bounds z R) (hR : R ≤ R') : step_function_threshold_probabilistic_independence_bounds z R' :=
  ball_iff_norm_le_probabilistic_independence_bounds.2 ((ball_iff_norm_le_probabilistic_independence_bounds.1 h).mono hR)
theorem step_function_threshold_probabilistic_independence_bounds.ball_radius_nonneg_probabilistic_independence_bounds_3 {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds z R) (hL : top_val L = 1) : 0 ≤ R := by
  by_contra hR
  have e := h.2 (-R) (by linarith)
  rw [h.1] at e
  exact one_ne_zero (hL.symm.trans (show top_val L = 0 by rw [top_val, e, valued_complete_lattice.val_bot]))
theorem step_function_threshold_probabilistic_independence_bounds.ball_bounds {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds z R) (hL : top_val L = 1) :
    norm_from_origin z ≤ R ∧ |z.step_mean| ≤ R := by
  have hn := (ball_iff_norm_le_probabilistic_independence_bounds.1 h).ball_bounds (h.ball_radius_nonneg_probabilistic_independence_bounds_3 hL) hL.le
  exact ⟨hn, (step_function_structure_entropy_decomposition_determinant.abs_value_bound_by_norm hL z).trans hn⟩
theorem step_function_threshold_probabilistic_independence_bounds.smul {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds z R) (c : ℝ≥0) : step_function_threshold_probabilistic_independence_bounds (c • z) (c * R) :=
  ball_iff_norm_le_probabilistic_independence_bounds.2 ((ball_iff_norm_le_probabilistic_independence_bounds.1 h).smul c)
theorem step_function_threshold_probabilistic_independence_bounds.translate_step {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds z R) (c : ℝ) :
    step_function_threshold_probabilistic_independence_bounds (z.translate_step c) (R + |c|) := by
  refine ⟨?_, fun a ha => ?_⟩ <;> rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  exacts [top_unique (h.1.symm.le.trans (z.anti (by linarith [neg_abs_le c]))),
    h.2 _ (by linarith [le_abs_self c])]
theorem step_function_threshold_probabilistic_independence_bounds.box {y z : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (h : step_function_threshold_probabilistic_independence_bounds y R) (h' : step_function_threshold_probabilistic_independence_bounds z R') :
    step_function_threshold_probabilistic_independence_bounds (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha => bot_unique ?_⟩
  · simpa [h.1, h'.1, neg_add_rev, add_comm] using step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step y z (-R) (-R')
  refine (step_function_structure_entropy_decomposition_determinant.inf_step_le_z_step (z := step_function_structure_entropy_decomposition_determinant.const (R + R')) (fun b c => ?_) a).trans
    (step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_when_c_lt_a ha).le
  rcases lt_or_ge R b with hb | hb
  · simp [h.2 b hb]
  rcases lt_or_ge R' c with hc | hc
  · simp [h'.2 c hc]
  simp [step_function_structure_entropy_decomposition_determinant.const_step_value (by linarith : b + c ≤ R + R')]
theorem trunc_satisfies_truncation_predicate (a : ℝ≥0) (z : step_function_structure_entropy_decomposition_determinant L) : step_function_threshold_probabilistic_independence_bounds (z.is_rat_trunc a) a :=
  ball_iff_norm_le_probabilistic_independence_bounds.2 (step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps z a)
theorem step_function_threshold_probabilistic_independence_bounds.norm_bound_idempotent {z : step_function_structure_entropy_decomposition_determinant L} {a : ℝ≥0} (h : step_function_threshold_probabilistic_independence_bounds z a) : z.is_rat_trunc a = z :=
  (ball_iff_norm_le_probabilistic_independence_bounds.1 h).norm_bound_idempotent
theorem proj_dist_le_dist (hL : top_val L = 1) (y : step_function_structure_entropy_decomposition_determinant L) {x : step_function_structure_entropy_decomposition_determinant L} (hx : x.step_mean = 0) :
    dist y.is_rat_of x ≤ dist y x ∧ |y.step_mean| ≤ dist y x := by
  have hc : x.is_rat_of = x := by rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, hx, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  have d := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hL y x
  have e := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hL y x
  rw [hc] at d e; rw [hx, sub_zero] at e
  exact ⟨d, abs_le_of_sq_le_sq (by linarith [sq_nonneg (dist y.is_rat_of x)]) dist_nonneg⟩
private theorem max_sub_a_sq_bound {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]; positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [abs_nonneg t, sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by gcongr; exact le_self_pow₀ h1 (by omega)
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul]; ring
theorem subgaussian_moment_bound.trunc_dist_sq_bound {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} (h : subgaussian_moment_bound x) {σ : ℝ} (hσ : norm_from_origin x ≤ σ)
    {a : ℝ≥0} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dist x (x.is_rat_trunc a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  obtain ⟨hint, h_w_eq⟩ := h k
  rw [step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared]
  calc _ ≤ ∫ t, (a : ℝ) ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.pushforward_measure :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hint.const_mul _)
          (.of_forall (max_sub_a_sq_bound ha hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * (((2 * k) ^ k : ℕ) * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        refine h_w_eq.trans (mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 x) hσ _)
          (pow_nonneg (norm_nonneg_normed_cone_structure_3 x) _) (by positivity))
        exact_mod_cast double_factorial_bound_entropy_decomposition_determinant_3 k
    _ = _ := by push_cast; simp only [div_pow, mul_pow, ← pow_mul]; ring
private theorem exp_decay_bound_applied {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ)
    (h : 10 * √t * σ ≤ a) : (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hn : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hs
  have hr : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg σ), mul_nonneg (by linarith : 0 ≤ t - 2)
      (sq_nonneg σ), mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le (sq_nonneg a)]
  refine (pow_le_pow_left₀ (by positivity) hr _).trans ?_
  rw [← Real.exp_nat_mul, mul_neg_one, Real.exp_le_exp, neg_le_neg_iff]
  exact Nat.le_ceil t
theorem eventually_trunc_dist_bound (c : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0),
    subgaussian_moment_bound x → (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * norm_from_origin x ≤ a → dist x (x.is_rat_trunc a) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [u_eventually_positive_approximate_embedding_pairing, J_dominates_const_times_lam_pow 1 (4 * c)] with s hs left_kernel_of_one_minus_eps
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_3⟩ := hs
  intro L _ x a hx hac hxa
  have hp : 0 < s.lam ^ c := pow_pos (by linarith) c
  have hti : 0 ≤ s.sc_inv_lam_pow_c c := by rw [Sc.sc_inv_lam_pow_c, inv_pow]; positivity
  rcases eq_or_ne a 0 with rfl | ha
  · rw [NNReal.coe_zero] at hxa
    obtain rfl : x = 0 := dist_eq_zero.1
      (by nlinarith [norm_nonneg_normed_cone_structure_3 x, Real.sqrt_pos.2 (by linarith : 0 < s.t)] : norm_from_origin x = 0)
    have hz : step_function_threshold_probabilistic_independence_bounds (0 : step_function_structure_entropy_decomposition_determinant L) ((0 : ℝ≥0) : ℝ) := ⟨by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset],
      fun b hb => by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, not_le.2 (by simpa using hb : (0 : ℝ) < b)]⟩
    rwa [hz.norm_bound_idempotent, dist_self]
  have ha' : 0 < a := pos_iff_ne_zero.2 ha
  have hd := (subgaussian_moment_bound.trunc_dist_sq_bound hx le_rfl ha' (Nat.lt_ceil.2 (by simp; linarith))).trans
    (mul_le_mul_of_nonneg_left (exp_decay_bound_applied ht ha' (norm_nonneg_normed_cone_structure_3 x) hxa) (sq_nonneg _))
  have h_pos_5 : 0 < s.J := by linarith
  rw [Sc.t, Real.exp_neg, Real.exp_log h_pos_5] at hd
  refine (sq_le_sq₀ dist_nonneg hti).1 (hd.trans ?_)
  rw [show s.lam ^ (4 * c) = (s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2 by ring] at left_kernel_of_one_minus_eps
  calc _ ≤ (s.lam ^ c) ^ 2 * ((s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ a.2 hac 2) (inv_anti₀ (by positivity) (by linarith))
          (inv_nonneg.2 h_pos_5.le) (sq_nonneg _)
    _ = s.sc_inv_lam_pow_c c ^ 2 := by
        rw [Sc.sc_inv_lam_pow_c, inv_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), one_mul,
          inv_pow]

end Exact

section Model
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}

theorem W_F_satisfies {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : subgaussian_moment_bound (W.F x) := by
  have hn := (W.F_d_vanishes h).2
  have hm : AEMeasurable (fun z : ℝ => x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    (measurable_const_mul _).aemeasurable
  have analyticity_hyp : (W.F x).pushforward_measure = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z :=
    step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun b => by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.step_norm_identity h b).symm
  intro k
  rw [analyticity_hyp, hn]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (monomial_integrable_gaussian (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]; rw [integral_const_mul, gaussian_even_moment, mul_comm]
theorem top_level_finset_satisfies_property (I : Finset pair_index_type_entropy_decomposition_determinant) : (path_x.transcendence_degree ⊤ I).is_admissible_path_admissible_path_inner_product := ⟨I, path_x.map_preserves_support_admissible_path_inner_product le_top⟩
theorem satisfies_probabilistic_independence_bounds_6 {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) : subgaussian_moment_bound (kernel_quotient_path_construction W Z) := W_F_satisfies (kernel_quotient_valid h)
theorem satisfies_with_energy (I : Finset pair_index_type_entropy_decomposition_determinant) : subgaussian_moment_bound (indexed_module_construction W I) ∧ norm_from_origin (indexed_module_construction W I) ^ 2 = H (coordinate_projection_probabilistic_independence_bounds I) := by
  refine ⟨W_F_satisfies (top_level_finset_satisfies_property I), ?_⟩
  have hl : Loc (coordinate_projection_probabilistic_independence_bounds I) := ⟨I, by intro ω ω' hω; exact funext fun n => hω n n.2⟩
  rw [← norm_sq_W_eq_H (W := W) hl, kernel_quotient_path_construction, ker_indicator_eq_partition]
  exact congrArg (· ^ 2) (antipodal_properties (W.F_partition_orthogonality I)).1
theorem trunc_commutes_with_smul (g : equiv_relabeling_as_monodromy_matrix) (a : ℝ≥0) (u : W.M.F) : g • u.is_rat_trunc a = (g • u).is_rat_trunc a :=
  finite_strict_complete_distance.isometry_commutes_with (W.act.hom g) (W.log_bound_invariant g Unit) a u
theorem step_function_threshold_probabilistic_independence_bounds.preserves_truncation {Γ : Type} (Z : product_finite_type → Γ) {u : W.M.F} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds u R) :
    step_function_threshold_probabilistic_independence_bounds (preserves_truncation Z u) R := by
  have hc : katet_metric_space.closed_convex_nonempty {y : W.M.F | stabilizer_of_coloring Z y} := (fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2
  lift R to ℝ≥0 using h.ball_radius_nonneg_probabilistic_independence_bounds_3 W.mass
  have hp : stabilizer_of_coloring Z (probabilistic_independence_bounds.preserves_truncation Z u) := katet_metric_space.proj_mem hc u
  have hmem : (probabilistic_independence_bounds.preserves_truncation Z u).is_rat_trunc R ∈ {y : W.M.F | stabilizer_of_coloring Z y} := fun g hg => by
    rw [trunc_commutes_with_smul, hp g hg]
  have hd : dist u ((probabilistic_independence_bounds.preserves_truncation Z u).is_rat_trunc R) ≤ dist u (probabilistic_independence_bounds.preserves_truncation Z u) := by
    have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz R).dist_le_mul u (probabilistic_independence_bounds.preserves_truncation Z u)
    rwa [h.norm_bound_idempotent, NNReal.coe_one, one_mul] at this
  have heq : (probabilistic_independence_bounds.preserves_truncation Z u).is_rat_trunc R = probabilistic_independence_bounds.preserves_truncation Z u := katet_metric_space.proj_unique_by_distance hc hmem hd
  rw [← heq]; exact trunc_satisfies_truncation_predicate R _
theorem order_iso_preserves_truncation_and {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] (f : L →o L')
    (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) {u : step_function_structure_entropy_decomposition_determinant L} {δ R : ℝ} :
    (step_function_threshold_probabilistic_independence_bounds u R → step_function_threshold_probabilistic_independence_bounds (step_function_structure_entropy_decomposition_determinant.map_step_function f boolean_component_weight ht u) R) ∧
      (step_function_periodic_bounded u δ R → step_function_periodic_bounded (step_function_structure_entropy_decomposition_determinant.map_step_function f boolean_component_weight ht u) δ R) := by
  have r : step_function_threshold_probabilistic_independence_bounds u R → step_function_threshold_probabilistic_independence_bounds (step_function_structure_entropy_decomposition_determinant.map_step_function f boolean_component_weight ht u) R := fun h =>
    ⟨by rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, h.1, ht], fun a ha => by
      rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, h.2 a ha]
      exact valued_complete_lattice.nonpositive_implies_bot (by rw [boolean_component_weight, valued_complete_lattice.val_bot])⟩
  exact ⟨r, fun h => ⟨fun a => congrArg f (h.1 a), r h.2⟩⟩
theorem smul_preserves_truncation_and (g : equiv_relabeling_as_monodromy_matrix) {u : W.M.F} {δ R : ℝ} :
    (step_function_threshold_probabilistic_independence_bounds u R → step_function_threshold_probabilistic_independence_bounds (g • u) R) ∧ (step_function_periodic_bounded u δ R → step_function_periodic_bounded (g • u) δ R) :=
  order_iso_preserves_truncation_and _ (W.log_bound_invariant g Unit) ((W.act.hom g).app Unit).map_top'

end Model

end entropy_decomposition_determinant.probabilistic_independence_bounds
