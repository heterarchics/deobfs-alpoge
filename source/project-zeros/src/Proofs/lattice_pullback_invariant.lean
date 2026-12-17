module
public import Proofs.complete_lattice_valuation_rank
import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace lipschitz_evaluation_approximation_bounds
open valued_lattice type_c
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem q_succ_eq_q_mul_qf (Λ : chain_threshold_structure K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  rw [chain_threshold_structure.Q, chain_threshold_structure.Q, pow_succ', Nat.cast_mul]

theorem qf_pos (Λ : chain_threshold_structure K) (f : ℕ) : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.lambda_Q_positive f)

theorem one_point_det_ne_zero (s : OnePoint K) : (matrix_from_fin3 s).det ≠ 0 := by
  rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero

theorem pull_ratio_invariant (𝔟 : integral_element_structure M) (f : ℕ) : (𝔟.pull Λ).sup_value / Λ.Q (f + 1) = 𝔟.sup_value / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [(𝔟.pull_scales_by_q Λ).2.2, q_succ_eq_q_mul_qf, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem pull_invariant (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).normalized_birkhoff_sum Λ (f + 1) s z = 𝔟.normalized_birkhoff_sum Λ f s z := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, q_succ_eq_q_mul_qf, mul_smul, integral_element_structure.beta_pull_scaling, Λ.up_one_down_succ_eq_down, NNReal.coe_mul,
    NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

variable [Infinite K]

omit [Infinite K] in
private theorem ennreal_of_real_add_finite {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

theorem iterate_shift_by_k {f g : ℕ} {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.sup_value / Λ.Q g = 𝔟.sup_value / Λ.Q f ∧ ∀ s z, 𝔠.normalized_birkhoff_sum Λ g s z = 𝔟.normalized_birkhoff_sum Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull_scales_by_q Λ).2.1.2 hc, (gen_succ_pull_eq_gen_complete_lattice_valuation_rank_3 g hc).trans e, (pull_ratio_invariant 𝔠 g).trans d,
      fun s z => (pull_invariant 𝔠 g s z).trans (c s z)⟩

theorem approx_iff_gen_le {x : type_c Λ M} {f : ℕ} {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {ε : ℝ} :
    corner_distance_structure Λ x.1 f 𝔟 ε ↔ D1_lt_d x (gen Λ f 𝔟 h) ≤ ε := by
  rw [type_c.sup_dist_char_pointwise]; exact and_iff_right h

theorem eq_gen_const (S : M.Sub Unit) : c_of_sub_eval Λ S = gen Λ 0 (integral_element_structure.const S) (integral_element_structure.const_satisfies_with_zero_limit S).1 :=
    type_c.ext fun _ => (integral_element_structure.const_eq_set S _).symm

def def_lipschitz_evaluation_approximation_bounds (x : type_c Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : integral_element_structure M) (_ : corner_distance_structure Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.sup_value / Λ.Q f)

omit [Infinite K] in
theorem as_sup (x : type_c Λ M) : sup_value x = ⨆ ε ∈ Set.Ioi (0 : ℝ), def_lipschitz_evaluation_approximation_bounds x ε := rfl

theorem bound_by_ratio {x : type_c Λ M} {f : ℕ} {𝔟 : integral_element_structure M} {h : 𝔟.bdd_above_condition} {ε : ℝ} (Z_satisfies_relation : D1_lt_d x (gen Λ f 𝔟 h) ≤ ε) :
    def_lipschitz_evaluation_approximation_bounds x ε ≤ ENNReal.ofReal (𝔟.sup_value / Λ.Q f) := by
  unfold def_lipschitz_evaluation_approximation_bounds; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((approx_iff_gen_le h).2 Z_satisfies_relation) le_rfl)

theorem norm_of_generator_bound (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : sup_value (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.sup_value / Λ.Q f) := by
  rw [as_sup]; exact iSup₂_le fun ε hε => bound_by_ratio ((dist_self_eq_zero_modular_lattice_metric _).le.trans (le_of_lt hε))

theorem approximation_by_reals (x : type_c Λ M) (hx : sup_value x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, D1_lt_d x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.sup_value / Λ.Q g ≤ (sup_value x).toReal + ε := by
  have le : def_lipschitz_evaluation_approximation_bounds x ε ≤ sup_value x := by rw [as_sup]; exact le_iSup₂_of_le ε hε le_rfl
  have lt : def_lipschitz_evaluation_approximation_bounds x ε < ENNReal.ofReal ((sup_value x).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hx]
    exact le.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.2 hε).ne')
  simp only [def_lipschitz_evaluation_approximation_bounds, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := iterate_shift_by_k n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (approx_iff_gen_le n.1).1 n
  · rw [d]
    exact ((ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).1 lt).le

theorem volume_le_of_approx_characterization {x : type_c Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, D1_lt_d x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.sup_value / Λ.Q f ≤ c + ε) : sup_value x ≤ ENNReal.ofReal c := by
  rw [as_sup]
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, n, d⟩ := h (min ε δ) (lt_min hε (NNReal.coe_pos.2 hδ))
  calc def_lipschitz_evaluation_approximation_bounds x ε ≤ ENNReal.ofReal (𝔟.sup_value / Λ.Q f) := bound_by_ratio (n.trans (min_le_left _ _))
  _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ : ℝ)])
  _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem volume_le_of_limit (x : ℕ → type_c Λ M) (y : type_c Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => D1_lt_d (x i) y) atTop (𝓝 0))
    (hc : ∀ i, sup_value (x i) ≤ c) : sup_value y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hc']
  refine volume_le_of_approx_characterization fun ε hε => ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ :=
    (approximation_by_reals (x i) (ne_top_of_le_ne_top hc' (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, d.trans ?_⟩
  · linarith [edist_triangle_inequality y (x i) (gen Λ f 𝔟 hb), dist_comm_modular_lattice_metric_3 y (x i)]
  · linarith [ENNReal.toReal_mono hc' (hc i)]

theorem volume_add_le_of_approx {u v : type_c Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, D1_lt_d u (gen Λ f 𝔞 ha) ≤ ε ∧ D1_lt_d v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.sup_value / Λ.Q f + 𝔟.sup_value / Λ.Q f + r ≤ c + ε) : sup_value u + sup_value v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  have key : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ δ ∈ Set.Ioi (0 : ℝ),
      def_lipschitz_evaluation_approximation_bounds u ε + ENNReal.ofReal r + def_lipschitz_evaluation_approximation_bounds v δ ≤ ENNReal.ofReal c := by
    intro ε hε δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, fin_function_fin_equiv_combinatorics, d⟩ := h _ (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
    have a0 := div_nonneg 𝔞.digit_extraction_is_nonnegative (qf_pos Λ f).le
    have index_three := div_nonneg 𝔟.digit_extraction_is_nonnegative (qf_pos Λ f).le
    calc _ ≤ ENNReal.ofReal (𝔞.sup_value / Λ.Q f) + ENNReal.ofReal r +
            ENNReal.ofReal (𝔟.sup_value / Λ.Q f) := by
          gcongr
          exacts [bound_by_ratio (nu.trans ((min_le_left _ _).trans (min_le_left _ _))),
            bound_by_ratio (fin_function_fin_equiv_combinatorics.trans ((min_le_left _ _).trans (min_le_right _ _)))]
    _ = ENNReal.ofReal (𝔞.sup_value / Λ.Q f + 𝔟.sup_value / Λ.Q f + r) := by
          rw [← ENNReal.ofReal_add a0 hr, ← ENNReal.ofReal_add (add_nonneg a0 hr) index_three,
            add_right_comm]
    _ ≤ ENNReal.ofReal (c + η) :=
        ENNReal.ofReal_le_ofReal (d.trans (by linarith [min_le_right (min ε δ) (η : ℝ)]))
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  rw [as_sup, as_sup, add_right_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  exact ENNReal.biSup_add_biSup_le Set.nonempty_Ioi Set.nonempty_Ioi key

theorem sup_inf_gen_approx_bound {x y : type_c Λ M} {f : ℕ} {𝔞 𝔟 : integral_element_structure M} {ha : 𝔞.bdd_above_condition} {hb : 𝔟.bdd_above_condition} {η : ℝ}
    (iterate_99 : D1_lt_d x (gen Λ f 𝔞 ha) ≤ η) (ny : D1_lt_d y (gen Λ f 𝔟 hb) ≤ η) :
    D1_lt_d (x ⊔ y) (gen Λ f _ (ha.min_add_x hb)) ≤ 2 * η ∧ D1_lt_d (x ⊓ y) (gen Λ f _ (ha.inf_2 hb)) ≤ 2 * η := by
  rw [gen_preserves_join f ha hb, gen_preserves_meet f ha hb]
  have h1 : D1_lt_d (x ⊔ y) (gen Λ f 𝔞 ha ⊔ gen Λ f 𝔟 hb) + D1_lt_d (x ⊓ y) (gen Λ f 𝔞 ha ⊓ gen Λ f 𝔟 hb) ≤
      D1_lt_d x (gen Λ f 𝔞 ha) + D1_lt_d y (gen Λ f 𝔟 hb) := four_element_inequality _ _ _ _
  have h2 : D1_lt_d x (gen Λ f 𝔞 ha) + D1_lt_d y (gen Λ f 𝔟 hb) ≤ 2 * η := by
    rw [two_mul]; exact add_le_add iterate_99 ny
  exact ⟨(le_add_of_nonneg_right (dist_nonneg_modular_lattice_metric _ _)).trans (h1.trans h2),
    (le_add_of_nonneg_left (dist_nonneg_modular_lattice_metric _ _)).trans (h1.trans h2)⟩

theorem norm_submodular_inequality_complete_lattice_valuation_rank_3 (x y : type_c Λ M) : sup_value (x ⊔ y) + sup_value (x ⊓ y) ≤ sup_value x + sup_value y := by
  rcases eq_or_ne (sup_value x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (sup_value y) ∞ with hy | hy; · simp [hy]
  suffices H : sup_value (x ⊔ y) + sup_value (x ⊓ y) + ENNReal.ofReal 0 ≤
      ENNReal.ofReal ((sup_value x).toReal + (sup_value y).toReal) by
    rwa [ENNReal.ofReal_zero, add_zero, ennreal_of_real_add_finite hx hy] at H
  refine volume_add_le_of_approx le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, le_add_dup, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden⟩, 𝔟, hb, nb, fourier_transform_sum_b_identity⟩ :=
    ((approximation_by_reals x hx (half_pos hε)).and (approximation_by_reals y hy (half_pos hε))).exists
  have hd : (𝔞.min_add_x 𝔟).sup_value + (𝔞.inf_2 𝔟).sup_value ≤ 𝔞.sup_value + 𝔟.sup_value := by simpa using integral_element_structure.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (qf_pos Λ f).le
  rw [add_div, add_div] at h1
  refine ⟨f, _, _, ha.min_add_x hb, ha.inf_2 hb, ?_, ?_, by linarith⟩
  · linarith [(sup_inf_gen_approx_bound le_add_dup nb).1]
  · linarith [(sup_inf_gen_approx_bound le_add_dup nb).2]

theorem valuation_inf_le_pointwise_inf (x y : type_c Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) := by
  rw [← elem_val_eq s (x ⊓ y)]
  exact val_monotone_orthogonal_pair_lattice_steps_3 (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))

theorem drop (x y : type_c (chain_threshold_structure.stab_one K) M) (T : Finset (OnePoint K)) :
    sup_value (x ⊔ y) + sup_value (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ sup_value x + sup_value y := by
  rcases eq_or_ne (sup_value x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (sup_value y) ∞ with hy | hy; · simp [hy]
  have poly_f : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) :=
    fun s _ => sub_nonneg.2 (valuation_inf_le_pointwise_inf x y s)
  rw [← ENNReal.ofReal_sum_of_nonneg poly_f, ← ennreal_of_real_add_finite hx hy]
  refine volume_add_le_of_approx (Finset.sum_nonneg poly_f) fun ε hε => ?_
  have hε' : (4 * (T.card : ℝ) + 2) * (ε / (4 * T.card + 2)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  set δ := ε / (4 * (T.card : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have h2 : 2 * δ ≤ ε := by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  obtain ⟨f, ⟨𝔞, ha, le_add_dup, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden⟩, 𝔟, hb, nb, fourier_transform_sum_b_identity⟩ :=
    ((approximation_by_reals x hx hδ).and (approximation_by_reals y hy hδ)).exists
  have hj := sup_inf_gen_approx_bound le_add_dup nb
  have hs : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (finite_strict_complete_distance.is_pow_of_succ (𝔞.support_pair (def_height_bounds_and_constructions_3 s) ⊓ 𝔟.support_pair (def_height_bounds_and_constructions_3 s)) - (𝔞.inf_2 𝔟).rank_in_subset) + 4 * δ := by
    intro s _
    have e1 := (type_c.sup_dist_char_pointwise _ _ _).1 le_add_dup s
    have e2 := (type_c.sup_dist_char_pointwise _ _ _).1 nb s
    change D1_lt_d (x.1 s) (𝔞.support_pair (def_height_bounds_and_constructions_3 ((chain_threshold_structure.stab_one K).tensor_decomposition_full f s))) ≤ δ at e1
    change D1_lt_d (y.1 s) (𝔟.support_pair (def_height_bounds_and_constructions_3 ((chain_threshold_structure.stab_one K).tensor_decomposition_full f s))) ≤ δ at e2
    rw [chain_threshold_structure.down_trivial_group_is_id] at e1 e2
    have eval_rename_sum_inr_eq_aeval_map := four_element_inequality (x.1 s) (𝔞.support_pair (def_height_bounds_and_constructions_3 s)) (y.1 s) (𝔟.support_pair (def_height_bounds_and_constructions_3 s))
    have bounded_rational_projection_from_linear_map := abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_3 (x.1 s ⊓ y.1 s) (𝔞.support_pair (def_height_bounds_and_constructions_3 s) ⊓ 𝔟.support_pair (def_height_bounds_and_constructions_3 s)))
    have bounded_height_and_index_main_implication := abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_3 (x ⊓ y) (gen (chain_threshold_structure.stab_one K) f _ (ha.inf_2 hb)))
    have nonzero_weight_existence_main_implication_chains_2 := dist_nonneg_modular_lattice_metric (x.1 s ⊔ y.1 s) (𝔞.support_pair (def_height_bounds_and_constructions_3 s) ⊔ 𝔟.support_pair (def_height_bounds_and_constructions_3 s))
    rw [gen_val_equals_val] at bounded_height_and_index_main_implication
    change _ ≤ val (𝔞.support_pair (def_height_bounds_and_constructions_3 s) ⊓ 𝔟.support_pair (def_height_bounds_and_constructions_3 s)) - _ + _
    linarith [hj.2]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hd := integral_element_structure.drop ha hb T
  simp only [chain_threshold_structure.Q_eq_one, NNReal.coe_one, div_one] at derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden fourier_transform_sum_b_identity ⊢
  exact ⟨f, _, _, ha.min_add_x hb, ha.inf_2 hb, hj.1.trans h2, hj.2.trans h2, by linarith⟩

end lipschitz_evaluation_approximation_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
