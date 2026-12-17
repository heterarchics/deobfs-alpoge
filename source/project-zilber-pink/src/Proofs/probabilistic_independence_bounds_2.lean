module
public import Proofs.sc_growth_condition_bounds
public import Proofs.empty_module_18
import Proofs.modular_shift_approximation
public import Proofs.schanuel_constants_filter
public import Proofs.zmod_approximation_equidistribution

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.domination_data_structure.OpSubgroupStructure]
open normed_smul_metric_space
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
private theorem _root_.bounded_height_framework.domination_data_structure.eventually_j20_le_count (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, s.J ^ 20 ≤ s.lift_to_extended_index n C₀ ∧
    ∀ p : product_dimension_structure C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.lift_to_extended_index n C₀ := by
  filter_upwards [bounded_height_framework.domination_data_structure.triple_bound_on_w_and_v n h,
    bounded_height_framework.domination_data_structure.eventually_c_le_J 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hs left_kernel_of_one_minus_eps
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) left_kernel_of_one_minus_eps]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 {J a q : ℝ} (left_kernel_of_one_minus_eps : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have eval_sum_result : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two left_kernel_of_one_minus_eps 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem _root_.bounded_height_framework.domination_data_structure.eventually_exists_good_modulus (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ (q : ℕ) [NeZero q] (X : saturation_set → ZMod q)
    (c : ℤ), s.lift_to_extended_index n C₀ ≤ q → proper_analytic_action_data X → ∀ p : product_dimension_structure C₀ s.J, ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E ∧
      probability_x (fun ω => E ω ≠ real_span_lie _ (fun ω => inv_apply_2 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_j20_le_count n h,
    bounded_height_framework.domination_data_structure.eventually_c_le_J 2 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hs left_kernel_of_one_minus_eps q _ X c hq hX p
  have hq' : (s.lift_to_extended_index n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h_pow_le_4 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, h_k_exists_3⟩ := modular_update_probability.basis_reindex_existence (Nat.cast_le.1 hm) hX (modular_update_probability.loc_implies_indep_trivial hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (equiv_is_measurable (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (modular_update_probability.prob_complement_monotone h_k_exists_3 fun ω e => by simp [real_span_lie, inv_apply_2, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem _root_.bounded_height_framework.domination_data_structure.eventually_X_satisfies_property (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ (q : ℕ) [NeZero q] (X : saturation_set → ZMod q),
    s.lift_to_extended_index n C₀ ≤ q → proper_analytic_action_data X → parameter_size_constraints_complexity_degree_bounds s n C₀ (inv_apply_2 X) := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_exists_good_modulus n h,
    bounded_height_framework.domination_data_structure.eventually_c_le_J 0 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hs left_kernel_of_one_minus_eps q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem _root_.bounded_height_framework.domination_data_structure.eventually_lift_to_zmod : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ {n C₀ : ℕ} {V : saturation_set → ℤ}, parameter_size_constraints_complexity_degree_bounds s n C₀ V → ∀ p : product_dimension_structure C₀ s.J,
    ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E V := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_c_le_J 2 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s left_kernel_of_one_minus_eps n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem _root_.bounded_height_framework.domination_data_structure.eventually_entropy_bound (c : ℕ)
    (h_shift_bound_3 : 4 * c + 1 ≤ bounded_height_framework.domination_data_structure.OpSubgroupStructure.be) : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework.domination_data_structure.lam_pow_a_le_j_eventually 3 (4 * c) (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.domination_data_structure.eventually_c_le_J 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.eventually_c_le_lam 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hc left_kernel_of_one_minus_eps hl τ N h0 hτ hN
  clear h_shift_bound_3
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (modular_update_probability.bin_entropy_sqrt_bound h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have tau_n_le_inv_j : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ j_squared_eq_neg_one (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.sc_inv_lam_pow_c c := by rw [Sc.sc_inv_lam_pow_c, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
private theorem equivalence_loc_and_distribution_bound {J z : ℝ} {L : saturation_set → ℤ} : equidistribution_bound_probabilistic_independence_bounds J z L ↔ Loc L ∧ ∀ A : Set ℤ, |probability_x (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset pair_index_type_entropy_decomposition_determinant}, DependsOn L (I : Set pair_index_type_entropy_decomposition_determinant) → ∀ A : Set ℤ,
      probability_x (fun ω => L ω ∈ A) = approx_probability I fun ω => L ω ∈ A := fun hI A => prob_eq_finite_sum fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, depends_on_iff_ker_partition.2 hI⟩, fun A => count (depends_on_iff_ker_partition.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, depends_on_iff_ker_partition.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem floor_exp_lower_bound {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem distribution_of_is_uniform {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : probability_x (fun ω => shifted_index_map z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := modular_update_probability.eval_is_monic (floor_exp_lower_bound hz) l
  refine (modular_update_probability.uniform_probability_expectation hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((modular_update_probability.zmod_expectation_as_interval_average _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem is_local_probabilistic_independence_bounds_2 (z : ℝ) (l : ℕ) : Loc (shifted_index_map z l) :=
  Loc.comp ⟨_, depends_on_singleton_modular_update_probability_3 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem _root_.bounded_height_framework.domination_data_structure.eventually_implies (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ (z : ℝ) (L : saturation_set → ℤ),
    s.sc_log_nat_ceil_bound n C₀ ≤ z → equidistribution_bound_probabilistic_independence_bounds s.J z L → parameter_size_constraints_complexity_degree_bounds s n C₀ L := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_exists_good_modulus n h,
    bounded_height_framework.domination_data_structure.triple_bound_on_w_and_v n h,
    bounded_height_framework.domination_data_structure.eventually_c_le_t 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hs hD ht z L hz hL
  have norm_nonneg_z : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.unit_avoidance_subset, fun p => ?_⟩
  have hq : s.lift_to_extended_index n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.lift_to_extended_index n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (modular_update_probability.eval_is_monic (floor_exp_lower_bound norm_nonneg_z) 0) p
  obtain ⟨I, hI, hI'⟩ := modular_update_probability.finite_support_union (is_local_probabilistic_independence_bounds_2 z 0) hL.unit_avoidance_subset
  obtain ⟨g, -, hg⟩ := approximate_renaming_dependent hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [distribution_of_is_uniform norm_nonneg_z]
    exact (abs_sub_le_iff.1 ((equivalence_loc_and_distribution_bound.1 hL).2 A)).2
  replace hτ := (prob_action_invariant g (modular_update_probability.loc_pair_fst_snd hE.1 (is_local_probabilistic_independence_bounds_2 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨loc_action g E, hE.loc_action g, le_trans (modular_update_probability.measure_subadditivity_union fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [real_span_lie, ← not_not.1 h₂]
  exact h₁
theorem _root_.bounded_height_framework.domination_data_structure.eventually_inequality (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ (z : ℝ) (l l' : ℕ), 30 * s.sc_log_nat_ceil_bound n C₀ ≤ z →
    box_level_from_exponential (z / 2 + s.sc_log_nat_ceil_bound n C₀) l ≠ box_level_from_exponential (z - Real.log (floor_exp_half z)) l' →
    let X := shifted_index_map (z / 2 + s.sc_log_nat_ceil_bound n C₀) l
    let Y := shifted_index_map (z - Real.log (floor_exp_half z)) l'
    let L := fun ω => X ω + floor_exp_half z * Y ω
    equidistribution_bound_probabilistic_independence_bounds s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : equiv_relabeling_as_monodromy_matrix,
      probability_x (fun ω => loc_action g (pair_height_add X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : product_dimension_structure C₀ s.J, ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E ∧ Indep E L ∧
      probability_x (fun ω => E ω ≠ real_span_lie _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_j20_le_count n h,
    bounded_height_framework.domination_data_structure.eventually_c_le_J 2 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.eventually_t_le_lam_le_J] with s hs left_kernel_of_one_minus_eps hpos z l l' hz ne X Y L
  set D : ℝ := (s.lift_to_extended_index n C₀ : ℝ)
  have h_pow_le_4 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have h_pow_ineq_4 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have def_adjoint_commutator : Real.exp (s.sc_log_nat_ceil_bound n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.sc_log_nat_ceil_bound n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← def_adjoint_commutator, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < floor_exp_half z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have int_weight_to_lie : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := modular_update_probability.floor_parameter_relations hD hx (A := ⌊Real.exp (z / 2 + s.sc_log_nat_ceil_bound n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (floor_exp_half z))⌋₊) (Q := floor_exp_half z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, def_adjoint_commutator]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), int_weight_to_lie]) (by rw [int_weight_to_lie]) rfl
  have : NeZero (floor_exp_half z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.sc_log_nat_ceil_bound n C₀)⌋₊ + 1) / floor_exp_half z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨modular_update_probability.eval_is_monic (l := l) (by omega), modular_update_probability.eval_is_monic (l := l') (by omega),
    modular_update_probability.eval_indep_distinct_vars ne⟩
  have small := (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps zero_le_one (h_pow_le_4 1 (by linarith)) hD0).2
  have nonzero_weight_existence_main_implication_chains_2 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨equivalence_loc_and_distribution_bound.2 ⟨modular_update_probability.loc_pair_fst_snd (is_local_probabilistic_independence_bounds_2 _ l) (is_local_probabilistic_independence_bounds_2 _ l') fun a b => a + floor_exp_half z * b, fun A =>
    (modular_update_probability.shifted_sum_distribution_bound rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v boolean_component_weight => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := modular_update_probability.exists_approximation_bound_modular_update_probability hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps (abs_nonneg (v : ℝ)) (h_pow_le_4 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two left_kernel_of_one_minus_eps 5)
    obtain ⟨hm₁, hm₂⟩ := bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := modular_update_probability.approximate_independent_modular_projection rfl (Nat.cast_le.1 hm₁) hXY
    have j_squared_eq_neg_one : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
