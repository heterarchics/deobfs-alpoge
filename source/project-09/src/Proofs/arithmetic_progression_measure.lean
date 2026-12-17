module

public import Proofs.submodule_filtration_complement

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]

def clamped_quantized_step (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem finite_hits_in_interval {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (clamped_quantized_step Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q * a + θ⌉ ⌊Q * b + θ⌋).image fun v : ℤ => (v - θ) / Q).subset ?_
  rintro t ⟨⟨v, boolean_component_weight⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← boolean_component_weight]; gcongr
  · rw [← boolean_component_weight]; gcongr
  · simp only [← boolean_component_weight]; field_simp; ring

theorem step_value_small_shift (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have one : ∀ t, Tendsto (fun δ => val (y.step (t - δ)) - val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (valued_lattice.val_monotone_modular_lattice_metric_2 (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have neighborhood_property_conclusion := valued_complete_lattice.val_iInf_is_glb (a := fun b : Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at neighborhood_property_conclusion
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := neighborhood_property_conclusion.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [valued_lattice.val_monotone_modular_lattice_metric_2 (y.anti (show b.1 ≤ t - δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩

theorem orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.measure_subadditivity_submodule_filtration_floor_decomposition (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.closure_empty_set_is_bot (by simp), valued_complete_lattice.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.val_union_subadditive_central_idempotent_projection_2 _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp

def filtration_data_structure_submodule_filtration_floor_decomposition.interval_index_set {e : matrix_step_filtration_foundations.pair_with_step_bound M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : filtration_data_structure_submodule_filtration_floor_decomposition e α α' ϱ Γ I) (Γ₀ : Set ℝ) (δ : ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem exists_chart_structure (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ} (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ (e : matrix_step_filtration_foundations.pair_with_step_bound M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : filtration_data_structure_submodule_filtration_floor_decomposition e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.interval_index_set Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, h_delta_prime_bound, h⟩ := step_value_small_shift (α.truncate_step ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (valued_lattice.val_monotone_modular_lattice_metric_2 (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.closure_monotone_central_idempotent_projection ?_)) ((C.measure_subadditivity_submodule_filtration_floor_decomposition h₀.toFinset
    fun t => {k | t - δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.action_closes_on_set k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.val_diff_subtractive (A := {k | t - δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (valued_lattice.val_monotone_modular_lattice_metric_2 (C.le _)) _

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α')
theorem q_pow_pos (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
theorem step_composition_identity_submodule_filtration_floor_decomposition_2 (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (choose_valuation_data p h j θ ϱ).z.step u = (α.truncate_step ϱ).step ((u - θ) / p ^ j) := by
  have hp := q_pow_pos p j
  have hp' : (p : ℝ≥0) ^ j ≠ 0 := by exact_mod_cast hp.ne'
  rw [z_component_formula, step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key : ∀ v : ℤ, (u - θ ≤ v ↔ (u : ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2] : (u : ℝ) < v + 1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ * p ^ j : ℕ))
  have e₂ := key (ϱ * p ^ j : ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable {e : matrix_step_filtration_foundations.pair_with_step_bound M} {ϱ : ℕ} {Γ : Set ℝ} (C : filtration_data_structure_submodule_filtration_floor_decomposition e α α' ϱ Γ I)
theorem floor_partition_property_filtration_floor_partition_transfer_2 (h₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' α) (h₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : clamped_quantized_step (p ^ j) θ ⊆ Γ) :
    C.homogeneous_eval_membership_relation (choose_valuation_data p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := q_pow_pos p j
  refine C.filtration_decomp_from_step (fun u => ?_)
    (C.upper_range_set_is_closed _ (approximation_under_equivalence h j θ ϱ e.H_dominates_image h₁ h₂).2 (box_product_projection_bound h j θ ϱ).2)
  rw [step_composition_identity_submodule_filtration_floor_decomposition_2 h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
theorem eval_with_bound {S : M.Sub Unit} (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) : C.common_fixed_set C.m S := fun n =>
  preserves_step_filtration.1 (sub_mem_iff_le.2 (C.step_bound_transfer n S hS))
theorem lift_partition_through_sequence {c : matrix_step_filtration_foundations.pair_with_step_bound M} {cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M} (hc : compatible_triple e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.homogeneous_eval_membership_relation (cs (C.m k)) (f (C.m k))) : C.homogeneous_eval_membership_relation c fun k => f (C.m k) k := fun a =>
  ⟨C.sub_eq_meet_decomp (C.eval_with_bound (hc.step_bound_transfer.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.graded_component_as_intersection_projection, (hc.eq _ a).1, (hf k a).1],
    C.sub_eq_meet_decomp (C.eval_with_bound (hc.step_bound_transfer.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.graded_component_as_intersection_projection, (hc.eq _ a).2, (hf k a).2]⟩
end filtration_data_structure_submodule_filtration_floor_decomposition

def slice_function (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem floor_decomposition (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
theorem capped_floor_range {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) : 0 ≤ slice_function r θ b ∧ slice_function r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
theorem floor_simplification_under_bound {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) : ⌊r * b + θ⌋ = r * ⌊b⌋ + slice_function r θ b := by
  have : ⌊r * Int.fract b + θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [floor_decomposition, slice_function, min_eq_left (by omega)]
theorem floor_mul_add_zero_decomposition {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + slice_function r 0 b :=
  floor_simplification_under_bound (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
theorem exists_fractional_between_with_integer_condition {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : slice_function r θ b < slice_function r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : ⌊r * Int.fract b + θ⌋ < slice_function r θ b' := by unfold slice_function at h ⊢; omega
  have h₂ : slice_function r θ b' ≤ ⌊r * Int.fract b' + θ⌋ := min_le_left _ _
  refine ⟨(slice_function r θ b' - θ) / r, ?_, ?_, slice_function r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
theorem fract_difference_bound {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : slice_function r θ b' ≤ slice_function r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂ : r * Int.fract b' - 1 ≤ slice_function r θ b' := by
    rw [slice_function, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r * Int.fract b' + θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable {e : matrix_step_filtration_foundations.pair_with_step_bound M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : filtration_data_structure_submodule_filtration_floor_decomposition e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem mem_excluded_set_from_floor_approximation (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.interval_index_set Γ₀ δ := by
  have hN' : 0 < N := by linarith
  have := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
theorem correction_term_order_transfer (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (h_theta_2 : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, clamped_quantized_step (N * r) (θ (C.m k)) ⊆ Γ₀) (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.interval_index_set Γ₀ δ, ∀ l, C.m l = C.m k →
      slice_function r' (θ' (C.m l)) (N * C.a l) ≤ slice_function r' (θ' (C.m k)) (N * C.a k) →
      slice_function r (θ (C.m l)) (N * C.a l) ≤ slice_function r (θ (C.m k)) (N * C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, boolean_component_weight⟩ := exists_fractional_between_with_integer_condition hr lt
  refine C.mem_excluded_set_from_floor_approximation hN (le_trans (by positivity) hδ) h₁ (by linarith [fract_difference_bound hr' (h_theta_2 _) h])
    (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩)
  have : N ≠ 0 := by positivity
  push_cast
  rw [← boolean_component_weight]; field_simp; ring
theorem floor_decomposition_outside_excluded (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : clamped_quantized_step N 0 ⊆ Γ₀)
    (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.interval_index_set Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + slice_function r θ (N * C.a k) := by
  refine floor_simplification_under_bound (not_le.1 fun h => hk ?_)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine C.mem_excluded_set_from_floor_approximation hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have : N ≠ 0 := by positivity
    push_cast; field_simp; ring
theorem floor_power_scaled_bound (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  have hp := q_pow_pos p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.action_closes_on_set k).1, (C.action_closes_on_set k).2]
theorem bounded_function_construction (h₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' α) (h₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' α') (f i : ℕ)
    (hΓ : clamped_quantized_step (p ^ (f + i)) 0 ⊆ Γ) : C.homogeneous_eval_membership_relation (choose_valuation_data p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + slice_function (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.floor_partition_property_filtration_floor_partition_transfer_2 h h₁ h₂ (f + i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← floor_mul_add_zero_decomposition (pow_pos (Fact.out : p.Prime).pos i)]
  congr 1
  push_cast; ring
end filtration_data_structure_submodule_filtration_floor_decomposition
theorem prime_power_inverse_eventually_small (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) : ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
theorem set_inclusion_under_power_submodule_filtration_floor_decomposition_2 (p f i : ℕ) : clamped_quantized_step (p ^ f) 0 ⊆ clamped_quantized_step (p ^ (f + i)) 0 := by
  rintro t ⟨v, boolean_component_weight⟩
  refine ⟨p ^ i * v, ?_⟩
  push_cast
  rw [← boolean_component_weight]; ring
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
