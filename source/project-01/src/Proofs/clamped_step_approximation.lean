module

public import Proofs.shifted_lattice_integrability

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem step_function_transform_identity {x y : step_function_structure_entropy_decomposition_determinant L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) : joint_step_measure x y = x.ad_equiv_t_scalar_action.map fun s => (s, φ s) := by
  refine pair_measure_unique x y fun a b => ?_
  rw [map_measureReal_apply (measurable_id'.prodMk hφ) (measurableSet_Ici.prod measurableSet_Ici)]
  rcases h b with ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨c, hs, e⟩
  · rw [e, inf_top_eq, ← real_icI_eq_val_step]
    congr 1
    ext s
    simp [hs]
  · rw [e, inf_bot_eq, valued_complete_lattice.val_bot, ← measureReal_empty (μ := x.ad_equiv_t_scalar_action)]
    congr 1
    ext s
    simp [hs]
  · rw [e, ← x.anti.map_sup, ← real_icI_eq_val_step]
    congr 1
    ext s
    simp [hs]

def exists_floor_interval (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem clamped_quantized_step_measurable (A δ : ℝ) : Measurable (exists_floor_interval A δ) := by unfold exists_floor_interval; fun_prop

theorem transform_of_truncated_quantized_step (x : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    joint_step_measure x ((x.is_unit_modulation δ 0 hδ).is_unit_dilation A) = x.ad_equiv_t_scalar_action.map fun s => (s, exists_floor_interval A δ s) := by
  refine step_function_transform_identity (clamped_quantized_step_measurable A δ) fun b => ?_
  rw [restrict_step_eq_ite]
  split_ifs with h₁ h₂
  · exact .inl ⟨fun s => h₁.trans (le_max_left _ _), rfl⟩
  · refine .inr (.inr ⟨_, fun s => ?_, rfl⟩)
    rw [exists_floor_interval, le_max_iff, or_iff_right h₁, le_min_iff, and_iff_right h₂, zero_add, sub_zero, ← div_le_iff₀' hδ,
      ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  · exact .inr (.inl ⟨fun s => max_lt (not_le.1 h₁) (min_lt_of_left_lt (not_le.1 h₂)), rfl⟩)

theorem clamped_step_approximation_error_bound {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) : |s - exists_floor_interval A δ s| ≤ δ + max (|s| - A) 0 := by
  have h₁ : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h₂ : s < δ * (⌊s / δ⌋ + 1) := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one _)
  have h₃ := le_max_left (|s| - A) 0
  have h₄ := le_max_right (|s| - A) 0
  have h₅ := le_abs_self s
  have h₆ := neg_le_abs s
  generalize max (|s| - A) 0 = m at *
  rw [exists_floor_interval, abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem clamped_step_L2_convergence {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : MemLp (fun s : ℝ => s) 2 μ) :
    Tendsto (fun n : ℕ => ∫ s, (s - exists_floor_interval n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have of_target : ∀ (n : ℕ) s, |s - exists_floor_interval n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 := fun n s =>
    clamped_step_approximation_error_bound n.cast_nonneg Nat.one_div_pos_of_nat s
  have habs : MemLp (fun s : ℝ => |s|) 2 μ := hμ.abs
  have bound : MemLp (fun s : ℝ => 1 + |s|) 2 μ := (memLp_const (1 : ℝ)).add habs
  have image_measurable_set : ∀ n : ℕ, Measurable fun s => (s - exists_floor_interval n (1 / (n + 1)) s) ^ 2 := fun n =>
    (measurable_id'.fun_sub (clamped_quantized_step_measurable n (1 / (n + 1)))).pow_const 2
  have dom : ∀ (n : ℕ) s, ‖(s - exists_floor_interval n (1 / (n + 1)) s) ^ 2‖ ≤ (1 + |s|) ^ 2 := fun n s => by
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((of_target n s).trans (add_le_add ?_ ?_)) 2
    · exact div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)
    · exact max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg s)
  have point : ∀ s, Tendsto (fun n : ℕ => s - exists_floor_interval n (1 / (n + 1)) s) atTop (𝓝 0) := fun s => by
    refine squeeze_zero_norm' (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have := of_target n s
    rwa [max_eq_right (sub_nonpos.2 hn), add_zero] at this
  have lim := tendsto_integral_of_dominated_convergence _ (fun n => (image_measurable_set n).aestronglyMeasurable)
    bound.integrable_sq (fun n => .of_forall (dom n)) (.of_forall fun s => (point s).pow 2)
  simpa using lim

theorem squared_distance_integral_formula_step_function_convergence (x : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    symmetric_distance_orthogonal_pair_lattice_steps x ((x.is_unit_modulation δ 0 hδ).is_unit_dilation A) ^ 2 = ∫ s, (s - exists_floor_interval A δ s) ^ 2 ∂x.ad_equiv_t_scalar_action := by
  rw [squared_distance_integral_identity, transform_of_truncated_quantized_step, integral_map (measurable_id'.prodMk (clamped_quantized_step_measurable _ _)).aemeasurable
    (by fun_prop)]

theorem truncated_quantized_step_finite_range (x : step_function_structure_entropy_decomposition_determinant L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.is_unit_modulation δ 0 hδ).is_unit_dilation A).step).Finite := by
  refine (((finite_Icc ⌈(-A - 0) / δ⌉ ⌈(A - 0) / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [restrict_step_eq_ite]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - 0) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

theorem dense_finite_step_approximation (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) : ∃ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ symmetric_distance_orthogonal_pair_lattice_steps x y < ε := by
  obtain ⟨n, hn⟩ := ((clamped_step_L2_convergence (identity_memLp2 x)).eventually_lt_const (pow_pos hε 2)).exists
  rw [← NNReal.coe_natCast n, ← squared_distance_integral_formula_step_function_convergence x n (by positivity)] at hn
  refine ⟨_, truncated_quantized_step_finite_range x _ n, fun a => ?_, lt_of_pow_lt_pow_left₀ 2 hε.le hn⟩
  rw [restrict_step_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

end entropy_decomposition_determinant.step_function_convergence
