module

public import Proofs.special_pair_orthogonality

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space full_equivalence_data

section section_name_31
variable {p : ℕ}
open Classical in
theorem piecewise_measurable_and_bdd_above_galois_descent_heights_2 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : bounded_measurable_function (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  refine ⟨γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · exact .inl ⟨μ, hμ, (piecewise_eq_of_mem _ _ _ h).symm⟩
  · exact .inr ⟨μ, hμ, (piecewise_eq_of_notMem _ _ _ h).symm⟩
def matrix_patch {A : Set ℝ} (hA : MeasurableSet A) (γ δ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, piecewise_measurable_and_bdd_above_galois_descent_heights_2 hA γ δ⟩
theorem piecewise_on_set_eq_gamma {A : Set ℝ} (hA : MeasurableSet A) (γ δ : bounded_measurable_function (p := p)) {μ} (h : μ ∈ A) :
    (matrix_patch hA γ δ).1 μ = γ.1 μ := by classical exact piecewise_eq_of_mem _ _ _ h
theorem piecewise_off_set_eq_delta {A : Set ℝ} (hA : MeasurableSet A) (γ δ : bounded_measurable_function (p := p)) {μ} (h : μ ∉ A) :
    (matrix_patch hA γ δ).1 μ = δ.1 μ := by classical exact piecewise_eq_of_notMem _ _ _ h
theorem smul_eval_eq_mul (t : ℝ≥0) (γ : bounded_measurable_function (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl
theorem lp_sub_pointwise (γ δ : bounded_measurable_function (p := p)) (μ) : (γ.sub_bounded_measurable_valuations δ).1 μ = γ.1 μ - δ.1 μ := rfl
theorem uniform_bound_exists_multivariable_power_series_bounds (γ : bounded_measurable_function (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  let ⟨R, hR⟩ := γ.2.2; ⟨R, fun μ hμ => hR ⟨μ, hμ, rfl⟩⟩
theorem lp_element_measurable (γ : bounded_measurable_function (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
end section_name_31

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X)
theorem ae_mem_ico_one_p : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.supp
theorem linear_gaussian_integrable (γ δ : bounded_measurable_function (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m := by
  have := B.fin
  obtain ⟨R, hR⟩ := uniform_bound_exists_multivariable_power_series_bounds γ
  obtain ⟨R', hR'⟩ := uniform_bound_exists_multivariable_power_series_bounds δ
  refine Integrable.of_bound ((lp_element_measurable γ).mul (lp_element_measurable δ)).aestronglyMeasurable (R * R') ?_
  filter_upwards [ae_mem_ico_one_p B] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hR μ hμ) (hR' μ hμ)
theorem lp_additive_on_sum {h_iso_2 ψ₁ ψ : bounded_measurable_function (p := p)} (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = h_iso_2.1 μ + ψ₁.1 μ) :
    good_tuple_structure_growth_sequence_moments (B.invariant_extends_to_all_levels h_iso_2) (B.invariant_extends_to_all_levels ψ₁) (B.invariant_extends_to_all_levels ψ) := by
  have h₁ := B.add h_iso_2 ψ₁ (h_iso_2.add ψ₁) fun _ => rfl
  have h₂ : Eqv (B.invariant_extends_to_all_levels ψ) (B.invariant_extends_to_all_levels (h_iso_2.add ψ₁)) := B.ae_eq_implies_equiv ((ae_mem_ico_one_p B).mono h)
  exact ⟨h₁.1, h₂.1.trans h₁.2.1, h₂.2.trans h₁.2.2⟩
theorem lp_dist_bound_off_set {ψ ψ' : bounded_measurable_function (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε) (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.invariant_extends_to_all_levels ψ).f 0) ((B.invariant_extends_to_all_levels ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [(B.rep_distance_squared ψ ψ').1, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).indicator hA) ?_
  filter_upwards [ae_mem_ico_one_p B] with μ hμ
  by_cases hμA : μ ∈ A
  · rw [indicator_of_mem hμA]
    exact sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  · simp [indicator_of_notMem hμA, h' μ hμ hμA]

theorem lp_parallel_identity {A : Set ℝ} (hA : MeasurableSet A) (c : bounded_measurable_function (p := p)) :
    norm_from_origin ((B.invariant_extends_to_all_levels (matrix_patch hA (c.smul p) c)).f 0) ^ 2 + p * norm_from_origin ((B.invariant_extends_to_all_levels c).f 0) ^ 2 =
      (p + 1) * f_zero_distance (B.invariant_extends_to_all_levels (matrix_patch hA (c.smul p) c)) (B.invariant_extends_to_all_levels c) := by
  rw [← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq]
  change f_zero_distance _ _ + p * f_zero_distance _ _ = _
  rw [B.up_n_eq_low_iff, B.up_n_eq_low_iff, B.up_n_eq_low_iff, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (linear_gaussian_integrable B _ _) ((linear_gaussian_integrable B _ _).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases h : μ ∈ A
  · simp only [piecewise_on_set_eq_gamma hA _ _ h, smul_eval_eq_mul]; push_cast; ring
  · simp only [piecewise_off_set_eq_delta hA _ _ h]; ring

def idx_2 (z : OnePoint (ZMod p) → M.F) (c : bounded_measurable_function (p := p)) : ℝ :=
  ((p + 1) * ∑ s, norm_from_origin (z s) ^ 2 - norm_at_infty z ^ 2) / 2 - p * norm_from_origin ((B.invariant_extends_to_all_levels c).f 0) ^ 2
def is_step_function_on_interval (c : bounded_measurable_function (p := p)) : Prop := ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.top_val = 1) {z : OnePoint (ZMod p) → M.F} (hz : admissible_sequence_structure B z) {c : bounded_measurable_function (p := p)}
  (hc : is_step_function_on_interval c)
include hM hz hc
theorem measurable_set_satisfies_bound {A : Set ℝ} (hA : MeasurableSet A) : height_bounded_by B z c (matrix_patch hA (c.smul p) c) (idx_2 B z c) := fun σ => by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (B.invariant_extends_to_all_levels (matrix_patch hA (c.smul p) c)).is_extremal_condition := B.property_holds_for_power_level_sets hM _ fun μ hμ => by
    by_cases h : μ ∈ A
    · rw [piecewise_on_set_eq_gamma hA _ _ h, smul_eval_eq_mul]
      rcases hc μ hμ with h0 | ⟨n, hn⟩
      · exact .inl (by rw [h0, mul_zero])
      · exact .inr ⟨n + 1, by rw [NNReal.coe_mul, hn, zpow_add_one₀ hp, NNReal.coe_natCast]; ring⟩
    · rw [piecewise_off_set_eq_delta hA _ _ h]; exact hc μ hμ
  have h₁ := hz.main_quadratic_inequality hM σ hu
  have h₂ := lp_parallel_identity B hA c
  rw [height_difference, idx_2]
  linarith

theorem exists_additive_shift_bound : ∃ D : ℝ, ∀ (n : ℕ) (ψ : bounded_measurable_function (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      height_bounded_by B z c ψ ((n + 1) * idx_2 B z c + D) := by
  obtain ⟨R, hR⟩ := uniform_bound_exists_multivariable_power_series_bounds c
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine ⟨realized_L_lipschitz B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h := (measurable_set_satisfies_bound hM hz hc MeasurableSet.empty).convergence_via_distance (ψ := ψ)
      (lp_dist_bound_off_set B MeasurableSet.univ (ε := p * R) (by positivity) (fun μ hμ => ?_) fun _ _ h => (h trivial).elim)
    · simpa using h
    · have h₁ : (c.1 μ : ℝ) ≤ ψ.1 μ := by simpa using (hψ μ hμ).1
      have h₂ : ψ.1 μ ≤ p * R := le_trans (by simpa using (hψ μ hμ).2) (mul_le_mul_right (hR μ hμ) _)
      have h₃ : (ψ.1 μ : ℝ) ≤ p * R := by exact_mod_cast h₂
      rw [piecewise_off_set_eq_delta _ _ _ (notMem_empty μ),  abs_of_nonneg (by linarith)]
      linarith [(c.1 μ).2]
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    have key : ∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ + (matrix_patch hA (c.smul p) c).1 μ ≤ ψ.1 μ ∧
        ψ.1 μ ≤ (n + 1) * (p * c.1 μ) + (matrix_patch hA (c.smul p) c).1 μ := fun μ hμ => by
      obtain ⟨h₁, h₂⟩ := hψ μ hμ
      push_cast at h₁ h₂
      by_cases h : μ ∈ {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
      · rw [piecewise_on_set_eq_gamma hA _ _ h, smul_eval_eq_mul]
        exact ⟨h, h₂.trans_eq (by ring)⟩
      · rw [piecewise_off_set_eq_delta hA _ _ h]
        refine ⟨le_trans (le_of_eq (by ring)) h₁, (not_le.1 h).le.trans ?_⟩
        calc (n + 1) * c.1 μ + p * c.1 μ = n * (1 * c.1 μ) + (p * c.1 μ + c.1 μ) := by ring
          _ ≤ n * (p * c.1 μ) + (p * c.1 μ + c.1 μ) := by gcongr
          _ = _ := by ring
    have h := (ih (ψ.sub_bounded_measurable_valuations (matrix_patch hA (c.smul p) c)) fun μ hμ =>
      ⟨le_tsub_of_add_le_right (key μ hμ).1, tsub_le_iff_right.2 (key μ hμ).2⟩).add (measurable_set_satisfies_bound hM hz hc hA)
      (lp_additive_on_sum B (ψ := ψ) fun μ hμ => (tsub_add_cancel_of_le (le_add_self.trans (key μ hμ).1)).symm)
    convert h using 1
    push_cast
    ring

theorem single_step_bound {ψ : bounded_measurable_function (p := p)} (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    height_bounded_by B z c ψ (idx_2 B z c) := fun σ => by
  obtain ⟨D, hD⟩ := exists_additive_shift_bound hM hz hc
  have h : ∀ n : ℕ, height_difference z c σ ψ ≤ idx_2 B z c + D * (1 / (n + 1)) := fun n => by
    have h₁ := hD n (ψ.smul (n + 1)) (fun μ hμ => ⟨by rw [smul_eval_eq_mul]; gcongr; exact (hψ μ hμ).1,
      by rw [smul_eval_eq_mul]; gcongr; exact (hψ μ hμ).2⟩) σ
    rw [height_difference_smul] at h₁
    push_cast at h₁
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ hn]
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul D).const_add (idx_2 B z c)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h

omit [IsAlgClosed K] hM hz hc in
theorem measure_tendsto_zero_approximation {h_iso_2 : bounded_measurable_function (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < h_iso_2.1 μ ∧ h_iso_2.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  have lim := tendsto_measure_biInter_gt (μ := B.m) (a := (0 : ℝ))
    (s := fun ε => {μ | (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε})
    (fun ε _ => ((measurableSet_le (lp_element_measurable h_iso_2) ((lp_element_measurable c).add_const _)).union
      (measurableSet_le ((lp_element_measurable c).const_mul _) ((lp_element_measurable h_iso_2).add_const _))).nullMeasurableSet)
    (fun i j _ hij μ hμ => hμ.imp (fun h => by linarith) fun h => by linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have null : B.m (⋂ ε > (0 : ℝ), {μ | (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε}) = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 h)
    intro hμ'
    have h₁ : (c.1 μ : ℝ) < h_iso_2.1 μ := hμ'.1
    have h₂ : (h_iso_2.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hμ'.2
    have h₃ := mem_iInter₂.1 hμ (min ((h_iso_2.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_iso_2.1 μ) / 2)
      (half_pos (lt_min (by linarith) (by linarith)))
    rcases h₃ with h₃ | h₃
    · linarith [min_le_left ((h_iso_2.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_iso_2.1 μ)]
    · linarith [min_le_right ((h_iso_2.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_iso_2.1 μ)]
  rw [null] at lim
  simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).sqrt

theorem eventual_epsilon_bound {h_iso_2 : bounded_measurable_function (p := p)} (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ h_iso_2.1 μ ∧ h_iso_2.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < h_iso_2.1 μ ∧ h_iso_2.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ ψ : bounded_measurable_function (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - h_iso_2.1 μ| ≤ ε) → height_bounded_by B z c ψ (idx_2 B z c + η * ε) := by
  have lim := (measure_tendsto_zero_approximation h).const_mul (realized_L_lipschitz B z c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, self_mem_nhdsWithin] with ε hε hε₀ ψ hψ σ
  have hlo : MeasurableSet {μ | ψ.1 μ ≤ c.1 μ} := measurableSet_le ψ.2.1 c.2.1
  have hhi : MeasurableSet {μ | p * c.1 μ ≤ ψ.1 μ} := measurableSet_le (c.2.1.const_mul _) ψ.2.1
  have hA : MeasurableSet {μ | (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε} :=
    (measurableSet_le (lp_element_measurable h_iso_2) ((lp_element_measurable c).add_const _)).union
      (measurableSet_le ((lp_element_measurable c).const_mul _) ((lp_element_measurable h_iso_2).add_const _))
  set χ := matrix_patch hhi (c.smul p) (matrix_patch hlo c ψ) with hχ
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ χ.1 μ ∧ χ.1 μ ≤ p * c.1 μ) ∧ |(ψ.1 μ : ℝ) - χ.1 μ| ≤ ε ∧
      (μ ∉ {μ | (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε} → ψ.1 μ = χ.1 μ) := fun μ hμ => by
    obtain ⟨h₁, h₂⟩ := h₀ μ hμ
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hψ μ hμ)
    have h₁' : (c.1 μ : ℝ) ≤ h_iso_2.1 μ := h₁
    have h₂' : (h_iso_2.1 μ : ℝ) ≤ p * c.1 μ := by exact_mod_cast h₂
    by_cases hh : μ ∈ {μ | p * c.1 μ ≤ ψ.1 μ}
    · have hh' : (p * c.1 μ : ℝ) ≤ ψ.1 μ := by exact_mod_cast hh
      rw [hχ, piecewise_on_set_eq_gamma hhi _ _ hh, smul_eval_eq_mul]
      refine ⟨⟨h₁.trans h₂, le_rfl⟩, ?_, fun hn => (hn (.inr (by linarith))).elim⟩
      push_cast
      exact abs_le.2 ⟨by linarith [mem_Ioi.1 hε₀], by linarith⟩
    · rw [hχ, piecewise_off_set_eq_delta hhi _ _ hh]
      by_cases hl : μ ∈ {μ | ψ.1 μ ≤ c.1 μ}
      · have hl' : (ψ.1 μ : ℝ) ≤ c.1 μ := hl
        rw [piecewise_on_set_eq_gamma hlo _ _ hl]
        exact ⟨⟨le_rfl, h₁.trans h₂⟩, abs_le.2 ⟨by linarith, by linarith [mem_Ioi.1 hε₀]⟩,
          fun hn => (hn (.inl (by linarith))).elim⟩
      · rw [piecewise_off_set_eq_delta hlo _ _ hl]
        exact ⟨⟨(not_le.1 hl).le, (not_le.1 hh).le⟩, by simpa using (mem_Ioi.1 hε₀).le, fun _ => rfl⟩
  have h₁ := (single_step_bound hM hz hc fun μ hμ => (key μ hμ).1).convergence_via_distance
    (lp_dist_bound_off_set B hA (mem_Ioi.1 hε₀).le (fun μ hμ => (key μ hμ).2.1) fun μ hμ => (key μ hμ).2.2) σ
  linarith [mul_le_mul_of_nonneg_right hε (mem_Ioi.1 hε₀).le]

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
