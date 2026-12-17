module

public import Proofs.graph_edge_orthogonality

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space full_equivalence_data

section section_name_69
variable {p : ℕ}
open Classical in
theorem piecewise_measurable_and_bdd_above_galois_descent_heights_3 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : bounded_measurable_function (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2; obtain ⟨C', hC'⟩ := δ.2.2
  refine ⟨Measurable.piecewise hA γ.2.1 δ.2.1, max C C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]; exact (hC ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; exact (hC' ⟨μ, hμ, rfl⟩).trans (le_max_right _ _)

def convex_combination_probabilistic_independence_bounds_3 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) :=
  ⟨_, piecewise_measurable_and_bdd_above_galois_descent_heights_3 hA γ δ⟩

theorem piecewise_on_A_equals_gamma {A : Set ℝ} (hA : MeasurableSet A) (γ δ : bounded_measurable_function (p := p)) {μ} (h : μ ∈ A) :
    (convex_combination_probabilistic_independence_bounds_3 hA γ δ).1 μ = γ.1 μ :=
  ite_eq_left h

theorem piecewise_outside_A_equals_delta {A : Set ℝ} (hA : MeasurableSet A) (γ δ : bounded_measurable_function (p := p)) {μ} (h : μ ∉ A) :
    (convex_combination_probabilistic_independence_bounds_3 hA γ δ).1 μ = δ.1 μ :=
  ite_eq_right h

theorem smul_pointwise (t : ℝ≥0) (γ : bounded_measurable_function (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem sub_pointwise (γ δ : bounded_measurable_function (p := p)) (μ) : (γ.sub_bounded_measurable_valuations δ).1 μ = γ.1 μ - δ.1 μ := rfl

theorem inverse_error_bounded (γ : bounded_measurable_function (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  ⟨_, fun μ hμ => Set.Nonempty.some_mem γ.2.2 ⟨μ, hμ, rfl⟩⟩

theorem measurable_coe_x (γ : bounded_measurable_function (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real

private theorem approximate_order_set_measurable (h_iso_2 c : bounded_measurable_function (p := p)) (ε : ℝ) :
    MeasurableSet {μ | (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε} :=
  (measurableSet_le (measurable_coe_x h_iso_2) ((measurable_coe_x c).add_const ε)).union
    (measurableSet_le ((measurable_coe_x c).const_mul _) ((measurable_coe_x h_iso_2).add_const ε))

end section_name_69

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} (B : hilbert_space_like_structure X)

theorem in_Ico_one_p_galois_descent_heights : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.measure_ae_in_interval

theorem product_gamma_integrable (γ δ : bounded_measurable_function (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m :=
  B.product_gamma_integrable γ δ

theorem additive_decomposition_preserved {h_iso_2 ψ₁ ψ : bounded_measurable_function (p := p)}
    (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = h_iso_2.1 μ + ψ₁.1 μ) :
    structured_height_bound (B.is_orthogonal_to_span_generalized h_iso_2) (B.is_orthogonal_to_span_generalized ψ₁) (B.is_orthogonal_to_span_generalized ψ) :=
  B.additive_on_support h

theorem dist_bound_by_epsilon {ψ ψ' : bounded_measurable_function (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε)
    (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.is_orthogonal_to_span_generalized ψ).f 0) ((B.is_orthogonal_to_span_generalized ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  have hle : ∫ μ, ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ∂B.m ≤ ∫ μ, A.indicator (fun _ => ε ^ 2) μ ∂B.m := by
    refine integral_mono_ae (((B.mem_lp ψ).sub (B.mem_lp ψ')).integrable_sq)
      ((integrable_const _).indicator hA) (B.measure_ae_in_interval.mono fun μ hμ => ?_)
    show ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ≤ A.indicator (fun _ => ε ^ 2) μ
    by_cases hμA : μ ∈ A
    · rw [indicator_of_mem hμA]
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2)
    · rw [indicator_of_notMem hμA, h' μ hμ hμA, sub_self]; norm_num
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, ← (B.integral_distance_squared_formula ψ ψ').1] at hle
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem scaled_function_integral_identity {A : Set ℝ} (hA : MeasurableSet A) (c : bounded_measurable_function (p := p)) :
    p_adic_norm_formula ((B.is_orthogonal_to_span_generalized (convex_combination_probabilistic_independence_bounds_3 hA (c.smul p) c)).f 0) ^ 2 + p * p_adic_norm_formula ((B.is_orthogonal_to_span_generalized c).f 0) ^ 2 =
      (p + 1) * f_zero_distance (B.is_orthogonal_to_span_generalized (convex_combination_probabilistic_independence_bounds_3 hA (c.smul p) c)) (B.is_orthogonal_to_span_generalized c) := by
  have e : ∀ γ : bounded_measurable_function (p := p), p_adic_norm_formula ((B.is_orthogonal_to_span_generalized γ).f 0) ^ 2 = ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂B.m :=
    fun γ => (norm_sq_eq_sq_norm _).symm.trans (B.invariant_2 γ γ)
  set u := convex_combination_probabilistic_independence_bounds_3 hA (c.smul p) c
  rw [e, e, B.invariant_2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (B.product_gamma_integrable u u) ((B.product_gamma_integrable c c).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ A
  · simp only [u, piecewise_on_A_equals_gamma hA _ _ hμ, smul_pointwise]; push_cast; ring
  · simp only [u, piecewise_outside_A_equals_delta hA _ _ hμ]; ring

def idx_2 (z : OnePoint (ZMod p) → M.F) (c : bounded_measurable_function (p := p)) : ℝ :=
  ((p + 1) * ∑ s, p_adic_norm_formula (z s) ^ 2 - norm_at_infty z ^ 2) / 2 - p * p_adic_norm_formula ((B.is_orthogonal_to_span_generalized c).f 0) ^ 2
def power_law_condition (c : bounded_measurable_function (p := p)) : Prop :=
  ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {z : OnePoint (ZMod p) → M.F} (hz : admissible_sequence_structure B z)
  {c : bounded_measurable_function (p := p)} (hc : power_law_condition c)
include hM hz hc

theorem scaled_construction_satisfies_bound {A : Set ℝ} (hA : MeasurableSet A) :
    height_bounded_by B z c (convex_combination_probabilistic_independence_bounds_3 hA (c.smul p) c) (idx_2 B z c) := by
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne'
  have hu : (B.is_orthogonal_to_span_generalized (convex_combination_probabilistic_independence_bounds_3 hA (c.smul p) c)).is_extremal_condition := B.dyadic_support_implies_property hM _ fun μ hμ => by
    by_cases hμA : μ ∈ A
    · rw [piecewise_on_A_equals_gamma hA _ _ hμA, smul_pointwise]
      rcases hc μ hμ with h | ⟨n, hn⟩
      · simp [h]
      · exact .inr ⟨n + 1, by push_cast [hn]; rw [zpow_add_one₀ hp]; ring⟩
    · rw [piecewise_outside_A_equals_delta hA _ _ hμA]; exact hc μ hμ
  intro σ
  simp only [def_energy_form, idx_2]
  linarith [hz.quadratic_bound_with_sigma hM σ hu, scaled_function_integral_identity B hA c]

theorem exists_shift_for_bounded_psi : ∃ D : ℝ, ∀ (n : ℕ) (ψ : bounded_measurable_function (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      height_bounded_by B z c ψ ((n + 1) * idx_2 B z c + D) := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  obtain ⟨R, hR⟩ := inverse_error_bounded c
  refine ⟨minimizer_stability B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have box_extension_bound : ∀ μ ∈ Ico (1 : ℝ) p,
        |(ψ.1 μ : ℝ) - (convex_combination_probabilistic_independence_bounds_3 MeasurableSet.empty (c.smul p) c).1 μ| ≤ p * R := fun μ hμ => by
      have h := hψ μ hμ
      simp only [Nat.cast_zero, zero_add, one_mul] at h
      have h2 : ψ.1 μ ≤ p * R := h.2.trans (mul_le_mul_of_nonneg_left (hR μ hμ) (by positivity))
      rw [piecewise_outside_A_equals_delta _ _ _ (notMem_empty μ)]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast h2) (by positivity)
        (by exact_mod_cast h.1.trans h2)
    have hd := dist_bound_by_epsilon B MeasurableSet.univ (by positivity) box_extension_bound
      fun μ _ h => absurd (mem_univ μ) h
    have hb := (scaled_construction_satisfies_bound hM hz hc MeasurableSet.empty).perturbation hd
    exact fun σ => (hb σ).trans (le_of_eq (by push_cast; ring))
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    set u := convex_combination_probabilistic_independence_bounds_3 hA (c.smul p) c
    have key : ∀ μ ∈ Ico (1 : ℝ) p, u.1 μ ≤ ψ.1 μ ∧ ((n : ℝ≥0) + 1) * c.1 μ ≤ ψ.1 μ - u.1 μ ∧
        ψ.1 μ - u.1 μ ≤ ((n : ℝ≥0) + 1) * (p * c.1 μ) := fun μ hμ => by
      have ha : 0 ≤ (c.1 μ : ℝ) := (c.1 μ).2
      have h1 : ((n : ℝ) + 1 + 1) * c.1 μ ≤ ψ.1 μ := by exact_mod_cast (hψ μ hμ).1
      have h2 : (ψ.1 μ : ℝ) ≤ ((n : ℝ) + 1 + 1) * (p * c.1 μ) := by exact_mod_cast (hψ μ hμ).2
      have p_j_eq_two_false : ((u.1 μ : ℝ) = p * c.1 μ ∧ ((n : ℝ) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ) ∨
          ((u.1 μ : ℝ) = c.1 μ ∧ (ψ.1 μ : ℝ) < ((n : ℝ) + 1) * c.1 μ + p * c.1 μ) := by
        by_cases hμA : μ ∈ {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
        · exact .inl ⟨by simp [u, piecewise_on_A_equals_gamma hA _ _ hμA, smul_pointwise], by exact_mod_cast hμA⟩
        · exact .inr ⟨by simp [u, piecewise_outside_A_equals_delta hA _ _ hμA], by exact_mod_cast not_le.1 hμA⟩
      have h4 := mul_nonneg (sub_nonneg.2 hp1) ha
      have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
      have reduction_coordinate_height_dichotomy := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h4
      rcases p_j_eq_two_false with ⟨hu, hx⟩ | ⟨hu, hx⟩ <;>
      · have h_tendsto_sum_2 : u.1 μ ≤ ψ.1 μ := by rw [← NNReal.coe_le_coe, hu]; nlinarith
        refine ⟨h_tendsto_sum_2, ?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, NNReal.coe_sub h_tendsto_sum_2] <;> push_cast <;>
          rw [hu] <;> nlinarith
    have hB := (scaled_construction_satisfies_bound hM hz hc hA).add (ih (ψ.sub_bounded_measurable_valuations u) fun μ hμ => (key μ hμ).2)
      (additive_decomposition_preserved B fun μ hμ => (add_tsub_cancel_of_le (key μ hμ).1).symm)
    exact fun σ => (hB σ).trans (le_of_eq (by push_cast; ring))

theorem unit_bound_for_psi {ψ : bounded_measurable_function (p := p)}
    (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    height_bounded_by B z c ψ (idx_2 B z c) := by
  obtain ⟨D, hD⟩ := exists_shift_for_bounded_psi hM hz hc
  intro σ
  have key : ∀ n : ℕ, def_energy_form z c σ ψ ≤ idx_2 B z c + D * (1 / ((n : ℝ) + 1)) := fun n => by
    have h' := hD n (ψ.smul ((n : ℝ≥0) + 1)) (fun μ hμ =>
      ⟨mul_le_mul_of_nonneg_left (hψ μ hμ).1 (by positivity),
        mul_le_mul_of_nonneg_left (hψ μ hμ).2 (by positivity)⟩) σ
    rw [energy_form_smul_linearity] at h'; push_cast at h'
    rw [mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D).const_add (idx_2 B z c)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

omit [IsAlgClosed K] hM hz hc in
theorem measure_tendsto_approximation_galois_descent_heights {h_iso_2 : bounded_measurable_function (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < h_iso_2.1 μ ∧ h_iso_2.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  set S := fun ε : ℝ => {μ | (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε}
  have h₁ : Tendsto (B.m ∘ S) (𝓝[>] 0) (𝓝 (B.m (⋂ r > 0, S r))) := by
    refine tendsto_measure_biInter_gt (fun r _ => (approximate_order_set_measurable h_iso_2 c r).nullMeasurableSet)
      (fun i j _ hij μ hμ => ?_) ⟨1, one_pos, measure_ne_top _ _⟩
    exact Or.imp (fun h => by linarith) (fun h => by linarith) hμ
  have h₂ : B.m (⋂ r > 0, S r) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro μ hμ ⟨hlo, hhi⟩
    have l1 : (c.1 μ : ℝ) < h_iso_2.1 μ := by exact_mod_cast hlo
    have choice_q_H_pi_bound : (h_iso_2.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hhi
    have m1 := min_le_left ((h_iso_2.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_iso_2.1 μ)
    have double_poly_map := min_le_right ((h_iso_2.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_iso_2.1 μ)
    rcases mem_iInter₂.1 hμ _ (half_pos (lt_min (sub_pos.2 l1) (sub_pos.2 choice_q_H_pi_bound))) with h | h <;>
      linarith
  rw [h₂] at h₁
  have h₃ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h₃; exact h₃

theorem epsilon_approximation_bound {h_iso_2 : bounded_measurable_function (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ h_iso_2.1 μ ∧ h_iso_2.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < h_iso_2.1 μ ∧ h_iso_2.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : bounded_measurable_function (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - h_iso_2.1 μ| ≤ ε) →
      height_bounded_by B z c ψ (idx_2 B z c + η * ε) := by
  have hlim := (measure_tendsto_approximation_galois_descent_heights h).const_mul (minimizer_stability B z c)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε hlt hε ψ hψ
  have hε0 : 0 < ε := hε
  have hm := approximate_order_set_measurable h_iso_2 c ε
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ (convex_combination_probabilistic_independence_bounds_3 hm h_iso_2 ψ).1 μ ∧ (convex_combination_probabilistic_independence_bounds_3 hm h_iso_2 ψ).1 μ ≤ p * c.1 μ) ∧
      |(ψ.1 μ : ℝ) - (convex_combination_probabilistic_independence_bounds_3 hm h_iso_2 ψ).1 μ| ≤ ε := fun μ hμ => by
    by_cases hμA : (h_iso_2.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_iso_2.1 μ + ε
    · rw [piecewise_on_A_equals_gamma hm _ _ hμA]; exact ⟨h₀ μ hμ, hψ μ hμ⟩
    · rw [piecewise_outside_A_equals_delta hm _ _ hμA, sub_self, abs_zero]
      simp only [not_or, not_le] at hμA
      have := abs_le.1 (hψ μ hμ)
      refine ⟨⟨?_, ?_⟩, hε0.le⟩ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith
  have hd := dist_bound_by_epsilon B hm hε0.le (fun μ hμ => (key μ hμ).2)
    fun μ _ hμA => (piecewise_outside_A_equals_delta hm _ _ hμA).symm
  have hb := (unit_bound_for_psi hM hz hc fun μ hμ => (key μ hμ).1).perturbation hd
  exact fun σ => (hb σ).trans (by linarith [mul_le_mul_of_nonneg_left hlt.le hε0.le])

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
