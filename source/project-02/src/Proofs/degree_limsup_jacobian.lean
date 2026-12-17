import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def degree_limsup_at_epsilon (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) (ε : ℝ) : ℝ :=
  limsup (fun s : ℝ => ((n + 1).factorial * dim (U.submatrix_adjugate_row (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1)) atTop

private lemma degree_as_infimum (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) : U.atom_2 φ = ⨅ ε : Ioi (0 : ℝ), degree_limsup_at_epsilon U φ ε := rfl

omit [TopologicalSpace X] in
private lemma valuation_nonneg_on_module {m : ℕ} (U : structure_with_polynomial_data X m) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))

private lemma upper_level_set_monotone_valuation_dimension_and_covering_bounds {m : ℕ} (U : structure_with_polynomial_data X m) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.submatrix_adjugate_row φ ⊆ U.submatrix_adjugate_row ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_) hm⟩
  dsimp only
  gcongr
  exact h _

private lemma add_constant_valuation_dimension_and_covering_bounds (l : entropy_admissibility) {m : ℕ} (U : structure_with_polynomial_data X m) (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) (c : ℝ) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ + c • U.α) :=
  Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span (l.weakly_differentiable_of_norm_bounded m X U hU).2.2.2.2.2.2.1))

private lemma dim_monotone_under_order (l : entropy_admissibility) {m : ℕ} (U : structure_with_polynomial_data X m) (hU : U.valid_branch_chart) {φ ψ : X → ℝ} (hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ)
    (h : ∀ x, φ x ≤ ψ x) : dim (U.submatrix_adjugate_row φ) ≤ dim (U.submatrix_adjugate_row ψ) := by
  have := ((l.chart_growth_finiteness m X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (upper_level_set_monotone_valuation_dimension_and_covering_bounds U h))

private lemma degree_limsup_nonneg (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) (ε : ℝ) : 0 ≤ degree_limsup_at_epsilon U φ ε := by
  by_cases hb : IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.submatrix_adjugate_row (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1))
  · refine le_limsup_of_frequently_le ?_ hb
    exact ((eventually_gt_atTop 0).mono fun s hs => by positivity).frequently
  · exact (Real.limsup_of_not_isBoundedUnder hb).ge

private lemma degree_limsup_monotone (l : entropy_admissibility) (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) {φ ψ : X → ℝ} (hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ)
    (ε ε' : ℝ) (h : ∀ᶠ s : ℝ in atTop, dim (U.submatrix_adjugate_row (s • (φ + ε • U.α))) ≤ dim (U.submatrix_adjugate_row (s • (ψ + ε' • U.α)))) :
    degree_limsup_at_epsilon U φ ε ≤ degree_limsup_at_epsilon U ψ ε' := by
  obtain ⟨C, hC⟩ := ((l.chart_growth_finiteness _ X U hU).2 _ (add_constant_valuation_dimension_and_covering_bounds l U hU hψ ε')).2.2.2.2
  refine limsup_le_limsup ?_ ?_ ⟨(n + 1).factorial * C, ?_⟩
  · filter_upwards [h, eventually_gt_atTop 0] with s hs hs0
    gcongr
  · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      ((eventually_gt_atTop 0).mono fun s hs => by positivity)
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (0 : ℝ) < s ^ (n + 1) := by positivity
    rw [div_le_iff₀ hs0, mul_assoc]
    gcongr
    exact hC s hs

private lemma degree_limsup_bdd_below (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) :
    BddBelow (range fun ε : Ioi (0 : ℝ) => degree_limsup_at_epsilon U φ ε) :=
  ⟨0, by rintro _ ⟨ε, rfl⟩; exact degree_limsup_nonneg U φ ε⟩

private lemma degree_le_limsup_at_epsilon (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) {ε : ℝ} (hε : 0 < ε) : U.atom_2 φ ≤ degree_limsup_at_epsilon U φ ε :=
  ciInf_le (degree_limsup_bdd_below U φ) ⟨ε, hε⟩

private lemma degree_ge_lower_bound (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) {a : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ degree_limsup_at_epsilon U φ ε) :
    a ≤ U.atom_2 φ :=
  le_ciInf fun ε => h ε ε.2

private lemma scaled_dim_bounded (l : entropy_admissibility) (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) {ψ : X → ℝ}
    (hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ) : ∃ B : ℝ, ∀ᶠ s : ℝ in atTop,
      0 ≤ ((n + 1).factorial * dim (U.submatrix_adjugate_row (s • ψ)) : ℝ) / s ^ (n + 1) ∧
      ((n + 1).factorial * dim (U.submatrix_adjugate_row (s • ψ)) : ℝ) / s ^ (n + 1) ≤ B := by
  obtain ⟨C, hC⟩ := ((l.chart_growth_finiteness _ X U hU).2 ψ hψ).2.2.2.2
  refine ⟨(n + 1).factorial * C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s ^ (n + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs0, mul_assoc]
  gcongr
  exact hC s hs

private lemma degree_limsup_scaling (l : entropy_admissibility) (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) {c : ℝ}
    (hc : 0 < c) (ε : ℝ) : degree_limsup_at_epsilon U (c • φ) ε = c ^ (n + 1) * degree_limsup_at_epsilon U φ (ε / c) := by
  set f : ℝ → ℝ := fun s => ((n + 1).factorial * dim (U.submatrix_adjugate_row (s • (φ + (ε / c) • U.α))) : ℝ) / s ^ (n + 1) with hf
  obtain ⟨B, hB⟩ := scaled_dim_bounded l U hU (add_constant_valuation_dimension_and_covering_bounds l U hU hφ (ε / c))
  have hB' : ∀ᶠ s : ℝ in atTop, 0 ≤ f (c * s) ∧ f (c * s) ≤ B :=
    (tendsto_id.const_mul_atTop hc).eventually hB
  have pow_le_house_pow : (0 : ℝ) < c ^ (n + 1) := by positivity
  have hcomp : degree_limsup_at_epsilon U φ (ε / c) = limsup (fun s => f (c * s)) atTop := by
    change limsup f atTop = limsup (f ∘ (OrderIso.mulLeft₀ c hc)) atTop
    rw [Filter.limsup_comp, OrderIso.map_atTop]
  have hg : c ^ (n + 1) * limsup (fun s => f (c * s)) atTop =
      OrderIso.mulLeft₀ (c ^ (n + 1)) pow_le_house_pow (limsup (fun s => f (c * s)) atTop) := rfl
  rw [hcomp, hg, OrderIso.limsup_apply _ (isBoundedUnder_of_eventually_le (hB'.mono fun s hs => hs.2))
    (isCoboundedUnder_le_of_eventually_le atTop (hB'.mono fun s hs => hs.1))
    (isBoundedUnder_of_eventually_le (a := c ^ (n + 1) * B) (hB'.mono fun s hs => by
      change c ^ (n + 1) * f (c * s) ≤ _
      exact mul_le_mul_of_nonneg_left hs.2 pow_le_house_pow.le))
    (isCoboundedUnder_le_of_eventually_le atTop (x := 0) (hB'.mono fun s hs => by
      change 0 ≤ c ^ (n + 1) * f (c * s)
      exact mul_nonneg pow_le_house_pow.le hs.1))]
  unfold degree_limsup_at_epsilon
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  change _ = c ^ (n + 1) * f (c * s)
  have h_sum_elim_eq_2 : s • (c • φ + ε • U.α) = (c * s) • (φ + (ε / c) • U.α) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hf, h_sum_elim_eq_2]
  dsimp only
  rw [mul_pow]
  field_simp

private lemma degree_scalar_mult (l : entropy_admissibility) (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) {c : ℝ}
    (hc : 0 < c) : U.atom_2 (c • φ) = c ^ (n + 1) * U.atom_2 φ := by
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) :=
    { toFun := fun ε => ⟨ε / c, div_pos ε.2 hc⟩
      invFun := fun ε => ⟨ε * c, mul_pos ε.2 hc⟩
      left_inv := fun ε => Subtype.ext (by simp [hc.ne'])
      right_inv := fun ε => Subtype.ext (by simp [hc.ne']) }
  rw [degree_as_infimum, degree_as_infimum, Real.mul_iInf_of_nonneg (by positivity),
    ← e.iInf_comp (g := fun ε : Ioi (0 : ℝ) => c ^ (n + 1) * degree_limsup_at_epsilon U φ ε)]
  refine iInf_congr fun ε => ?_
  rw [degree_limsup_scaling l U hU hφ hc ε]
  rfl

private lemma integral_continuity_perturbation (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) :
    Tendsto (fun ε : ℝ => U.atom_2 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.atom_2 φ)) := by
  have hshift : ∀ ε δ : ℝ, degree_limsup_at_epsilon U (φ + ε • U.α) δ = degree_limsup_at_epsilon U φ (ε + δ) := fun ε δ => by
    simp only [degree_limsup_at_epsilon, add_assoc, ← add_smul]
  have hle : ∀ ε > (0 : ℝ), U.atom_2 φ ≤ U.atom_2 (φ + ε • U.α) := fun ε hε =>
    degree_ge_lower_bound U _ fun δ hδ => (degree_le_limsup_at_epsilon U φ (add_pos hε hδ)).trans_eq (hshift ε δ).symm
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun ε hε => ha.trans_le (hle ε hε),
    fun b hb => ?_⟩
  rw [degree_as_infimum] at hb
  obtain ⟨⟨η, hη⟩, h_weight_bounded⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη)] with ε hε
  calc U.atom_2 (φ + ε • U.α) ≤ degree_limsup_at_epsilon U (φ + ε • U.α) (η - ε) := degree_le_limsup_at_epsilon U _ (sub_pos.2 hε.2)
    _ = degree_limsup_at_epsilon U φ η := by rw [hshift, add_sub_cancel]
    _ < b := h_weight_bounded

private lemma cover_has_partition_of_unity {m : ℕ} (U : structure_with_polynomial_data X m) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, mem_univ x, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩

private lemma dim_inequality_large_scale (l : entropy_admissibility) (bound_x_minus_y : dimension_bound_under_perturbation) (dim_bound_pullback : dimension_bound_under_pullback) (U : structure_with_polynomial_data X (n + 1))
    (hU : U.connected_branch_chart) {φ β : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) (hβ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation β) (h_final_4 : U.algebraic_independence_bounding β) {t : ℝ} (ht : 0 ≤ t)
    {ε ε' : ℝ} (h_eps_lt : ε < ε') : ∀ᶠ s : ℝ in atTop,
      dim (U.submatrix_adjugate_row (s • (φ + ε • U.α))) ≤ dim (U.submatrix_adjugate_row (s • ((φ + t • β) + ε' • U.α))) := by
  obtain ⟨k, hk, h, hh, kernel_nonzero⟩ := h_final_4
  have hS := hU.1
  have h_k_eq_beta : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((k : ℝ) • β) := Submodule.smul_mem _ _ hβ
  obtain ⟨c₀, hc₀⟩ := bound_x_minus_y (n + 1) X U ((k : ℝ) • β) hS h_k_eq_beta
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (c₀ / (ε' - ε)), eventually_ge_atTop 0] with s hs hs0
  have h_second_component_3 : (c₀ : ℝ) ≤ s * (ε' - ε) := (div_le_iff₀ (sub_pos.2 h_eps_lt)).1 hs
  set ψ : X → ℝ := s • (φ + ε • U.α)
  have hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ := Submodule.smul_mem _ _ (add_constant_valuation_dimension_and_covering_bounds l U hS hφ ε)
  set j : ℕ := ⌊s * t / k⌋₊
  have hst : 0 ≤ s * t / k := div_nonneg (mul_nonneg hs0 ht) h_k_pos.le
  have hj1 : (j : ℝ) ≤ s * t / k := Nat.floor_le hst
  have hj2 : s * t / k < j + 1 := Nat.lt_floor_add_one _
  have h1 := (dim_bound_pullback (n + 1) X X U id 1 ψ ((k : ℝ) • β) h j hU (cover_has_partition_of_unity U) hψ h_k_eq_beta hh kernel_nonzero).1
  set b : X → ℝ := ψ + (s * t) • β
  have hb : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation b := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hβ)
  have ht' : (j * k - s * t) / k ∈ Icc (-1 : ℝ) 1 := by
    rw [le_div_iff₀ h_k_pos] at hj1
    rw [div_lt_iff₀ h_k_pos] at hj2
    constructor
    · rw [le_div_iff₀ h_k_pos]; nlinarith
    · rw [div_le_iff₀ h_k_pos]; nlinarith
  have h2 := (hc₀ b hb _ ht').1
  have heq : b + ((j * k - s * t) / k) • ((k : ℝ) • β) = ψ + (j : ℝ) • ((k : ℝ) • β) := by
    ext x
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq] at h2
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (s • ((φ + t • β) + ε' • U.α)) :=
    Submodule.smul_mem _ _ (add_constant_valuation_dimension_and_covering_bounds l U hS (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) ε')
  refine h1.trans (h2.trans (dim_monotone_under_order l U hS h_cong_lift fun x => ?_))
  have hα := valuation_nonneg_on_module U x
  simp only [b, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma integral_monotone_perturbation (l : entropy_admissibility) (bound_x_minus_y : dimension_bound_under_perturbation) (dim_bound_pullback : dimension_bound_under_pullback) (U : structure_with_polynomial_data X (n + 1))
    (hU : U.connected_branch_chart) {φ β : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) (hβ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation β) (h_final_4 : U.algebraic_independence_bounding β) {t : ℝ} (ht : 0 ≤ t) :
    U.atom_2 φ ≤ U.atom_2 (φ + t • β) := by
  refine degree_ge_lower_bound U _ fun η hη => (degree_le_limsup_at_epsilon U φ (half_pos hη)).trans ?_
  exact degree_limsup_monotone l U hU.1 (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) _ _
    (dim_inequality_large_scale l bound_x_minus_y dim_bound_pullback U hU hφ hβ h_final_4 ht (half_lt_self hη))

private lemma indicator_preserves_integrability {m : ℕ} (U : structure_with_polynomial_data X m) {f : X → ℂ} (hf : U.monodromy_around_circle f) : U.monodromy_around_circle (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private lemma bounded_implies_positive {m : ℕ} (U : structure_with_polynomial_data X m) (hU : U.connected_branch_chart) {B : X → ℝ} (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : U.algebraic_independence_bounding B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨x, hx⟩ := hU.2.nonempty
  obtain ⟨i, hi⟩ : ∃ i, W i x ≠ 0 := by
    by_contra! h
    have := (hpos x hx).1
    simp [max_abs_value, squared_norm_sum_main_multivariable_approximation, h] at this
  refine ⟨1, one_pos, U.Ω.indicator (W i), ⟨indicator_preserves_integrability U (hW i).1, fun y hy => Set.indicator_of_notMem hy _,
    1, fun y hy => ?_⟩, fun h0 => hi ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, one_mul, (hpos y hy).2, Real.exp_log (hpos y hy).1]
    exact Finset.single_le_sum (f := fun j => ‖W j y‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

private lemma bound_monotone_increasing_hahn_series_coefficients_and_embeddings {m : ℕ} (U : structure_with_polynomial_data X m) (hU : U.connected_branch_chart) {φ : X → ℝ} (h : U.Le 0 φ) : U.algebraic_independence_bounding φ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx⟩ := hU.2.nonempty
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨indicator_preserves_integrability U fun O σ _ => differentiableOn_const 1,
    fun y hy => Set.indicator_of_notMem hy _, Real.exp C, fun y hy => ?_⟩, fun h0 => ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, Pi.one_apply, norm_one, one_pow, ← Real.exp_add]
    exact Real.one_le_exp (by have := hC y hy; simp only [Pi.zero_apply] at this; linarith)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

omit [TopologicalSpace X] in
private lemma nonzero_dim_implies_nonzero_element {A : Set (X → ℂ)} (h : dim A ≠ 0) : ∃ f ∈ A, f ≠ 0 := by
  by_contra! h'
  exact h (by rw [dim, Submodule.span_eq_bot.2 h', finrank_bot])

private lemma positive_integral_plus_alpha_positive (valuation_dim_covering_bounds : multiplicity_characterization) (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) (frame_derivative_formula : 0 < U.atom_2 φ) {ε : ℝ} (hε : 0 < ε) : U.algebraic_independence_bounding (φ + ε • U.α) := by
  obtain ⟨k, hk, from_membership⟩ := (((valuation_dim_covering_bounds n X U φ (U.atom_2 φ / 2) hU hφ).2 (half_lt_self frame_derivative_formula) ε hε).and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero⟩ := nonzero_dim_implies_nonzero_element fun h0 => by
    rw [h0] at hk
    have : 0 < U.atom_2 φ / 2 * (k : ℝ) ^ (n + 1) := mul_pos (half_pos frame_derivative_formula) (pow_pos (by exact_mod_cast from_membership) _)
    simp at hk
    linarith
  exact ⟨k, from_membership, f, hf, rational_in_zmultiples_implies_zero⟩

private lemma scaled_positive_plus_alpha_positive (l : entropy_admissibility) (bound_x_minus_y : dimension_bound_under_perturbation) {m : ℕ} (U : structure_with_polynomial_data X m) (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) {c : ℝ} (hc : 0 < c) (he : U.algebraic_independence_bounding φ) {ε : ℝ} (hε : 0 < ε) : U.algebraic_independence_bounding (c • φ + ε • U.α) := by
  obtain ⟨k, hk, h, ⟨non_splitting_chain, hz, C, hC⟩, h0⟩ := he
  have hα : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span (l.weakly_differentiable_of_norm_bounded m X U hU).2.2.2.2.2.2.1
  have hχ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
  obtain ⟨c₀, hc₀⟩ := bound_x_minus_y m X U ((k : ℝ) • φ) hU hχ
  set k' : ℕ := ⌈(c₀ : ℝ) / ε⌉₊ + 1 with hk'
  set j : ℕ := ⌊(k' : ℝ) * c / k⌋₊
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast hk
  have h_c0_le_k_eps : (c₀ : ℝ) ≤ k' * ε := by
    rw [← div_le_iff₀ hε, hk']
    push_cast
    linarith [Nat.le_ceil ((c₀ : ℝ) / ε)]
  have hj₁ : (j : ℝ) ≤ k' * c / k := Nat.floor_le (by positivity)
  have hj₂ : (k' : ℝ) * c / k < j + 1 := Nat.lt_floor_add_one _
  set t : ℝ := (j + 1) - k' * c / k
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set ψ : X → ℝ := (k' : ℝ) • (c • φ + ε • U.α) - (c₀ : ℝ) • U.α
  have hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ := Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hα))) (Submodule.smul_mem _ _ hα)
  have h_tendsto : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (ψ + t • (k : ℝ) • φ) := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hχ)
  have complex_sign_to_zmod2 : ∀ y, (ψ + t • (k : ℝ) • φ) y = ((j + 1) * k) * φ y + (k' * ε - c₀) * U.α y := fun y => by
    simp only [ψ, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hg : (fun y => h y ^ (j + 1)) ∈ U.bounded_function_subalgebra (ψ + t • (k : ℝ) • φ) := by
    refine ⟨fun O σ hσ => (non_splitting_chain O σ hσ).pow (j + 1), fun y hy => by simp [hz y hy], max C 0 ^ (j + 1),
      fun y hy => ?_⟩
    have h1 : ‖h y‖ ^ 2 ≤ max C 0 * Real.exp (k * φ y) :=
      (hC y hy).trans (by simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact le_max_left _ _)
    rw [complex_sign_to_zmod2, norm_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
    calc (‖h y‖ ^ 2) ^ (j + 1) ≤ (max C 0 * Real.exp (k * φ y)) ^ (j + 1) := by gcongr
      _ = max C 0 ^ (j + 1) * Real.exp ((j + 1) * k * φ y) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        gcongr
        have := valuation_nonneg_on_module U y
        nlinarith
  have hfin := ((l.chart_growth_finiteness m X U hU).2 _ h_tendsto).2.1
  have hpos : 0 < dim (U.bounded_function_subalgebra (ψ + t • (k : ℝ) • φ)) := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, Submodule.subset_span hg⟩, fun h' => h0 (funext fun y => by
      have := congrFun (congrArg Subtype.val h') y
      simpa using this)⟩
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero⟩ := nonzero_dim_implies_nonzero_element
    (((hc₀ ψ hψ t ht).2.trans_lt' hpos).ne' : dim (U.bounded_function_subalgebra (ψ + (c₀ : ℝ) • U.α)) ≠ 0)
  refine ⟨k', Nat.succ_pos _, f, ?_, rational_in_zmultiples_implies_zero⟩
  simpa [ψ] using hf

private lemma perturbed_divisor_existence (l : entropy_admissibility) {m : ℕ} (U : structure_with_polynomial_data X m) (hU : U.connected_branch_chart) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) :
    ∃ c : ℕ, U.algebraic_independence_bounding ((c : ℝ) • U.α - φ) := by
  have infimum_related_value := l.weakly_differentiable_of_norm_bounded m X U hU.1
  obtain ⟨a, C, hC⟩ := (infimum_related_value.2.2.2.2.2.2.2.2 φ hφ).2
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hΔ : ∀ y ∈ U.Ω, 0 < ‖MvPolynomial.eval (U.p y) U.Δ‖ := fun y hy => norm_pos_iff.2 (hU.1.2.1 y hy)
  have non_splitting_chain : U.monodromy_around_circle fun y => MvPolynomial.eval (U.p y) U.Δ ^ a := fun O σ hσ => ((infimum_related_value.1 U.Δ).1 O σ hσ).pow a
  refine ⟨a * (U.Δ.totalDegree + 1), 2, two_pos, U.Ω.indicator fun y => MvPolynomial.eval (U.p y) U.Δ ^ a,
    ⟨indicator_preserves_integrability U non_splitting_chain, fun y hy => Set.indicator_of_notMem hy _, Real.exp (2 * C), fun y hy => ?_⟩, fun h0 => ?_⟩
  · have hle := hC y hy
    rw [Set.indicator_of_mem hy, norm_pow, ← pow_mul, ← Real.exp_add,
      ← Real.exp_log (pow_pos (hΔ y hy) (a * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hle ⊢
    push_cast at hle ⊢
    nlinarith
  · have := congrFun h0 x
    simp only [Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact hU.1.2.1 x hx (pow_eq_zero_iff'.1 this).1

theorem main_theorem_box_twist_dimension_holds : implication_to_valuation_dimension_and_covering_bounds_3 := by
  intro l bound_x_minus_y dim_bound_pullback valuation_dim_covering_bounds n X _ U φ hU hφ
  exact ⟨degree_ge_lower_bound U φ fun ε hε => degree_limsup_nonneg U φ ε, fun c hc => degree_scalar_mult l U hU.1 hφ hc,
    integral_continuity_perturbation U φ, fun β hβ h_final_4 t ht => integral_monotone_perturbation l bound_x_minus_y dim_bound_pullback U hU hφ hβ h_final_4 ht,
    fun B hB => bounded_implies_positive U hU hB, bound_monotone_increasing_hahn_series_coefficients_and_embeddings U hU, fun frame_derivative_formula ε hε => positive_integral_plus_alpha_positive valuation_dim_covering_bounds U hU.1 hφ frame_derivative_formula hε,
    fun c hc he ε hε => scaled_positive_plus_alpha_positive l bound_x_minus_y U hU.1 hφ hc he hε, perturbed_divisor_existence l U hU hφ⟩

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
