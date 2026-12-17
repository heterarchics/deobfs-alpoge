import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)


namespace local_bounded_weighted_spaces

variable {X : Type} {n : ℕ}

theorem nonnegativity_of_norm_bound {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_le_sum_sq_norm_local_bounded_weighted_spaces {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem analytic_on_congr [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f g : X → ℂ}
    (hfg : ∀ x ∈ U.Ω, f x = g x) (hf : U.monodromy_around_circle f) :
    U.monodromy_around_circle g := by
  intro O σ hσ
  refine (hf O σ hσ).congr ?_
  intro ξ hξ
  exact (hfg _ (hσ.2.2 ξ hξ).1).symm

theorem analytic_on_mul [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f g : X → ℂ} (hf : U.monodromy_around_circle f)
    (hg : U.monodromy_around_circle g) : U.monodromy_around_circle (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem analytic_on_const [TopologicalSpace X] (U : structure_with_polynomial_data X n) (c : ℂ) : U.monodromy_around_circle fun _ => c :=
  fun _ _ _ => differentiableOn_const c

def analytic_valuation_subring [TopologicalSpace X] (U : structure_with_polynomial_data X n) : Submodule ℂ (X → ℂ) where
  carrier := {f | U.monodromy_around_circle f ∧ ∀ x ∉ U.Ω, f x = 0}
  add_mem' := fun {f g} hf hg =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).add (hg.1 O σ hσ), fun x hx => by
      simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).const_smul c, fun x hx => by simp [hf.2 x hx]⟩

theorem fiber_integral_congr (U : structure_with_polynomial_data X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.top_val g = U.top_val g' := by
  unfold structure_with_polynomial_data.top_val
  congr 1
  funext ξ
  exact tsum_congr fun x => h x x.2.1

theorem integral_monotone_in_g (U : structure_with_polynomial_data X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.top_val g ≤ U.top_val g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x x.2.1

theorem integral_smul_left (U : structure_with_polynomial_data X n) (c : ℝ≥0∞) (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.top_val (fun x => c * g x) = c * U.top_val g := by
  unfold structure_with_polynomial_data.top_val
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem integral_congr_on_domain [TopologicalSpace X] (U : structure_with_polynomial_data X n) {w w' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, w x = w' x) :
    U.degree_submodule w = U.degree_submodule w' := by
  ext f
  simp only [structure_with_polynomial_data.degree_submodule, Set.mem_ofPred_eq]
  rw [fiber_integral_congr U (g' := fun x => ‖f x‖ₑ ^ 2 * w' x) (fun x hx => by rw [h x hx])]

theorem norm_sq_mul_exp_ofReal (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem integral_weight_exp_formula {ι : Type} [Fintype ι] (V : structure_with_polynomial_data X n) (W : ι → X → ℂ) (B : X → ℝ)
    (k : ℕ) (x : X)    (hpos : 0 < max_abs_value W x) (hB : B x = Real.log (max_abs_value W x)) :
    V.integrand W 1 k x = ENNReal.ofReal (Real.exp (-(B + (k : ℝ) • V.α) x)) := by
  have ht : 0 < 1 + squared_norm_sum_main_multivariable_approximation (V.p x) := by linarith [nonnegativity_of_norm_bound (V.p x)]
  simp only [structure_with_polynomial_data.integrand, Pi.add_apply, Pi.smul_apply, smul_eq_mul, structure_with_polynomial_data.α, hB]
  rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos hpos, ← Real.log_pow, ← Real.log_mul
    hpos.ne' (pow_pos ht k).ne', Real.exp_neg, Real.exp_log (mul_pos hpos (pow_pos ht k)), mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]

variable [TopologicalSpace X]

theorem mul_mem_weighted_space (U : structure_with_polynomial_data X n) {h g : X → ℂ} {φ : X → ℝ} (hh : U.monodromy_around_circle h)
    (hle : ∀ x ∈ U.Ω, ‖h x‖ ^ 2 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x)) (hg : g ∈ U.submatrix_adjugate_row φ) :
    h * g ∈ U.submatrix_adjugate_row (φ + U.α) := by
  obtain ⟨hgh, hg0, hgm⟩ := hg
  refine ⟨analytic_on_mul U hh hgh, fun x hx => by simp [hg0 x hx],
    lt_of_le_of_lt (integral_monotone_in_g U fun x hx => ?_) hgm⟩
  have hpos : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by linarith [nonnegativity_of_norm_bound (U.p x)]
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [norm_sq_mul_exp_ofReal, norm_sq_mul_exp_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), structure_with_polynomial_data.α, Real.exp_log hpos]
    ring
  rw [e, norm_mul, mul_pow]
  calc ‖h x‖ ^ 2 * ‖g x‖ ^ 2 * (Real.exp (-φ x) / (1 + squared_norm_sum_main_multivariable_approximation (U.p x)))
      = (‖h x‖ ^ 2 / (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) * (‖g x‖ ^ 2 * Real.exp (-φ x)) := by ring
    _ ≤ 1 * (‖g x‖ ^ 2 * Real.exp (-φ x)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (hle x hx) hpos.le) (by positivity)
    _ = ‖g x‖ ^ 2 * Real.exp (-φ x) := one_mul _

theorem V_smoothness_of_coordinate (l : entropy_admissibility) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) (i : Fin n) :
    U.monodromy_around_circle fun x => U.p x i := by
  have := ((l.weakly_differentiable_of_norm_bounded n X U hU).1 (MvPolynomial.X i)).1
  simpa using this

theorem weight_shift_by_constant (l : entropy_admissibility) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {B : X → ℝ} (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B)
    (c : ℝ) :
    U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (B + c • U.α) :=
  Submodule.add_mem _ (Submodule.subset_span hB)
    (Submodule.smul_mem _ c (Submodule.subset_span (l.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.2.1))

theorem weight_continuous_on (l : entropy_admissibility) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) :
    ContinuousOn φ U.Ω :=
  ((l.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.2.2.2 φ hφ).1

theorem norm_sq_times_exp_continuous (l : entropy_admissibility) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {f : X → ℂ} (hf : U.monodromy_around_circle f)
    {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun x => ‖f x‖ ^ 2 * Real.exp (-φ x)) U.Ω :=
  ((((l.lintegral_tsum_ite_eq_change_of_vars n X U hU).2.2.2.2.2.1 f hf).norm).pow 2).mul
    (Real.continuous_exp.comp_continuousOn hφ.neg)

theorem weighted_space_is_span (l : entropy_admissibility) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) :
    (Submodule.span ℂ (U.submatrix_adjugate_row φ) : Set (X → ℂ)) = U.submatrix_adjugate_row φ :=
  (l.mass n X U hU).2.1 _ (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (weight_continuous_on l U hU hφ).neg))

theorem mem_weighted_space_iff_span (l : entropy_admissibility) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) (f : X → ℂ) :
    f ∈ Submodule.span ℂ (U.submatrix_adjugate_row φ) ↔ f ∈ U.submatrix_adjugate_row φ := by
  rw [← SetLike.mem_coe, weighted_space_is_span l U hU hφ]

theorem reindex_exponential_sum_approximate_solution (l : entropy_admissibility) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {ι : Type} (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i, ContinuousOn (F i) U.Ω) :
    U.top_val (fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) =
      ∑ i ∈ s, U.top_val fun x => ENNReal.ofReal (F i x) := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (l.mass n X U hU).1.2.2.2
  have hm : ∀ i, Measurable (U.Ω.domRestrict fun x => ENNReal.ofReal (F i x)) := fun i =>
    (continuousOn_iff_continuous_domRestrict.1
      (ENNReal.continuous_ofReal.comp_continuousOn (hF i))).measurable
  have hms : Measurable (U.Ω.domRestrict fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) := by
    have := Finset.measurable_sum s (fun i _ => hm i)
    convert this using 1
    funext x
    simp [Set.domRestrict_apply]
  rw [(hμ _ hms).2]
  simp only [fun i => (hμ _ (hm i)).2]
  exact lintegral_finsetSum s fun i _ => hm i

theorem division_by_coordinate_in_weighted_space (l : entropy_admissibility) (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ)
    {g : X → ℂ} (hg : U.monodromy_around_circle g) (hg0 : ∀ x ∉ U.Ω, g x = 0) (h1 : g ∈ U.submatrix_adjugate_row (φ + U.α))
    (hp : ∀ i, (fun x => U.p x i * g x) ∈ U.submatrix_adjugate_row (φ + U.α)) : g ∈ U.submatrix_adjugate_row φ := by
  refine ⟨hg, hg0, ?_⟩
  have hα : ContinuousOn (φ + U.α) U.Ω := weight_continuous_on l U hU
    (Submodule.add_mem _ hφ (Submodule.subset_span (l.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.2.1))
  let F : Option (Fin n) → X → ℝ := fun i x =>
    ‖Option.elim i (g x) (fun j => U.p x j * g x)‖ ^ 2 * Real.exp (-(φ + U.α) x)
  have hF : ∀ i, ContinuousOn (F i) U.Ω := by
    intro i
    cases i with
    | none => exact norm_sq_times_exp_continuous l U hU hg hα
    | some j => exact norm_sq_times_exp_continuous l U hU (analytic_on_mul U (V_smoothness_of_coordinate l U hU j) hg) hα
  have heq : U.top_val (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.top_val (fun x => ∑ i ∈ Finset.univ, ENNReal.ofReal (F i x)) := by
    congr 1
    funext x
    have hpos : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by linarith [nonnegativity_of_norm_bound (U.p x)]
    rw [norm_sq_mul_exp_ofReal, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1
    have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), structure_with_polynomial_data.α, Real.exp_log hpos]
      ring
    have hs : ∑ j, ‖U.p x j‖ ^ 2 = squared_norm_sum_main_multivariable_approximation (U.p x) := rfl
    simp only [F, Fintype.sum_option, Option.elim_none, Option.elim_some, norm_mul, mul_pow,
      Pi.add_apply, e]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs]
    field_simp
  rw [heq, reindex_exponential_sum_approximate_solution l U hU _ F hF]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  cases i with
  | none => exact lt_of_eq_of_lt (congrArg U.top_val (funext fun x => (norm_sq_mul_exp_ofReal _ _).symm)) h1.2.2
  | some j =>
    exact lt_of_eq_of_lt (congrArg U.top_val (funext fun x => (norm_sq_mul_exp_ofReal _ _).symm)) (hp j).2.2

theorem slice_indicator_weighted_membership (l : entropy_admissibility) (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) (a : lifting_data_valuation_ring_axioms (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (m : ℕ) {F : X → ℂ}
    (hF : F ∈ U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α))
    (top_val_eq : (U.slice a).top_val (fun x => ‖F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x))) < ⊤) :
    (U.slice a).Ω.indicator F ∈ (U.slice a).submatrix_adjugate_row (B + (m : ℝ) • (U.slice a).α) := by
  have h_smooth_number_bound := (l.slice n X U hU).2 a ha
  refine ⟨analytic_on_congr _ (fun x hx => (Set.indicator_of_mem hx F).symm) (h_smooth_number_bound.2.2.1 F hF.1),
    fun x hx => Set.indicator_of_notMem hx F, ?_⟩
  obtain ⟨C, hC⟩ := h_smooth_number_bound.2.2.2.2.2.1
  refine lt_of_le_of_lt (integral_monotone_in_g _ (g' := fun x => ENNReal.ofReal (Real.exp ((m + 1) * C)) *
    (‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
      ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x)))) fun x hx => ?_) ?_
  · rw [Set.indicator_of_mem hx, norm_sq_mul_exp_ofReal]
    have inverse_complexity_factor : ENNReal.ofReal (Real.exp ((m + 1) * C) * ((‖F x‖ ^ 2 *
        Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) * (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x)))) =
        ENNReal.ofReal (Real.exp ((m + 1) * C)) * (‖F x‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
            ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), norm_sq_mul_exp_ofReal]
    rw [← inverse_complexity_factor]
    apply ENNReal.ofReal_le_ofReal
    have hc_quotient := hC x hx
    have ht : 0 < 1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x) := by linarith [nonnegativity_of_norm_bound ((U.slice a).p x)]
    have C_times_plus_T_pow : 1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x) = Real.exp ((U.slice a).α x) := (Real.exp_log ht).symm
    rw [C_times_plus_T_pow]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    have exp_nilpotent_intertiner : Real.exp (-(B x + m * (U.slice a).α x)) ≤ Real.exp (((m : ℝ) + 1) * C +
        (-(B x + ((m : ℝ) + 1) * U.α x) + (U.slice a).α x)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hc_quotient (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    rw [Real.exp_add, Real.exp_add] at exp_nilpotent_intertiner
    calc _ ≤ ‖F x‖ ^ 2 * (Real.exp (((m : ℝ) + 1) * C) *
          (Real.exp (-(B x + ((m : ℝ) + 1) * U.α x)) * Real.exp ((U.slice a).α x))) :=
        mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (by positivity)
      _ = _ := by ring
  · rw [integral_smul_left _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top top_val_eq

theorem slice_extension_to_full_space (ext : structure_embedding) (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) (a : lifting_data_valuation_ring_axioms (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {r : ℕ} (W : Fin r → X → ℂ) (h_int_structure : ∀ i, U.polynomial_growth_holomorphic (W i))
    {B : X → ℝ} (hW : ∀ x ∈ U.Ω, 0 < max_abs_value W x ∧ B x = Real.log (max_abs_value W x)) (m : ℕ)
    (hm : 1 ≤ m)
    {f : X → ℂ} (hf : f ∈ (U.slice a).submatrix_adjugate_row (B + (m : ℝ) • (U.slice a).α)) :
    ∃ F ∈ U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α), (U.slice a).Ω.indicator F = f := by
  obtain ⟨C, hC⟩ := ext n
  have hf' : f ∈ (U.slice a).degree_submodule ((U.slice a).integrand W 1 m) := by
    rw [integral_congr_on_domain (U.slice a)
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + (m : ℝ) • (U.slice a).α) x)))
      (fun x hx => integral_weight_exp_formula _ W B m x (hW x hx.1).1 (hW x hx.1).2)]
    exact hf
  obtain ⟨F, hF, q_exists, -⟩ := hC X U a (Fin r) W 1 m hU ha (fun i => (h_int_structure i).1)
    zero_le_one hm f hf'
  refine ⟨F, ?_, ?_⟩
  · rw [integral_congr_on_domain U
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)))
      (fun x hx => integral_weight_exp_formula _ W B (m + 1) x (hW x hx).1 (hW x hx).2)] at hF
    exact hF
  · funext x
    by_cases hx : x ∈ (U.slice a).Ω
    · rw [Set.indicator_of_mem hx, q_exists hx]
    · rw [Set.indicator_of_notMem hx, hf.2.1 x hx]

theorem mv_polynomial_eval_homogeneous_scaling {σ : Type} {P : MvPolynomial σ ℂ} {e : ℕ} (hP : P.IsHomogeneous e)
    (t : ℂ) (u : σ → ℂ) : MvPolynomial.eval (t • u) P = t ^ e * MvPolynomial.eval u P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem nonzero_poly_ae_nonzero_eval (l : entropy_admissibility) (k : ℕ) (Q : MvPolynomial (Fin k) ℂ) (hQ : Q ≠ 0) :
    ∀ᵐ a : lifting_data_valuation_ring_axioms k, MvPolynomial.eval a Q ≠ 0 := by
  let T : structure_with_polynomial_data (lifting_data_valuation_ring_axioms k) k := ⟨Set.univ, id, 1⟩
  have hcov : IsCoveringMapOn (T.Ω.domRestrict T.p) {ξ | MvPolynomial.eval ξ T.Δ ≠ 0} := by
    have h : T.Ω.domRestrict T.p = Homeomorph.Set.univ (lifting_data_valuation_ring_axioms k) := by
      funext x
      rfl
    rw [h]
    exact (Homeomorph.Set.univ (lifting_data_valuation_ring_axioms k)).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => (Set.finite_singleton x).preimage (Homeomorph.injective _).injOn)
      (Homeomorph.isLocalHomeomorph _).isLocalHomeomorphOn
  have hT : T.valid_branch_chart := ⟨one_ne_zero, fun x _ => by simp [T], hcov,
    fun ξ => (Set.finite_singleton ξ).subset fun x hx => hx.2⟩
  have non_splitting_chain : T.monodromy_around_circle fun a => MvPolynomial.eval a Q := ((l.weakly_differentiable_of_norm_bounded k _ T hT).1 Q).1
  have kernel_nonzero : ∃ x ∈ T.Ω, MvPolynomial.eval x Q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x trivial)
  have := ((l.lintegral_tsum_ite_eq_change_of_vars k _ T hT).2.2.2.2.2.2.1 isPreconnected_univ _ non_splitting_chain kernel_nonzero).2
  rw [MeasureTheory.ae_iff]
  convert this using 2
  ext a
  simp [T]

def wt {k : ℕ} (a : lifting_data_valuation_ring_axioms (k + 1)) : Option (Fin (k + 1)) → ℂ :=
  fun v => Option.elim v (-a 0) fun j => if j = 0 then 1 else -a j

def wt_poly {k : ℕ} : Option (Fin (k + 1)) → MvPolynomial (Fin (k + 1)) ℂ :=
  fun v => Option.elim v (-MvPolynomial.X 0) fun j => if j = 0 then 1 else -MvPolynomial.X j

theorem eval_wt_poly_eq_wt {k : ℕ} (a : lifting_data_valuation_ring_axioms (k + 1)) (v : Option (Fin (k + 1))) :
    MvPolynomial.eval a (wt_poly v) = wt a v := by
  cases v with
  | none => simp [wt_poly, wt]
  | some j => by_cases hj : j = 0 <;> simp [wt_poly, wt, hj]

theorem aeval_wt_poly_eq_eval_wt {k : ℕ} (P : MvPolynomial (Option (Fin (k + 1))) ℂ) (a : lifting_data_valuation_ring_axioms (k + 1)) :
    MvPolynomial.eval a (MvPolynomial.aeval wt_poly P) = MvPolynomial.eval (wt a) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [eval_wt_poly_eq_wt]

theorem homogeneous_nonzero_aeval_ne_zero {k : ℕ} {P : MvPolynomial (Option (Fin (k + 1))) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) (hP0 : P ≠ 0) : MvPolynomial.aeval wt_poly P ≠ 0 := by
  intro hQ
  have hz : ∀ a, MvPolynomial.eval (wt a) P = 0 := fun a => by
    rw [← aeval_wt_poly_eq_eval_wt, hQ, map_zero]
  apply hP0
  have h2 : MvPolynomial.X (some 0) * P = 0 := MvPolynomial.funext fun v => by
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases ht : v (some 0) = 0
    · simp [ht]
    · let a : lifting_data_valuation_ring_axioms (k + 1) := fun j =>
        if j = 0 then -(v none) / v (some 0) else -(v (some j)) / v (some 0)
      have frame_derivative_formula : v = v (some 0) • wt a := by
        funext w
        cases w with
        | none =>
          simp only [wt, a, Option.elim_none, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          field_simp
        | some j =>
          by_cases hj : j = 0
          · subst hj
            simp [wt]
          · simp only [wt, a, Option.elim_some, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            field_simp
      have : MvPolynomial.eval v P = 0 := by
        rw [frame_derivative_formula, mv_polynomial_eval_homogeneous_scaling hP, hz, mul_zero]
      rw [this, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left (MvPolynomial.X_ne_zero _)

def W_x_T_l (U : structure_with_polynomial_data X (n + 1)) : Option (Fin (n + 1)) → X → ℂ :=
  fun v => Option.elim v 1 fun j x => U.p x j

theorem extended_U_property (l : entropy_admissibility) (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) (i : Option (Fin (n + 1))) :
    U.monodromy_around_circle (W_x_T_l U i) := by
  cases i with
  | none => exact analytic_on_const U 1
  | some j => exact V_smoothness_of_coordinate l U hU j

omit [TopologicalSpace X] in
theorem extended_U_norm_bound (U : structure_with_polynomial_data X (n + 1)) (i : Option (Fin (n + 1))) (x : X) :
    ‖W_x_T_l U i x‖ ^ 2 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by
  cases i with
  | none => simp [W_x_T_l, nonnegativity_of_norm_bound (U.p x)]
  | some j => simp only [W_x_T_l, Option.elim_some]; linarith [norm_sq_le_sum_sq_norm_local_bounded_weighted_spaces (U.p x) j]

omit [TopologicalSpace X] in
theorem sum_wt_smul_extended_U (U : structure_with_polynomial_data X (n + 1)) (a : lifting_data_valuation_ring_axioms (n + 1)) :
    (∑ i, wt a i • W_x_T_l U i) = U.submodule_2 a := by
  funext x
  simp [Finset.sum_apply, Fintype.sum_option, Fin.sum_univ_succ, W_x_T_l, wt, structure_with_polynomial_data.submodule_2,
    Fin.succ_ne_zero]
  ring

omit [TopologicalSpace X] in
theorem vanishes_on_slice (U : structure_with_polynomial_data X (n + 1)) (a : lifting_data_valuation_ring_axioms (n + 1)) {x : X} (hx : x ∈ (U.slice a).Ω) :
    U.submodule_2 a x = 0 :=
  sub_eq_zero.2 hx.2

end local_bounded_weighted_spaces

theorem local_bounded_weighted_spaces : cond_implication_e_prop := by
  intro l ext sat div smul_2 complex_quotient_or_lhopital n X _ U B m hU hB hm
  have hBf : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B := hB
  obtain ⟨r, W, h_int_structure, hW⟩ := hB
  have t1 := local_bounded_weighted_spaces.weight_shift_by_constant l U hU hBf ((m + 1 : ℕ) : ℝ)
  have t0 := local_bounded_weighted_spaces.weight_shift_by_constant l U hU hBf (m : ℝ)
  have h_finite_dim := (l.chart_growth_finiteness (n + 1) X U hU).2
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α))) :=
    (h_finite_dim _ t1).1
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.submatrix_adjugate_row (B + (m : ℝ) • U.α))) := (h_finite_dim _ t0).1
  obtain ⟨χ, hχ, h_quotient_bound⟩ := complex_quotient_or_lhopital n X U (B + ((m + 1 : ℕ) : ℝ) • U.α) hU t1
  have reduce_polynomial_identity_to_S : ∀ k : ℕ,
      B + ((m + (k + 1) : ℕ) : ℝ) • U.α = (B + ((m + k : ℕ) : ℝ) • U.α) + U.α := by
    intro k
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have joint_vanishing_ideal : ∀ k : ℕ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (B + ((m + k : ℕ) : ℝ) • U.α) := fun k =>
    local_bounded_weighted_spaces.weight_shift_by_constant l U hU hBf _
  obtain ⟨P, e, hP0, h_nonvanishing_17, sup_tangent_det_pos⟩ := sat (X → ℂ) (Option (Fin (n + 1))) (local_bounded_weighted_spaces.W_x_T_l U)
    (local_bounded_weighted_spaces.analytic_valuation_subring U) (Submodule.span ℂ (U.bounded_function_subalgebra χ))
    (fun k => Submodule.span ℂ (U.submatrix_adjugate_row (B + ((m + k : ℕ) : ℝ) • U.α)))
    (fun i g hg => ⟨local_bounded_weighted_spaces.analytic_on_mul U (local_bounded_weighted_spaces.extended_U_property l U hU i) hg.1,
      fun x hx => by simp [hg.2 x hx]⟩)
    (fun k i g hg => by
      have hg' := (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU (joint_vanishing_ideal k) g).1 hg
      refine (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU (joint_vanishing_ideal (k + 1)) _).2 ?_
      rw [reduce_polynomial_identity_to_S k]
      exact local_bounded_weighted_spaces.mul_mem_weighted_space U (local_bounded_weighted_spaces.extended_U_property l U hU i)
        (fun x _ => local_bounded_weighted_spaces.extended_U_norm_bound U i x) hg')
    (fun k g hg hi => by
      refine (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU (joint_vanishing_ideal k) g).2 ?_
      have hi' : ∀ i,
          local_bounded_weighted_spaces.W_x_T_l U i * g ∈ U.submatrix_adjugate_row ((B + ((m + k : ℕ) : ℝ) • U.α) + U.α) :=
        fun i => by
          rw [← reduce_polynomial_identity_to_S k]
          exact (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU (joint_vanishing_ideal (k + 1)) _).1 (hi i)
      have h1 := hi' none
      simp only [local_bounded_weighted_spaces.W_x_T_l, Option.elim_none, one_mul] at h1
      exact local_bounded_weighted_spaces.division_by_coordinate_in_weighted_space l U hU (joint_vanishing_ideal k) hg.1 hg.2 h1 (fun j => hi' (some j)))
    (Submodule.span_le.2 fun f hf => ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (h_finite_dim χ hχ).2.1)
  let b := Module.finBasis ℂ (Submodule.span ℂ (U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α)))
  have adjoin_membership : ∀ j, (b j : X → ℂ) ∈ U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α) := fun j =>
    (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU t1 _).1 (b j).2
  have h_ae_valuation_ring : ∀ᵐ a : lifting_data_valuation_ring_axioms (n + 1), ∀ j,
      (U.slice a).top_val (fun x => ‖(b j : X → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x))) < ⊤ := by
    refine ae_all_iff.2 fun j => smul_2 n X U _ hU ?_ (adjoin_membership j).2.2
    exact (ENNReal.continuous_ofReal.comp_continuousOn (local_bounded_weighted_spaces.norm_sq_times_exp_continuous l U hU
      (adjoin_membership j).1 (local_bounded_weighted_spaces.weight_continuous_on l U hU t1))).congr
      fun x _ => local_bounded_weighted_spaces.norm_sq_mul_exp_ofReal _ _
  have eval_ne_zero_2 : ∀ᵐ a : lifting_data_valuation_ring_axioms (n + 1), MvPolynomial.eval (local_bounded_weighted_spaces.wt a) P ≠ 0 := by
    filter_upwards [local_bounded_weighted_spaces.nonzero_poly_ae_nonzero_eval l (n + 1) _ (local_bounded_weighted_spaces.homogeneous_nonzero_aeval_ne_zero h_nonvanishing_17 hP0)]
      with a ha
    rwa [local_bounded_weighted_spaces.aeval_wt_poly_eq_eval_wt] at ha
  filter_upwards [(l.slice n X U hU).1, h_ae_valuation_ring, eval_ne_zero_2] with a ha top_val_eq hPa
  have h_smooth_number_bound := (l.slice n X U hU).2 a ha
  have tsum_power_series := local_bounded_weighted_spaces.weight_shift_by_constant l (U.slice a) h_smooth_number_bound.1 (h_smooth_number_bound.2.2.2.2.1 B hBf) (m : ℝ)
  let r₀ : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f => (U.slice a).Ω.indicator f
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx] }
  let r' := r₀.comp (Submodule.span ℂ (U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α))).subtype
  have hrange : LinearMap.range r' =
      Submodule.span ℂ ((U.slice a).submatrix_adjugate_row (B + (m : ℝ) • (U.slice a).α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show r₀ (v : X → ℂ) ∈ _
      rw [← b.sum_repr v, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, map_smul]
      refine Submodule.smul_mem _ _ ((local_bounded_weighted_spaces.mem_weighted_space_iff_span l _ h_smooth_number_bound.1 tsum_power_series _).2 ?_)
      exact local_bounded_weighted_spaces.slice_indicator_weighted_membership l U hU a ha m (adjoin_membership j) (top_val_eq j)
    · intro f hf
      obtain ⟨F, hF, hFf⟩ := local_bounded_weighted_spaces.slice_extension_to_full_space ext U hU a ha W h_int_structure hW m hm
        ((local_bounded_weighted_spaces.mem_weighted_space_iff_span l _ h_smooth_number_bound.1 tsum_power_series f).1 hf)
      exact ⟨⟨F, (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU t1 F).2 hF⟩, hFf⟩
  have height_zero_one_bound : B + ((m + 1 : ℕ) : ℝ) • U.α = (B + (m : ℝ) • U.α) + U.α := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  let μ₀ := LinearMap.mulLeft ℂ (U.submodule_2 a)
  have h_is_integral_16 : ∀ g : Submodule.span ℂ (U.submatrix_adjugate_row (B + (m : ℝ) • U.α)),
      (μ₀.comp (Submodule.span ℂ (U.submatrix_adjugate_row (B + (m : ℝ) • U.α))).subtype) g ∈
        Submodule.span ℂ (U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α)) := by
    intro g
    have hg := (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU t0 g).1 g.2
    show U.submodule_2 a * (g : X → ℂ) ∈ _
    rw [← local_bounded_weighted_spaces.sum_wt_smul_extended_U U a, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ((local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU t1 _).2 ?_)
    rw [height_zero_one_bound]
    exact local_bounded_weighted_spaces.mul_mem_weighted_space U (local_bounded_weighted_spaces.extended_U_property l U hU i)
      (fun x _ => local_bounded_weighted_spaces.extended_U_norm_bound U i x) hg
  let μ := (μ₀.comp (Submodule.span ℂ (U.submatrix_adjugate_row (B + (m : ℝ) • U.α))).subtype).codRestrict
    (Submodule.span ℂ (U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α))) h_is_integral_16
  have hinj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hg' : U.submodule_2 a * (g : X → ℂ) = 0 := congrArg Subtype.val hg
    have hgm := (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU t0 g).1 g.2
    have h0 := (div n X U a g hU hgm.1).1 (fun x _ => by simpa using congrFun hg' x)
    apply Subtype.ext
    funext x
    show (g : X → ℂ) x = 0
    by_cases hx : x ∈ U.Ω
    · exact h0 x hx
    · exact hgm.2.1 x hx
  have existence_of_differentiable_determinant_function : LinearMap.range μ = LinearMap.ker r' := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      show (U.slice a).Ω.indicator (U.submodule_2 a * (g : X → ℂ)) = 0
      funext x
      by_cases hx : x ∈ (U.slice a).Ω
      · rw [Set.indicator_of_mem hx, Pi.mul_apply, local_bounded_weighted_spaces.vanishes_on_slice U a hx, zero_mul]
        rfl
      · rw [Set.indicator_of_notMem hx]
        rfl
    · intro F hF
      rw [LinearMap.mem_ker] at hF
      have h_measurable_2 := (local_bounded_weighted_spaces.mem_weighted_space_iff_span l U hU t1 F).1 F.2
      have hF0 : ∀ x ∈ (U.slice a).Ω, (F : X → ℂ) x = 0 := fun x hx => by
        have := congrFun hF x
        rwa [show r' F = (U.slice a).Ω.indicator (F : X → ℂ) from rfl,
          Set.indicator_of_mem hx] at this
      obtain ⟨g, hg, squared_polynomial_bound⟩ := (div n X U a F hU h_measurable_2.1).2.1 hF0
      have hg' : U.monodromy_around_circle (U.Ω.indicator g) :=
        local_bounded_weighted_spaces.analytic_on_congr U (fun x hx => (Set.indicator_of_mem hx g).symm) hg
      have h_f_eq_enreal : U.submodule_2 a * U.Ω.indicator g = (F : X → ℂ) := by
        funext x
        by_cases hx : x ∈ U.Ω
        · rw [Pi.mul_apply, Set.indicator_of_mem hx]
          exact (squared_polynomial_bound x hx).symm
        · rw [Pi.mul_apply, Set.indicator_of_notMem hx, mul_zero]
          exact (h_measurable_2.2.1 x hx).symm
      have h_indicator_bounded : U.Ω.indicator g ∈ U.bounded_function_subalgebra χ :=
        h_quotient_bound a _ hg' (fun x hx => Set.indicator_of_notMem hx g) (by rw [h_f_eq_enreal]; exact h_measurable_2)
      have hg0 := sup_tangent_det_pos (local_bounded_weighted_spaces.wt a) hPa _ (Submodule.subset_span h_indicator_bounded)
        (by rw [local_bounded_weighted_spaces.sum_wt_smul_extended_U, h_f_eq_enreal]; exact F.2)
      refine ⟨⟨U.Ω.indicator g, hg0⟩, ?_⟩
      apply Subtype.ext
      exact h_f_eq_enreal
  have hrn := LinearMap.finrank_range_add_finrank_ker r'
  rw [hrange, ← existence_of_differentiable_determinant_function, LinearMap.finrank_range_of_inj hinj] at hrn
  simp only [dim]
  omega


end bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition
