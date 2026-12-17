import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)


namespace fiber_integral_analyticity

variable {Y : Type} [TopologicalSpace Y]

def up (Q : MvPolynomial (Fin 1) ℂ) : ℂ[X] := MvPolynomial.aeval (fun _ => (X : ℂ[X])) Q


lemma mv_eval_equals_univariate_eval (Q : MvPolynomial (Fin 1) ℂ) (ξ : lifting_data_valuation_ring_axioms 1) :
    MvPolynomial.eval ξ Q = (up Q).eval (ξ 0) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [up]
  | add p q hp hq => rw [map_add, hp, hq]; simp [up]
  | mul_X p i hp =>
    simp only [up, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      MvPolynomial.eval_X] at *
    rw [hp, Subsingleton.elim i 0]


lemma up_preserves_nonzero {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) : up Q ≠ 0 := by
  intro h0
  apply hQ
  apply MvPolynomial.funext
  intro ξ
  rw [mv_eval_equals_univariate_eval, h0]
  simp


lemma nonzero_poly_nonvanish_cofinite {P : ℂ[X]} (hP : P ≠ 0) : ∀ᶠ T in cofinite, P.eval T ≠ 0 := by
  rw [Filter.eventually_cofinite]
  simpa using Polynomial.finite_setOfPred_isRoot hP


lemma nonzero_poly_nonvanish_ae {P : ℂ[X]} (hP : P ≠ 0) : ∀ᵐ T : ℂ, P.eval T ≠ 0 := by
  rw [ae_iff]
  have h1 := (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
  simpa [Polynomial.IsRoot] using h1


lemma mv_poly_nonvanish_cofinite {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ T in cofinite, MvPolynomial.eval (fun _ => T) Q ≠ 0 := by
  filter_upwards [nonzero_poly_nonvanish_cofinite (up_preserves_nonzero hQ)] with T hT
  rwa [mv_eval_equals_univariate_eval]


omit [TopologicalSpace Y] in
lemma val_eq_M_val (F : structure_with_polynomial_data Y 1) (G : Y → ℝ≥0∞) :
    F.top_val G = ∫⁻ T : ℂ, ∑' y : F.fiber_of_p (fun _ => T), G y := by
  have hp := (volume_preserving_funUnique (Fin 1) ℂ).symm
  have h1 := lintegral_map_equiv (μ := (volume : Measure ℂ))
    (fun ξ : Fin 1 → ℂ => ∑' y : F.fiber_of_p ξ, G y) (MeasurableEquiv.funUnique (Fin 1) ℂ).symm
  rw [hp.map_eq] at h1
  unfold structure_with_polynomial_data.top_val
  exact h1


lemma weighted_integral_formula (F : structure_with_polynomial_data Y 1) (hF : F.valid_branch_chart) {A : Subalgebra ℂ ℂ⸨X⸩} (φ b : A)
    (x : Y → A →ₐ[ℂ] ℂ) (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.fiber_of_p T) (adjoin_element_of_sequence φ (T 0)))
    (P : ℂ[X]) (hP : P ≠ 0) (G : Y → ℂ)
    (hG : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → G y = x y b / P.eval (F.p y 0)) :
    winding_number_integral φ b P = F.top_val fun y => ‖G y‖ₑ ^ 2 := by
  have hΔ : ∀ᵐ T : ℂ, MvPolynomial.eval (fun _ => T) F.Δ ≠ 0 := by
    filter_upwards [nonzero_poly_nonvanish_ae (up_preserves_nonzero hF.1)] with T hT
    rwa [mv_eval_equals_univariate_eval]
  rw [val_eq_M_val]
  unfold winding_number_integral
  refine lintegral_congr_ae ?_
  filter_upwards [hΔ, nonzero_poly_nonvanish_ae hP] with T hT wronskian_vanishing_membership
  have hb := hx _ hT
  refine ((hb.equiv x).tsum_eq (fun w : adjoin_element_of_sequence φ T => ‖w.1 b / P.eval T‖ₑ ^ 2)).symm.trans
    (tsum_congr fun y => ?_)
  have hy := y.2
  have hpy : F.p y 0 = T := congrFun (hy.2 : F.p y.1 = fun _ => T) 0
  rw [hG y.1 hy.1 (by rw [hpy]; exact wronskian_vanishing_membership), hpy]
  rfl


lemma derivative_nonzero_nonzero_order {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : leading_term_at_k k y) : shift_deriv y ≠ 0 := by
  intro h0
  have h1 := LaurentSeries.derivative_iterate_coeff (R := ℂ) 1 y (-(k : ℤ) - 1)
  simp only [Function.iterate_one] at h1
  have h2 : shift_deriv y = LaurentSeries.derivative ℂ y := rfl
  rw [← h2, h0] at h1
  have h4 : -(k : ℤ) - 1 + ((1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
  rw [h4, hy.1] at h1
  simp only [descPochhammer_one, Polynomial.smeval_X, HahnSeries.coeff_zero] at h1
  have hk' : (-(k : ℤ)) ≠ 0 := by omega
  have h3 : ((-(k : ℤ)) • (1 : ℂ)) ≠ 0 := by
    rw [zsmul_eq_mul, mul_one]; exact_mod_cast hk'
  apply h3
  convert h1.symm using 2
  simp


lemma order_neg_of_positive_degree {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : leading_term_at_k k y) : y.order < 0 := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have h2 := HahnSeries.order_le_of_coeff_ne_zero h1
  omega

lemma alg_hom_aeval_eval_fiber_integral_analyticity {A : Subalgebra ℂ ℂ⸨X⸩} (w : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) :
    w (aeval φ q) = q.eval (w φ) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

lemma norm_sum_nonneg {n : ℕ} (ξ : lifting_data_valuation_ring_axioms n) : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ := by
  unfold squared_norm_sum_main_multivariable_approximation
  positivity

lemma polynomial_eval_norm_bound {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ξ : lifting_data_valuation_ring_axioms n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 := norm_sum_nonneg ξ
  have h1 : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := le_add_of_nonneg_right h0
  have hi : ∀ i, ‖ξ i‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ := by
      unfold squared_norm_sum_main_multivariable_approximation
      exact Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ = ∏ i ∈ d.support, ‖ξ i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ d i := by
        gcongr with i
        exact hi i
    _ = (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Q.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

lemma analytic_from_weighted_bound {n : ℕ} (U : structure_with_polynomial_data Y n) (f : Y → ℂ) (E c : ℕ) (hf : U.monodromy_around_circle f)
    (hb : (fun y => MvPolynomial.eval (U.p y) U.Δ ^ E * f y) ∈ U.bounded_function_subalgebra ((c : ℝ) • U.α)) :
    U.polynomial_growth_holomorphic f := by
  obtain ⟨-, -, C0, valuation_compat_4⟩ := hb
  obtain ⟨K, hK0, hK⟩ := polynomial_eval_norm_bound U.Δ
  refine ⟨hf, E + c, K ^ c * (1 + max C0 0), fun y hy => ?_⟩
  have h_log_height_nonneg_4 := norm_sum_nonneg (U.p y)
  have hX1 : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p y) := le_add_of_nonneg_right h_log_height_nonneg_4
  have exp_nilpotent_intertiner : Real.exp (((c : ℝ) • U.α) y) = (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ c := by
    simp only [Pi.smul_apply, smul_eq_mul, structure_with_polynomial_data.α]
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h1 := valuation_compat_4 y hy
  rw [exp_nilpotent_intertiner] at h1
  have h_analytic_at_3 : 1 ≤ (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ c := one_le_pow₀ hX1
  have omega1_relation := le_max_right C0 0
  have hM1 := le_max_left C0 0
  have ht : ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ ≤ (1 + max C0 0) * (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ c := by
    set t := ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖
    have height_of_finite_family_nonneg : 0 ≤ t := norm_nonneg _
    by_cases h : t ≤ 1
    · nlinarith
    · have h' := not_le.mp h
      nlinarith
  have hD : ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c ≤
      K ^ c * (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ (U.Δ.totalDegree * c) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK _) c
  have h_exp_bound_2 : U.Δ.totalDegree * c + c ≤ (E + c) * (U.Δ.totalDegree + 1) := by
    nlinarith [Nat.zero_le (E * U.Δ.totalDegree), Nat.zero_le E]
  calc ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ (E + c) * ‖f y‖
        = ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c * ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ := by
          rw [norm_mul, norm_pow]; ring
    _ ≤ (K ^ c * (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ (U.Δ.totalDegree * c)) *
          ((1 + max C0 0) * (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ c) :=
        mul_le_mul hD ht (norm_nonneg _) (by positivity)
    _ = K ^ c * (1 + max C0 0) * (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ (U.Δ.totalDegree * c + c) := by ring
    _ ≤ K ^ c * (1 + max C0 0) * (1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ ((E + c) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 h_exp_bound_2) (by positivity)

lemma power_of_bounded_function_is_bounded (hl : entropy_admissibility) {n : ℕ} (U : structure_with_polynomial_data Y n) (hU : U.valid_branch_chart) (f : Y → ℂ)
    (hf : U.polynomial_growth_holomorphic f) (j : ℕ) : U.polynomial_growth_holomorphic fun y => f y ^ j := by
  have hm := hl.weakly_differentiable_of_norm_bounded n Y U hU
  induction j with
  | zero => exact hm.2.2.1 _ _ (hm.1 1) (fun y _ => by simp)
  | succ j ih => exact hm.2.2.1 _ _ (hm.2.1 _ _ ih hf).2 (fun y _ => by simp [pow_succ])

lemma bounded_linear_combination_fiber_integral_analyticity {n : ℕ} (U : structure_with_polynomial_data Y n) {ι : Type} [Fintype ι] (h : ι → Y → ℂ) (c : ι → ℂ)
    (hh : ∀ i, U.monodromy_around_circle (h i)) : U.monodromy_around_circle fun y => ∑ i, c i * h i y := by
  intro O σ hs
  have e : (fun y => ∑ i, c i * h i y) ∘ σ = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  exact DifferentiableOn.fun_sum (fun i _ => ((hh i) O σ hs).const_mul (c i))

lemma bounded_sum_over_fiber (hl : entropy_admissibility) {n : ℕ} (U : structure_with_polynomial_data Y n) (hU : U.valid_branch_chart) (h : Y → ℂ)
    (hh : U.monodromy_around_circle h) : U.monodromy_around_circle fun y => ∑ᶠ y' ∈ U.fiber_of_p (U.p y), h y' := by
  have hs := hl.lintegral_tsum_ite_eq_change_of_vars n Y U hU
  intro O σ hσ
  obtain ⟨hO, -, h_sigma_2⟩ := hσ
  intro h_k_witness xi_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO h_k_witness xi_ne_zero
  have hΔ : ∀ ξ ∈ ball h_k_witness r, MvPolynomial.eval ξ U.Δ ≠ 0 := fun ξ hξ => by
    have h1 := hU.2.1 _ (h_sigma_2 ξ (hball hξ)).1
    rwa [(h_sigma_2 ξ (hball hξ)).2] at h1
  obtain ⟨τ, hτ, hbij⟩ := hs.2.2.1 (ball h_k_witness r) isOpen_ball (convex_ball h_k_witness r) hΔ
  have heq : EqOn (fun ξ => ∑ i, h (τ i ξ))
      ((fun y => ∑ᶠ y' ∈ U.fiber_of_p (U.p y), h y') ∘ σ) (ball h_k_witness r) := by
    intro ξ hξ
    simp only [Function.comp, (h_sigma_2 ξ (hball hξ)).2]
    rw [← finsum_mem_eq_of_bijOn (fun i => τ i ξ) (hbij ξ hξ) (fun i _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hd : DifferentiableOn ℂ (fun ξ => ∑ i, h (τ i ξ)) (ball h_k_witness r) :=
    DifferentiableOn.fun_sum fun i _ => hh _ _ (hτ i)
  exact ((hd.congr fun ξ hξ => (heq hξ).symm).differentiableAt
    (ball_mem_nhds h_k_witness hr)).differentiableWithinAt

lemma analytic_sum_over_fiber (hl : entropy_admissibility) {n : ℕ} (U : structure_with_polynomial_data Y n) (hU : U.valid_branch_chart) (h : Y → ℂ)
    (hh : U.polynomial_growth_holomorphic h) : U.polynomial_growth_holomorphic fun y => ∑ᶠ y' ∈ U.fiber_of_p (U.p y), h y' := by
  have hs := hl.lintegral_tsum_ite_eq_change_of_vars n Y U hU
  obtain ⟨non_splitting_chain, a, C, hb⟩ := hh
  refine ⟨bounded_sum_over_fiber hl U hU h non_splitting_chain, a, U.degree_2 * max C 0, fun x hx => ?_⟩
  have hfin := hU.2.2.2 (U.p x)
  have hcard : hfin.toFinset.card = U.degree_2 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hs.2.1 _ (hU.2.1 x hx)
  set B := (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1))
  have hn : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := pow_nonneg (by linarith) _
  show _ * ‖∑ᶠ y' ∈ U.fiber_of_p (U.p x), h y'‖ ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖∑ y' ∈ hfin.toFinset, h y'‖
      ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ∑ y' ∈ hfin.toFinset, ‖h y'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ y' ∈ hfin.toFinset, ‖MvPolynomial.eval (U.p y') U.Δ‖ ^ a * ‖h y'‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' hy' => ?_
        rw [(hfin.mem_toFinset.1 hy').2]
    _ ≤ ∑ y' ∈ hfin.toFinset, max C 0 * B := by
        refine Finset.sum_le_sum fun y' hy' => ?_
        have h_destructured_2 := hfin.mem_toFinset.1 hy'
        have h1 := hb y' h_destructured_2.1
        rw [h_destructured_2.2] at h1 ⊢
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    _ = U.degree_2 * max C 0 * B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

lemma analytic_identity_univariate (hl : entropy_admissibility) (F : structure_with_polynomial_data Y 1) (hF : F.valid_branch_chart) (f g : Y → ℂ)
    (hf : F.monodromy_around_circle f) (hg : F.monodromy_around_circle g) (P : ℂ[X]) (hP : P ≠ 0)
    (h : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → f y = g y) : ∀ y ∈ F.Ω, f y = g y := by
  have hs := hl.lintegral_tsum_ite_eq_change_of_vars 1 Y F hF
  intro y hy
  have hopen : IsOpen {ξ : lifting_data_valuation_ring_axioms 1 | MvPolynomial.eval ξ F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (F.p y) (hF.2.1 y hy)
  obtain ⟨τ, hτ, hbij⟩ :=
    hs.2.2.1 (ball (F.p y) r) isOpen_ball (convex_ball _ r) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij (F.p y) (mem_ball_self hr)).surjOn
    (show y ∈ F.fiber_of_p (F.p y) from ⟨hy, rfl⟩)
  have hcf : ContinuousOn (f ∘ τ i) (ball (F.p y) r) := (hf _ _ (hτ i)).continuousOn
  have hcg : ContinuousOn (g ∘ τ i) (ball (F.p y) r) := (hg _ _ (hτ i)).continuousOn
  let Z : Set (lifting_data_valuation_ring_axioms 1) := (fun ζ : lifting_data_valuation_ring_axioms 1 => ζ 0) ⁻¹' {T | P.IsRoot T}
  have morphism_evaluation_at_points : Z.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hP).preimage fun a _ b _ hab => ?_
    funext j
    rw [Subsingleton.elim j 0]
    exact hab
  have q_exists : EqOn (f ∘ τ i) (g ∘ τ i) (ball (F.p y) r ∩ Zᶜ) := fun ζ hζ => by
    have h1 := (hτ i).2.2 ζ hζ.1
    simp only [Function.comp]
    refine h _ h1.1 ?_
    rw [h1.2]
    exact hζ.2
  have hsub : ball (F.p y) r ⊆ closure (ball (F.p y) r ∩ Zᶜ) :=
    (morphism_evaluation_at_points.countable.dense_compl ℂ).open_subset_closure_inter isOpen_ball
  have h2 := q_exists.of_subset_closure hcf hcg inter_subset_left hsub (mem_ball_self hr)
  simpa [Function.comp, hi] using h2

lemma analytic_clear_denominator (hl : entropy_admissibility) {n : ℕ} (U : structure_with_polynomial_data Y n) (hU : U.valid_branch_chart) (total_coeff_degree : 0 < U.degree_2)
    (t : lifting_data_valuation_ring_axioms n → ℂ) (ht : U.polynomial_growth_holomorphic fun y => t (U.p y)) :
    ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      MvPolynomial.eval ξ U.Δ ^ a * t ξ = MvPolynomial.eval ξ R := by
  obtain ⟨a, P, hP⟩ := (hl.weakly_differentiable_of_norm_bounded n Y U hU).2.2.2.1 _ ht
  have hcard := (hl.lintegral_tsum_ite_eq_change_of_vars n Y U hU).2.1
  refine ⟨a, MvPolynomial.C (-((U.degree_2 : ℂ)⁻¹)) * P.coeff (U.degree_2 - 1), fun ξ hξ => ?_⟩
  set w := MvPolynomial.eval ξ U.Δ ^ a * t ξ
  have H_product_rule : ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = (s - w) ^ U.degree_2 := by
    intro s
    rw [hP ξ hξ s, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    have h1 : ∀ y ∈ (hU.2.2.2 ξ).toFinset,
        s - MvPolynomial.eval ξ U.Δ ^ a * t (U.p y) = s - w := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [hy.2]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, ← hcard ξ hξ,
      Set.ncard_eq_toFinset_card _ (hU.2.2.2 ξ)]
  have coefficients_realizable_as_mvpolynomials : P.map (MvPolynomial.eval ξ) = (X + C (-w)) ^ U.degree_2 := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_map, H_product_rule, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_add_neg]
  have co_intertwining := congrArg (fun q : ℂ[X] => q.coeff (U.degree_2 - 1)) coefficients_realizable_as_mvpolynomials
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_add_C_pow] at co_intertwining
  have hm : U.degree_2 - (U.degree_2 - 1) = 1 := by omega
  rw [hm, pow_one, Nat.choose_symm_of_eq_add (show U.degree_2 = (U.degree_2 - 1) + 1 by omega),
    Nat.choose_one_right] at co_intertwining
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, co_intertwining]
  have hd : (U.degree_2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 total_coeff_degree.ne'
  field_simp

lemma uniform_denominator_clearing_fiber_integral_analyticity {n : ℕ} {ι : Type} [Finite ι] (Δ : MvPolynomial (Fin n) ℂ) (t : ι → lifting_data_valuation_ring_axioms n → ℂ)
    (h : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ R) :
    ∃ (a : ℕ) (R : ι → MvPolynomial (Fin n) ℂ), ∀ i ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ (R i) := by
  choose a R hR using h
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup a, fun i => Δ ^ (Finset.univ.sup a - a i) * R i, fun i ξ hξ => ?_⟩
  have hle : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, ← hR i ξ hξ, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

lemma vandermonde_adjugate_identity {m : ℕ} (v w : Fin m → ℂ) (c : ℂ) :
    (Matrix.vandermonde v).mulVec
      ((c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).adjugate.mulVec
        (c • (Matrix.vandermonde v).transpose.mulVec w)) =
      (c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).det • w := by
  set V := Matrix.vandermonde v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  have key : V * (c • (V.transpose * V)).adjugate * (c • V.transpose) =
      (c • (V.transpose * V)).det • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.adjugate_smul, Matrix.adjugate_mul_distrib, Matrix.det_smul, Matrix.det_mul,
      Fintype.card_fin]
    have hc : c ^ (m - 1) * c = c ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    calc V * (c ^ (m - 1) • (V.adjugate * V.transpose.adjugate)) * (c • V.transpose)
        = (c ^ (m - 1) * c) • ((V * V.adjugate) * (V.transpose.adjugate * V.transpose)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          rw [mul_comm c]
      _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hc, smul_mul_smul_comm, Matrix.one_mul,
            smul_smul, Matrix.det_transpose]
  rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key, Matrix.smul_mulVec,
    Matrix.one_mulVec]

lemma dual_submodule_construction (hl : entropy_admissibility) (F : structure_with_polynomial_data Y 1) (hF : F.valid_branch_chart) (total_coeff_degree : 0 < F.degree_2) (u f : Y → ℂ)
    (hu : F.polynomial_growth_holomorphic u) (hf : F.polynomial_growth_holomorphic f) :
    ∃ (P : MvPolynomial (Fin 1) ℂ) (N : ℕ → MvPolynomial (Fin 1) ℂ),
      (∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → InjOn u (F.fiber_of_p ξ) → MvPolynomial.eval ξ P ≠ 0) ∧
      ∀ y ∈ F.Ω, f y * MvPolynomial.eval (F.p y) P =
        ∑ j ∈ Finset.range F.degree_2, MvPolynomial.eval (F.p y) (N j) * u y ^ j := by
  have hML := hl.weakly_differentiable_of_norm_bounded 1 Y F hF
  have threshold_bound_2 := hl.lintegral_tsum_ite_eq_change_of_vars 1 Y F hF
  let t : (Fin F.degree_2 × Fin F.degree_2) ⊕ Fin F.degree_2 → lifting_data_valuation_ring_axioms 1 → ℂ := Sum.elim
    (fun nat_log_eval ξ => ∑ᶠ y ∈ F.fiber_of_p ξ, u y ^ ((nat_log_eval.1 : ℕ) + nat_log_eval.2))
    (fun j ξ => ∑ᶠ y ∈ F.fiber_of_p ξ, f y * u y ^ (j : ℕ))
  have ht : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin 1) ℂ), ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 →
      MvPolynomial.eval ξ F.Δ ^ a * t i ξ = MvPolynomial.eval ξ R := by
    intro i
    apply analytic_clear_denominator hl F hF total_coeff_degree
    rcases i with nat_log_eval | j
    · exact analytic_sum_over_fiber hl F hF _ (power_of_bounded_function_is_bounded hl F hF u hu _)
    · exact analytic_sum_over_fiber hl F hF _ ((hML.2.1 f _ hf (power_of_bounded_function_is_bounded hl F hF u hu _)).2)
  obtain ⟨a, R, hR⟩ := uniform_denominator_clearing_fiber_integral_analyticity F.Δ t ht
  let lower_bound_set : Matrix (Fin F.degree_2) (Fin F.degree_2) (MvPolynomial (Fin 1) ℂ) :=
    Matrix.of fun i j => R (Sum.inl (i, j))
  let flat_energy : Fin F.degree_2 → MvPolynomial (Fin 1) ℂ := fun j => R (Sum.inr j)
  have enum : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∃ e : Fin F.degree_2 → Y, BijOn e univ (F.fiber_of_p ξ) := by
    intro ξ hξ
    have hopen : IsOpen {ζ : lifting_data_valuation_ring_axioms 1 | MvPolynomial.eval ζ F.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
    obtain ⟨σ, -, hσ⟩ := threshold_bound_2.2.2.1 (Metric.ball ξ r) Metric.isOpen_ball (convex_ball ξ r)
      (fun ζ hζ => hball hζ)
    exact ⟨fun i => σ i ξ, hσ ξ (Metric.mem_ball_self hr)⟩
  have hsum : ∀ ξ (e : Fin F.degree_2 → Y), BijOn e univ (F.fiber_of_p ξ) → ∀ g : Y → ℂ,
      ∑ᶠ y ∈ F.fiber_of_p ξ, g y = ∑ l, g (e l) := by
    intro ξ e he g
    rw [← finsum_mem_eq_of_bijOn e he (fun _ _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have h_matrix_def_2 : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∀ e : Fin F.degree_2 → Y, BijOn e univ (F.fiber_of_p ξ) →
      lower_bound_set.map (MvPolynomial.eval ξ) = (MvPolynomial.eval ξ F.Δ ^ a) •
        ((Matrix.vandermonde fun l => u (e l)).transpose * Matrix.vandermonde fun l => u (e l)) ∧
      (fun j => MvPolynomial.eval ξ (flat_energy j)) = (MvPolynomial.eval ξ F.Δ ^ a) •
        (Matrix.vandermonde fun l => u (e l)).transpose.mulVec fun l => f (e l) := by
    intro ξ hξ e he
    constructor
    · ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, lower_bound_set, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inl, hsum ξ e he, pow_add]
    · ext j
      simp only [flat_energy, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inr, hsum ξ e he]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨lower_bound_set.det, fun j => if hj : j < F.degree_2 then (lower_bound_set.adjugate.mulVec flat_energy) ⟨j, hj⟩ else 0, ?_, ?_⟩
  · intro ξ hξ hinj
    obtain ⟨e, he⟩ := enum ξ hξ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, (h_matrix_def_2 ξ hξ e he).1, Matrix.det_smul,
      Matrix.det_mul, Matrix.det_transpose]
    have frame_derivative_formula : Function.Injective fun l => u (e l) := fun l1 q_times_H1_times_exp_le_H1_pi h12 =>
      he.injOn (mem_univ _) (mem_univ _)
        (hinj (he.mapsTo (mem_univ _)) (he.mapsTo (mem_univ _)) h12)
    have hV := (Matrix.det_vandermonde_ne_zero_iff).2 frame_derivative_formula
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hξ)) (mul_ne_zero hV hV)
  · intro y hy
    have hξ := hF.2.1 y hy
    obtain ⟨e, he⟩ := enum _ hξ
    obtain ⟨l, -, hl⟩ := he.surjOn (show y ∈ F.fiber_of_p (F.p y) from ⟨hy, rfl⟩)
    obtain ⟨h1, h2⟩ := h_matrix_def_2 _ hξ e he
    have hs := congrFun (vandermonde_adjugate_identity (fun l => u (e l)) (fun l => f (e l))
      (MvPolynomial.eval (F.p y) F.Δ ^ a)) l
    rw [← h1, ← h2] at hs
    have hN : ∀ j, MvPolynomial.eval (F.p y) ((lower_bound_set.adjugate.mulVec flat_energy) j) =
        ((lower_bound_set.map (MvPolynomial.eval (F.p y))).adjugate.mulVec
          fun j => MvPolynomial.eval (F.p y) (flat_energy j)) j := by
      intro j
      rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply (MvPolynomial.eval (F.p y)) lower_bound_set.adjugate,
        RingHom.map_adjugate]
      rfl
    rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true, Fin.eta, hN]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.smul_apply,
      smul_eq_mul, hl] at hs
    rw [mul_comm, ← hs]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma algebra_map_hahn_series_fiber_integral_analyticity (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by
  show (HahnSeries.ofPowerSeries ℤ ℂ) (algebraMap ℂ (PowerSeries ℂ) c) = _
  simp [HahnSeries.ofPowerSeries_C]

lemma hahn_series_linear_combination_product {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (φ : C.ring) (a : Fin g → C.ring) (D : ℂ[X])
    (ha : ∀ i, multiplicative_homomorphism_structure φ (a i) D (inv_sq C i)) (c : Fin g → ℂ) :
    ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * shift_deriv φ.1 = (aeval φ D).1 * ∑ i, c i • inv_sq C i := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, algebra_map_hahn_series_fiber_integral_analyticity]
  ring

lemma is_adic_complete_span_p (hl : entropy_admissibility) (he : core_hypotheses_bundle) (hfl : bundled_prop_structure_with_evaluation_and_reduction) (hfe : integrality_membership_criterion) {g k : ℕ}
    (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) (F : structure_with_polynomial_data Y 1)
    (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ) (hV : C.good_hypotheses) (destructured_hyp : IsIntegrallyClosed C.ring)
    (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1)
    (ha : ∀ i, multiplicative_homomorphism_structure φ (a i) D (inv_sq C i)) (hF : F.valid_branch_chart)
    (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.fiber_of_p T) (adjoin_element_of_sequence φ (T 0)))
    (infimum_related_value : F.polynomial_growth_holomorphic fun y => x y f)
    (hh : ∀ i, F.monodromy_around_circle (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0))
    (u : Y → ℂ) (hu : u ∈ F.submatrix_adjugate_row 0) : ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, u y = ∑ i, c i * h i y := by
  rcases F.Ω.eq_empty_or_nonempty with sym_implies | ⟨residual_vector, hy0⟩
  · exact ⟨0, fun y hy => by simp [sym_implies] at hy⟩
  have threshold_bound_2 := hl.lintegral_tsum_ite_eq_change_of_vars 1 Y F hF
  have hxφ : ∀ y ∈ F.Ω, x y φ = F.p y 0 := fun y hy =>
    (hx _ (hF.2.1 y hy)).mapsTo (show y ∈ F.fiber_of_p (F.p y) from ⟨hy, rfl⟩)
  have hcard : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → (F.fiber_of_p T).ncard = F.degree_2 := threshold_bound_2.2.1
  have total_coeff_degree : 0 < F.degree_2 := by
    rw [← hcard _ (hF.2.1 residual_vector hy0)]
    exact (Set.ncard_pos (hF.2.2.2 _)).2 ⟨residual_vector, hy0, rfl⟩
  obtain ⟨E, c0, sup_tangent_det_pos⟩ := hl.pointwise 1 Y F (Fin 0) Fin.elim0 hF (fun i => Fin.elim0 i)
  have hb := sup_tangent_det_pos 0 (Submodule.zero_mem _) u hu
  rw [zero_add] at hb
  have h_poly_growth_5 : F.polynomial_growth_holomorphic u := analytic_from_weighted_bound F u E c0 hu.1 hb
  obtain ⟨P, N, h_ideal_neq, hPN⟩ := dual_submodule_construction hl F hF total_coeff_degree (fun y => x y f) u infimum_related_value h_poly_growth_5
  have sieve_nonzero_cond : order_gap_property C.ring g := he.subalgebra_genus_properties_2.1 g C hV
  obtain ⟨-, ⟨cc, hcc, -⟩, -, hsep⟩ := he.disc_and_sep C.ring g k φ f sieve_nonzero_cond hk hφ hf
  have h_index_bound_7 := (hsep 0 (cc, Fin.elim0) hcc).1
  obtain ⟨valuation_subring_integral, f_2, nonvanish_witness⟩ := (h_index_bound_7.and (mv_poly_nonvanish_cofinite hF.1)).exists
  have hinj : InjOn (fun y => x y f) (F.fiber_of_p (fun _ => valuation_subring_integral)) := by
    intro parameter_y_at_least_one hy1 y2 hy2 h12
    have corollary_Q := hx _ nonvanish_witness
    exact corollary_Q.injOn hy1 hy2 (((hsep 0 (cc, Fin.elim0) hcc).2 valuation_subring_integral).2.2 f_2 |>.injOn
      (corollary_Q.mapsTo hy1) (corollary_Q.mapsTo hy2) h12)
  have zbp_nonneg : MvPolynomial.eval (fun _ => valuation_subring_integral) P ≠ 0 := h_ideal_neq _ nonvanish_witness hinj
  have h_eval_ne_zero_15 : (up P).eval valuation_subring_integral ≠ 0 := by rwa [mv_eval_equals_univariate_eval] at zbp_nonneg
  have h_divides : up P ≠ 0 := fun h0 => h_eval_ne_zero_15 (by simp [h0])
  let b : C.ring := ∑ j ∈ Finset.range F.degree_2, aeval φ (up (N j)) * f ^ j
  have hxb : ∀ y ∈ F.Ω, x y b = u y * (up P).eval (F.p y 0) := by
    intro y hy
    simp only [b, map_sum, map_mul, map_pow, alg_hom_aeval_eval_fiber_integral_analyticity, hxφ y hy, ← mv_eval_equals_univariate_eval]
    exact (hPN y hy).symm
  obtain ⟨parameter_y_at_least_one, hy1⟩ : (F.fiber_of_p (fun _ => valuation_subring_integral)).Nonempty := by
    rw [← Set.ncard_pos (hF.2.2.2 _), hcard _ nonvanish_witness]; exact total_coeff_degree
  have hxP : x parameter_y_at_least_one (aeval φ (up P)) = (up P).eval valuation_subring_integral := by
    rw [alg_hom_aeval_eval_fiber_integral_analyticity, hxφ parameter_y_at_least_one hy1.1, hy1.2]
  have kernel_nonzero : (aeval φ (up P)).1 ≠ 0 := by
    intro h0
    have h1 : aeval φ (up P) = 0 := Subtype.ext h0
    rw [h1, map_zero] at hxP
    exact h_eval_ne_zero_15 hxP.symm
  obtain ⟨ω, h_omega_def_2⟩ : ∃ ω : ℂ⸨X⸩, ω = b.1 * shift_deriv φ.1 / (aeval φ (up P)).1 := ⟨_, rfl⟩
  have hrep : multiplicative_homomorphism_structure φ b (up P) ω := ⟨h_divides, by rw [h_omega_def_2]; field_simp⟩
  have lift_zeros_mod_nilpotent : winding_number_integral φ b (up P) < ⊤ := by
    rw [weighted_integral_formula F hF φ b x hx (up P) h_divides u (fun y hy hp => by
      rw [hxb y hy, mul_div_cancel_right₀ _ hp])]
    have h2 := hu.2.2
    simpa using h2
  have hω : ω ∈ triple_from_pair C.ring := (hfe C.ring g k φ f b (up P) ω sieve_nonzero_cond hk hφ hf destructured_hyp hrep).1 lift_zeros_mod_nilpotent
  have hfl_apply := ((hfl g C hV).2.1 ω).1 hω
  let c : Fin g → ℂ := fun i => ω.coeff (to_nat_primrec C i - 1 : ℤ)
  have h_shift_deriv_eq : b.1 * shift_deriv φ.1 = (aeval φ (up P)).1 * ∑ i, c i • inv_sq C i := by
    rw [hrep.2, ← hfl_apply]
  have hd := derivative_nonzero_nonzero_order hk φ.1 hφ
  refine ⟨c, ?_⟩
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    have corollary_Q : b = 0 := by
      apply Subtype.ext
      have h3 : b.1 * shift_deriv φ.1 = 0 := by rw [h_shift_deriv_eq]; simp
      exact (mul_eq_zero.1 h3).resolve_right hd
    refine analytic_identity_univariate hl F hF u _ hu.1 (bounded_linear_combination_fiber_integral_analyticity F h c fun i => (hh i).1) (up P) h_divides ?_
    intro y hy hp
    have h4 := hxb y hy
    rw [corollary_Q, map_zero] at h4
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (mul_eq_zero.1 h4.symm).resolve_right hp
  have v_le_bound_expr : aeval φ D * b = aeval φ (up P) * ∑ i, c i • a i := by
    apply Subtype.ext
    apply mul_right_cancel₀ hd
    have e2 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * shift_deriv φ.1 =
        (aeval φ D).1 * ∑ i, c i • inv_sq C i := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, algebra_map_hahn_series_fiber_integral_analyticity]
      ring
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_assoc, h_shift_deriv_eq, mul_assoc (aeval φ (up P)).1, e2]
    ring
  refine analytic_identity_univariate hl F hF u _ hu.1 (bounded_linear_combination_fiber_integral_analyticity F h c fun i => (hh i).1) (up P * D)
    (mul_ne_zero h_divides hD) ?_
  intro y hy hp
  rw [Polynomial.eval_mul] at hp
  have hp1 := left_ne_zero_of_mul hp
  have hp2 := right_ne_zero_of_mul hp
  have h5 := congrArg (x y) v_le_bound_expr
  simp only [map_mul, map_sum, map_smul, smul_eq_mul, hxb y hy, alg_hom_aeval_eval_fiber_integral_analyticity, hxφ y hy] at h5
  simp only [(hh _).2 y hy, mul_div_assoc']
  rw [← Finset.sum_div, eq_div_iff hp2]
  apply mul_left_cancel₀ hp1
  linear_combination h5

end fiber_integral_analyticity

theorem fiber_integral_analyticity : main_hypothesis_to_integrality_criterion_implication := by
  intro hl he hfl hfe g k C φ f a D H Y _ F x h hV destructured_hyp hk hφ hf ha hH hF hx infimum_related_value hh
  refine ⟨hH.1, fun i => (hh i).1, fiber_integral_analyticity.is_adic_complete_span_p hl he hfl hfe C φ f a D F x h hV destructured_hyp
    hk hφ hf ha hF hx infimum_related_value hh, ?_⟩
  intro c
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    simp [structure_with_polynomial_data.top_val]
  have hrep : multiplicative_homomorphism_structure φ (∑ i, c i • a i) D (∑ i, c i • inv_sq C i) :=
    ⟨hD, fiber_integral_analyticity.hahn_series_linear_combination_product C φ a D ha c⟩
  rw [← hH.2 c φ (∑ i, c i • a i) D (fiber_integral_analyticity.order_neg_of_positive_degree hk _ hφ) hrep]
  symm
  refine fiber_integral_analyticity.weighted_integral_formula F hF φ _ x hx D hrep.1 _ fun y hy _ => ?_
  simp only [map_sum, map_smul, smul_eq_mul, (hh _).2 y hy, Finset.sum_div, mul_div_assoc]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
