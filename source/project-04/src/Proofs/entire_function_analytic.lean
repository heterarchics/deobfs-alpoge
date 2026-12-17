module
public import Proofs.bivariate_series_derivatives

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain
open MvPowerSeries

namespace analytic_taylor_expansion

theorem analytic_on_univ_iff_membership {φ : (Fin 2 → ℂ) → ℂ} : φ ∈ entire_function_subalgebra ↔ AnalyticOnNhd ℂ φ Set.univ := Iff.rfl

theorem translation_preserves_analytic_class {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ entire_function_subalgebra) (y : Fin 2 → ℂ) : (fun z => φ (z + y)) ∈ entire_function_subalgebra :=
  fun z _ => by
    have hy : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w + y) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := φ) (f := fun w => w + y) (hφ _ trivial) hy

def partial_derivative_in_direction (i : Fin 2) (G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  fderiv ℂ G p (0, Pi.single i 1)

theorem partial_derivative_of_analytic_is_analytic {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) :
    AnalyticOnNhd ℂ (partial_derivative_in_direction i G) Set.univ := fun p _ =>
  (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 2 → ℂ), (Pi.single i 1 : Fin 2 → ℂ))).analyticAt _ |>.comp
    (hG.fderiv p trivial)

theorem analytic_iterated_partial_deriv {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) (n : ℕ) :
    AnalyticOnNhd ℂ ((partial_derivative_in_direction i)^[n] G) Set.univ := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact partial_derivative_of_analytic_is_analytic ih i

theorem partial_deriv_commutes_with_slice {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2)
    (a : Fin 2 → ℂ) : partial_fderiv i (fun ε => G (a, ε)) = fun ε => partial_derivative_in_direction i G (a, ε) := by
  funext ε
  have h := (hG (a, ε) trivial).differentiableAt.hasFDerivAt.comp ε (hasFDerivAt_prodMk_right a ε)
  unfold partial_fderiv partial_derivative_in_direction
  rw [show (fun ε => G (a, ε)) = G ∘ fun ε => (a, ε) from rfl, h.fderiv]
  rfl

theorem iterated_partial_deriv_commutes_with_slice {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (i : Fin 2) (n : ℕ) (a : Fin 2 → ℂ) :
    (partial_fderiv i)^[n] (fun ε => G (a, ε)) = fun ε => (partial_derivative_in_direction i)^[n] G (a, ε) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, partial_deriv_commutes_with_slice (analytic_iterated_partial_deriv hG i n), Function.iterate_succ_apply']

def taylor_coeff_at_point (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) (a : Fin 2 → ℂ) : ℂ :=
  coeff μ (taylor_series_at 0 fun ε => U (a, ε))

theorem taylor_coeff_in_formal_power_series {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU : AnalyticOnNhd ℂ U Set.univ) (μ : Fin 2 →₀ ℕ) :
    taylor_coeff_at_point U μ ∈ entire_function_subalgebra := by
  have e : taylor_coeff_at_point U μ = fun a => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (partial_derivative_in_direction 0)^[μ 0] ((partial_derivative_in_direction 1)^[μ 1] U) (a, 0) := by
    funext a
    change _ * (partial_fderiv 0)^[μ 0] ((partial_fderiv 1)^[μ 1] fun ε => U (a, ε)) 0 = _
    rw [iterated_partial_deriv_commutes_with_slice hU, iterated_partial_deriv_commutes_with_slice (analytic_iterated_partial_deriv hU 1 _)]
  rw [e]
  intro a _
  have hp : AnalyticAt ℂ (fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ))) a := analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul (AnalyticAt.comp (f := fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ)))
    (analytic_iterated_partial_deriv (analytic_iterated_partial_deriv hU 1 _) 0 _ (a, 0) trivial) hp)

def taylor_series_of_two_var (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : is_adic_power_series_pair (is_adic_power_series_pair ℂ) := fun μ => taylor_series_at 0 (taylor_coeff_at_point U μ)

theorem taylor_series_coeff_eq_taylor_coeff (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (taylor_series_of_two_var U) = taylor_series_at 0 (taylor_coeff_at_point U μ) := rfl

theorem constant_coeff_is_value (x : Fin 2 → ℂ) (φ : (Fin 2 → ℂ) → ℂ) : constantCoeff (taylor_series_at x φ) = φ x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change ((((0 : Fin 2 →₀ ℕ) 0).factorial * ((0 : Fin 2 →₀ ℕ) 1).factorial : ℕ) : ℂ)⁻¹ *
    (partial_fderiv 0)^[(0 : Fin 2 →₀ ℕ) 0] ((partial_fderiv 1)^[(0 : Fin 2 →₀ ℕ) 1] φ) x = φ x
  simp

theorem taylor_series_is_unit_when_nonzero_at_origin {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (h_bound_39 : U 0 ≠ 0) : IsUnit (taylor_series_of_two_var U) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, taylor_series_coeff_eq_taylor_coeff, isUnit_iff_constantCoeff,
    constant_coeff_is_value, taylor_coeff_at_point, coeff_zero_eq_constantCoeff_apply, constant_coeff_is_value]
  rw [Prod.zero_eq_mk] at h_bound_39
  exact isUnit_iff_ne_zero.2 h_bound_39

section Laws
variable (L : taylor_isomorphism_properties)
include L

theorem taylor_expansion_multiplicative (x : Fin 2 → ℂ) {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ entire_function_subalgebra) (hψ : ψ ∈ entire_function_subalgebra) :
    taylor_series_at x (φ * ψ) = taylor_series_at x φ * taylor_series_at x ψ := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have h := hι (⟨φ, hφ⟩ * ⟨ψ, hψ⟩)
  rw [map_mul, hι, hι] at h
  exact h.symm

theorem taylor_expansion_preserves_scaled_sum (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) (c : κ → ℂ) {φ : κ → (Fin 2 → ℂ) → ℂ}
    (hφ : ∀ i, φ i ∈ entire_function_subalgebra) : taylor_series_at x (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • taylor_series_at x (φ i) := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have e : ((∑ i ∈ s, c i • (⟨φ i, hφ i⟩ : entire_function_subalgebra) : entire_function_subalgebra) : (Fin 2 → ℂ) → ℂ) = ∑ i ∈ s, c i • φ i := by simp
  rw [← e, ← hι, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hι]

theorem taylor_expansion_preserves_sum (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) {φ : κ → (Fin 2 → ℂ) → ℂ} (hφ : ∀ i, φ i ∈ entire_function_subalgebra) :
    taylor_series_at x (∑ i ∈ s, φ i) = ∑ i ∈ s, taylor_series_at x (φ i) := by
  simpa using taylor_expansion_preserves_scaled_sum L x s (fun _ => 1) hφ

theorem iterated_partial_deriv_taylor_coeff (x : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ entire_function_subalgebra) :
    (partial_fderiv i)^[n] φ ∈ entire_function_subalgebra ∧ taylor_series_at x ((partial_fderiv i)^[n] φ) = (pderiv i)^[n] (taylor_series_at x φ) := by
  induction n with
  | zero => exact ⟨hφ, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := ((L x).2 _ ih.1).1 i
    exact ⟨h₁, h₂.trans (congrArg _ ih.2)⟩

theorem shifted_taylor_coeff_is_formal_power_series (x₀ : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ entire_function_subalgebra) (ν : Fin 2 →₀ ℕ) :
    (fun a => coeff ν (taylor_series_at (x₀ + a) f)) ∈ entire_function_subalgebra ∧
      taylor_series_at 0 (fun a => coeff ν (taylor_series_at (x₀ + a) f)) = coeff ν (shift (taylor_series_at x₀ f)) := by
  obtain ⟨m₁, j₁⟩ := iterated_partial_deriv_taylor_coeff L x₀ 1 (ν 1) hf
  obtain ⟨m₀, j₀⟩ := iterated_partial_deriv_taylor_coeff L x₀ 0 (ν 0) m₁
  have e : (fun a => coeff ν (taylor_series_at (x₀ + a) f)) = (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ •
      fun a => (partial_fderiv 0)^[ν 0] ((partial_fderiv 1)^[ν 1] f) (a + x₀) := by
    funext a
    change (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (partial_fderiv 0)^[ν 0] ((partial_fderiv 1)^[ν 1] f) (x₀ + a) =
      (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (partial_fderiv 0)^[ν 0] ((partial_fderiv 1)^[ν 1] f) (a + x₀)
    rw [add_comm]
  have m := translation_preserves_analytic_class m₀ x₀
  refine ⟨e ▸ Subalgebra.smul_mem _ m _, ?_⟩
  have h := taylor_expansion_preserves_scaled_sum L 0 {()} (fun _ => (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹) (fun _ => m)
  simp only [Finset.sum_singleton] at h
  rw [e, h, ((L 0).2 _ m₀).2.1 x₀, zero_add, j₀, j₁]
  rfl

theorem translate_taylor_coefficient {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ entire_function_subalgebra) (y : Fin 2 → ℂ) :
    taylor_series_at 0 (fun z => φ (z + y)) = taylor_series_at y φ := by
  rw [((L 0).2 φ hφ).2.1 y, zero_add]

theorem taylor_coefficient_product_decomposition {κ : Type} [Fintype κ] {f : (Fin 2 → ℂ) → ℂ} {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {g h : κ → (Fin 2 → ℂ) → ℂ} {x₀ x : Fin 2 → ℂ} (hf : f ∈ entire_function_subalgebra) (hU : AnalyticOnNhd ℂ U Set.univ)
    (hh : ∀ i, h i ∈ entire_function_subalgebra) (hfg : ∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) (a : Fin 2 → ℂ) :
    taylor_series_at (x₀ + a) f * taylor_series_at 0 (fun ε => U (a, ε)) = ∑ i, g i a • taylor_series_at x (h i) := by
  have m : (fun ε => U (a, ε)) ∈ entire_function_subalgebra := fun ε _ => by
    have hp : AnalyticAt ℂ (fun e : Fin 2 → ℂ => (a, e)) ε := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := U) (f := fun e : Fin 2 → ℂ => (a, e)) (hU _ trivial) hp
  have e₁ : (fun ε => f (x₀ + a + ε) * U (a, ε)) = (fun ε => f (ε + (x₀ + a))) * fun ε => U (a, ε) := by
    funext ε; simp [add_comm]
  have e₂ : (fun ε => ∑ i, g i a * h i (x + ε)) = ∑ i, g i a • fun ε => h i (ε + x) := by
    funext ε; simp [add_comm]
  have k := congrArg (taylor_series_at 0) (funext (hfg a))
  rw [e₁, e₂, taylor_expansion_multiplicative L 0 (translation_preserves_analytic_class hf _) m, taylor_expansion_preserves_scaled_sum L 0 _ _ fun i => translation_preserves_analytic_class (hh i) x,
    translate_taylor_coefficient L hf] at k
  rw [k]
  exact Finset.sum_congr rfl fun i _ => by rw [translate_taylor_coefficient L (hh i)]

end Laws

theorem taylor_isomorphism_implies_analytic_factorization_lift (L : taylor_isomorphism_properties) : analytic_factorization_lift := by
  intro κ _ f U g h x₀ x hf hU h_bound_39 hgh hfg
  refine ⟨taylor_series_of_two_var U, taylor_series_is_unit_when_nonzero_at_origin h_bound_39, MvPowerSeries.ext fun μ => ?_⟩
  have int_matrix_to_complex_matrix := fun ν => (shifted_taylor_coeff_is_formal_power_series L x₀ hf ν).1
  have key : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (taylor_series_at (x₀ + a) f)) * taylor_coeff_at_point U p.2) =
      ∑ i, coeff μ (taylor_series_at x (h i)) • g i := by
    funext a
    have k := congrArg (coeff μ) (taylor_coefficient_product_decomposition L hf hU (fun i => (hgh i).2) hfg a)
    rw [coeff_mul, map_sum] at k
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, taylor_coeff_at_point, coeff_smul] at k ⊢
    rw [k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc coeff μ (shift (taylor_series_at x₀ f) * taylor_series_of_two_var U)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, taylor_series_at 0 (fun a => coeff p.1 (taylor_series_at (x₀ + a) f)) * taylor_series_at 0 (taylor_coeff_at_point U p.2) := by
        rw [coeff_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [(shifted_taylor_coeff_is_formal_power_series L x₀ hf p.1).2, taylor_series_coeff_eq_taylor_coeff]
    _ = taylor_series_at 0 (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (taylor_series_at (x₀ + a) f)) * taylor_coeff_at_point U p.2) := by
        rw [taylor_expansion_preserves_sum L 0 (Finset.HasAntidiagonal.antidiagonal μ)
          (φ := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (fun a => coeff p.1 (taylor_series_at (x₀ + a) f)) * taylor_coeff_at_point U p.2)
          fun p => Subalgebra.mul_mem _ (int_matrix_to_complex_matrix p.1) (taylor_coeff_in_formal_power_series hU p.2)]
        exact Finset.sum_congr rfl fun p _ => (taylor_expansion_multiplicative L 0 (int_matrix_to_complex_matrix p.1) (taylor_coeff_in_formal_power_series hU p.2)).symm
    _ = ∑ i, coeff μ (taylor_series_at x (h i)) • taylor_series_at 0 (g i) := by rw [key, taylor_expansion_preserves_scaled_sum L 0 _ _ fun i => (hgh i).1]
    _ = coeff μ (∑ i, C (taylor_series_at 0 (g i)) * map C (taylor_series_at x (h i))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

end analytic_taylor_expansion

theorem modular_equation_corollary_unconditional : analytic_taylor_expansion := analytic_taylor_expansion.taylor_isomorphism_implies_analytic_factorization_lift

end valuation_height_bounds_4.main_result_and_hypothesis_chain
