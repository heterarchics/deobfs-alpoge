module
public import Proofs.additive_combinatorics_sieve_12
public import Proofs.additive_combinatorics_sieve_15
public import Proofs.weight_perturbation_bounds
public import Proofs.bounded_sum_collapse
public import Proofs.piecewise_linear_bump

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.field_condition_congruence {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hab : ∀ P ∈ ω.S, a P = b P) {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) :
    w.compatibility_condition_extension_data_boundedness ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono' {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.compatibility_condition_extension_data_boundedness ω S n a q B' e' := fun X hX => (h X hX).mono hB he

theorem sub_const_2 (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ => zero_or_gamma_selector g i μ - θ) = zero_or_gamma_selector fun μ => g μ - θ := by
  funext i μ
  by_cases h : i = 0 <;> simp [zero_or_gamma_selector, h]

theorem smul_additive_combinatorics_sieve_3 (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • zero_or_gamma_selector g = zero_or_gamma_selector (c • g) := by
  funext i μ
  by_cases h : i = 0 <;> simp [zero_or_gamma_selector, h]

theorem nndreal_identity {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (1 / η).toNNReal * (η * piecewise_linear_kernel η x).toNNReal = (piecewise_linear_kernel η x).toNNReal := by
  rw [← Real.toNNReal_mul (by positivity)]
  congr 1
  field_simp

private theorem bounded_log_product_bound {ω : prime_weight_structure} {S : ℝ} (hS : 1 ≤ S) (nonvanishing_log_representation : ∀ P ∈ ω.S, Real.log P ≤ S)
    {g : Nat.Primes → ℝ → ℝ≥0} (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (g P)) := by
  refine ⟨fun P hP => ⟨fun _ => bounded_measurable_integrable_additive_combinatorics_sieve (hgm P hP) ⟨S.toNNReal, fun μ => ?_⟩, fun _ m μ => ?_⟩,
    ?_, fun P hP => ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hgb P hP μ)
  · show ((zero_or_gamma_selector (g P) m μ : ℝ≥0) : ℝ) ≤ S
    by_cases h : m = 0
    · simp only [zero_or_gamma_selector, h, if_true]
      exact hgb P hP μ
    · simp only [zero_or_gamma_selector, h, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact hS
  · simpa using nonvanishing_log_representation P hP

theorem main_construction_data_additive_combinatorics_sieve.field_condition_transfer {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S G η l : ℝ} (hreg : ultrafilter_growth_data ω S G) (hη : 0 < η)
    (h_exp_eta_le : η ≤ 1 / 5) (h_eta_in_set : 1 / η ≤ S) (nonvanishing_log_representation : ∀ P ∈ ω.S, Real.log P ≤ S) {q q₁ : ℕ} [NeZero q] [NeZero q₁] (hq : parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q))
    (hq₁ : parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q₁)) (h_eq_q : (q : ℝ) * S ^ 20 ≤ q₁) {f : Nat.Primes → ℝ → ℝ≥0}
    (hfm : ∀ P, Measurable (f P)) (hfb : ∀ P μ, (f P μ : ℝ) ≤ 3)
    (hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * piecewise_linear_kernel η (μ / l)).toNNReal)
    {B e : ℝ} (hB : B ≤ G) (hB' : B + 2 * S ^ 30 ≤ G) (he : e ≤ 1) (coroot_commutes_with_other_e : e + 2 / S ≤ 1)
    (hce : (1 / η) * (e + 2 / S) ≤ 1)
    (h : w.compatibility_condition_extension_data_boundedness ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) (fun _ => q₁) B e) :
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (piecewise_linear_kernel η (μ / l)).toNNReal)
      (fun _ => q) ((1 / η) * (B + 2 * S ^ 30)) ((1 / η) * (e + 2 / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  set θ : ℝ≥0 := (2 - η / 2).toNNReal with hθ
  have h_theta_maps_to_s : (θ : ℝ) ≤ S := by
    rw [hθ, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) :=
    bounded_log_product_bound (by linarith) nonvanishing_log_representation (fun P _ => hfm P) (fun P _ μ => (hfb P μ).trans (by linarith))
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h1 := h.predicate_monotone_in_radius_v2 hreg hst hσ hq₁ hq (fun _ => h_eq_q) h_theta_maps_to_s hB he
  have weighted_monomial_function : (fun (P : Nat.Primes) (α : Unit) (i : ℕ) (μ : ℝ) => zero_or_gamma_selector (f P) i μ - θ) =
      fun P (_ : Unit) => zero_or_gamma_selector fun μ => f P μ - θ := by
    funext P α
    exact sub_const_2 (f P) θ
  rw [weighted_monomial_function] at h1
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - θ : ℝ≥0) : ℝ) ≤ η / 2 := by
    intro P hP μ
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (bump_function_nonneg_additive_combinatorics_sieve hη _))]
    have := bump_function_le_half hη (μ / l)
    nlinarith
  have hst' : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector fun μ => f P μ - θ) :=
    bounded_log_product_bound (by linarith) nonvanishing_log_representation (fun P _ => (hfm P).sub measurable_const)
      (fun P hP μ => (hgt P hP μ).trans (by linarith))
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have h_deriv_nonzero : (c : ℝ) = 1 / η := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have imag_lower_bound : (c : ℝ) ≤ S := by rw [h_deriv_nonzero]; exact h_eta_in_set
  have P_holds_for_algebra_map : (c • fun (P : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => f P μ - θ) =
      fun P (_ : Unit) => zero_or_gamma_selector (c • fun μ => f P μ - θ) := by
    funext P α
    simp only [Pi.smul_apply]
    exact smul_additive_combinatorics_sieve_3 c _
  have h_cov : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (c • fun (P : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => f P μ - θ) := by
    rw [P_holds_for_algebra_map]
    refine bounded_log_product_bound (by linarith) nonvanishing_log_representation (fun P _ => ((hfm P).sub measurable_const).const_smul c) ?_
    intro P hP μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [h_deriv_nonzero]
    have := hgt P hP μ
    have h0 : (0 : ℝ) ≤ ((f P μ - θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc 1 / η * ((f P μ - θ : ℝ≥0) : ℝ) ≤ 1 / η * (η / 2) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ S := by linarith
  have h2 := h1.smul hreg hst' imag_lower_bound h_cov hq hB' coroot_commutes_with_other_e (by rw [h_deriv_nonzero]; exact hce)
  rw [h_deriv_nonzero] at h2
  refine main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.field_condition_congruence (fun P hP => ?_) h2
  funext α
  simp only [Pi.smul_apply]
  rw [smul_additive_combinatorics_sieve_3]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf P hP μ, hc]
  exact nndreal_identity hη _

end additive_combinatorics_sieve
