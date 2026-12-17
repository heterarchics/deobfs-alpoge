module
public import Proofs.field_sieve_approximation_2
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
import Proofs.log_sqrt_asymptotics
import Proofs.galois_approx_density

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.fiber_size_bound (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ht : w.chain_and_tails_property ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o α => E α o) :
    p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨-, hcard, htP⟩ := ht
  obtain ⟨hst, hb, hnl, -⟩ := htP P hP
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hcard
  have h := w.omega_is_good.cone_norm_bound P (ω.prime_lower_bound_2 P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ => by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]; exact hb α 0 μ) hE
  rw [Real.coe_toNNReal _ hS0] at h
  have nonvanishing_log_representation : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have H_product_rule : (Fintype.card σ : ℝ) * n * Real.log P ≤ S * S := by
    rw [mul_assoc]; exact mul_le_mul hcard hnl nonvanishing_log_representation hS0
  have hsq : Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ S := by
    calc Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ Real.sqrt (S * S) := Real.sqrt_le_sqrt H_product_rule
      _ = S := Real.sqrt_mul_self hS0
  calc p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ S * Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) := h
    _ ≤ S * S := mul_le_mul_of_nonneg_left hsq hS0
    _ = S ^ 2 := by ring

theorem main_construction_data_additive_combinatorics_sieve.main_counting_with_variance (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ht : w.chain_and_tails_property ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) {ν : ℝ} (hν : 1 ≤ ν) (h_nu_not_mem : ν ≤ S ^ 2)
    (h_red : ∀ P ∈ ω.S, ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), (proper_analytic_action_data fun o α => E α o) →
      p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.valid_modular_assignment P n (4 * delta_i S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ 3 / 2) (independent_on_Z : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P => dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.approximation_bound_condition_field_sieve_construction ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_one_mem_2 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hc := w.large_sieve_main_estimate hreg ht hy hν h_nu_not_mem h_red E hE hg (by linarith) independent_on_Z h_approx_bound_6
  obtain ⟨y', f, hy', rational_in_zmultiples_implies_zero, hsum, hd⟩ := hc
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) independent_on_Z
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, rational_in_zmultiples_implies_zero, hsum, hd⟩
  have : e * (1 + 1 / S) ≤ 3 / 2 * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by norm_num)
  linarith

theorem main_construction_data_additive_combinatorics_sieve.main_counting_simplified (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ht : w.chain_and_tails_property ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.valid_modular_assignment P n (4 * delta_i S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (independent_on_Z : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P => dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.approximation_with_fixed_radius ω S n a V B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_one_mem_2 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hν : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  have hc := w.large_sieve_main_estimate hreg ht hy hν le_rfl (fun P hP E' h_k_exists_3 => w.fiber_size_bound ht hP h_k_exists_3) E hE hg he
    independent_on_Z h_approx_bound_6
  obtain ⟨y', f, hy', rational_in_zmultiples_implies_zero, hsum, hd⟩ := hc
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, rational_in_zmultiples_implies_zero, hsum, hd⟩
  have hA := nu_sqrt_log_le_cubic_bound hS hν le_rfl
  have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by linarith)
  nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation
