module
public import Proofs.galois_valuation_product
public import Proofs.disjoint_support_weighted_sum
public import Proofs.weighted_integral_cone
public import Proofs.measurable_interval_indicators
public import Proofs.smooth_sieve_weight
public import Proofs.additive_combinatorics_sieve_8

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open additive_combinatorics_sieve

variable {g : Parameters}

def exponential_weight_main_existence_theorem (g : Parameters) (i : ℕ) : ℝ := g.β * Real.exp (i * g.η)

def compatible_pair_with_bounds (A B : CoefficientData g) (lo hi : ℝ) : Prop :=
  ∀ i, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
    (A.f i ≠ B.f i → lo ≤ exponential_weight_main_existence_theorem g i ∧ exponential_weight_main_existence_theorem g (i + 1) ≤ hi)

def trivial_element_of (g : Parameters) (f : ℕ → ℕ) : CoefficientData g where
  φ := fun _ => 1
  f := f
  phi_le_one := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def shifted_index_lower_bound (g : Parameters) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

def conditional_f_adjustment (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

def conditional_element_construction (g : Parameters) (n iA commuting_subalgebra_def j : ℕ) : CoefficientData g :=
  if j ≤ n then g.interval_indicator_function iA commuting_subalgebra_def else trivial_element_of g fun _ => 0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def g_interpolation_def (g : Parameters) (σ : L ≃ₐ[ℚ] L) (n iA commuting_subalgebra_def iL : ℕ) (S : CoefficientData g) (j : ℕ) : (L ≃ₐ[ℚ] L) → CoefficientData g :=
  combine_valuations σ (conditional_element_construction g n iA commuting_subalgebra_def j) (trivial_element_of g (conditional_f_adjustment n iL S.f j))

namespace interpolation_component_evaluation

theorem eq_of_fields_eq {A B : CoefficientData g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  cases B
  simp only [CoefficientData.mk.injEq]
  exact ⟨hφ, hf⟩

theorem seq_monotone (g : Parameters) {i k : ℕ} (h : i ≤ k) : exponential_weight_main_existence_theorem g i ≤ exponential_weight_main_existence_theorem g k :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.h_eta_pos_3.le)) g.beta_pos_x.le

theorem beta_lower_bound_by_seq (g : Parameters) (i : ℕ) : g.β ≤ exponential_weight_main_existence_theorem g i :=
  le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_3.le))

theorem indicator_function_eval (g : Parameters) (n iA commuting_subalgebra_def j i : ℕ) :
    (conditional_element_construction g n iA commuting_subalgebra_def j).f i = if j ≤ n then (if iA ≤ i ∧ i < commuting_subalgebra_def then 1 else 0) else 0 := by
  unfold conditional_element_construction
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]; rfl
  · rw [if_neg hj, if_neg hj]; rfl

open Classical in
theorem operator_f_component_general (g : Parameters) (σ : L ≃ₐ[ℚ] L) (n iA commuting_subalgebra_def iL : ℕ) (S : CoefficientData g) (j : ℕ) (τ' : L ≃ₐ[ℚ] L)
    (i : ℕ) : (g_interpolation_def g σ n iA commuting_subalgebra_def iL S j τ').f i =
      (if τ' = 1 then (conditional_element_construction g n iA commuting_subalgebra_def j).f i else 0) + (if τ' = σ then conditional_f_adjustment n iL S.f j i else 0) :=
  rfl

theorem operator_f_component_sigma {g : Parameters} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA commuting_subalgebra_def iL : ℕ} {S : CoefficientData g} {j i : ℕ} :
    (g_interpolation_def g σ n iA commuting_subalgebra_def iL S j σ).f i = conditional_f_adjustment n iL S.f j i := by
  rw [operator_f_component_general, if_neg hσ, if_pos (rfl : σ = σ), zero_add]

theorem operator_f_component_identity {g : Parameters} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA commuting_subalgebra_def iL : ℕ} {S : CoefficientData g} {j i : ℕ} :
    (g_interpolation_def g σ n iA commuting_subalgebra_def iL S j 1).f i = (conditional_element_construction g n iA commuting_subalgebra_def j).f i := by
  rw [operator_f_component_general, if_pos (rfl : (1 : L ≃ₐ[ℚ] L) = 1), if_neg (Ne.symm hσ), add_zero]

theorem operator_f_component_other_zero {g : Parameters} {σ τ' : L ≃ₐ[ℚ] L} (h1 : τ' ≠ 1) (h2 : τ' ≠ σ) {n iA commuting_subalgebra_def iL : ℕ}
    {S : CoefficientData g} {j i : ℕ} : (g_interpolation_def g σ n iA commuting_subalgebra_def iL S j τ').f i = 0 := by
  rw [operator_f_component_general, if_neg h1, if_neg h2, add_zero]

end interpolation_component_evaluation

theorem operator_base_case (g : Parameters) (σ : L ≃ₐ[ℚ] L) (n iA commuting_subalgebra_def iL : ℕ) (S : CoefficientData g) :
    g_interpolation_def g σ n iA commuting_subalgebra_def iL S 0 = combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) S := by
  funext τ'
  have h1 : conditional_element_construction g n iA commuting_subalgebra_def 0 = g.interval_indicator_function iA commuting_subalgebra_def := if_pos (Nat.zero_le n)
  have hd : ∀ i, conditional_f_adjustment n iL S.f 0 i = S.f i := fun i => by
    unfold conditional_f_adjustment
    rw [if_pos (Nat.zero_le n)]
    split_ifs <;> rfl
  refine interpolation_component_evaluation.eq_of_fields_eq rfl (funext fun i => ?_)
  rw [interpolation_component_evaluation.operator_f_component_general, h1, hd]
  rfl

theorem operator_vanishes_at_odd_bound (g : Parameters) (σ : L ≃ₐ[ℚ] L) (n iA commuting_subalgebra_def iL : ℕ) (S : CoefficientData g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (g_interpolation_def g σ n iA commuting_subalgebra_def iL S (2 * n + 1) τ').f i = 0 := by
  have hn : ¬ 2 * n + 1 ≤ n := by omega
  have hd : conditional_f_adjustment n iL S.f (2 * n + 1) i = 0 := by
    have := hS i
    unfold conditional_f_adjustment
    rw [if_neg hn]
    split_ifs <;> omega
  rw [interpolation_component_evaluation.operator_f_component_general, interpolation_component_evaluation.indicator_function_eval, if_neg hn, hd]
  simp

theorem operator_step_stabilization_and_approx (g : Parameters) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA commuting_subalgebra_def iL : ℕ) (S : CoefficientData g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → g_interpolation_def g σ n iA commuting_subalgebra_def iL S (j + 1) τ' = g_interpolation_def g σ n iA commuting_subalgebra_def iL S j τ') ∧
      compatible_pair_with_bounds (g_interpolation_def g σ n iA commuting_subalgebra_def iL S j σ) (g_interpolation_def g σ n iA commuting_subalgebra_def iL S (j + 1) σ) g.β (exponential_weight_main_existence_theorem g iL) := by
  have hj1 : j ≤ n := hj.le
  have hj2 : j + 1 ≤ n := hj
  refine ⟨fun τ' hτ' => interpolation_component_evaluation.eq_of_fields_eq rfl (funext fun i => ?_), ?_⟩
  · rw [interpolation_component_evaluation.operator_f_component_general, interpolation_component_evaluation.operator_f_component_general, if_neg hτ', if_neg hτ', interpolation_component_evaluation.indicator_function_eval,
      interpolation_component_evaluation.indicator_function_eval, if_pos hj1, if_pos hj2]
  · intro i
    rw [interpolation_component_evaluation.operator_f_component_sigma hσ, interpolation_component_evaluation.operator_f_component_sigma hσ]
    unfold conditional_f_adjustment
    rw [if_pos hj1, if_pos hj2]
    refine ⟨rfl, ?_, ?_, fun kernel_nonzero => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · exact ⟨interpolation_component_evaluation.beta_lower_bound_by_seq g i, interpolation_component_evaluation.seq_monotone g hi⟩
      · rw [if_neg hi, if_neg hi] at kernel_nonzero
        exact absurd rfl kernel_nonzero

theorem operator_step_at_n (g : Parameters) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA commuting_subalgebra_def iL : ℕ) (S : CoefficientData g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → g_interpolation_def g σ n iA commuting_subalgebra_def iL S (n + 1) τ' = g_interpolation_def g σ n iA commuting_subalgebra_def iL S n τ') ∧
      compatible_pair_with_bounds (g_interpolation_def g σ n iA commuting_subalgebra_def iL S n 1) (g_interpolation_def g σ n iA commuting_subalgebra_def iL S (n + 1) 1) (exponential_weight_main_existence_theorem g iA) (exponential_weight_main_existence_theorem g commuting_subalgebra_def) := by
  have hn1 : ¬ n + 1 ≤ n := by omega
  refine ⟨fun τ' hτ' => interpolation_component_evaluation.eq_of_fields_eq rfl (funext fun i => ?_), ?_⟩
  · by_cases h2 : τ' = σ
    · rw [h2, interpolation_component_evaluation.operator_f_component_sigma hσ, interpolation_component_evaluation.operator_f_component_sigma hσ]
      have := hS i
      unfold conditional_f_adjustment
      rw [if_pos (le_refl n), if_neg hn1]
      split_ifs <;> omega
    · rw [interpolation_component_evaluation.operator_f_component_other_zero hτ' h2, interpolation_component_evaluation.operator_f_component_other_zero hτ' h2]
  · intro i
    rw [interpolation_component_evaluation.operator_f_component_identity hσ, interpolation_component_evaluation.operator_f_component_identity hσ, interpolation_component_evaluation.indicator_function_eval,
      interpolation_component_evaluation.indicator_function_eval, if_pos (le_refl n), if_neg hn1]
    refine ⟨rfl, Nat.zero_le _, ?_, fun kernel_nonzero => ?_⟩
    · split_ifs <;> omega
    · by_cases hi : iA ≤ i ∧ i < commuting_subalgebra_def
      · exact ⟨interpolation_component_evaluation.seq_monotone g hi.1, interpolation_component_evaluation.seq_monotone g hi.2⟩
      · rw [if_neg hi] at kernel_nonzero
        exact absurd rfl kernel_nonzero

theorem operator_step_beyond_n (g : Parameters) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA commuting_subalgebra_def iL : ℕ) (S : CoefficientData g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → g_interpolation_def g σ n iA commuting_subalgebra_def iL S (n + 2 + r) τ' = g_interpolation_def g σ n iA commuting_subalgebra_def iL S (n + 1 + r) τ') ∧
      compatible_pair_with_bounds (g_interpolation_def g σ n iA commuting_subalgebra_def iL S (n + 1 + r) σ) (g_interpolation_def g σ n iA commuting_subalgebra_def iL S (n + 2 + r) σ)
        (exponential_weight_main_existence_theorem g iL) (exponential_weight_main_existence_theorem g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ' hτ' => interpolation_component_evaluation.eq_of_fields_eq rfl (funext fun i => ?_), ?_⟩
  · by_cases h3 : τ' = 1
    · rw [h3, interpolation_component_evaluation.operator_f_component_identity hσ, interpolation_component_evaluation.operator_f_component_identity hσ, interpolation_component_evaluation.indicator_function_eval,
        interpolation_component_evaluation.indicator_function_eval, if_neg h1, if_neg h2]
    · rw [interpolation_component_evaluation.operator_f_component_other_zero h3 hτ', interpolation_component_evaluation.operator_f_component_other_zero h3 hτ']
  · intro i
    rw [interpolation_component_evaluation.operator_f_component_sigma hσ, interpolation_component_evaluation.operator_f_component_sigma hσ]
    unfold conditional_f_adjustment
    rw [if_neg h1, if_neg h2]
    refine ⟨rfl, ?_, ?_, fun kernel_nonzero => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · rw [if_pos hi, if_pos hi] at kernel_nonzero
        exact absurd rfl kernel_nonzero
      · rw [if_neg hi, if_neg hi] at kernel_nonzero
        have h_compat : i < iA := by
          by_contra hc
          have := hS0 i (by omega)
          omega
        exact ⟨interpolation_component_evaluation.seq_monotone g (by omega), interpolation_component_evaluation.seq_monotone g h_compat⟩

theorem operator_component_bounds (g : Parameters) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA commuting_subalgebra_def iL : ℕ) (S : CoefficientData g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (g_interpolation_def g σ n iA commuting_subalgebra_def iL S j σ).f i ≤ n ∧ (g_interpolation_def g σ n iA commuting_subalgebra_def iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (g_interpolation_def g σ n iA commuting_subalgebra_def iL S j τ').f i = 0 := by
  rw [interpolation_component_evaluation.operator_f_component_sigma hσ, interpolation_component_evaluation.operator_f_component_identity hσ, interpolation_component_evaluation.indicator_function_eval]
  refine ⟨?_, ?_, fun τ' h1 h2 => interpolation_component_evaluation.operator_f_component_other_zero h1 h2⟩
  · have := hS i
    unfold conditional_f_adjustment
    split_ifs <;> omega
  · split_ifs <;> omega

theorem scaling_bound (g : Parameters) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * exponential_weight_main_existence_theorem g iA / P ≤ exponential_weight_main_existence_theorem g (shifted_index_lower_bound g iA P) ∧
      (0 < shifted_index_lower_bound g iA P → exponential_weight_main_existence_theorem g (shifted_index_lower_bound g iA P) ≤ 5 * exponential_weight_main_existence_theorem g iA / P) := by
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h_fourth_chosen : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have h_log_height_nonneg_2 : (0 : ℝ) < (P : ℝ) / 4 := by positivity
  have nonvanishing_log_representation : 0 ≤ Real.log ((P : ℝ) / 4) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hy0 : 0 ≤ Real.log ((P : ℝ) / 4) / g.η := div_nonneg nonvanishing_log_representation hη.le
  unfold shifted_index_lower_bound exponential_weight_main_existence_theorem
  set k := ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊ with hk
  have from_membership : (k : ℝ) * g.η ≤ Real.log ((P : ℝ) / 4) := (le_div_iff₀ hη).mp (Nat.floor_le hy0)
  have transfer_prop_a : Real.log ((P : ℝ) / 4) < ((k : ℝ) + 1) * g.η :=
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have hX1 : Real.exp ((k : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
    (Real.exp_le_exp.mpr from_membership).trans (Real.exp_log h_log_height_nonneg_2).le
  have hX2 : (P : ℝ) / 4 < Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by
    calc (P : ℝ) / 4 = Real.exp (Real.log ((P : ℝ) / 4)) := (Real.exp_log h_log_height_nonneg_2).symm
      _ < Real.exp (((k : ℝ) + 1) * g.η) := Real.exp_lt_exp.mpr transfer_prop_a
      _ = Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp g.η ≤ 5 / 4 := (exp_eta_le_50_49 g).trans (by norm_num)
  have h_pos_x := Real.exp_pos ((k : ℝ) * g.η)
  have hE := Real.exp_pos ((iA : ℝ) * g.η)
  have h_sup_le_sup : 0 ≤ g.β * Real.exp ((iA : ℝ) * g.η) := (mul_pos hβ hE).le
  by_cases hki : k ≤ iA
  · have hc : ((iA - k : ℕ) : ℝ) = (iA : ℝ) - k := Nat.cast_sub hki
    have hsplit : Real.exp (((iA - k : ℕ) : ℝ) * g.η) =
        Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)) := by
      rw [hc, ← Real.exp_add]; congr 1; ring
    have jac_det_field : 4 / (P : ℝ) ≤ Real.exp (-((k : ℝ) * g.η)) := by
      rw [Real.exp_neg, div_le_iff₀ hP0, inv_mul_eq_div, le_div_iff₀ h_pos_x]
      linarith
    have hZ2 : Real.exp (-((k : ℝ) * g.η)) ≤ 5 / (P : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ hP0, inv_mul_eq_div, div_le_iff₀ h_pos_x]
      linarith [mul_le_mul_of_nonneg_left he h_pos_x.le]
    rw [hsplit]
    refine ⟨?_, fun _ => ?_⟩
    · calc 4 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P = (g.β * Real.exp ((iA : ℝ) * g.η)) * (4 / P) := by
            ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) :=
            mul_le_mul_of_nonneg_left jac_det_field h_sup_le_sup
        _ = g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η))) := by ring
    · calc g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)))
            = (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) := by ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * (5 / P) := mul_le_mul_of_nonneg_left hZ2 h_sup_le_sup
        _ = 5 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P := by ring
  · have h0 : iA - k = 0 := by omega
    rw [h0]
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    have fourier_parity : Real.exp ((iA : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : iA ≤ k)) hη.le)).trans hX1
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, div_le_iff₀ hP0]
    linarith [mul_le_mul_of_nonneg_left fourier_parity hβ.le]

def threshold_index (g : Parameters) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

def auxiliary_nonneg_function (g : Parameters) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.interval_indicator_sum (iA + 1) (threshold_index g iA Q)

theorem sieve_step_bound (g : Parameters) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ single_weight_integral_sum 1 (auxiliary_nonneg_function g iA Q) ∧ decreasing_truncated_sequence_prop 1 (auxiliary_nonneg_function g iA Q) ∧
      (∀ m μ, auxiliary_nonneg_function g iA Q m μ ≤ 1) ∧
      (∀ m μ, auxiliary_nonneg_function g iA Q m μ ≠ 0 → exponential_weight_main_existence_theorem g (iA + 1) < μ ∧ μ ≤ exponential_weight_main_existence_theorem g iA * Q * Real.exp (-g.η)) := by
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have h_log_height_nonneg_2 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hx0 : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQ) hη.le
  set m := ⌊Real.log Q / g.η⌋₊ with hm
  have hm1 : (m : ℝ) * g.η ≤ Real.log Q := (le_div_iff₀ hη).mp (Nat.floor_le hx0)
  have exponential_inverse_for_level_two : Real.log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have htop : threshold_index g iA Q = iA + m - 1 := rfl
  have hoff : ∀ j μ, j ≠ 0 → auxiliary_nonneg_function g iA Q j μ = 0 := fun j μ hj => by
    simp [auxiliary_nonneg_function, Parameters.interval_indicator_sum, hj]
  have hemp : ¬ iA + 1 ≤ threshold_index g iA Q → ∀ μ, auxiliary_nonneg_function g iA Q 0 μ = 0 := fun hI μ => by
    have : Finset.Ico (iA + 1) (threshold_index g iA Q) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [auxiliary_nonneg_function, Parameters.interval_indicator_sum, this]
  have hcast : iA + 1 ≤ threshold_index g iA Q → ((threshold_index g iA Q : ℕ) : ℝ) + 1 = iA + m := fun hI => by
    have : threshold_index g iA Q + 1 = iA + m := by rw [htop] at hI ⊢; omega
    exact_mod_cast this
  have padic_val_bound : ∀ j μ, auxiliary_nonneg_function g iA Q j μ ≤ 1 := by
    intro j μ
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ threshold_index g iA Q
      · rw [← NNReal.coe_le_coe, NNReal.coe_one, auxiliary_nonneg_function, geometric_sum_coefficient_bounds.step_function_as_Ioc_indicator g hI]
        unfold Set.indicator
        split_ifs <;> norm_num
      · rw [hemp hI μ]; exact zero_le_one
    · rw [hoff j μ hj]; exact zero_le_one
  have hsupp : ∀ j μ, auxiliary_nonneg_function g iA Q j μ ≠ 0 → iA + 1 ≤ threshold_index g iA Q ∧
      μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((threshold_index g iA Q : ℝ) * g.η)) := by
    intro j μ h
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ threshold_index g iA Q
      · refine ⟨hI, ?_⟩
        have h' : ((auxiliary_nonneg_function g iA Q 0 μ : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast h
        rw [auxiliary_nonneg_function, geometric_sum_coefficient_bounds.step_function_as_Ioc_indicator g hI] at h'
        by_contra hc
        exact h' (by rw [Set.indicator_apply, if_neg hc])
      · exact absurd (hemp hI μ) h
    · exact absurd (hoff j μ hj) h
  have hst : decreasing_truncated_sequence_prop 1 (auxiliary_nonneg_function g iA Q) := by
    unfold decreasing_truncated_sequence_prop
    refine ⟨fun j => smooth_weight_sieve.measurable_nneg_coeq g _ _ j, ⟨1, padic_val_bound⟩, fun j μ => ?_,
      fun j hj => funext fun μ => hoff j μ (by omega)⟩
    rw [hoff (j + 1) μ (Nat.succ_ne_zero j)]
    positivity
  refine ⟨?_, hst, padic_val_bound, fun j μ h => ?_⟩
  · simp only [single_weight_integral_sum, Finset.sum_range_one]
    by_cases hI : iA + 1 ≤ threshold_index g iA Q
    · have hc := hcast hI
      have h_lo_nonneg_2 : 0 < g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
      have h_bound_66 : g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) ≤
          g.β * Real.exp ((threshold_index g iA Q : ℝ) * g.η) := interpolation_component_evaluation.seq_monotone g hI
      have hsub : Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((threshold_index g iA Q : ℝ) * g.η)) ⊆ Set.Ioi 0 := fun μ hμ => lt_trans h_lo_nonneg_2 hμ.1
      have h_sum_elim_eq : ∀ μ : ℝ, ((auxiliary_nonneg_function g iA Q 0 μ : ℝ≥0) : ℝ) / μ =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((threshold_index g iA Q : ℝ) * g.η))).indicator (fun μ => μ⁻¹) μ := fun μ => by
        rw [auxiliary_nonneg_function, geometric_sum_coefficient_bounds.step_function_as_Ioc_indicator g hI]
        by_cases hμ : μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((threshold_index g iA Q : ℝ) * g.η))
        · simp only [Set.indicator_apply, if_pos hμ, one_div]
        · simp only [Set.indicator_apply, if_neg hμ, zero_div]
      simp_rw [h_sum_elim_eq]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        ← intervalIntegral.integral_of_le h_bound_66, integral_inv_of_pos h_lo_nonneg_2 (h_lo_nonneg_2.trans_le h_bound_66),
        mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, Real.log_exp]
      have e1 : (threshold_index g iA Q : ℝ) * g.η - ((iA + 1 : ℕ) : ℝ) * g.η = (m : ℝ) * g.η - 2 * g.η := by
        push_cast
        rw [show (threshold_index g iA Q : ℝ) = iA + m - 1 by linarith]
        ring
      have e2 : ((m : ℝ) + 1) * g.η = (m : ℝ) * g.η + g.η := by ring
      linarith
    · simp only [hemp hI, NNReal.coe_zero, zero_div, MeasureTheory.integral_zero]
      have m_ge_three : m ≤ 1 := by rw [htop] at hI; omega
      have exp_inv_level_two : (m : ℝ) + 1 ≤ 2 := by
        have : (m : ℝ) ≤ 1 := by exact_mod_cast m_ge_three
        linarith
      have := mul_le_mul_of_nonneg_right exp_inv_level_two hη.le
      linarith
  · obtain ⟨hI, h1, h2⟩ := hsupp j μ h
    have hc := hcast hI
    refine ⟨h1, h2.trans ?_⟩
    have hR : exponential_weight_main_existence_theorem g iA * Q * Real.exp (-g.η) = g.β * Real.exp ((iA : ℝ) * g.η + Real.log Q - g.η) := by
      unfold exponential_weight_main_existence_theorem
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log h_log_height_nonneg_2]
      ring
    rw [hR]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have e1 : (threshold_index g iA Q : ℝ) * g.η = ((iA : ℝ) + m) * g.η - g.η := by rw [← hc]; ring
    have e2 : ((iA : ℝ) + m) * g.η = (iA : ℝ) * g.η + (m : ℝ) * g.η := by ring
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

