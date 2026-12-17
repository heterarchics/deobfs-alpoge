import Proofs.hasse_derivative_lift

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial witt_vector_height_assembly.hensel_lift_transcendence

section Defs
variable {L : Type} [Field L] [CharZero L]

def unit_coefficient_power_series_condition (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ hensel_lift_transcendence.hasse_derivative_list n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (power_series_log_derivative_at_zero s) ≤ 1

def valuation_exponent_approximation (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ hensel_lift_transcendence.hasse_derivative_list n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (power_series_log_derivative_at_zero s - ρ * e) < 1

def root_bound_property (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → unit_coefficient_power_series_condition w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (power_series_log_derivative_at_zero x) ≤ B

def root_valuation_property_schanuel_height_assembly (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → unit_coefficient_power_series_condition w n g →
    valuation_exponent_approximation w q ρ n g → ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (power_series_log_derivative_at_zero x - ρ * e) < 1

end Defs

def hasse_deriv_taylor_identity : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
    PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
        (∑ k ∈ Finset.range (g.natDegree + 1), (k : L) * (PowerSeries.coeff 0
            ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * power_series_log_derivative_at_zero y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * power_series_log_derivative_at_zero
            ((hasseDeriv k g).eval a) = 0

def power_series_order : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
  P.Monic → (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def comp_linear_taylor : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def hensel_lemma_power_series : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ hensel_lift_transcendence.hasse_derivative_list (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (normalized_derivative_hensel_lift_main_2 n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (hasse_charpoly n k g).eval ((hasseDeriv k g).eval a) = 0)

def factorial_valuation_bounds : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
  (m d : ℕ), m ≤ d → max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def nonarchimedean_valuation_root : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
  (e : ℕ → ℚ) (y : L), q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 →
      ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def valuation_linear_combination_bound_schanuel_height_assembly : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z eval2_hom_from_subring : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (eval2_hom_from_subring k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * eval2_hom_from_subring i = 0 →
  w (j - ρ * (f : L)) < 1

def valuation_bound_inductive_step_schanuel_height_assembly : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → root_bound_property w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    root_bound_property w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def unit_valuation_inductive_step_schanuel_height_assembly : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → root_bound_property w n 1 →
      root_bound_property w (n + 1) 1

def q_adic_approximation_inductive_step : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (q n : ℕ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    root_valuation_property_schanuel_height_assembly w q ρ n → root_valuation_property_schanuel_height_assembly w q ρ (n + 1)

def group_one_implication : Prop := power_series_polynomial_root_factorization → characteristic_polynomial_factorization → power_series_order → hensel_lemma_power_series
def hasse_deriv_coeff_bounds : Prop := unit_poly_coeff_bounds → power_series_order → hasse_deriv_taylor_identity → comp_linear_taylor → hensel_lemma_power_series →
    factorial_valuation_bounds → valuation_bound_inductive_step_schanuel_height_assembly
def monic_derivative_roots_set : Prop := unit_poly_coeff_bounds → power_series_order → hasse_deriv_taylor_identity → comp_linear_taylor → hensel_lemma_power_series →
    unit_valuation_inductive_step_schanuel_height_assembly
def hasse_deriv_valuation_lemmas : Prop :=
  unit_poly_coeff_bounds → power_series_order → hasse_deriv_taylor_identity → comp_linear_taylor → hensel_lemma_power_series → nonarchimedean_valuation_root → valuation_linear_combination_bound_schanuel_height_assembly →
      q_adic_approximation_inductive_step

section field_structure_main_convergence
variable {L : Type} [Field L] [CharZero L]

private theorem valuation_bound_base_case (w : AbsoluteValue L ℝ) (B : ℝ) : root_bound_property w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem base_case_q_adic_approximation (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    root_valuation_property_schanuel_height_assembly w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end field_structure_main_convergence

theorem main_result_schanuel_height_assembly (h₁ : hasse_deriv_taylor_identity) (h₂ : power_series_order) (h₃ : comp_linear_taylor)
    (h₄ : group_one_implication)
    (h₅ : factorial_valuation_bounds) (h₆ : nonarchimedean_valuation_root) (h₇ : valuation_linear_combination_bound_schanuel_height_assembly) (h₈ : hasse_deriv_coeff_bounds) (h₉ : monic_derivative_roots_set)
    (h₁₀ : hasse_deriv_valuation_lemmas) :
    main_theorem_conjunction_hensel_lift_transcendence := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have s_component := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg total_coeff_degree hx hx0 hsym
    have bound : ∀ m ≤ d, root_bound_property w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact valuation_bound_base_case w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have poly_congruent_mod_uniformizer_implies_divisibility : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 → ∀ m ≤ d, root_valuation_property_schanuel_height_assembly w q ρ m := by
      intro q ρ hq h_q_in_omega_set hna hwq hρ m
      induction m with
      | zero => intro _; exact base_case_q_adic_approximation w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg total_coeff_degree hsym x hx hx0, ?_⟩
    intro q ρ hq h_q_in_omega_set hna hwq hρ hcong
    exact poly_congruent_mod_uniformizer_implies_divisibility q ρ hq h_q_in_omega_set hna hwq hρ n hn g hg total_coeff_degree hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg total_coeff_degree hx hna hd hsym
    have chain_from_atTop_convergence : ∀ m ≤ d, root_bound_property w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact valuation_bound_base_case w _
      | succ m ih => intro hm; exact s_component L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [power_series_log_derivative_at_zero]
    · exact chain_from_atTop_convergence n hn g hg total_coeff_degree hsym x hx hx0

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
