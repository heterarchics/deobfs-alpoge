module
public import Proofs.diophantine_log_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

def admissible_condition (n d : ℕ) (κ : ℝ) : Prop := height_condition_kappa_alt n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def bound_property_diophantine_approximation_bounds_3_2 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → diophantine_approximation_bound_diophantine_approximation_bounds_3_4 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def bound_property_diophantine_approximation_bounds_3_3 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → diophantine_bound_with_sieve n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def bound_property_diophantine_approximation_bounds_3_4 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → coprime_root_log_bound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def exists_computable_bound_diophantine_approximation_bounds_3_2 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ bound_property_diophantine_approximation_bounds_3_2 admissible_condition fun n d t => C (n, d, t)

def exists_computable_bound_diophantine_approximation_bounds_3_3 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ bound_property_diophantine_approximation_bounds_3_3 admissible_condition fun n d t => C (n, d, t)

def exists_computable_bound_diophantine_approximation_bounds_3_4 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ bound_property_diophantine_approximation_bounds_3_4 admissible_condition fun n d t => C (n, d, t)

def specialized_bound_diophantine_approximation_bounds_3_2 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F →
    diophantine_approximation_bound_diophantine_approximation_bounds_3_4 (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

def specialized_bound_diophantine_approximation_bounds_3_3 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F →
    diophantine_bound_with_sieve (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

theorem equiv_diophantine_approximation_bounds_3_2 (C : ℕ → ℕ → ℕ → ℕ) : parametric_constant_bound C ↔ bound_property_diophantine_approximation_bounds_3_2 good_kappa_condition_disjunction C := Iff.rfl

theorem equiv_diophantine_approximation_bounds_3_3 (C : ℕ → ℕ → ℕ → ℕ) : computable_bound_multivar C ↔ bound_property_diophantine_approximation_bounds_3_3 good_kappa_condition_disjunction C := Iff.rfl

theorem equiv_diophantine_approximation_bounds_3_4 (C : ℕ → ℕ → ℕ → ℕ) : computable_bound_coprime_root C ↔ bound_property_diophantine_approximation_bounds_3_4 good_kappa_condition_disjunction C := Iff.rfl

theorem admissible_40_3_5_2_concrete :
    admissible_condition 40 3 (5 / 2) ∧ 2 * (1 / ((7 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) :=
  ⟨Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩

end bounded_height_framework.diophantine_approximation_bounds_2
