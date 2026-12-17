module
public import Proofs.diophantine_approx_bounds
public import Proofs.diophantine_bound_params

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

def aux_32ndt (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

def bound_r_m_N (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def aux_d1n2 (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (aux_32ndt n d t + 1)

def aux_combined (n d t : ℕ) : ℕ := bound_r_m_N (2 * (n - 1)) (aux_32ndt n d t) + aux_d1n2 n d t + 4 * n

def aux_final (n d t : ℕ) : ℕ := 6 * aux_combined n d t + aux_32ndt n d t + 8 * (d + 2)

def aux_j0qk (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2

def aux_c_d (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2

def aux_composed_bound (B : ℕ → ℕ) (n d t : ℕ) : ℕ := aux_c_d (aux_j0qk (B (aux_final n d t)) (B (aux_final n d t)) (aux_final n d t)) d

def aux_param_d_t (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

def aux_param_t (t : ℕ) : ℕ := 12 * t + 11

def aux_bound_C (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (aux_param_d_t d t) d (aux_param_t t) + 8 * (d + 2) * (t + 1))

end bounded_height_framework.diophantine_approximation_bounds_2

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def poly_shift_sequence : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

def exponent_sequence (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

def gamma_sequence (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

def nonvanishing_condition_diophantine_approximation_bounds_3_2 (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (fun j => aeval (teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (phi_polynomial_shift F j)) τ
      (gamma_sequence γ₀ γ₁)
      (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (poly_shift_sequence j f)) ^ exponent_sequence K (3 * h) j f) 2,
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 3 => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (evaluation_triple F x y)) P ≠ 0

def main_property_diophantine_approximation_bounds_3_2 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → eval_two_var F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ negation_vector D ≤ k * (1 + Real.log (continuity_law_structure F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → eval_two_var F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    nonvanishing_condition_diophantine_approximation_bounds_3_2 p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

def parameter_constraints_diophantine_approximation_bounds_3_3 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

def admissible_implies_main (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, parameter_constraints_diophantine_approximation_bounds_3_3 n d (aux_final n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      main_property_diophantine_approximation_bounds_3_2 n d (aux_final n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

def main_conjecture_diophantine_approximation_bounds_3_2 : Prop := admissible_implies_main height_condition_kappa

def admissible_with_bound (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → height_inequality_condition d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def log_bound_property_diophantine_approximation_bounds_3 (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → eval_two_var F x y ≠ 0 →
    C * (1 + Real.log (continuity_law_structure F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(eval_two_var F x y : ℝ)|

def log_bound_from_main_diophantine_approximation_bounds_3 : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → parameter_constraints_diophantine_approximation_bounds_3_3 n d k K h e t₀ κ → main_property_diophantine_approximation_bounds_3_2 n d k K h e t₀ κ →
    witt_vector_submodule_bounds (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → eval_two_var F 1 0 ≠ 0 → log_bound_property_diophantine_approximation_bounds_3 d κ (aux_j0qk J₀ Q k) F

def bound_propagation_diophantine_approximation_bounds_3 : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → eval_two_var F 1 0 ≠ 0 → log_bound_property_diophantine_approximation_bounds_3 d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → height_inequality_condition d κ 0 (aux_c_d C d) F

def final_conjecture : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, computable_constant_property_alt C → effective_roth_bound (aux_bound_C C)

end bounded_height_framework.diophantine_approximation_bounds_2
