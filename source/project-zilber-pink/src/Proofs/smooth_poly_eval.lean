import Proofs.group_action_period_domain
set_option autoImplicit false
noncomputable section
namespace automorphic_forms.complex_factorization
open Matrix Complex MvPolynomial matrix_quadratic_form_bounds automorphic_forms.is_regular_zero

variable {g : ℕ} {W : Set (triplet_structure g)} {Δ : Subgroup (multiplicative_submultiplicative g)}

section subalgebra_extension_existence

variable {M : ℕ}

lemma constant_function_is_smooth_period_domain_smoothness_and_growth (c : ℂ) : growth_condition_period_domain_smoothness_and_growth W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

lemma zero_function_is_smooth_period_domain_smoothness_and_growth (k : ℕ) : growth_condition_period_domain_smoothness_and_growth W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

lemma sum_preserves_condition {k : ℕ} {u v : triplet_structure g → ℂ} (hu : growth_condition_period_domain_smoothness_and_growth W Δ M k u) (boolean_component_weight : growth_condition_period_domain_smoothness_and_growth W Δ M k v) :
    growth_condition_period_domain_smoothness_and_growth W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := boolean_component_weight.bdd
  refine ⟨hu.jet_implies.add boolean_component_weight.jet_implies, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, boolean_component_weight.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖rational_theta_series M τ‖ ^ k + C₂ * ‖rational_theta_series M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖rational_theta_series M τ‖ ^ k := by ring

lemma smooth_product {a b : ℕ} {u v : triplet_structure g → ℂ} (hu : growth_condition_period_domain_smoothness_and_growth W Δ M a u) (boolean_component_weight : growth_condition_period_domain_smoothness_and_growth W Δ M b v) :
    growth_condition_period_domain_smoothness_and_growth W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := boolean_component_weight.bdd
  refine ⟨hu.jet_implies.mul boolean_component_weight.jet_implies, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, boolean_component_weight.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖rational_theta_series M τ‖ ^ a) * (C₂ * ‖rational_theta_series M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖rational_theta_series M τ‖ ^ (a + b) := by ring

end subalgebra_extension_existence

section Line

variable {κ : Type}

def row_update_single (b : κ → ℕ) (u : κ → triplet_structure g → ℂ) (τ : triplet_structure g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

lemma mv_to_univariate_eval_eq_matrix_quadratic_form_bounds (b : κ → ℕ) (u : κ → triplet_structure g → ℂ) (τ : triplet_structure g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (row_update_single b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [row_update_single]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [row_update_single, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

lemma coeff_bounded_by_M {M : ℕ} {b : κ → ℕ} {u : κ → triplet_structure g → ℂ}
    (hu : ∀ i, growth_condition_period_domain_smoothness_and_growth W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    growth_condition_period_domain_smoothness_and_growth W Δ M k fun τ => (row_update_single b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (row_update_single b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [row_update_single]
      rw [h]
      exact constant_function_is_smooth_period_domain_smoothness_and_growth a
    · have h : (fun τ => (row_update_single b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [row_update_single]
      rw [h]
      exact zero_function_is_smooth_period_domain_smoothness_and_growth _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact sum_preserves_condition (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (row_update_single b u τ (p * X i)).coeff k =
        if b i ≤ k then (row_update_single b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : row_update_single b u τ (p * X i) =
          row_update_single b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [row_update_single, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := smooth_product (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact zero_function_is_smooth_period_domain_smoothness_and_growth k

end Line

end automorphic_forms.complex_factorization
