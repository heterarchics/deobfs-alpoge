module
public import Proofs.witt_eval_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

structure main_structure_prop (ι κ : Type) [Fintype ι] [Fintype κ] (c N : ℕ) where
  ρ : κ → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  η : ι → MvPolynomial (ι ⊕ Option κ) ℤ
  degree_bound_6 : ∀ i, (ρ i).totalDegree ≤ c
  total_degree_le_c : Δ.totalDegree ≤ c
  support : ∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
    ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))
  aeval_membership : ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
    Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
      Ideal.span {X (.inr none) * rename .inl Δ - 1}

namespace main_structure_prop
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : main_structure_prop ι κ c p) (K : Type) [Field K]

def shift : witt_mv_polynomial K 2 ι →ₐ[K] witt_mv_polynomial K 2 (ι ⊕ Option κ) := ev K _ fun l =>
  teichm_ller_lift p (fun _ : ι ⊕ Option κ => 2) K (.inl l) + WittVector.teichmuller p ((def_witt_eval_poly p K (S.η l)).coeff 0)

def lifted_witt_vector_map : tree_truncation_data p (ι ⊕ Option κ) (Polynomial (Polynomial (witt_mv_polynomial K 2 ι)))
  | .inl l => WittVector.map (Polynomial.C.comp Polynomial.C) (teichm_ller_lift p (fun _ : ι => 2) K l)
  | .inr none => WittVector.teichmuller p (Polynomial.C Polynomial.X)
  | .inr (some i) => WittVector.teichmuller p
      (Polynomial.X * Polynomial.C (Polynomial.C ((def_witt_eval_poly p K (S.ρ i)).coeff 0)))

def frobenius_like_operator (A : witt_mv_polynomial K 2 ι) : witt_mv_polynomial K 2 ι :=
  ∑ j ∈ Finset.range p, Polynomial.eval ((def_witt_eval_poly p K S.Δ).coeff 0)
    (Polynomial.reflect (2 * p) ((ev K _ (S.lifted_witt_vector_map K) (S.shift K A)).coeff j))

def ideal_from_coefficients_witt_vector_bounded_forms : Ideal (witt_mv_polynomial K 2 (ι ⊕ Option κ)) :=
  Ideal.span (Set.range fun i : κ => (def_witt_eval_poly p K (X (.inr (some i)))).coeff 0) ^ p ⊔
    Ideal.span {(def_witt_eval_poly p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0}
end main_structure_prop

def universal_property_scheme_ball_containment_transcendence (P : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (_ : main_structure_prop ι κ c p) (K : Type)
    [Field K], Prop) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (S : main_structure_prop ι κ c p)
  (K : Type) [Field K] [CharP K p], P ι κ c p S K

def shift_boundedness_property : Prop := universal_property_scheme_ball_containment_transcendence fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ s γ : ℝ), 0 ≤ t₀ → 0 ≤ s →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ,
    S.shift K A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)) γ

def pull_filtration_bound : Prop := universal_property_scheme_ball_containment_transcendence fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ, S.frobenius_like_operator K A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + 4 * c * t₀)

def operator_linearity_property : Prop := universal_property_scheme_ball_containment_transcendence fun _ _ _ _ _ p _ S K _ => IsLinearMap K (S.frobenius_like_operator K) ∧
  ∀ h A, S.frobenius_like_operator K (def_witt_coeff_power p K h * A) = def_witt_coeff_power p K h * S.frobenius_like_operator K A

def evaluation_coefficient_identity_ball_containment_transcendence : Prop := universal_property_scheme_ball_containment_transcendence fun ι _ _ _ _ p _ S K _ => ∀ x : tree_truncation_data p ι K,
  good_point_with_nonzero_eval (Set.range S.ρ) S.Δ x → ∀ A,
    ev K _ x (S.frobenius_like_operator K A) = (aeval x S.Δ).coeff 0 ^ (2 * p) * ev K _ x A

def shift_teichmuller_relation : Prop := universal_property_scheme_ball_containment_transcendence fun ι κ _ _ _ p _ S K _ => ∀ i, ∀ j < 2,
  S.shift K ((def_witt_eval_poly p K (S.ρ i)).coeff j) - (def_witt_eval_poly (ι := ι ⊕ Option κ) p K (rename .inl (S.ρ i)) +
    WittVector.teichmuller p (-(def_witt_eval_poly (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0)).coeff j ∈
      S.ideal_from_coefficients_witt_vector_bounded_forms K

def valuation_bound_property_ball_containment_transcendence : Prop := universal_property_scheme_ball_containment_transcendence fun _ _ _ _ c p _ S K _ => p ≠ 2 → (def_witt_eval_poly p K S.Δ).coeff 0 ≠ 0 →
  ∀ b, ∀ A ∈ def_span_submodule p K S.ρ b, S.frobenius_like_operator K A ∈ def_shifted_submodule p K S.ρ (b + (9 * c + 2))

def degree_condition : Prop := coeff_truncation_and_eval_property → shift_boundedness_property → pull_filtration_bound
def value_condition : Prop := coeff_truncation_and_eval_property → shift_boundedness_property → evaluation_coefficient_identity_ball_containment_transcendence
def valuation_hypothesis_chain : Prop := coeff_truncation_and_eval_property → shift_boundedness_property → shift_teichmuller_relation → operator_linearity_property → pull_filtration_bound →
  valuation_bound_property_ball_containment_transcendence

theorem main_witt_vector_theorem_ball_containment_transcendence (weight : shift_boundedness_property) (T_structure_bundle : operator_linearity_property) (relations : shift_teichmuller_relation)
    (degree : degree_condition) (value : value_condition) (h_col_matrix_zero : valuation_hypothesis_chain) : implies_coeff_truncation_to_witness := by
  intro facts ι κ _ _ ρ Δ c hs h₁ h₂ p _ K _ _ hp h₀
  obtain ⟨η, h₃, h₄⟩ := hs p
  let S : main_structure_prop ι κ c p := ⟨ρ, Δ, η, h₁, h₂, h₃, h₄⟩
  refine ⟨(T_structure_bundle ι κ c p S K).1.mk' _, fun τ t₀ γ ht hτ A hA => ?_, (T_structure_bundle ι κ c p S K).2,
    value facts weight ι κ c p S K, h_col_matrix_zero facts weight relations T_structure_bundle (degree facts weight) ι κ c p S K hp h₀⟩
  refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (degree facts weight ι κ c p S K τ t₀ γ ht hτ A hA) a ha).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) ht]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
