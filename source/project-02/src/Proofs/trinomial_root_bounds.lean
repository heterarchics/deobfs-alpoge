import Proofs.root_separation_bounds_2
import Proofs.discriminant_conductor_bound

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

def combined_field_map {R : Type} [CommRing R] (n : ℕ) (u : R) : R[X] := X ^ (n + 1) + (C ((n : R) ^ n) + C u * X) ^ n

def schwarz_lemma_polynomial : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F), 0 < n → (combined_field_map n u).Monic ∧
  (combined_field_map n u).natDegree = n + 1 ∧ (combined_field_map n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 ∧
  (u ^ (n + 1) ≠ (n + 1) ^ (n + 1) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (α : Fin (n + 1) → E), Function.Injective α ∧ combined_field_map n (algebraMap F E u) = ∏ i, (X - C (α i)))

def nonarchimedean_root_bounds_2 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (w : FinitePlace E), w u ≤ 1 → combined_field_map n u = ∏ i, (X - C (α i)) → w K ≤ max_pairwise_difference w.1 α

def root_separation_and_height : Prop := ∀ n : ℕ, 2 ≤ n → ∃ B ≥ (1 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (t : ℝ), IsIntegral ℤ u → combined_field_map n u = ∏ i, (X - C (α i)) → B ≤ t →
    (∀ v : InfinitePlace E, t ≤ v u) → finrank ℚ E * (n * Real.log t - B) ≤ pairwise_difference_log_height α

def finite_place_bound : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F) (m : ℕ), 0 < n → 0 < m →
  IsIntegral ℤ u → (∀ w : FinitePlace F, w m = 1 → w (n * (u ^ (n + 1) - (n + 1) ^ (n + 1))) = 1) →
    {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (combined_field_map n u) w}.Finite ∧ sum_log_abs_norm_places {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (combined_field_map n u) w} ≤ finrank ℚ F * Real.log m

def discriminant_bound : Prop := ∀ d m : ℕ, 0 < d → 0 < m → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : F), u ^ d = m ∧
  finrank ℚ F ≤ d ∧ Real.log |(NumberField.discr F : ℝ)| ≤ finrank ℚ F * ((d - 1) * (Real.log 2 + Real.log m / d))

def auxiliary_complex_polynomial (e : ℕ) (t : ℂ) : ℂ[X] :=
  X * (X ^ 2 - 1) ^ e - C (t / 2) * (X + 1) ^ (2 * e) - C (1 / (2 * t)) * (X - 1) ^ (2 * e)

def mobius_lift_polynomial : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ t : ℝ, B ≤ t → ∃ w : Fin (2 * e + 1) → ℂ,
  auxiliary_complex_polynomial e t = ∏ i, (X - C (w i)) ∧ t ≤ B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ∧
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ≤ B * t

def root_magnitude_inequality : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ (t : ℝ) (w : Fin (2 * e + 1) → ℂ), B ≤ t →
  auxiliary_complex_polynomial e t = ∏ i, (X - C (w i)) → (∀ i, w i ≠ 0) ∧ ∃ i j, t ≤ B * ‖w i‖ ∧ 2 * ‖w j‖ ≤ ‖w i‖

def sqrt_two_pell_approximation : Prop := ∀ e : ℕ, ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ size f ≤ B * t ∧
  (f.map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X) = C ((√2 : ℂ) ^ (2 * e + 1)) * auxiliary_complex_polynomial e t

def polynomial_root_factorization : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ f.Monic ∧
  f.natDegree = 2 * e + 1 ∧ f.coeff 0 ≠ 0 ∧ size f ≤ B * t ∧ t ≤ B * |(f.discr : ℝ)| ∧ |(f.discr : ℝ)| ≤ B * t ∧
    ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, t ≤ B * ‖α‖ ∧ 2 * ‖β‖ ≤ ‖α‖

def implication_schanuel_to_trinomial_properties : Prop := discriminant_formula_conjecture → schwarz_lemma_polynomial

def implication_schanuel_to_finite_place_bound : Prop := discriminant_formula_conjecture → schwarz_lemma_polynomial → nonarchimedean_root_bounds_2

def implication_finite_to_infinite_place : Prop := nonarchimedean_root_bounds_2 → root_separation_and_height

def implication_to_bad_prime_bound : Prop := conductor_properties_conjecture → schwarz_lemma_polynomial → finite_place_bound

def conjunction_of_hypotheses_chain_c : Prop := schwarz_lemma_polynomial → root_separation_and_height → finite_place_bound → binomial_factor

def condition_a_implication : Prop := schwarz_lemma_polynomial → root_separation_and_height → finite_place_bound → discriminant_bound → finrank_scaling

def condition_b_implication : Prop := discriminant_formula_conjecture → mobius_lift_polynomial → root_magnitude_inequality → sqrt_two_pell_approximation → polynomial_root_factorization

def condition_c_implication : Prop := polynomial_root_factorization → odd_degree_discriminant_root_separation

def condition_d_implication : Prop := discriminant_formula_conjecture → polynomial_root_factorization → reverse_polynomial_roots

structure valuation_subring_axioms : Prop where
  discriminant_bound_3 : discriminant_bound
  mobius_lift_poly : mobius_lift_polynomial
  aux_poly_eval : root_magnitude_inequality
  pell_approx : sqrt_two_pell_approximation
  schanuel_to_trinomial : implication_schanuel_to_trinomial_properties
  implication_2 : implication_schanuel_to_finite_place_bound
  finite_to_infinite : implication_finite_to_infinite_place
  bad_prime_bound : implication_to_bad_prime_bound
  hypotheses_chain : conjunction_of_hypotheses_chain_c
  cond_a_implies : condition_a_implication
  h_condition_b_2 : condition_b_implication
  cond_c_impl : condition_c_implication
  cond_d_implies : condition_d_implication

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (h₁ : discriminant_formula_conjecture) (h₂ : conductor_properties_conjecture) :
    binomial_factor ∧ finrank_scaling ∧ odd_degree_discriminant_root_separation ∧ reverse_polynomial_roots := by
  have schanuel_to_trinomial := s.schanuel_to_trinomial h₁
  have implication_2 := s.implication_2 h₁ schanuel_to_trinomial
  have finite_to_infinite := s.finite_to_infinite implication_2
  have bad_prime_bound := s.bad_prime_bound h₂ schanuel_to_trinomial
  have hypotheses_chain := s.hypotheses_chain schanuel_to_trinomial finite_to_infinite bad_prime_bound
  have cond_a_implies := s.cond_a_implies schanuel_to_trinomial finite_to_infinite bad_prime_bound s.discriminant_bound_3
  have h_condition_b_2 := s.h_condition_b_2 h₁ s.mobius_lift_poly s.aux_poly_eval s.pell_approx
  have cond_c_impl := s.cond_c_impl h_condition_b_2
  have cond_d_implies := s.cond_d_implies h₁ h_condition_b_2
  exact ⟨hypotheses_chain, cond_a_implies, cond_c_impl, cond_d_implies⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
