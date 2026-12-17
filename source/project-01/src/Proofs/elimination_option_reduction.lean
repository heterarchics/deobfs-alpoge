module
public import Proofs.noether_schwartz_fiber

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

def sum_option_elim {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i

def integral_matrix_smith_normal_form : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, bounded_height_number_field_conditions g (Y i)) →
  (∃ t : ℕ, t ≤ bounded_height_framework_2.option_elimination_reduction.aux_bound_exp M g ∧ bounded_height_framework_2.option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz (fun i => rename sum_option_elim (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ bounded_height_framework_2.option_elimination_reduction.aux_bound_exp M g ∧
      (∀ k, bounded_height_number_field_conditions (bounded_height_framework_2.option_elimination_reduction.aux_bound_exp M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0

def unit_variable_split : Prop := bounded_height_framework_2.option_elimination_reduction.uniform_fiber_transfer → integral_matrix_smith_normal_form

def elimination_without_option_statement : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, bounded_height_number_field_conditions g (Y i)) →
  bounded_height_framework_2.option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ bounded_height_framework_2.option_elimination_reduction.aux_bound_exp M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ bounded_height_framework_2.option_elimination_reduction.aux_bound_exp M g ∧
        (∀ k, bounded_height_number_field_conditions (bounded_height_framework_2.option_elimination_reduction.aux_bound_exp M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))

def elimination_injection_lemmas : Prop := integral_matrix_smith_normal_form → elimination_without_option_statement

def degree_shift_coefficient_bounds : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, bounded_height_number_field_conditions B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))

def height_inequality_lemmas : Prop := elimination_without_option_statement → degree_shift_coefficient_bounds → bounded_height_framework_2.option_elimination_reduction.diophantine_vanishing

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
