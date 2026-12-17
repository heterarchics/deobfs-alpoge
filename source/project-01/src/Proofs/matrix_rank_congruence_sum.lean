import Proofs.quadratic_form_vanishing
import Proofs.complex_exp_symmetry_2

namespace matrix_quadratic_forms_2.solution_search_encoding

open Finset Matrix ring_automorphism_lifting.K multivariable_power_series_bounds

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def matrix_rank {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ := (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def sub_module_monotone_structure (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop := ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (sub_module_monotone_structure q x y) := by
  unfold sub_module_monotone_structure
  infer_instance

variable {M : ℕ} (ζ : R) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → R)

def indicator_map (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with sub_module_monotone_structure M (l + u) (approximation_hypotheses_valuation_definitions.up r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((approximation_hypotheses_valuation_definitions.up r).1 ⬝ᵥ q' - (approximation_hypotheses_valuation_definitions.up r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def pi_sum_definition {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (approximation_hypotheses_valuation_definitions.up (μ j)).1 i) ∧ ∀ i i', ∑ j, (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (approximation_hypotheses_valuation_definitions.up (μ j)).2) % M ^ 2).toNat)

def main_hypothesis : Prop :=
  let D := complexity_bound_B (aux_func_three_pow g M)
  let row_at_label := pi_sum_definition (g := g) (M := M) (D := D) (t := aux_func_three_pow g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4, ∃ b, sub_module_monotone_structure (M / 2) (approximation_hypotheses_valuation_definitions.up b) ((M / 4) • approximation_hypotheses_valuation_definitions.up a) ∧ y b ≠ 0) ∧
      matrix_rank (fun o : Option _ => o.elim (fun μ => ∏ j, ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) row_at_label) =
        matrix_rank row_at_label

instance : Decidable (main_hypothesis ζ y) := by
  unfold main_hypothesis
  infer_instance

end matrix_quadratic_forms_2.solution_search_encoding
