module
public import Proofs.weierstrass_height_bounds_6
public import Proofs.auxiliary_height_bounds
public import Proofs.multivariable_height_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField Height Real Module MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding mordell_heights_and_laurent_derivatives pair_decomposition_height_bounds

def independent_set_with_integer_witness {N m : ℕ} (g : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N) : Prop :=
  (∀ p : MvPolynomial (Fin m) ℚ, rename I p ∈ P → p = 0) ∧
    ∀ a, ∃ H : MvPolynomial (Option (Fin m)) ℤ, H ≠ 0 ∧ bounded_height_number_field_structure g H ∧
      aeval (fun o : Option (Fin m) => o.elim (X a) fun j => X (I j)) H ∈ P

def height_bound_with_subsets (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    prime_ideal_conditions P → independent_set_with_integer_witness g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), ideal_vanishes_at_height_bounds_special_sets P e →
      distinct_nonzero_tuple e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        bounded_algebraic_dependence (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, normalized_log_height_height_bounds_special_sets (inverse_shift_map (S i) e (x i)) ≤ restricted_height_sum_pair_decomposition_height_bounds S e x +
            (1 / (g + 1) : ℝ) * normalized_log_height_height_bounds_special_sets (prepend_one_append e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def height_bound_without_subsets (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    prime_ideal_conditions P → independent_set_with_integer_witness g P I →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), ideal_vanishes_at_height_bounds_special_sets P e →
      distinct_nonzero_tuple e → (∀ i a, x i ≠ e a) →
        bounded_algebraic_dependence (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, normalized_log_height_height_bounds_special_sets (inverse_differences e (x i)) ≤ extended_height_sum e x +
            (1 / (g + 1) : ℝ) * normalized_log_height_height_bounds_special_sets (prepend_one_append e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def height_bound_subsets_bounded_degree (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    prime_ideal_conditions P → independent_set_with_integer_witness g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      ideal_vanishes_at_height_bounds_special_sets P e → distinct_nonzero_tuple e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        bounded_algebraic_dependence (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, normalized_log_height_height_bounds_special_sets (inverse_shift_map (S i) e (x i)) ≤ restricted_height_sum_pair_decomposition_height_bounds S e x +
            (1 / (g + 1) : ℝ) * normalized_log_height_height_bounds_special_sets (prepend_one_append e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def height_bound_no_subsets_bounded_degree (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    prime_ideal_conditions P → independent_set_with_integer_witness g P I →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      ideal_vanishes_at_height_bounds_special_sets P e → distinct_nonzero_tuple e → (∀ i a, x i ≠ e a) →
        bounded_algebraic_dependence (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, normalized_log_height_height_bounds_special_sets (inverse_differences e (x i)) ≤ extended_height_sum e x +
            (1 / (g + 1) : ℝ) * normalized_log_height_height_bounds_special_sets (prepend_one_append e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def tower_bound_valuation_height_bounds_5_3 (g : ℕ) : ℕ := (g + 3) ^ (g + 3)

def composed_height_bound (B : ℕ → ℕ) (g : ℕ) : ℕ := B (tower_bound_valuation_height_bounds_5_3 g)

def composed_discriminant_bound (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := C (tower_bound_valuation_height_bounds_5_3 g) d

def composed_single_arg_bound (C : ℕ → ℕ) (g : ℕ) : ℕ := C (tower_bound_valuation_height_bounds_5_3 g)

def implies_height_bound_with_subsets : Prop := ∀ B C, main_auxiliary_statement B C →
  height_bound_with_subsets (composed_height_bound B) (composed_discriminant_bound C)

def implies_height_bound_without_subsets : Prop := ∀ B C, height_bound_with_subsets B C → height_bound_without_subsets B C

def implies_bounded_degree_subsets : Prop := ∀ B C, bounded_height_framework.V.height_bound_framework_2.height_bound_mL_over_d_variant B C →
  height_bound_subsets_bounded_degree (composed_height_bound B) (composed_single_arg_bound C)

def implies_bounded_degree_no_subsets : Prop :=
  ∀ B C, height_bound_subsets_bounded_degree B C → height_bound_no_subsets_bounded_degree B C

def computability_of_composed_bounds : Prop :=
  Computable tower_bound_valuation_height_bounds_5_3 ∧ (∀ B : ℕ → ℕ, Computable B → Computable (composed_height_bound B)) ∧
    ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (composed_discriminant_bound C)

end valuation_height_bounds_4
