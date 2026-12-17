module
public import Proofs.bounded_poly_mobius_data
public import Proofs.galois_invariant_integer

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

def galois_automorphism_fixed_point_existence : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : well_typed_assignment L) (q : ℕ), Over w q → Nat.card (L ≃ₐ[ℚ] L) < q →
    ∃ γ, maximal_galois_element w γ

def automorphism_power_fixes_valuation_elements_algebraic_height_bounds_5_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : well_typed_assignment L)
    (P : well_typed_assignment F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → maximal_galois_element w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) → ∀ y : F, (γ ^ (to_fin_conversion P (q : F)).toNat) (σ y) = σ y

def height_bound_with_permutation : Prop :=
  subalgebra_extension_existence.galois_invariant_element_is_integer → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : well_typed_assignment L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d))
    (e : Fin d → ℕ), good_hypothesis ζ x g → Over w q → d < q → maximal_galois_element w γ → galois_action_condition_algebraic_height_bounds_5 ζ x γ π →
    (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → branch_data d, (∀ a, (H a).perm = π ∧ (H a).branch_shift_constraint) ∧ matrix_determinant_algebraic_height_bounds_5 ζ x g H ≠ 0 ∧
      ∑ a, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) (x (A a)) -
          if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1)
        ≤ normalized_valuation_ratio_core_diophantine_approximation w q (Matrix.of fun a => g (A a)).det - normalized_valuation_ratio_core_diophantine_approximation w q (matrix_determinant_algebraic_height_bounds_5 ζ x g H) - valuation_indicator_algebraic_height_bounds_5 ζ x w H

def absolute_value_height_bound_algebraic_height_bounds_5_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (index_map_fin2_to_fin7 : AbsoluteValue L ℝ), (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → branch_data d, (∀ a, (H a).perm = 1 ∧ (H a).branch_shift_constraint) ∧ matrix_determinant_algebraic_height_bounds_5 ζ x g H ≠ 0 ∧
      ∑ a, truncated_valuation_sum (fun y => -Real.log (index_map_fin2_to_fin7 y)) (x (A a)) - s * (Real.log 2 - Real.log (index_map_fin2_to_fin7 ((d.factorial : ℕ) : L)))
        ≤ -Real.log (index_map_fin2_to_fin7 (Matrix.of fun a => g (A a)).det) + Real.log (index_map_fin2_to_fin7 (matrix_determinant_algebraic_height_bounds_5 ζ x g H))

def averaged_log_height_function {L : Type} [Field L] [NumberField L] (w : Nat.Primes → well_typed_assignment L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (normalized_valuation_ratio_core_diophantine_approximation (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def averaged_height_vanishes_algebraic_height_bounds_5_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → well_typed_assignment L) (τ : L →+* ℂ) (y : L),
    (∀ q : Nat.Primes, Over (w q) q) → y ≠ 0 → averaged_log_height_function w τ id y = 0

def valuation_degree_formula_algebraic_height_bounds_5_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : well_typed_assignment L)
    (q : ℕ) (P : well_typed_assignment F), Over w q → ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (to_fin_conversion P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def height_upper_bound_via_embedding_algebraic_height_bounds_5_2 : Prop :=
  valuation_degree_formula_algebraic_height_bounds_5_2 → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → well_typed_assignment L) (τ : L →+* ℂ) (x : F),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → diophantine_approximation_height_bounds.ht x ≤ averaged_log_height_function w τ (fun v => max v 0) (σ x)

def height_bound_with_discriminant_algebraic_height_bounds_5 : Prop :=
  valuation_degree_formula_algebraic_height_bounds_5_2 → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → well_typed_assignment L) (x : F) (P : Nat.Primes → (L ≃ₐ[ℚ] L) → well_typed_assignment F) (S : Finset Nat.Primes),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
    (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
    (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then 1 - 1 / (to_fin_conversion (P q g) ((q : ℕ) : F) : ℝ)
        else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
      diophantine_approximation_height_bounds.normalized_varying_places_height x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def galois_automorphism_fixed_point_main_implication : Prop :=
  galois_automorphism_fixed_point_existence → subalgebra_extension_existence.galois_invariant_element_is_integer → automorphism_power_fixes_valuation_elements_algebraic_height_bounds_5_2 → height_bound_with_permutation → absolute_value_height_bound_algebraic_height_bounds_5_2 → averaged_height_vanishes_algebraic_height_bounds_5_2 → valuation_degree_formula_algebraic_height_bounds_5_2 → height_upper_bound_via_embedding_algebraic_height_bounds_5_2 →
    height_bound_with_discriminant_algebraic_height_bounds_5 → finite_place_bounds

def galois_invariant_valuation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : well_typed_assignment L) (γ : L ≃ₐ[ℚ] L), valuation_approximately_fixed w γ → ∀ y, w.valuation L (γ y) = w.valuation L y

def branch_data_tuple_constructor {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) : branch_data d :=
  ⟨π, u, i, k, false⟩

def sum_identities_with_primitive_root : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (π : Equiv.Perm (Fin d))
    (u : Fin 3) (i : Fin d), IsPrimitiveRoot ζ d.factorial →
    ∑ k, (branch_data_tuple_constructor π u i k).pair_def ζ x = (d.factorial : L) * mobius_transforms u (x i) ∧
    ∑ k, (branch_data_tuple_constructor π u i k).braid_vector ζ x g = (d.factorial : L) • (mobius_derivatives u (x i) • g i)

def eigenvalue_valuation_bound : Prop :=
  subalgebra_extension_existence.galois_invariant_element_is_integer → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (w : well_typed_assignment L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ),
    IsPrimitiveRoot ζ d.factorial → galois_action_condition_algebraic_height_bounds_5 ζ x γ π →
    ζ ^ (k : ℕ) * γ ((branch_data_tuple_constructor π u i k).pair_def ζ x) = (branch_data_tuple_constructor π u i k).pair_def ζ x ∧
    (Over w q → d < q → maximal_galois_element w γ → (k : ℕ) ≠ 0 → 0 < e → (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
      (∀ j, w.valuation L (mobius_transforms u (x ((π ^ j) i))) ≤ 1) → (branch_data_tuple_constructor π u i k).pair_def ζ x ≠ 0 →
      1 / (e : ℝ) ≤ normalized_valuation_ratio_core_diophantine_approximation w q ((branch_data_tuple_constructor π u i k).pair_def ζ x))

def valuation_determinant_selection : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : well_typed_assignment L) {s : ℕ} {ι : Type} [Fintype ι] (u : Fin s → ι → Fin s → L),
    (Matrix.of fun a => ∑ k, u a k).det ≠ 0 → ∃ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det ≠ 0 ∧
      w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤ w.valuation L (Matrix.of fun a => u a (κ a)).det

def unit_decomposition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : well_typed_assignment L) (q : ℕ) (y : L), y ≠ 0 → y ≠ 1 → Over w q →
    ∃ u : Fin 3, w.valuation L (mobius_transforms u y) ≤ 1 ∧
      truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) y = normalized_valuation_ratio_core_diophantine_approximation w q (mobius_transforms u y) - normalized_valuation_ratio_core_diophantine_approximation w q (mobius_derivatives u y) ∧
      (w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 → normalized_valuation_ratio_core_diophantine_approximation w q (mobius_transforms u y) = 0)

def main_theorem_height_bound_implication : Prop := galois_invariant_valuation → sum_identities_with_primitive_root → eigenvalue_valuation_bound → valuation_determinant_selection → unit_decomposition → height_bound_with_permutation

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
