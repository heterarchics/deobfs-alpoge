import Proofs.mobius_branch_data
import Proofs.valuation_ratio_axioms

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open NumberField IsDedekindDomain

def galois_valuation_existence : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : height_one_spectrum_number_field_height_closure L) (q : ℕ),
    prime_in_valuation_ideal w q → Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ, is_generator_of_galois_group w γ

def field_embedding_valuation_transfer : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : height_one_spectrum_number_field_height_closure L) (P : height_one_spectrum_number_field_height_closure F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), prime_in_valuation_ideal w q →
        is_generator_of_galois_group w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) →
    ∀ y : F, (γ ^ (height_one_valuation_log P (q : F)).toNat) (σ y) = σ y

def height_bound_with_valuation_correction : Prop :=
  valuation_ratio_properties.integral_element_on_fixed_subfield →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : height_one_spectrum_number_field_height_closure L) (q : ℕ) (γ : L ≃ₐ[ℚ] L)
      (π : Equiv.Perm (Fin d)) (e : Fin d → ℕ),
      good_hypothesis ζ x g → prime_in_valuation_ideal w q → d < q → is_generator_of_galois_group w γ → galois_compatibility_condition_number_field_height_closure ζ x γ π →
      (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
      ∃ H : Fin s → branch_data d, (∀ a, (H a).perm = π ∧ (H a).bounded_error_term) ∧ jacobian_matrix_outside_set ζ x g H ≠ 0 ∧
        ∑ a, (truncated_valuation_sum (valuation_ratio w q) (x (A a)) -
            if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then
              1 - 1 / (e (A a) : ℝ)
            else 1)
          ≤ valuation_ratio w q (Matrix.of
              fun a => g (A a)).det - valuation_ratio w q (jacobian_matrix_outside_set ζ x g H) -
            valuation_indicator_number_field_height_closure ζ x w H

def absolute_value_height_bound_number_field_height_closure : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (index_map_fin2_to_fin7 : AbsoluteValue L ℝ),
    (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → branch_data d, (∀ a, (H a).perm = 1 ∧ (H a).bounded_error_term) ∧ jacobian_matrix_outside_set ζ x g H ≠ 0 ∧
      ∑ a, truncated_valuation_sum (fun y => -Real.log (index_map_fin2_to_fin7 y)) (x (A a)) -
          s * (Real.log 2 - Real.log (index_map_fin2_to_fin7 ((d.factorial : ℕ) : L)))
        ≤ -Real.log (index_map_fin2_to_fin7 (Matrix.of fun a => g (A a)).det) + Real.log (index_map_fin2_to_fin7 (jacobian_matrix_outside_set ζ x g H))

def averaged_log_height {L : Type} [Field L] [NumberField L] (w : Nat.Primes → height_one_spectrum_number_field_height_closure L) (τ : L →+* ℂ)
    (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (valuation_ratio (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def averaged_log_height_vanishes_number_field_height_closure_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → height_one_spectrum_number_field_height_closure L)
    (τ : L →+* ℂ) (y : L), (∀ q : Nat.Primes, prime_in_valuation_ideal (w q) q) → y ≠ 0 → averaged_log_height w τ id y = 0

def valuation_count_identity_number_field_height_closure_3 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : height_one_spectrum_number_field_height_closure L) (q : ℕ) (P : height_one_spectrum_number_field_height_closure F), prime_in_valuation_ideal w q →
    ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (height_one_valuation_log P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def height_lower_bound_number_field_height_closure : Prop :=
  valuation_count_identity_number_field_height_closure_3 →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → height_one_spectrum_number_field_height_closure L) (τ : L →+* ℂ) (x : F),
      (∀ q : Nat.Primes, prime_in_valuation_ideal (w q) q) → x ≠ 0 →
      diophantine_approximation_height_bounds.ht x ≤ averaged_log_height w τ (fun v => max v 0) (σ x)

def height_upper_bound_with_discriminant_number_field_height_closure : Prop :=
  valuation_count_identity_number_field_height_closure_3 →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → height_one_spectrum_number_field_height_closure L) (x : F)
      (P : Nat.Primes → (L ≃ₐ[ℚ] L) → height_one_spectrum_number_field_height_closure F) (S : Finset Nat.Primes),
      (∀ q : Nat.Primes, prime_in_valuation_ideal (w q) q) → x ≠ 0 → x ≠ 1 →
      (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
      (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
          (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then
            1 - 1 / (height_one_valuation_log (P q g) ((q : ℕ) : F) : ℝ)
          else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
        diophantine_approximation_height_bounds.normalized_varying_places_height x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def main_chain_implication_number_field_height_closure : Prop :=
  galois_valuation_existence → valuation_ratio_properties.integral_element_on_fixed_subfield → field_embedding_valuation_transfer → height_bound_with_valuation_correction → absolute_value_height_bound_number_field_height_closure →
    averaged_log_height_vanishes_number_field_height_closure_3 → valuation_count_identity_number_field_height_closure_3 → height_lower_bound_number_field_height_closure → height_upper_bound_with_discriminant_number_field_height_closure → finite_place_bounds

def mk_triple_data {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : branch_data d :=
  ⟨π, u, i, k, false⟩

def fixed_point_valuation_bound : Prop :=
  valuation_ratio_properties.integral_element_on_fixed_subfield →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
      (w : height_one_spectrum_number_field_height_closure L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
      (k : Fin d.factorial) (e : ℕ),
      IsPrimitiveRoot ζ d.factorial → galois_compatibility_condition_number_field_height_closure ζ x γ π →
      ζ ^ (k : ℕ) * γ ((mk_triple_data π u i k).sieve_main_bound ζ x) = (mk_triple_data π u i k).sieve_main_bound ζ x ∧
      (prime_in_valuation_ideal w q → d < q → is_generator_of_galois_group w γ → (k : ℕ) ≠ 0 → 0 < e →
        (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
        (∀ j, w.valuation L (mobius_transforms u (x ((π ^ j) i))) ≤ 1) →
        (mk_triple_data π u i k).sieve_main_bound ζ x ≠ 0 →
        1 / (e : ℝ) ≤ valuation_ratio w q ((mk_triple_data π u i k).sieve_main_bound ζ x))

end multivariate_polynomial_homogeneous.number_field_height_closure
