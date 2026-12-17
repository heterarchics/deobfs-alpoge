module
public import Proofs.graded_element_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)

private theorem filter_measure_nonneg (A : saturation_set → Prop) : 0 ≤ probability_x A := measureReal_nonneg

theorem field_condition_update (P : Nat.Primes) (n : ℕ) {ε δ : ℝ} (v : ℤ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : w.evasion_condition_field_sieve_construction_2 P n ε E signed_divisors.V)
    (hδ : probability_x (fun o => w.twisted_module_map 1 (def_height_bounds_and_constructions_4 signed_divisors v) o ≠ w.twisted_module_map 1 signed_divisors.X o + (v : 𝓞 L) * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤ δ) :
    w.evasion_condition_field_sieve_construction_2 P n (2 * ε + δ) (field_shift_add signed_divisors E (v : ZMod ((P : ℕ) ^ n))) fun α => w.twisted_module_map 1 (integer_vector signed_divisors v α) := by
  set s : ZMod ((P : ℕ) ^ n) := (v : ZMod ((P : ℕ) ^ n)) with hs
  let e : (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => Option.elim i.1 (f i + s * f (some (.inr signed_divisors.j), i.2)) fun _ => f i
      invFun := fun f i => Option.elim i.1 (f i - s * f (some (.inr signed_divisors.j), i.2)) fun _ => f i
      left_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp
      right_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp }
  refine ⟨?_, ?_⟩
  · convert independent_family_measure.equiv_preserves_valid_config hE.1 e
    all_goals first | rfl | (classical exact inferInstance)
  · rintro (_ | γ) τ'
    · have hA := hE.2 none τ'
      have hB := hE.2 (some (.inr signed_divisors.j)) τ'
      have hsub : ∀ o, field_shift_add signed_divisors E s (none, τ') o ≠ w.gamma_existence_2 P n (τ' • w.twisted_module_map 1 (integer_vector signed_divisors v none) o) →
          (E (none, τ') o ≠ w.gamma_existence_2 P n (τ' • signed_divisors.V none o) ∨
            E (some (.inr signed_divisors.j), τ') o ≠ w.gamma_existence_2 P n (τ' • signed_divisors.V (some (.inr signed_divisors.j)) o)) ∨
          w.twisted_module_map 1 (def_height_bounds_and_constructions_4 signed_divisors v) o ≠ w.twisted_module_map 1 signed_divisors.X o + (v : 𝓞 L) * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o := by
        intro o h
        by_contra hc
        push_neg at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply h
        show E (none, τ') o + s * E (some (.inr signed_divisors.j), τ') o = w.gamma_existence_2 P n (τ' • w.twisted_module_map 1 (def_height_bounds_and_constructions_4 signed_divisors v) o)
        have boolean_component_weight : τ' • ((v : 𝓞 L)) = (v : 𝓞 L) := by
          first
            | (rw [← zsmul_one, smul_comm, smul_one])
            | simp
        rw [h3, h1, h2, smul_add, smul_mul', map_add, boolean_component_weight]
        congr 1
        rw [hs, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul]
        rfl
      have h_e_eq_zero : 0 ≤ ε := le_trans (filter_measure_nonneg _) hA
      calc probability_x (fun o => field_shift_add signed_divisors E s (none, τ') o ≠ w.gamma_existence_2 P n (τ' • w.twisted_module_map 1 (integer_vector signed_divisors v none) o))
          ≤ probability_x (fun o => (E (none, τ') o ≠ w.gamma_existence_2 P n (τ' • signed_divisors.V none o) ∨
              E (some (.inr signed_divisors.j), τ') o ≠ w.gamma_existence_2 P n (τ' • signed_divisors.V (some (.inr signed_divisors.j)) o)) ∨
              w.twisted_module_map 1 (def_height_bounds_and_constructions_4 signed_divisors v) o ≠ w.twisted_module_map 1 signed_divisors.X o + (v : 𝓞 L) * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) :=
            measureReal_mono (fun o h => hsub o h)
        _ ≤ probability_x (fun o => E (none, τ') o ≠ w.gamma_existence_2 P n (τ' • signed_divisors.V none o)) +
              probability_x (fun o => E (some (.inr signed_divisors.j), τ') o ≠ w.gamma_existence_2 P n (τ' • signed_divisors.V (some (.inr signed_divisors.j)) o)) +
              probability_x (fun o => w.twisted_module_map 1 (def_height_bounds_and_constructions_4 signed_divisors v) o ≠ w.twisted_module_map 1 signed_divisors.X o + (v : 𝓞 L) * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) := by
            refine le_trans (measureReal_union_le _ _) ?_
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 2 * ε + δ := by linarith
    · have hA := hE.2 (some γ) τ'
      have h_delta_nonneg_3 : 0 ≤ δ := le_trans (filter_measure_nonneg _) hδ
      have h_e_eq_zero : 0 ≤ ε := le_trans (filter_measure_nonneg _) hA
      have heq : (fun o => field_shift_add signed_divisors E s (some γ, τ') o ≠ w.gamma_existence_2 P n (τ' • w.twisted_module_map 1 (integer_vector signed_divisors v (some γ)) o)) =
          fun o => E (some γ, τ') o ≠ w.gamma_existence_2 P n (τ' • signed_divisors.V (some γ) o) := rfl
      rw [heq]
      linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
