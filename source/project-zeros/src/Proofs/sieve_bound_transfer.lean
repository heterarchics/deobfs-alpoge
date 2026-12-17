module
public import Proofs.sieve_weight_construction
public import Proofs.field_galois_approximation_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem sieve_main_bound_transfer {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hω : w.tendsto_to_zero_transverse_tendsto ω) {q : σ → ℕ}
    [∀ α, NeZero (q α)] {X : ∀ α, product_finite_type → vec_mod_q w.D (q α)} (hX : uniform_random_variable fun o α => X α o) {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S n a (scaled_pair_of_spectral_projections w X) B e) : uniform_distribution_property w ω S n a q B e := by
  intro X' hX'
  have h_xa_coeff_zero : uniform_random_variable fun o α => X' α o := by convert hX'
  obtain ⟨g, hg⟩ := uniform_random_variable.conj hX h_xa_coeff_zero
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (scaled_pair_of_spectral_projections w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • lift_vec_to_O (w.basis_poly_term 1) (X α.1 o) = α.2 • lift_vec_to_O (w.basis_poly_term 1) (X α.1 o')
      rw [h']⟩
  have key := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.move hst hω hV h g
  have e : scaled_pair_of_spectral_projections w X' = fun α => loc_action g (scaled_pair_of_spectral_projections w X α) := by
    funext α
    have hx : X' α.1 = fun o => (loc_action g fun o α => X α o) o α.1 := by rw [hg]
    unfold scaled_pair_of_spectral_projections
    rw [hx]
    rfl
  rw [e]
  convert key

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer
