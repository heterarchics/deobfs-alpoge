module

public import Proofs.bilinear_variance_decomp
public import Proofs.balanced_option_counting

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open Real

variable {G : Type*} [Group G] [Fintype G]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

def option_to_seq {K : Type} (g : K → ℕ → ℝ) : Option K → ℕ → ℝ
  | none => fun _ => 0
  | some t => g t

noncomputable def averaged_partial_seq (alg_closure_zmod_p_unitary_approximation_setup : ℕ → Type) (g : ∀ n, alg_closure_zmod_p_unitary_approximation_setup n → ℕ → ℝ) (ρ : ∀ n, F → Option (alg_closure_zmod_p_unitary_approximation_setup n)) :
    G → ℕ → ℕ → ℕ → ℝ :=
  fun _ _ n j => (Fintype.card F : ℝ)⁻¹ * ∑ y, option_to_seq (g n) (ρ n y) j

open scoped Classical in
noncomputable def localized_averaged_seq (η : ℝ) (alg_closure_zmod_p_unitary_approximation_setup : ℕ → Type) (g : ∀ n, alg_closure_zmod_p_unitary_approximation_setup n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (alg_closure_zmod_p_unitary_approximation_setup n)) (approximation_step_frobenius_approximation_convergence : ι → G) (num start : ι → ℕ) (i : ι) (y : F) : G → ℝ → ℝ :=
  fun τ u => if approximation_step_frobenius_approximation_convergence i = τ then stepped_function_value η (option_to_seq (g (num i)) (ρ (num i) y)) (start i) u else 0

theorem scalar_mul_sum_commute_transform {Y : Type} [Fintype Y] (η : ℝ) (ψ : Y → ℕ → ℝ) (c : ℝ) (s : ℕ) (u : ℝ) :
    c * ∑ y, stepped_function_value η (ψ y) s u = stepped_function_value η (fun j => c * ∑ y, ψ y j) s u := by
  unfold stepped_function_value
  split_ifs <;> simp

theorem localized_eq_transformed_averaged (η : ℝ) (alg_closure_zmod_p_unitary_approximation_setup : ℕ → Type) (g : ∀ n, alg_closure_zmod_p_unitary_approximation_setup n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (alg_closure_zmod_p_unitary_approximation_setup n)) (approximation_step_frobenius_approximation_convergence : ι → G) (num start : ι → ℕ) (i : ι) :
    average_over_f (localized_averaged_seq η alg_closure_zmod_p_unitary_approximation_setup g ρ approximation_step_frobenius_approximation_convergence num start i) =
      basis_polynomial η (averaged_partial_seq (G := G) alg_closure_zmod_p_unitary_approximation_setup g ρ) approximation_step_frobenius_approximation_convergence num start i := by
  classical
  funext τ u
  simp only [average_over_f, localized_averaged_seq, basis_polynomial, averaged_partial_seq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  split_ifs
  · exact scalar_mul_sum_commute_transform η _ _ _ _
  · simp

theorem sum_localized_eq_global_transform (η : ℝ) (alg_closure_zmod_p_unitary_approximation_setup : ℕ → Type) (g : ∀ n, alg_closure_zmod_p_unitary_approximation_setup n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (alg_closure_zmod_p_unitary_approximation_setup n)) (approximation_step_frobenius_approximation_convergence : ι → G) (num start : ι → ℕ) :
    ∑ i, average_over_f (localized_averaged_seq η alg_closure_zmod_p_unitary_approximation_setup g ρ approximation_step_frobenius_approximation_convergence num start i) =
      group_indexed_step_sum η (averaged_partial_seq (G := G) alg_closure_zmod_p_unitary_approximation_setup g ρ) approximation_step_frobenius_approximation_convergence num start := by
  rw [decomposition_equals_sum_components]
  exact Finset.sum_congr rfl fun i _ => localized_eq_transformed_averaged η alg_closure_zmod_p_unitary_approximation_setup g ρ approximation_step_frobenius_approximation_convergence num start i

theorem commute_injective_map_transform (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {η β : ℝ} (hη : 0 < η)
    (hβ : β ≤ Real.log 2) (alg_closure_zmod_p_unitary_approximation_setup : ℕ → Type) (g : ∀ n, alg_closure_zmod_p_unitary_approximation_setup n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (alg_closure_zmod_p_unitary_approximation_setup n)) (hg0 : ∀ n t (j : ℕ), β < ((j : ℝ) + 1) * η → g n t j = 0)
    (hgb : ∀ n t j, |g n t j| ≤ n) (approximation_step_frobenius_approximation_convergence : ι → G) (num start : ι → ℕ) (e : ι → F)
    (he : Function.Injective e) :
    normalized_double_sum (fun index_map_fin2_to_fin7 => spectral_character_approximation.prime_expansion_integral sh K0 T
        (affine_combination_sum e (localized_averaged_seq η alg_closure_zmod_p_unitary_approximation_setup g ρ approximation_step_frobenius_approximation_convergence num start) index_map_fin2_to_fin7)) =
      spectral_character_approximation.prime_expansion_integral sh K0 T (group_indexed_step_sum η (averaged_partial_seq (G := G) alg_closure_zmod_p_unitary_approximation_setup g ρ) approximation_step_frobenius_approximation_convergence num start) := by
  classical
  have h_opt_zero : ∀ n (o : Option (alg_closure_zmod_p_unitary_approximation_setup n)) (j : ℕ), β < ((j : ℝ) + 1) * η → option_to_seq (g n) o j = 0 := by
    intro n o j hj
    cases o with
    | none => rfl
    | some t => exact hg0 n t j hj
  have h_seq_bound : ∀ n (o : Option (alg_closure_zmod_p_unitary_approximation_setup n)) (j : ℕ), |option_to_seq (g n) o j| ≤ n := by
    intro n o j
    cases o with
    | none => simp [option_to_seq]
    | some t => exact hgb n t j
  have hX : ∀ i y, chain_and_tails_property (localized_averaged_seq η alg_closure_zmod_p_unitary_approximation_setup g ρ approximation_step_frobenius_approximation_convergence num start i y) := by
    intro i y τ
    refine ⟨?_, num i, fun u => ?_⟩
    · unfold localized_averaged_seq
      split_ifs
      · exact measurable_partial_sum _ _ _
      · exact measurable_const
    · unfold localized_averaged_seq
      split_ifs
      · exact partial_sum_bounded (Nat.cast_nonneg _) (h_seq_bound _ _) _ _
      · simp
  have hA : ∀ i, ∃ A : ℝ, ∀ y τ v, localized_averaged_seq η alg_closure_zmod_p_unitary_approximation_setup g ρ approximation_step_frobenius_approximation_convergence num start i y τ v ≠ 0 →
      A ≤ v ∧ v < A + β := by
    intro i
    refine ⟨(start i : ℝ) * η, fun y τ v boolean_component_weight => ?_⟩
    unfold localized_averaged_seq at boolean_component_weight
    split_ifs at boolean_component_weight
    · exact support_interval_membership hη (h_opt_zero _ _) boolean_component_weight
    · exact absurd rfl boolean_component_weight
  rw [← sum_localized_eq_global_transform]
  exact sum_decomposition_additivity sh K0 T e he _ hX hβ hA

end spectral_character_approximation.prime_sum_bounded_measurable
