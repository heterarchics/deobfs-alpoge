module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_equidistribution_bound
import Proofs.cone_eval_mod_p
import Proofs.binomial_interpolation_bounds
import Proofs.cone_family_admissibility
import Proofs.sum_map_equivariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

private theorem surj_zmod_to (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : option_int_type, s.mk_word p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [option_int_type.mk_word]⟩

private theorem injectivity_small_gap {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    option_int_type.mk_word p (some x) ≠ option_int_type.mk_word p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem injective_on_fin3 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => option_int_type.mk_word p (some (three_point_finset v)) := by
  intro a b hab
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ a b : Fin 3, |three_point_finset b - three_point_finset a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, three_point_finset b - three_point_finset a = 0 → a = b := by decide
  by_contra kernel_nonzero_2
  exact injectivity_small_gap hp (fun h => kernel_nonzero_2 (hinj a b h)) (aeval_homogeneous_scaling_span_integrality_transcendence a b) hab

open Classical in
theorem prime_three_element_existence (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) :
    (Finset.univ.image fun i : Fin 3 => option_int_type.mk_word (P : ℕ) (some (three_point_finset i))).card = 3 ∧
      sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (0, 1) = option_int_type.mk_word (P : ℕ) (some 0) ∧
      ∃ ℓ : OnePoint (ZMod (P : ℕ)) → option_int_type, (∀ v, (ℓ v).mk_word (P : ℕ) = v) ∧
        ∀ i, ℓ (option_int_type.mk_word (P : ℕ) (some (three_point_finset i))) = some (three_point_finset i) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : Fact (1 < (P : ℕ)) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (injective_on_fin3 h7)]
    simp
  · simp [sieve_equidistribution.projective_point_mod_p_sieve_equidistribution, option_int_type.mk_word]
  · refine ⟨fun u => if hu : ∃ v : Fin 3, option_int_type.mk_word (P : ℕ) (some (three_point_finset v)) = u then some (three_point_finset hu.choose)
      else (surj_zmod_to (P : ℕ) u).choose, fun u => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hu
      · exact hu.choose_spec
      · exact (surj_zmod_to (P : ℕ) u).choose_spec
    · have hex : ∃ v : Fin 3, option_int_type.mk_word (P : ℕ) (some (three_point_finset v)) = option_int_type.mk_word (P : ℕ) (some (three_point_finset i)) := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex, injective_on_fin3 h7 hex.choose_spec]

open Classical in
theorem equivalence_of_two_counting_expressions {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) (t c ρ₀ : ℝ≥0) (g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0) (hg : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (g α))
    {E : product_finite_type → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) (ℓ : OnePoint (ZMod (P : ℕ)) → option_int_type)
    (hℓ : ∀ i, ℓ (option_int_type.mk_word (P : ℕ) (some (three_point_finset i))) = some (three_point_finset i)) (x : OnePoint (ZMod (P : ℕ))) :
    fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i : Fin 3 => option_int_type.mk_word (P : ℕ) (some (three_point_finset i)))
                          (sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) P n three_point_finset (fun i => some (three_point_finset i)) t (fun _ => c) (fun _ => ρ₀) (fun _ => g) E) x =
      fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i : Fin 3 => option_int_type.mk_word (P : ℕ) (some (three_point_finset i)))
        (fun v => span_of_finset_pairwise Finset.univ fun φ =>
          cone_family_by_option_int (w.sys P h7) n ((t * c) • sieve_equidistribution.scaled_weight_family ρ₀ g φ) (fun o l => E o (φ, l)) (ℓ v)) x := by
  have height_bound_bilinear : ∀ φ, all_satisfy_predicate n (sieve_equidistribution.scaled_weight_family ρ₀ g φ) := fun φ l => is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties.scalar_mult_preserves_condition_scalar_mult_equiv_constructions (hg (φ, l)) _
  refine dense_module_embedding.sum_congr_fun _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, option_int_type.mk_word (P : ℕ) (some (three_point_finset v')) = option_int_type.mk_word (P : ℕ) (some (three_point_finset v)) := ⟨v, rfl⟩
  have h_s_c_ne_zero : hex.choose = v := injective_on_fin3 h7 hex.choose_spec
  simp only [sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution]
  rw [dif_pos hex, hℓ v, h_s_c_ne_zero]
  unfold sieve_equidistribution.conditional_main_term
  rw [dif_pos h7, additive_combinatorics_sieve.scalar_mul_sum_commutes]
  congr 1
  funext φ
  exact (linear_in_first_arg (w.sys P h7) (height_bound_bilinear φ) (t * c) (admissible_system_maps.slice_preserves_admissibility P n hE φ) _).symm

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds
