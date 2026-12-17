module
public import Proofs.galois_field_data_construction
public import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace measure_house_bounds

private theorem card_D_positive_measure_house_bounds (w : main_construction_data_additive_combinatorics_sieve L) : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem counting_bound_main (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} (hω : w.monotone_predicate_le ω) (f : transcendental_witness L → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B K : ℝ} (hK : 0 < K) (hB : ∀ T : Finset (transcendental_witness L), ∑ q ∈ T, f q * w.normalized_log_norm_field_ext_galois_submodule q ≤ B) :
    ω.weight_exception_sum_bound ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, f (w.prime_index_pair P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.multiplicative_submultiplicative then f (w.prime_index_pair P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := card_D_positive_measure_house_bounds w
  have hT := hB (ω.S.attach.image fun P => w.prime_index_pair P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : transcendental_witness L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.prime_index_pair P.1 (hω P.2)) * w.normalized_log_norm_field_ext_galois_submodule (w.prime_index_pair P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), additive_combinatorics_sieve.Field.Ext.normalized_log_norm_field_ext_galois_submodule, main_construction_data_additive_combinatorics_sieve.prime_index_pair]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

private theorem log_max_n_one_eq_log_n (n : ℕ) : Real.log ((max n 1 : ℕ) : ℝ) = Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [max_eq_left h]

private theorem house_bound_by_H {x : ℤ} {H : ℕ} (hx : |x| ≤ (H : ℤ)) :
    NumberField.house (((x : 𝓞 L)) : L) ≤ (H : ℝ) := by
  have hc : (((x : 𝓞 L)) : L) = (x : L) := by push_cast; rfl
  rw [hc, NumberField.house_intCast]
  exact_mod_cast hx

end measure_house_bounds

open measure_house_bounds in
theorem local_distance_bound (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {k : ℕ} (E : w.matrix_family_structure k) (Q : ℕ) {M : ℝ}
    (hM : w.error_budget_field_ext_reduction_map w.supported_by_K_only E (Q + k) ≤ M) :
    ω.weight_exception_sum_bound (((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.is_real_vector : ℝ) + 1) * M) / ω.Λ)) fun P =>
      ∀ hP : P ∈ w.multiplicative_submultiplicative, ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k, E.matrix_family_local_compat (w.prime_index_pair P hP) E' →
        dist (w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((Q : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set ((-((v : ℕ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).box_sum_over_finite_set ((-((v : ℕ) : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 := by
  classical
  have h_matrix_eq : (0 : ℝ) ≤ (E.is_real_vector : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.is_real_vector : ℝ) + 1)) with h_k_def_2
  have abs_norm_pos_4 : 0 < K := by rw [h_k_def_2]; positivity
  set Hp : ℕ := max (Q + k) 1 with hHp
  have h_one_le_hp : 1 ≤ Hp := le_max_right _ _
  have hMb : w.error_budget_field_ext_reduction_map w.supported_by_K_only E Hp ≤ M := by
    have he : w.error_budget_field_ext_reduction_map w.supported_by_K_only E Hp = w.error_budget_field_ext_reduction_map w.supported_by_K_only E (Q + k) := by
      simp only [hHp, masking_structure.error_budget_field_ext_reduction_map, log_max_n_one_eq_log_n]
    rw [he]
    exact hM
  let pt : Option (Fin k) → ℤ := fun o => match o with
    | none => (Q : ℤ)
    | some v => -((v : ℕ) : ℤ)
  have existence_special_eigenvector : ∀ o, |pt o| ≤ (Hp : ℤ) := by
    intro o
    have h1 : ((Q + k : ℕ) : ℤ) ≤ (Hp : ℤ) := by exact_mod_cast le_max_left (Q + k) 1
    cases o with
    | none =>
      simp only [pt, Nat.abs_cast]
      push_cast at h1
      omega
    | some v =>
      simp only [pt, abs_neg, Nat.abs_cast]
      have boolean_component_weight := v.isLt
      push_cast at h1
      omega
  have h1 : |(1 : ℤ)| ≤ (Hp : ℤ) := by rw [abs_one]; exact_mod_cast h_one_le_hp
  have key : ∀ o : Option (Fin k), ω.weight_exception_sum_bound ((Fintype.card w.D : ℝ) * (4 * ((E.is_real_vector : ℝ) + 1) * M) / ω.Λ) fun P =>
      ∀ hP : P ∈ w.multiplicative_submultiplicative, ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k, E.matrix_family_local_compat (w.prime_index_pair P hP) E' →
        dist (w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((pt o : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 := by
    intro o
    have hp0 : ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    obtain ⟨-, -, err, h_kronecker, h_err_bound, hdist⟩ := w.entropy_admissible.node E ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) Hp hp0
      h_one_le_hp (house_bound_by_H (existence_special_eigenvector o)) (house_bound_by_H h1)
    have hm := counting_bound_main w hω err h_kronecker abs_norm_pos_4 fun T => (h_err_bound T).trans hMb
    refine prime_weight_structure.weight_exception_sum_bound.mono ω hm (le_of_eq ?_) ?_
    · rw [h_k_def_2]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.h_lambda_positive
      have h4 : (4 * ((E.is_real_vector : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP hSp E' h_k_exists_3
      have kernel_nonzero : ((w.prime_index_pair P hSp).1.ι (((pt o : ℤ) : 𝓞 L)), (w.prime_index_pair P hSp).1.ι (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        simp at h2
      have h2 := hdist (w.prime_index_pair P hSp) E' h_k_exists_3 kernel_nonzero
      have hc1 : (((pt o : ℤ) : 𝓞 L) : L) = ((pt o : ℤ) : L) := by push_cast; rfl
      have norm_inv_two_complex_le_one : (((1 : ℤ) : 𝓞 L) : L) = ((1 : ℤ) : L) := by push_cast; rfl
      have hi1 : (w.prime_index_pair P hSp).1.ι (((pt o : ℤ) : 𝓞 L)) = ((pt o : ℤ) : algebraic_closure_zmod P) := map_intCast _ _
      have norm_inv_two_i_complex_le_one : (w.prime_index_pair P hSp).1.ι (((1 : ℤ) : 𝓞 L)) = ((1 : ℤ) : algebraic_closure_zmod P) := map_intCast _ _
      dsimp only at h2
      rw [hc1, norm_inv_two_complex_le_one, hi1, norm_inv_two_i_complex_le_one] at h2
      have h_main_bound_2 : w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set (((pt o : ℤ) : L), ((1 : ℤ) : L))) =
          w.field_map (w.prime_index_pair P hSp) (E.prime_power_vanishing.box_sum_over_finite_set (((pt o : ℤ) : L), ((1 : ℤ) : L))) := by
        simp only [main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel, dif_pos hSp]
        rfl
      rw [h_main_bound_2]
      have hlt : 4 * (E.is_real_vector : ℝ) * err (w.prime_index_pair P hSp) < 1 := by
        have hP' := hP hSp
        have h_coeff_eq_15 : 4 * (E.is_real_vector : ℝ) * err (w.prime_index_pair P hSp) ≤ 4 * (E.is_real_vector : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP'.le (by positivity)
        have h3 : 4 * (E.is_real_vector : ℝ) * K < 1 := by
          rw [h_k_def_2]
          have hpos : (0 : ℝ) < 4 * ((E.is_real_vector : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hsq : dist (w.field_map (w.prime_index_pair P hSp) (E.prime_power_vanishing.box_sum_over_finite_set (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((pt o : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ^ 2 ≤ 1 :=
        (lt_of_le_of_lt h2 hlt).le
      exact (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 hsq
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_condition_finset_sum ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => (Fintype.card w.D : ℝ) * (4 * ((E.is_real_vector : ℝ) + 1) * M) / ω.Λ) _ (fun o _ => key o)
  refine prime_weight_structure.weight_exception_sum_bound.mono ω cubic_diophantine_bound_for_helper_fn (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP hSp E' h_k_exists_3
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) hSp E' h_k_exists_3
    · simpa [pt] using hP (some v) (Finset.mem_univ _) hSp E' h_k_exists_3

end additive_combinatorics_sieve.Field.field_galois_approximation
