module

public import Proofs.crt_zmod_combination
public import Proofs.zmod_matrix_crt_decomposition
public import Proofs.crt_gauss_sum_decompose
public import Proofs.shift_map_error_bound
public import Proofs.crt_encoding_bijection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.valid_modular_assignment

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem modular_decomposition_existence_modular_decomposition {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (hq3_2 : q₃ = q₂ * m)
    (h_det_norm_lower_bound : valuation_and_integral_element_tools ω S n q₂) (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m)
    (h_parameter_size_constraints : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ) (boolean_component_weight : 1 ≤ v ∧ v ≤ 3)
    (Z : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D q₂) (U : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D m)
    (hZU : uniform_random_variable (shifted_pair (fun o ν => Z ν o) fun o ν => U ν o)) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ (F₀ : κ × Fin (r + 1) → product_finite_type → w.D → ZMod ((P : ℕ) ^ n))
      (Q : κ × Fin (r + 1) → product_finite_type → w.D → Fin (q₂ / (P : ℕ) ^ n))
      (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → vec_mod_q w.D m) → ZMod ((P : ℕ) ^ n)),
      uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o) ∧
      (∀ x j, probability_x (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
        (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂) ∧
      additive_combinatorics_sieve.valid_modular_assignment (delta_i S) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        (fun ν => entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (combine_zmod_values_via_crt w q₂ m q₃ v Z U ν)) := by
  classical
  subst hq3_2
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_find_spec : (P : ℕ) ^ n ≤ q₂ := by
    have h := h_det_norm_lower_bound P hP
    have h1 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h2 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ q₂ := by push_cast; nlinarith
    exact_mod_cast h2
  let e₁ : ((κ × Fin (r + 1) → vec_mod_q w.D q₂) × (κ × Fin (r + 1) → vec_mod_q w.D m)) ≃
      ((κ × Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → vec_mod_q w.D m)) :=
    { toFun := fun p => (fun ν => p.1 (ν.1, ν.2.1) ν.2.2, p.2)
      invFun := fun p => (fun x j => p.1 (x.1, x.2, j), p.2)
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  have h_x_le_u : uniform_random_variable (shifted_pair (fun o (ν : κ × Fin (r + 1) × w.D) => Z (ν.1, ν.2.1) o ν.2.2) fun o ν => U ν o) :=
    independent_family_measure.indep_equiv_map hZU e₁
  obtain ⟨hX, map_cast_mul, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_x_le_u
  obtain ⟨E₀, Q₀, h_adjoin_le_q, hind, hpr⟩ := field_ext_pigeonhole_decoding (q := fun _ : κ × Fin (r + 1) × w.D => q₂)
    (X := fun ν o => Z (ν.1, ν.2.1) o ν.2.2) hX map_cast_mul.1 hI (m := (P : ℕ) ^ n) (fun _ => h_find_spec)
  have h_proper_action_20 : uniform_random_variable (shifted_pair (fun o (ν : κ × Fin (r + 1) × w.D) => (E₀ ν o, Q₀ ν o)) fun o ν => U ν o) := by
    refine indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_adjoin_le_q, map_cast_mul, hind.mono (fun o o' h => ?_) (fun _ _ h => h)⟩
    have h1 := congrArg (fun t => t.2.1) h
    have h2 := congrArg (fun t => t.2.2) h
    funext ν
    exact Prod.ext (congrFun h1 ν) (congrFun h2 ν)
  let g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := cone_evaluation_bounds.binomial_lower_triangular_matrix r v
  have hgU : IsUnit (g.map (Int.cast : ℤ → ZMod (q₂ * m))) := by
    rw [binomial_coefficient_bounds.binomial_int_cast_compat]
    exact binomial_coefficient_bounds.binomial_is_unit r _
  let G : product_finite_type → κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m := fun o ν =>
    (Z (ν.1, ν.2.1) o ν.2.2, U (ν.1, ν.2.1) o ν.2.2)
  let gb_result : ((κ × Fin (r + 1) → vec_mod_q w.D q₂) × (κ × Fin (r + 1) → vec_mod_q w.D m)) ≃
      (κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m) :=
    { toFun := fun p ν => (p.1 (ν.1, ν.2.1) ν.2.2, p.2 (ν.1, ν.2.1) ν.2.2)
      invFun := fun f => (fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).1,
        fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).2)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have hG : uniform_random_variable G := independent_family_measure.indep_equiv_map hZU gb_result
  let W : κ → w.D → product_finite_type → Fin (r + 1) → ZMod (q₂ * m) := fun b ι o l =>
    crt_encoding_measure.min_add_x q₂ m (Z (b, l) o ι, U (b, l) o ι)
  have hW : ∀ b ι, uniform_random_variable (W b ι) := by
    intro b ι
    have h1 : uniform_random_variable (fun o (l : Fin (r + 1)) => G o (b, l, ι)) :=
      additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.encoding_existence.witt_verschiebung_filtration.injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds hG (f := fun l => (b, l, ι))
        (fun l l' h => by simpa using h)
    exact independent_family_measure.indep_equiv_map h1
      (Equiv.piCongrRight fun _ => Equiv.ofBijective _ (crt_encoding_measure.crt_encode_bijective q₂ m))
  have hc : ∀ (b : κ) (ι : w.D), ∃ c : (Fin (r + 1) → ZMod m) → Fin (r + 1) → ℤ,
      probability_x (fun o => matrix_division_correction (q₂ * m) g (W b ι o) ≠ c (truncation_mod_p_restricted q₂ m (W b ι o))) ≤
        4 * Fintype.card (Fin (r + 1)) * ((r + 1) * 4 ^ r) / m :=
    fun b ι => entropy_bound_via_matrix_correction q₂ m g hgU _ (binomial_coefficient_bounds.sum_abs_coeff_bound_binomial_coefficient_bounds_3 r boolean_component_weight) (hW b ι)
  choose c h_c_property using hc
  let ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → vec_mod_q w.D m) → ZMod ((P : ℕ) ^ n) := fun ν u =>
    ((∑ l, g ν.2.1 l * ((q₂ : ℤ) * ((u (ν.1, l) ν.2.2).val : ℤ)) -
      ((q₂ * m : ℕ) : ℤ) * c ν.1 ν.2.2 (fun l => u (ν.1, l) ν.2.2) ν.2.1 : ℤ) : ZMod ((P : ℕ) ^ n))
  have proper_analytic_action_5 : uniform_random_variable (shifted_pair (shifted_pair (fun o (x : κ × Fin (r + 1)) (j : w.D) => E₀ (x.1, x.2, j) o)
      fun o (x : κ × Fin (r + 1)) (j : w.D) => Q₀ (x.1, x.2, j) o) fun o ν => U ν o) := by
    let e₃ : ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) × Fin (q₂ / (P : ℕ) ^ n)) ×
        (κ × Fin (r + 1) → vec_mod_q w.D m)) ≃
        (((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
          (κ × Fin (r + 1) → vec_mod_q w.D m)) :=
      { toFun := fun p => ((fun x j => (p.1 (x.1, x.2, j)).1, fun x j => (p.1 (x.1, x.2, j)).2), p.2)
        invFun := fun p => (fun ν => (p.1.1 (ν.1, ν.2.1) ν.2.2, p.1.2 (ν.1, ν.2.1) ν.2.2), p.2)
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    exact independent_family_measure.indep_equiv_map h_proper_action_20 e₃
  refine ⟨fun x o j => E₀ (x.1, x.2, j) o, fun x o j => Q₀ (x.1, x.2, j) o, ψ, proper_analytic_action_5, fun x j => hpr (x.1, x.2, j), ?_, ?_⟩
  ·
    have e_mul_u_eq_zero : uniform_random_variable (shifted_pair (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o ν => U ν o) := by
      obtain ⟨eigenvalue_bound, h_prob_indep_4, hI'⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_action_20
      have h2 : uniform_random_variable (shifted_pair (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o (ν : κ × Fin (r + 1) × w.D) => Q₀ ν o) :=
        independent_family_measure.indep_equiv_map eigenvalue_bound (Equiv.arrowProdEquivProdArrow _ _ _)
      exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 h2).1, h_prob_indep_4, hI'.mono
        (fun o o' h => by funext ν; exact congrArg Prod.fst (congrFun h ν)) (fun _ _ h => h)⟩
    let T : (κ × Fin (r + 1) → vec_mod_q w.D m) → (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) →
        (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
      fun u f ν => cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => f (ν.1, l, ν.2.2)) ν.2.1 + ψ ν u
    have hT : ∀ u, Function.Bijective (T u) := by
      intro u
      refine Finite.injective_iff_bijective.1 ?_
      intro f f' h
      funext ν
      have h2 : (fun l => f (ν.1, l, ν.2.2)) = fun l => f' (ν.1, l, ν.2.2) := by
        apply (binomial_coefficient_bounds.binomial_bijective_finite_ring r (v : ZMod ((P : ℕ) ^ n))).1
        funext i
        have := congrFun h (ν.1, i, ν.2.2)
        simpa [T] using this
      exact congrFun h2 ν.2.1
    obtain ⟨cubed_eq_neg_c, -, I_cubed_eq_neg_I⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 e_mul_u_eq_zero
    exact (Indep.rel_update cubed_eq_neg_c I_cubed_eq_neg_I fun u => Equiv.ofBijective (T u) (hT u)).1
  · rintro ⟨b, i, ι⟩
    have existence_special_eigenvector : ∀ o, (∀ l, ((Z (b, l) o ι).val : ℤ) =
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) →
        matrix_division_correction (q₂ * m) g (W b ι o) = c b ι (truncation_mod_p_restricted q₂ m (W b ι o)) →
        cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) =
          slice_by_fixed_q ((P : ℕ) ^ n) (entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (combine_zmod_values_via_crt w q₂ m (q₂ * m) v Z U (b, i, ι))) o := by
      intro o hz h_apply
      have h_pow_bound_20 : truncation_mod_p_restricted q₂ m (W b ι o) = fun l => U (b, l) o ι := by
        funext l
        exact crt_encoding_measure.crt_encode_second_component q₂ m _
      rw [h_pow_bound_20] at h_apply
      have hX : combine_zmod_values_via_crt w q₂ m (q₂ * m) v Z U (b, i, ι) o =
          ((g.map (Int.cast : ℤ → ZMod (q₂ * m))).mulVec (W b ι o)) i := by
        rw [binomial_coefficient_bounds.binomial_int_cast_compat]
        rfl
      have hlift := congrFun (matrix_mul_mod_decomposition (q₂ * m) g (W b ι o)) i
      have complex_sign_to_zmod2 : entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (combine_zmod_values_via_crt w q₂ m (q₂ * m) v Z U (b, i, ι)) o =
          (g.mulVec (zmod_to_int (W b ι o)) - ((q₂ * m : ℕ) : ℤ) • matrix_division_correction (q₂ * m) g (W b ι o)) i := by
        rw [← hlift]
        simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O, zmod_to_int, hX]
      have aeval_sum_elim_eq : ∀ l, ((W b ι o l).val : ℤ) = ((Z (b, l) o ι).val : ℤ) + (q₂ : ℤ) * ((U (b, l) o ι).val : ℤ) := by
        intro l
        simp only [W]
        rw [crt_encoding_measure.crt_lift_val]
        push_cast
        ring
      simp only [slice_by_fixed_q, complex_sign_to_zmod2, h_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, zmod_to_int, aeval_sum_elim_eq]
      have key := crt_encoding_measure.modular_sum_decomposition_crt_encoding_measure (N := (P : ℕ) ^ n) (fun l => g i l) (fun l => ((Z (b, l) o ι).val : ℤ))
        (fun l => ((E₀ (b, l, ι) o).val : ℤ)) (fun l => ((U (b, l) o ι).val : ℤ))
        (fun l => ((Q₀ (b, l, ι) o : ℕ) : ℤ)) (fun l => E₀ (b, l, ι) o) (fun l => by simp) (fun l => hz l) (q₂ : ℤ)
        (((q₂ * m : ℕ) : ℤ) * c b ι (fun l => U (b, l) o ι) i)
      beta_reduce at key
      rw [key]
      congr 1
      show ((cone_evaluation_bounds.binomial_lower_triangular_matrix r (v : ZMod ((P : ℕ) ^ n))).mulVec fun l => E₀ (b, l, ι) o) i = _
      rw [← binomial_coefficient_bounds.binomial_int_cast_compat]
      simp [Matrix.mulVec, dotProduct, g]
    have hsub : ∀ o, cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) ≠
          slice_by_fixed_q ((P : ℕ) ^ n) (entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (combine_zmod_values_via_crt w q₂ m (q₂ * m) v Z U (b, i, ι))) o →
        (∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ∨
        matrix_division_correction (q₂ * m) g (W b ι o) ≠ c b ι (truncation_mod_p_restricted q₂ m (W b ι o)) := by
      intro o h
      by_contra hc
      push Not at hc
      exact h (existence_special_eigenvector o hc.1 hc.2)
    have h1 : (probability_x fun o => ∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ≤
        ∑ _l : Fin (r + 1), (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ :=
      le_trans (crt_encoding_measure.measure_le_sum_of_measures (fun l o => ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)))
        (Finset.sum_le_sum fun l _ => hpr (b, l, ι))
    have h2 := h_c_property b ι
    refine le_trans (crt_encoding_measure.filter_measure_monotone_filter_measure_lattice hsub) (le_trans (crt_encoding_measure.outer_measure_subadditive_outer_measure_and_shift_bounds _ _) ?_)
    refine le_trans (add_le_add h1 h2) ?_
    have hr : (r : ℝ) + 1 ≤ S := by
      have hf := (h_parameter_size_constraints (b, i, ι)).1
      have exp_inv_level_two : (4 : ℝ) ^ r ≤ ((q₂ * m : ℕ) : ℝ) := by
        have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.one_le
        have t_pow_bound_2 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
        have h4 : (0 : ℝ) < 4 ^ r := by positivity
        push_cast
        nlinarith
      have nonvanishing_log_representation : (r : ℝ) * Real.log 4 ≤ S := by
        rw [← Real.log_pow]
        exact le_trans (Real.log_le_log (by positivity) exp_inv_level_two) hf
      have log_4_le_3 : (1.38 : ℝ) ≤ Real.log 4 := by
        have := Real.log_two_gt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have zero_character_bounded_denominator : (0 : ℝ) < q₂ := by exact_mod_cast NeZero.pos q₂
    have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hS0 : (0 : ℝ) < S := by linarith
    have ha : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S⁻¹ ^ 80 := by
      rw [div_le_iff₀ zero_character_bounded_denominator, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have := h_det_norm_lower_bound P hP
      push_cast
      linarith
    have hb : (4 : ℝ) ^ r / m ≤ S⁻¹ ^ 30 := by
      rw [div_le_iff₀ hm0, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have height_of_finite_family_nonneg : 0 < S⁻¹ := inv_pos.2 hS0
    have height_eq_one_when_in_ring : S⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hS
    have hSt : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have e1 : ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S⁻¹ ^ 79 := by
      have ha' : (((P : ℕ) : ℝ) ^ n) / q₂ ≤ S⁻¹ ^ 80 := by exact_mod_cast ha
      calc ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S * S⁻¹ ^ 80 := by
            apply mul_le_mul hr ha' (by positivity) hS0.le
        _ = S⁻¹ ^ 79 := by rw [pow_succ, ← mul_assoc, mul_comm S, mul_assoc, hSt, mul_one]
    have e2 : 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m ≤ 4 * S⁻¹ ^ 28 := by
      have h_r_le_r_prime : ((r : ℝ) + 1) ^ 2 ≤ S ^ 2 := by
        have : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith
      calc 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m = 4 * ((r : ℝ) + 1) ^ 2 * (4 ^ r / m) := by ring
        _ ≤ 4 * S ^ 2 * S⁻¹ ^ 30 := by
            apply mul_le_mul (by linarith) hb (by positivity) (by positivity)
        _ = 4 * S⁻¹ ^ 28 := by
            rw [show S⁻¹ ^ 30 = S⁻¹ ^ 2 * S⁻¹ ^ 28 by ring, ← mul_assoc, mul_assoc 4, ← mul_pow, hSt, one_pow,
              mul_one]
    have eval_rename_sum_inr_eq_aeval_map : S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 := by
      have mul_le_mul_bound_2 : S⁻¹ ^ 59 ≤ 1 := pow_le_one₀ height_of_finite_family_nonneg.le (by linarith)
      have h_pow_le_pow_48 : 0 ≤ S⁻¹ ^ 20 := by positivity
      calc S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 = S⁻¹ ^ 20 * (S⁻¹ ^ 59 + 4 * S⁻¹ ^ 8) := by ring
        _ ≤ S⁻¹ ^ 20 * 1 := by
            apply mul_le_mul_of_nonneg_left _ h_pow_le_pow_48
            have pow_le_of_le_one_2 : S⁻¹ ^ 59 ≤ S⁻¹ := pow_le_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
            have h_m_bound_3 : S⁻¹ ^ 8 ≤ S⁻¹ := pow_le_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
            linarith
        _ = S⁻¹ ^ 20 := mul_one _
    have bounded_rational_projection_from_linear_map : additive_combinatorics_sieve.delta_i S = S⁻¹ ^ 20 := rfl
    rw [bounded_rational_projection_from_linear_map]
    linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.valid_modular_assignment
