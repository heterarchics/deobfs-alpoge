module
public import Proofs.shifted_convolution_bound
public import Proofs.tower_shift_distance_bound
public import Proofs.admissibility_rescaling
public import Proofs.weighted_integral_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation.modular_distance_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem independent_modular_distance_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {S : sieve_parameter_context} {Q Q₂ q : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data S Q a) (J₂ : w.field_sieve_data S Q₂ a) {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod q}
    {D : product_finite_type → ZMod Q₂} (hBX : uniform_random_variable (shifted_pair B X)) (hD : uniform_random_variable D) (d_is_integral : Indep D (shifted_pair B X))
    (hQ₂ : 4 * (Q : ℝ) ≤ S.τ * Q₂) (hcard : (Q₂ : ℝ) ≤ Real.exp S.T) (h_mem_3 : 4 * (q : ℝ) ≤ Q) {o : ℝ}
    (hip : inner_product_form (J.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ o) :
    uniform_random_variable (shifted_pair (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) X) ∧
      dist (preserves_truncation X (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B))
        (preserves_truncation X (J₂.Y (shift_label (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) (lift_vec_to_O X)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)))) ≤
        (70 * S.e + 20 * entropy_growth_bound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) +
          Real.sqrt (2 * o + 2 * (70 * S.e + 20 * entropy_growth_bound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) *
            Real.sqrt (Real.log Q)) := by
  classical
  set V : product_finite_type → ZMod Q := shift_label B (lift_vec_to_O X) with h_eval_2
  set B₂ : product_finite_type → ZMod Q₂ := fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂) with hb_eq_2
  set W : product_finite_type → ZMod Q₂ := shift_label D (lift_vec_to_O V) with h_span
  set W' : product_finite_type → ZMod Q₂ := shift_label B₂ (lift_vec_to_O X) with h_w_def_3
  have hB : uniform_random_variable B := ((indep_pair_iff_probabilistic_independence_bounds_3).1 hBX).1
  have hX : uniform_random_variable X := ((indep_pair_iff_probabilistic_independence_bounds_3).1 hBX).2.1
  have h_indep_pair_18 : Indep B X := ((indep_pair_iff_probabilistic_independence_bounds_3).1 hBX).2.2
  have hV : uniform_random_variable V := uniform_random_variable.fst_2 (uniform_random_variable.add_shift hBX (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q)))
  have h_height_bound_17 : measurable_wrt V (shifted_pair B X) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    simp only [h_eval_2, shift_label, lift_vec_to_O, h.1, h.2]
  have h_ideal_restrict_eq : Indep D V := d_is_integral.mono (fun _ _ h => h) h_height_bound_17
  have w_indep : Indep D (lift_vec_to_O V) := d_is_integral.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [lift_vec_to_O, h_height_bound_17 ω ω' h])
  have hW : uniform_random_variable W := uniform_random_variable.fst_2 (uniform_random_variable.add_shift ((indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨hD, hV, h_ideal_restrict_eq⟩)
    (fun v : ZMod Q => (((v.val : ℤ)) : ZMod Q₂)))
  have shifted_pair_analytic : uniform_random_variable (shifted_pair D (shifted_pair B X)) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨hD, hBX, d_is_integral⟩
  have h_proper_analytic_data_2 : uniform_random_variable (shifted_pair B₂ (shifted_pair B X)) :=
    uniform_random_variable.add_shift shifted_pair_analytic (fun bounded_function_finset : ZMod Q × ZMod q => (((bounded_function_finset.1.val : ℕ)) : ZMod Q₂))
  have hB₂ : uniform_random_variable B₂ := ((indep_pair_iff_probabilistic_independence_bounds_3).1 h_proper_analytic_data_2).1
  have h_analytic_action_10 : uniform_random_variable (shifted_pair B₂ X) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨hB₂, hX,
    ((indep_pair_iff_probabilistic_independence_bounds_3).1 h_proper_analytic_data_2).2.2.mono (fun _ _ h => h) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; exact h.2)⟩
  have hW' : uniform_random_variable W' := uniform_random_variable.fst_2 (uniform_random_variable.add_shift h_analytic_action_10 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₂)))
  have hτ := S.tau_positive_2
  have he := S.chain_edge_lengths_positive
  have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have quadratic_form_bound_2 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have pos_power_term : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hunit : dist (J₂.Y W ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J.Y V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤ 50 * S.e := by
    refine spectral_character_approximation.jacobian_chart_compatibility_lifting.shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w J₂ J (ceiling_of_N := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hD.1 (by simpa [ZMod.card] using hcard) hV h_ideal_restrict_eq.symm (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hW ?_
    have h_discrepancy_bound := exceptional_set_degree_bound (X := D) (V := lift_vec_to_O V) hD w_indep (m := Q) (fun ω => by
      have h1 : ((V ω).val : ℝ) < Q := by exact_mod_cast ZMod.val_lt (V ω)
      simp only [lift_vec_to_O]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q : ℝ) / Q₂ ≤ S.τ / 4 := by
      rw [div_le_div_iff₀ quadratic_form_bound_2 (by norm_num)]
      linarith
    refine le_trans (le_of_eq ?_) (h_discrepancy_bound.trans hle)
    simp [lift_vec_to_O, W]
  have third_component_4 : dist (J₂.Y W) (J₂.Y W') ≤ 20 * S.e + 20 * entropy_growth_bound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    refine main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w J₂ J₂ hW hW' ?_ ?_
    · rw [div_le_iff₀ q_pos_3]; linarith
    · have indep_lift : Indep B (lift_vec_to_O X) := h_indep_pair_18.mono (fun _ _ h => h) (fun ω ω' h => by simp only [lift_vec_to_O, h])
      have h_discrepancy_bound := exceptional_set_degree_bound (X := B) (V := lift_vec_to_O X) hB indep_lift (m := q) (fun ω => by
        have h1 : ((X ω).val : ℝ) < q := by exact_mod_cast ZMod.val_lt (X ω)
        simp only [lift_vec_to_O]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
      refine le_trans ?_ h_discrepancy_bound
      unfold probability_x
      refine measureReal_mono (fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro kernel_nonzero_2
      apply hω
      have hne' : (((shift_label B (lift_vec_to_O X) ω).val : ℤ)) = ((B ω).val : ℤ) + ((X ω).val : ℤ) := kernel_nonzero_2
      have h_w_prime_times_w : W ω = W' ω := by
        show D ω + ((((shift_label B (lift_vec_to_O X)) ω).val : ℤ) : ZMod Q₂) =
          (D ω + (((B ω).val : ℕ) : ZMod Q₂)) + (((X ω).val : ℤ) : ZMod Q₂)
        rw [hne']
        push_cast
        ring
      show (((W ω).val : ℤ)) = ((W' ω).val : ℤ)
      rw [h_w_prime_times_w]
  have height_product_bound_height_invariance_and_dependence : dist (J₂.Y W ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y W' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤
      20 * S.e + 20 * entropy_growth_bound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T :=
    by
      refine (op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact third_component_4
  have hd : dist (J.Y V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y W' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤
      70 * S.e + 20 * entropy_growth_bound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    have := dist_triangle (J.Y V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y W ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
      (J₂.Y W' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
    rw [dist_comm] at hunit
    linarith
  have hXD : uniform_random_variable (shifted_pair X D) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨hX, hD,
    (d_is_integral.mono (fun _ _ h => h) (fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.2)).symm⟩
  have h_indep_shifted_5 : Indep B (shifted_pair D X) := (Indep.associativity_x d_is_integral h_indep_pair_18).2
  have h_shifted_pair_indep_3 : Indep B (shifted_pair X D) := h_indep_shifted_5.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hU : uniform_random_variable fun ω => (B ω, X ω, D ω) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨hB, hXD, h_shifted_pair_indep_3⟩
  have bilinear_form_add_left_pointwise_product_bilinear_shift : stabilizer_of_coloring (shifted_pair B X) (J.Y V) := stabilizer_of_coloring.mono (J.fix V hV) h_height_bound_17
  have stabilizer_shifted_pair_3 : stabilizer_of_coloring (shifted_pair B₂ X) (J₂.Y W') := stabilizer_of_coloring.mono (J₂.fix W' hW') (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [W', shift_label, lift_vec_to_O, h.1, h.2])
  have h_norm_bound_13 := spectral_character_approximation.jacobian_chart_compatibility_lifting.distance_bound_with_tower_shift w.A hU (fun b : ZMod Q => (((b.val : ℕ)) : ZMod Q₂))
    (J.mean V hV) bilinear_form_add_left_pointwise_product_bilinear_shift (J₂.mean W' hW') stabilizer_shifted_pair_3 hd hip
  have sum_nonneg_2 : H B = Real.log Q := by rw [uniform_random_variable.H hB, ZMod.card]
  rw [sum_nonneg_2] at h_norm_bound_13
  exact ⟨h_analytic_action_10, h_norm_bound_13.2.1⟩

end spectral_character_approximation.smooth_number_approximation.modular_distance_bound
