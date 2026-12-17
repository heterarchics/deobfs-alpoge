module
public import Proofs.zmod_tuple_bijections
public import Proofs.shifted_convolution_bound
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.weighted_integral_cone
public import Proofs.conditional_expectation
public import Proofs.good_regime_bounds
public import Proofs.modular_shift_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.diophantine_approximation_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Filter

private theorem pairwise_swap_decomposition {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : product_finite_type → ∀ α, Γ α} {X : product_finite_type → ∀ α, Δ α} (h : uniform_random_variable (shifted_pair A X)) :
    (∀ α, uniform_random_variable fun o => (A o α, X o α)) ∧ mutually_independent fun α o => (A o α, X o α) := by
  have hu : uniform_random_variable (fun o (α : σ) => (A o α, X o α)) :=
    uniform_random_variable.comp h (f := fun p α => (p.1 α, p.2 α))
      (equiv_is_valid
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact indep_pi_iff.1 hu

theorem distance_bound_for_two_structures {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : is_norm_on_R2 κ m → ℕ → ℝ → ℝ≥0}
    (J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (a α)) {Q₂ : is_norm_on_R2 κ m → ℕ} [∀ α, NeZero (Q₂ α)]
    (J₂ : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q₂ α) (a α)) (h_four_q_le_a_sq : ∀ α : is_norm_on_R2 κ m, 4 * (Q α.2 : ℝ) ≤ sc.τ * Q₂ α)
    (hcard : ∀ α : is_norm_on_R2 κ m, (Q₂ α : ℝ) ≤ Real.exp sc.T) {pairwise_ord_bounded t : ℝ}
    (h_lifted_eval_bound : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (ht : ∀ i, pairwise_ord_bounded / Q i ≤ t) (galois_descent_main_group_action_analytic_chart_data : t ≤ 1 / 4)
    (B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → ∀ α : is_norm_on_R2 κ m, ZMod (Q₂ α))
    (hU : uniform_random_variable (shifted_pair D (shifted_pair B' X))) :
    dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B' o) (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((lifted_eval 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤
      √(Fintype.card (is_norm_on_R2 κ m) : ℝ) * (50 * sc.e) +
        Fintype.card (is_norm_on_R2 κ m) * (20 * sc.e + 20 * entropy_growth_bound (2 * t + 2 * sc.τ) sc.T) := by
  classical
  set M : ℝ := (Fintype.card (is_norm_on_R2 κ m) : ℝ) with hM
  obtain ⟨hD, hBX, d_is_integral⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := D) (E' := shifted_pair B' X)).1 hU
  obtain ⟨hB', hX, hB'X⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := B') (E' := X)).1 hBX
  set V : product_finite_type → ultrametric_germ_davenport (κ := κ) Q := fun o => shift_by_integer_modulus 1 (B' o) (X o) with hV
  have deriv_u_eq_one : uniform_random_variable V := matrix_word_data.composition_preserves_property_predicate_height_bounds shift_map_is_bijective _ hBX
  have h_height_bound_17 : measurable_wrt V (shifted_pair B' X) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : X o = X o' := congrArg Prod.snd h
    show shift_by_integer_modulus 1 (B' o) (X o) = shift_by_integer_modulus 1 (B' o') (X o')
    rw [h1, h2]
  have h_third : Indep V D := d_is_integral.symm.mono h_height_bound_17 (independent_family_measure.indep_self D)
  have h_ideal_restrict_eq : uniform_random_variable (shifted_pair D V) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hD, deriv_u_eq_one, h_third.symm⟩
  obtain ⟨hcu, hci⟩ := pairwise_swap_decomposition h_ideal_restrict_eq
  have hDs := (indep_pi_iff (E := fun α o => D o α)).1 hD
  have hVs := (indep_pi_iff (E := fun α o => V o α)).1 deriv_u_eq_one
  have indep_pi_family_4 := (indep_pi_iff (E := fun α o => B' o α)).1 hB'
  have hF : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => D o α :=
    (product_of_local_spaces w.A hDs.2 fun α => (hDs.1 α).1).symm
  set W : ∀ α : is_norm_on_R2 κ m, product_finite_type → ZMod (Q₂ α) := fun α => shift_label (fun o => D o α) (lift_vec_to_O fun o => V o α) with hW
  have hDiv : ∀ α : is_norm_on_R2 κ m, Indep (fun o => D o α) (lift_vec_to_O fun o => V o α) := fun α =>
    ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.mono
      (fun o o' h => h) (fun o o' h => by simp only [lift_vec_to_O, h])
  have h_unique_2 : ∀ α, uniform_random_variable (W α) := fun α => entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.independent_shift_preserves_property (hDs.1 α) (hDiv α)
  set W₂ : ∀ α : is_norm_on_R2 κ m, product_finite_type → ZMod (Q₂ α) := fun α o => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
    ((lifted_eval 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α)) with hW₂
  have h_proper_analytic_33 : ∀ α, uniform_random_variable (W₂ α) := fun α => by
    have hi : Indep (fun o => D o α) (fun o => ((B' o α).val : ℤ) + lifted_eval 𝓔 N (X o) α) :=
      d_is_integral.mono (fun o o' h => by simp only [h]) (fun o o' h => by
        have h1 : B' o = B' o' := congrArg Prod.fst h
        have h2 : X o = X o' := congrArg Prod.snd h
        simp only [h1, h2])
    have h := entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.independent_shift_preserves_property (hDs.1 α) hi
    convert h using 1
    funext o
    simp only [hW₂, shift_label]
    push_cast
    ring
  set x : is_norm_on_R2 κ m → w.A.M.F := fun α => (J α).Y fun o => V o α with hx
  set y : is_norm_on_R2 κ m → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : is_norm_on_R2 κ m → w.A.M.F := fun α => (J₂ α).Y (W₂ α) with hz
  set main_upper_bound_expression : is_norm_on_R2 κ m → w.A.M.F := fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => D o α with in_tsch_eval
  have hgoal : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B' o) (X o)) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((lifted_eval 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) =
      dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) (span_of_finset_pairwise Finset.univ z ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) := by
    rw [hF]; rfl
  rw [hgoal]
  set set_mapped_x : ∀ α : is_norm_on_R2 κ m, product_finite_type → ZMod (Q₂ α) × ZMod (Q α.2) := fun α o => (D o α, V o α) with four_k_eq
  have hmem : ∀ α, x α ∈ zero_valued_set w.A (set_mapped_x α) ∧ y α ∈ zero_valued_set w.A (set_mapped_x α) ∧
      main_upper_bound_expression α ∈ zero_valued_set w.A (set_mapped_x α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hVs.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hVs.1 α)⟩,
      ⟨((J₂ α).fix _ (h_unique_2 α)).mono fun o o' h => ?_, (J₂ α).mean _ (h_unique_2 α)⟩,
      ⟨(W_Z_satisfies_predicate (hDs.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D o α = D o' α := congrArg Prod.fst h
      have h2 : V o α = V o' α := congrArg Prod.snd h
      simp only [hW, shift_label, lift_vec_to_O, h1, h2]
    · simpa using approximation_data_field_sieve_construction.mean_zero_smul_tower (w := w) (1 : ℝ≥0) _ (hDs.1 α)
  have hxf : ∀ α, x α ⊞₂ main_upper_bound_expression α ∈ zero_valued_set w.A (set_mapped_x α) := fun α =>
    ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_add_mem (hmem α).1.1 (hmem α).2.2.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ main_upper_bound_expression α ∈ zero_valued_set w.A (set_mapped_x α) := fun α =>
    ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_add_mem (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (product_dist_and_shift w.A hci hxf hyf).1
  rw [← (product_dist_and_shift w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (product_dist_and_shift w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  have hA : ∀ α, dist (y α ⊞₂ main_upper_bound_expression α) (x α ⊞₂ main_upper_bound_expression α) ≤ 50 * sc.e := fun α => by
    have indep_v_d : Indep (fun o => V o α) (fun o => D o α) :=
      ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.symm
    have h_q2_pos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have card_fin_eq : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact hcard α
    refine spectral_character_approximation.jacobian_chart_compatibility_lifting.shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w (J₂ α) (J α) (ceiling_of_N := 1) le_rfl (fun P _ => Nat.coprime_one_left P)
      (hDs.1 α).1 card_fin_eq (hVs.1 α) indep_v_d (fun d => ((d.val : ℕ) : ℤ)) (h_unique_2 α) ?_
    have h_discrepancy_bound := exceptional_set_degree_bound (X := fun o => D o α) (V := lift_vec_to_O fun o => V o α) (hDs.1 α) (hDiv α) (m := Q α.2)
      (fun o => by
        have h1 : ((V o α).val : ℝ) < Q α.2 := by exact_mod_cast ZMod.val_lt (V o α)
        simp only [lift_vec_to_O]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α.2 : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ h_q2_pos (by norm_num)]
      linarith [h_four_q_le_a_sq α]
    refine le_trans (le_of_eq ?_) (h_discrepancy_bound.trans hle)
    simp [lift_vec_to_O, W]
  have hB : ∀ α, dist (y α) (z α) ≤ 20 * sc.e + 20 * entropy_growth_bound (2 * t + 2 * sc.τ) sc.T := fun α => by
    refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w (J₂ α) (J₂ α) (h_unique_2 α) (h_proper_analytic_33 α) galois_descent_main_group_action_analytic_chart_data ?_
    have h_prod_eq_one : Indep (fun o => B' o α) (fun o => lifted_eval 𝓔 N (X o) α) :=
      hB'X.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have h_discrepancy_bound := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.exceptional_set_degree_bound (X := fun o => B' o α) (V := fun o => lifted_eval 𝓔 N (X o) α) (indep_pi_family_4.1 α) h_prod_eq_one
      (b := pairwise_ord_bounded) (fun o => h_lifted_eval_bound (X o) α)
    refine le_trans ?_ (h_discrepancy_bound.trans (ht α.2))
    unfold probability_x
    refine measureReal_mono (fun o ho => ?_)
    simp only [Set.mem_ofPred_eq] at ho ⊢
    intro kernel_nonzero_2
    apply ho
    have hV' : ((V o α).val : ℤ) = ((B' o α).val : ℤ) + lifted_eval 𝓔 N (X o) α := by
      have : V o α = B' o α + ((lifted_eval 𝓔 N (X o) α : ℤ) : ZMod (Q α.2)) := by
        simp [hV, shift_by_integer_modulus]
      rw [this]; exact kernel_nonzero_2
    have h_w_prime_times_w : W α o = W₂ α o := by
      simp only [hW, hW₂, shift_label, lift_vec_to_O]
      rw [hV']
      push_cast
      ring
    simp only [lift_vec_to_O, h_w_prime_times_w]
  have hb₁ : 0 ≤ 50 * sc.e := by have := sc.chain_edge_lengths_positive; positivity
  have moller_column_decomposition : dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) ≤
      √M * (50 * sc.e) := by
    have hsq : dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) ^ 2 ≤
        (√M * (50 * sc.e)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ main_upper_bound_expression α) (y α ⊞₂ main_upper_bound_expression α) ^ 2 ≤ ∑ _α : is_norm_on_R2 κ m, (50 * sc.e) ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              rw [dist_comm]
              exact hA α
        _ = M * (50 * sc.e) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have modular_difference_expression_derivative : dist (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) (span_of_finset_pairwise Finset.univ z ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) ≤
      M * (20 * sc.e + 20 * entropy_growth_bound (2 * t + 2 * sc.τ) sc.T) := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : is_norm_on_R2 κ m, (20 * sc.e + 20 * entropy_growth_bound (2 * t + 2 * sc.τ) sc.T) :=
          Finset.sum_le_sum fun α _ => hB α
      _ = M * (20 * sc.e + 20 * entropy_growth_bound (2 * t + 2 * sc.τ) sc.T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) (span_of_finset_pairwise Finset.univ z ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression)
      ≤ dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) +
        dist (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) (span_of_finset_pairwise Finset.univ z ⊞₂ span_of_finset_pairwise Finset.univ main_upper_bound_expression) :=
        dist_triangle _ _ _
    _ ≤ √M * (50 * sc.e) + M * (20 * sc.e + 20 * entropy_growth_bound (2 * t + 2 * sc.τ) sc.T) := add_le_add moller_column_decomposition modular_difference_expression_derivative

end spectral_character_approximation.diophantine_approximation_2
