module

public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open NumberField Module bounded_height_framework.V.algebraic_independence_bounding

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ}
    (h : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} (he : e ≤ e') {t : σ → F}
    (h : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding he hb, hz⟩

private lemma discr_log_bound_field_extension_transfer (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private lemma pair_quadratic_form_nonneg (P : diophantine_approximation_height_bounds.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.defect_sum y := by
  unfold diophantine_approximation_height_bounds.Pair.defect_sum
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma is_monotone_kahler_differential_scheme_theory (h : total_search_exists) : Monotone (bounded_min_witness_sum h) := by
  intro a b hab
  unfold bounded_min_witness_sum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private lemma condition_upward_closed_kahler_differential_scheme_theory_2 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b) (h : bounded_integral_covering G) :
    bounded_integral_covering G' := by
  intro g K ι _ _ _ a n Y w hcard hind hw htop
  obtain ⟨J, left_kernel_of_one_minus_eps, A, hA, hj⟩ := h g K ι a n Y w hcard hind hw htop
  refine ⟨J, left_kernel_of_one_minus_eps.trans (hG g), A, hA, fun j => ?_⟩
  obtain ⟨hs, hx, hρ, hinv⟩ := hj j
  exact ⟨hs.trans (hG g), fun i => eval_vanishes_monotone (hG g) (hx i),
    fun i => poly_degree_monotone_algebraic_independence_bounding (hG g) (hρ i), poly_degree_monotone_algebraic_independence_bounding (hG g) hinv⟩

private lemma condition_upward_closed_kahler_differential_scheme_theory_3 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : counting_bound_zero_growth G) : counting_bound_zero_growth G' := by
  unfold counting_bound_zero_growth at h ⊢
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_det_norm_lower_bound F _ _ _ x hx hxb
  rcases h g k θ V b hb n m T f hθ hg ht hw hf h_det_norm_lower_bound F x hx hxb with h1 | h1
  · exact Or.inl (eval_vanishes_monotone (hG g) h1)
  · refine Or.inr (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (discr_log_bound_field_extension_transfer F)

private lemma condition_upward_closed_kahler_differential_scheme_theory_4 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : height_bound_counting_lift.counting_bound_product_form G) : height_bound_counting_lift.counting_bound_product_form G' := by
  unfold height_bound_counting_lift.counting_bound_product_form height_bound_counting_lift.height_bound_with_linear_coefficient at h ⊢
  intro g P T m f hb hQ hind F _ _ y hy
  rcases h g P T m f hb hQ hind F y hy with h1 | h1
  · exact Or.inl (eval_vanishes_monotone (hG g) h1)
  · refine Or.inr (h1.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG g) (pair_quadratic_form_nonneg P y)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (discr_log_bound_field_extension_transfer F)

theorem conjecture_hypotheses_conjunction_kahler_differential_scheme_theory_3 : conjecture_hypotheses_conjunction_kahler_differential_scheme_theory_2 := by
  intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hcp eval2_homogeneous_scaling_compatible_embedding_lifting h_transfer_hypothesis homogeneous_deriv_hyp w_conjugation h_transfer_8 h_intro_val hsmooth h_smooth_proof flat_graded_quotient h_matrix_identity_2 pred_trace homogeneous_poly_deriv_at_zero
    group_convolution_form hreg h_spanning h_closed_bound hjc hwe h_nat_degree_bound h_weighted_integral_zero
  refine ⟨homogeneous_deriv_hyp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (h_transfer_hypothesis flat_graded_quotient), fun h => ?_⟩
  obtain ⟨h_welem, -, hwe_third⟩ := hwe
  obtain ⟨-, -, h_fourth_3, -, -, -, -, -, w_nonzero, -, -⟩ := h_closed_bound _ h_welem
  have h_witness_17 : ∀ b, height_bound_framework_2.iterated_triple_composition_a b ≤ height_bound_counting_lift.bound_function_1 b := fun b => by
    have := w_nonzero 0 (Nat.zero_le _) b
    rw [pow_zero, Function.iterate_one] at this
    exact this
  let G₀ : ℕ → ℕ := fun b => height_bound_counting_lift.bound_function_1 b + bounded_min_witness_sum h b
  have h_bounded_3 : good_function_structure_probabilistic_independence_bounds G₀ := ⟨fun a b hab => add_le_add (h_fourth_3.1 hab) (is_monotone_kahler_differential_scheme_theory h hab),
    fun b => (h_fourth_3.2 b).trans (Nat.le_add_right _ _)⟩
  obtain ⟨-, -, -, tower_growth_result, -, -, -, hlift, h_level_relation, -, -⟩ := h_closed_bound G₀ h_bounded_3
  have hle : ∀ j, 1 ≤ j → ∀ b, G₀ b ≤ G₀^[j] b := fun j hj b => by
    have := tower_growth_result 1 j b b hj le_rfl
    rwa [Function.iterate_one] at this
  have entropy_admissible_iter : ∀ j, 1 ≤ j → size_bound_class.entropy_admissibility G₀^[j] := fun j hj =>
    (hwe_third _ fun b => (h_witness_17 b).trans ((Nat.le_add_right _ _).trans (hle j hj b))).boundary_divisor_structure_holds.1
  have entropy_admissible : size_bound_class.entropy_admissibility G₀ :=
    (hwe_third _ fun b => (h_witness_17 b).trans (Nat.le_add_right _ _)).boundary_divisor_structure_holds.1
  have lift_instance : Lift G₀ G₀^[99] := ⟨h_bounded_3, fun _ => le_rfl⟩
  have lift_iterated : Lift G₀^[99] G₀^[99 ^ 2] := by
    have := hlift 1 2 (by norm_num)
    rwa [pow_one] at this
  have h_lift_iterate : Lift G₀^[99 ^ 2] G₀^[99 ^ 3] := hlift 2 3 (by norm_num)
  have hres : bounded_integral_covering G₀^[99 ^ 2] :=
    h_intro_val h_matrix_identity_2 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h _ _ lift_iterated (fun b => (Nat.le_add_left _ _).trans (hle 99 (by norm_num) b))
      (entropy_admissible_iter 99 (by norm_num)) (h_nat_degree_bound _ _ lift_instance entropy_admissible) (h_transfer_8 _ _ lift_instance)
      (w_conjugation nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ _ lift_instance)
  have hlv : height_bound_counting_lift.counting_bound_product_form G₀^[99 ^ 2] :=
    condition_upward_closed_kahler_differential_scheme_theory_4 (fun b => (Nat.le_add_right _ _).trans (hle _ (by norm_num) b)) h_weighted_integral_zero.2.2.1
  have hbl : counting_bound_zero_growth G₀^[99 ^ 3] :=
    h_smooth_proof pred_trace homogeneous_poly_deriv_at_zero group_convolution_form hsmooth hreg h_spanning _ _ h_lift_iterate (entropy_admissible_iter _ (by norm_num)) hres hlv
  have hcomp : Computable G₀ := Primrec.nat_add.to_comp.comp h_weighted_integral_zero.1 (eval2_homogeneous_scaling_compatible_embedding_lifting hcp h)
  exact ⟨hjc G₀ hcomp, condition_upward_closed_kahler_differential_scheme_theory_2 (fun b => h_level_relation 2 (by norm_num) b) hres,
    condition_upward_closed_kahler_differential_scheme_theory_3 (fun b => h_level_relation 3 (by norm_num) b) hbl⟩

end bounded_height_framework.V.extended_scheme_height_properties
