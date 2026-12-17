module
public import Proofs.le_act_box_mod_quotient
public import Proofs.tower_transform_y_functional
public import Proofs.finset_sum_pairing_identities
public import Proofs.independence_factorization
public import Proofs.independence_norm_bounds
public import Proofs.shifted_convolution_bound
public import Proofs.event_probability_bounds
public import Proofs.convex_finsum_properties
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.good_regime_eventual_bounds
public import Proofs.inner_product_boxplus_ops
public import Proofs.quadratic_form_distance_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.triple_composition_distance_bound.shifted_box_entropy_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

namespace box_shift_independence_preservation

theorem scale_factor_lower_bound (sc : sieve_parameter_context) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  linarith [(sc.scaled_component_has P hP).2]

def box_translation_equiv_box_shift_independence_preservation {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) : Box (e.rescale_modulus a Q) ≃ Box (e.rescale_modulus a Q) :=
  Equiv.addRight (Pi.single (e.up π) ((c.val : ℕ) : ZMod (e.rescale_modulus a Q (e.up π))))

theorem box_shift_adds_constant {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) (x : Box (e.rescale_modulus a Q)) :
    box_translation_equiv_box_shift_independence_preservation e a π c x (e.up π) = x (e.up π) + ((c.val : ℕ) : ZMod (e.rescale_modulus a Q (e.up π))) := by
  simp [box_translation_equiv_box_shift_independence_preservation]

theorem add_group_shift_preserves_property {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {Q : σ → ℕ} {a : ℕ} [NeZero a] [∀ α, NeZero (e.rescale_modulus a Q α)] (π : Pl)
    {X : product_finite_type → Box (e.rescale_modulus a Q)} (hX : uniform_random_variable X) {W : product_finite_type → ZMod a} (w_subset_x : Indep W X) :
    uniform_random_variable (fun o => box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π)) ∧
      Indep (fun o => box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π)) W := by
  have h := Indep.rel_update hX w_subset_x.symm (box_translation_equiv_box_shift_independence_preservation e a π)
  exact ⟨(indep_pi_iff.1 h.1).1 (e.up π), h.2.mono (fun ω ω' hω => congrFun hω (e.up π)) (fun _ _ hω => hω)⟩

theorem shift_preserves_independence_of_projection {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [NeZero a] [∀ α, NeZero (e.rescale_modulus a Q α)]
    (π : Pl) {X : product_finite_type → Box (e.rescale_modulus a Q)} (hX : uniform_random_variable X) {W : product_finite_type → ZMod a} (hW : uniform_random_variable W) (w_subset_x : Indep W X) :
    Indep (fun o => box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π)) (fun o => lifted_coordinate_map e a π (X o)) := by
  classical
  have hqa : e.rescale_modulus a Q (e.up π) = a * Q (e.up π) := by simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.up]
  have hdvd : a ∣ e.rescale_modulus a Q (e.up π) := ⟨Q (e.up π), hqa⟩
  have kernel_nonzero_2 : e.lo π ≠ e.up π := fun h => by
    have h' := e.injective h
    simp at h'
  let f : Box (e.rescale_modulus a Q) × ZMod a →
      ZMod (e.rescale_modulus a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.rescale_modulus a Q β))) :=
    fun p => (box_translation_equiv_box_shift_independence_preservation e a π p.2 p.1 (e.up π), (((p.1 (e.up π)).val : ℕ) : ZMod a), fun β => p.1 β)
  have hinj : Function.Injective f := by
    rintro ⟨x, c⟩ ⟨x', c'⟩ h
    simp only [f, box_shift_adds_constant, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc : c = c' := by
      have h4 := congrArg (ZMod.castHom hdvd (ZMod a)) h1
      simp only [map_add, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val] at h4
      rw [h2] at h4
      exact add_left_cancel h4
    subst hc
    have hx : x (e.up π) = x' (e.up π) := add_right_cancel h1
    refine Prod.ext (funext fun β => ?_) rfl
    by_cases hβ : β = e.up π
    · subst hβ; exact hx
    · exact congrFun h3 ⟨β, hβ⟩
  have hcard : Fintype.card (Box (e.rescale_modulus a Q) × ZMod a) = Fintype.card
      (ZMod (e.rescale_modulus a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.rescale_modulus a Q β)))) := by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (e.up π)]
    ring
  let Ψ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair X W) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hW, w_subset_x.symm⟩
  have hΨ : uniform_random_variable (shifted_pair (fun o => box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))
      (shifted_pair (fun o => (((X o (e.up π)).val : ℕ) : ZMod a)) (fun o (β : {β // β ≠ e.up π}) => X o β))) :=
    independent_family_measure.indep_equiv_map h_lift_preserves_pair Ψ
  refine (indep_pair_iff_probabilistic_independence_bounds_3.1 hΨ).2.2.mono (fun _ _ h => h) ?_
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hlo := congrFun h2 ⟨e.lo π, kernel_nonzero_2⟩
  have infimum_related_value : (X ω (e.up π)).val % a = (X ω' (e.up π)).val % a := by
    have := congrArg ZMod.val h1
    simpa only [ZMod.val_natCast] using this
  simp only [lifted_coordinate_map, root_continuity_and_factorization.lifted_coordinate]
  rw [hlo, infimum_related_value]

end box_shift_independence_preservation

theorem entropy_bound_for_shifted_box {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : root_continuity_and_factorization Pl h_pl_type σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a Q α)] (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) (hT : zmod_equidistribution_main.sieve_condition sc) (hlo : 3 ≤ sc.lo)
    (h_bound_71 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α))
    (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π))) (X : product_finite_type → Box (e.rescale_modulus a Q)) (hX : uniform_random_variable X) (π : Pl) :
    -(50 * sc.e * norm_from_origin ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o)))) ≤
      inner_product_form ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π)))
        ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) := by
  classical
  haveI : NeZero a := ⟨by have := h_log_deriv.1; omega⟩
  have h_analytic_at_2 : ∀ α, uniform_random_variable fun o => X o α := (indep_pi_iff.1 hX).1
  have hqa : e.rescale_modulus a Q (e.up π) = a * Q (e.up π) := by simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.up]
  obtain ⟨W, h_unique_2, w_subset_x⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (ZMod a) hX.1
  have h_covering_prop : Loc W := h_unique_2.1
  obtain ⟨h_shift_indep_2, h_shift_indep⟩ := box_shift_independence_preservation.add_group_shift_preserves_property π hX w_subset_x
  have h_shift_independence := box_shift_independence_preservation.shift_preserves_independence_of_projection π hX h_unique_2 w_subset_x
  have ideal_restriction_norm_bound : uniform_random_variable fun o => lifted_coordinate_map e a π (X o) := composition_preserves_property_predicate_height_bounds (lifted_coordinate_surjective e h_log_deriv π) X hX
  have log_l_bound : measurable_wrt (fun o => X o (e.up π)) X := fun ω ω' h => congrArg (fun x => x (e.up π)) h
  have lifted_coord_measurable : measurable_wrt (fun o => lifted_coordinate_map e a π (X o)) X := fun ω ω' h => congrArg (fun x => lifted_coordinate_map e a π x) h
  have stabilizer_fixed_point_3 : stabilizer_of_coloring X ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π))) :=
    ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ (h_analytic_at_2 _)).mono log_l_bound
  have h_stabilizer_24 : stabilizer_of_coloring (fun o => lifted_coordinate_map e a π (X o)) ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) :=
    (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ ideal_restriction_norm_bound
  have h_stabilizer_22 : stabilizer_of_coloring (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))
      ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))) :=
    (J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ h_shift_indep_2
  have h_nonpositive_4 : is_nonpositive_on_special_set ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))) :=
    zero_implies_vanishing_under_hypothesis w.A.prod ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ h_shift_indep_2)
  have h_rank_function : is_nonpositive_on_special_set (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W) := loc_implies_of_construction h_covering_prop
  have stabilizer_fixed_point_4 : stabilizer_of_coloring W (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W) := W_Z_satisfies_predicate h_covering_prop
  have h_inner_bound_5 := convex_finset_sum_and_digit_independence.inner_bary_indep w_subset_x h_rank_function stabilizer_fixed_point_4 stabilizer_fixed_point_3 (h_stabilizer_24.mono lifted_coord_measurable)
  have h_inner_product_zero_4 : inner_product_form ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π)))
      ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) = 0 := by
    have := convex_finset_sum_and_digit_independence.inner_bary_indep h_shift_independence h_nonpositive_4 h_stabilizer_22 (entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) h_stabilizer_24
    simpa only [op_zero_right, zero_cone_shift_subtraction_properties] using this
  have inner_prod_shift_eq : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W) ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) = 0 := by
    have := convex_finset_sum_and_digit_independence.inner_bary_indep (w_subset_x.mono (fun _ _ h => h) lifted_coord_measurable) h_rank_function stabilizer_fixed_point_4 (entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) h_stabilizer_24
    simpa only [op_zero_right, zero_cone_shift_subtraction_properties] using this
  have h_inner_add_bound := additive_pairing ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o)))
    ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π)))
    (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)
  rw [inner_symm_normed_cone_structure _ ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y _), inner_symm_normed_cone_structure _ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W), h_inner_product_zero_4, inner_prod_shift_eq,
    inner_symm_normed_cone_structure] at h_inner_add_bound
  have hpr : probability_x (fun o => lift_vec_to_O (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
      ((1 : ℕ) : ℤ) * lift_vec_to_O (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π)) o) ≤ sc.τ / 4 := by
    have hsub : ∀ o, lift_vec_to_O (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
        ((1 : ℕ) : ℤ) * lift_vec_to_O (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π)) o →
        X o (e.up π) = (((e.rescale_modulus a Q (e.up π) - 1 : ℕ)) : ZMod (e.rescale_modulus a Q (e.up π))) := by
      intro o ho
      by_contra kernel_nonzero_2
      apply ho
      have boolean_component_weight := ZMod.val_lt (X o (e.up π))
      have hv' : (X o (e.up π)).val ≠ e.rescale_modulus a Q (e.up π) - 1 := fun h => kernel_nonzero_2 (by rw [← h, ZMod.natCast_zmod_val])
      have hw := ZMod.val_lt (W o)
      have kappa_times_a_bound : a ≤ e.rescale_modulus a Q (e.up π) := by
        rw [hqa]; exact Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero (NeZero.ne _))
      have hwv : (((W o).val : ℕ) : ZMod (e.rescale_modulus a Q (e.up π))).val = (W o).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt : (X o (e.up π)).val + (W o).val < e.rescale_modulus a Q (e.up π) := by omega
      have val_add_eq : (box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π)).val = (X o (e.up π)).val + (W o).val := by
        rw [box_shift_independence_preservation.box_shift_adds_constant, ZMod.val_add, hwv, Nat.mod_eq_of_lt hlt]
      simp only [lift_vec_to_O, val_add_eq]
      push_cast
      ring
    calc _ ≤ probability_x (fun o => X o (e.up π) = (((e.rescale_modulus a Q (e.up π) - 1 : ℕ)) : ZMod (e.rescale_modulus a Q (e.up π)))) :=
          modular_update_probability.entropy_monotone_in_event hsub
      _ = 1 / Fintype.card (ZMod (e.rescale_modulus a Q (e.up π))) := (h_analytic_at_2 _).2 _
      _ ≤ sc.τ / 4 := by
        rw [ZMod.card]
        have zero_character_bounded_denominator : (0 : ℝ) < e.rescale_modulus a Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have apply_extension := (J' (e.up π)).hat
        have h_r_bound_le_qy : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (box_shift_independence_preservation.scale_factor_lower_bound sc)
        rw [div_le_div_iff₀ zero_character_bounded_denominator (by norm_num)]
        linarith
  have hcard : (Fintype.card (ZMod a) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have ha : (a : ℝ) ≤ 2 := by exact_mod_cast main_implication_one_holds_number_theoretic_transfer
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
    linarith [Real.add_one_le_exp sc.T]
  have hd := jacobian_chart_compatibility_lifting.shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w (J' (e.up π)) (J' (e.up π)) le_rfl
    (fun P _ => Nat.coprime_one_left P) h_covering_prop hcard h_shift_indep_2 h_shift_indep (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (h_analytic_at_2 _) hpr
  have hA : 0 ≤ inner_product_form (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) := by linarith [h_inner_add_bound]
  have hB : inner_product_form (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) - inner_product_form ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π))) ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) ≤
      dist (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) * norm_from_origin ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) := by
    have h5 : inner_product_form (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) = inner_product_form ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π))) ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) := by
      rw [op_commutativity]; exact h_inner_bound_5
    have hq := inner_mixed_difference_bound (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) 0
    rw [inner_zero_right_normed_cone_structure_3, inner_zero_right_normed_cone_structure_3, h5] at hq
    have h_red : dist ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) 0 = norm_from_origin ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) := rfl
    rw [h_red] at hq
    linarith
  have hC : dist (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => box_shift_independence_preservation.box_translation_equiv_box_shift_independence_preservation e a π (W o) (X o) (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π))) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)) * norm_from_origin ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) ≤ 50 * sc.e * norm_from_origin ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) := by
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg_normed_cone_structure_3 _)
  linarith

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.triple_composition_distance_bound.shifted_box_entropy_bound
