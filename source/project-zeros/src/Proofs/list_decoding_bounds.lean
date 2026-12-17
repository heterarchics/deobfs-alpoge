module
public import Proofs.shear_matrix_equidistribution
import Proofs.zmod_approximation_equidistribution
import Proofs.event_probability_bounds
import Proofs.projection_norm_lipschitz
import Proofs.admissible_density_projection
import Proofs.independent_family_props
import Proofs.independent_rename_partition
import Proofs.kernel_equivariance_local
import Proofs.normed_cone_structure
import Proofs.finset_sum_cone_lemmas
import Proofs.entropy_distance_bounds_3
import Proofs.measurability_entropy_bound
import Proofs.backward_recurrence
import Proofs.product_metric_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.list_decoding_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem preservation_of_property_under_map_list_decoding_bounds {Θ Λ : Type} {Y : product_finite_type → Θ} {Z : product_finite_type → Λ} (h : measurable_wrt Y Z) {u : w.A.M.F}
    (hu : stabilizer_of_coloring Y u) : stabilizer_of_coloring Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

private theorem measure_bound_via_modular_ratios {A : product_finite_type → ∀ α, ZMod (q' α)} {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {D : product_finite_type → ∀ α, ZMod (q'' α)} (hA : uniform_random_variable A) (hI : Indep A D) :
    (probability_x fun ω => ∃ α ∈ (Finset.univ : Finset σ), q' α ≤ (A ω α).val + (D ω α).val) ≤
      ∑ α, (q'' α : ℝ) / q' α := by
  refine (additive_combinatorics_sieve.outer_measure_subadditivity_finite_independence_outer_measure Finset.univ
    (fun α ω => q' α ≤ (A ω α).val + (D ω α).val)).trans (Finset.sum_le_sum fun α _ => ?_)
  have h_weight_drop : uniform_random_variable fun ω => A ω α := ((indep_pi_iff (E := fun α ω => A ω α)).1 hA).1 α
  have ideal_choice : Indep (fun ω => A ω α) (fun ω => ((D ω α).val : ℤ)) :=
    hI.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by rw [h])
  have hV : ∀ ω, |((((D ω α).val : ℤ)) : ℝ)| ≤ (q'' α : ℝ) := by
    intro ω
    have := ZMod.val_lt (D ω α)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  refine le_trans (modular_update_probability.entropy_monotone_in_event fun ω hω => ?_) (exceptional_set_degree_bound h_weight_drop ideal_choice hV)
  intro heq
  simp only [lift_vec_to_O, shift_label] at heq
  have h1 := ZMod.val_lt (A ω α + (((D ω α).val : ℤ) : ZMod (q' α)))
  omega

private theorem distance_bound_near_codewords {Γ Δ : Type} [Fintype Γ] {D : product_finite_type → Δ} {C₁ C₂ : product_finite_type → Γ} (hD : Loc D)
    (h₁ : Loc C₁) (h₂ : Loc C₂) {τ h : ℝ} (hτ : 0 ≤ τ) (hpr : (probability_x fun o => C₁ o ≠ C₂ o) ≤ τ)
    (hh : Real.log (Fintype.card Γ) ≤ h) :
    dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair D C₁)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair D C₂)) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ h := by
  have finite_reindex_prop : Loc (shifted_pair D C₁) := modular_update_probability.loc_pair_fst_snd hD h₁ Prod.mk
  have h_decay : Loc (shifted_pair D C₂) := modular_update_probability.loc_pair_fst_snd hD h₂ Prod.mk
  have hP : Loc (shifted_pair (shifted_pair D C₁) (shifted_pair D C₂)) := modular_update_probability.loc_pair_fst_snd finite_reindex_prop h_decay Prod.mk
  have e1 : H (shifted_pair (shifted_pair D C₁) (shifted_pair D C₂)) = H (shifted_pair C₁ (shifted_pair D C₂)) :=
    mutual_relation_implies_equal_entropy hP (modular_update_probability.loc_pair_fst_snd h₁ h_decay Prod.mk)
      (fun ω ω' he => by
        simp only [shifted_pair, Prod.mk.injEq] at he ⊢
        exact ⟨⟨he.2.1, he.1⟩, he.2⟩)
      (fun ω ω' he => by
        simp only [shifted_pair, Prod.mk.injEq] at he ⊢
        exact ⟨he.1.2, he.2⟩)
  have e2 : H (shifted_pair (shifted_pair D C₁) (shifted_pair D C₂)) = H (shifted_pair C₂ (shifted_pair D C₁)) :=
    mutual_relation_implies_equal_entropy hP (modular_update_probability.loc_pair_fst_snd h₂ finite_reindex_prop Prod.mk)
      (fun ω ω' he => by
        simp only [shifted_pair, Prod.mk.injEq] at he ⊢
        exact ⟨he.2, ⟨he.2.1, he.1⟩⟩)
      (fun ω ω' he => by
        simp only [shifted_pair, Prod.mk.injEq] at he ⊢
        exact ⟨he.2.2, he.1⟩)
  have nonvanishing_log_representation : Real.log ((Finset.univ : Finset Γ).card : ℝ) ≤ h := by rw [Finset.card_univ]; exact hh
  have ceiling_quotient_formula := entropy_difference_bound_additive_combinatorics_sieve h₁ h_decay Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hpr nonvanishing_log_representation
  have h_destructured_2 : (probability_x fun o => C₂ o ≠ C₁ o) ≤ τ := by
    simpa only [ne_comm] using hpr
  have degree_formula_local_embedding_approximation := entropy_difference_bound_additive_combinatorics_sieve h₂ finite_reindex_prop Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ h_destructured_2 nonvanishing_log_representation
  rw [← e1] at ceiling_quotient_formula
  rw [← e2] at degree_formula_local_embedding_approximation
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h τ h := Real.sqrt_nonneg _
  have s1 : √(H (shifted_pair (shifted_pair D C₁) (shifted_pair D C₂)) - H (shifted_pair D C₂)) ≤ sqrt_three_tau_power_plus_tau_h τ h :=
    (Real.sqrt_le_sqrt ceiling_quotient_formula).trans_eq (Real.sqrt_sq transition_matrix_existence)
  have s2 : √(H (shifted_pair (shifted_pair D C₁) (shifted_pair D C₂)) - H (shifted_pair D C₁)) ≤ sqrt_three_tau_power_plus_tau_h τ h :=
    (Real.sqrt_le_sqrt degree_formula_local_embedding_approximation).trans_eq (Real.sqrt_sq transition_matrix_existence)
  have hd := dist_W_triangle_bound (W := w.A.toadmissible_structure_entropy_decomposition_determinant) finite_reindex_prop h_decay
  linarith

theorem list_decoding_error_bound_list_decoding_bounds (ρ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => zmod_shift_add a d) (injective_reindex ρ q' y)
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approximation_data_field_sieve_construction.scaled_cycle ρ : approximation_data_field_sieve_construction w (ZMod (q'' α))))
      (2 * ρ * sqrt_three_tau_power_plus_tau_h (∑ α, (q'' α : ℝ) / q' α) S) := by
  classical
  refine ⟨fun d => ⟨fun a a' he => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod (q' α)), ?_⟩⟩,
    fun A D h_witness_56 => ?_⟩
  · have := congrFun he α
    simp only [zmod_shift_add] at this
    exact add_right_cancel this
  · funext α
    simp [zmod_shift_add]
  obtain ⟨lex_value_group, h_dual_deriv_2, h_indep_result_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_witness_56
  obtain ⟨C, h_unit_cofactor, h_coeff_bound_8⟩ := exists_independent_rename (∀ α, ZMod (q α)) h_witness_56.1
  have hT : uniform_random_variable fun o => (C o, (A o, D o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_unit_cofactor, h_witness_56, h_coeff_bound_8⟩
  let e1 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun r => (r.1.2, (r.1.1, r.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have analytic_approx : uniform_random_variable fun o => ((A o, C o), D o) := independent_family_measure.indep_equiv_map hT e1
  obtain ⟨hAC, -, h_indep_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 analytic_approx
  let e2 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((zmod_shift_add p.2.1 p.2.2,
        fun α => zmod_shift_add p.1 p.2.1 α - ((zmod_shift_add p.2.1 p.2.2 α).val : ZMod (q α))), p.2.2)
      invFun := fun r => (fun α => r.1.2 α + ((r.1.1 α).val : ZMod (q α)) -
          ((r.1.1 α - ((r.2 α).val : ZMod (q' α))).val : ZMod (q α)),
        (fun α => r.1.1 α - ((r.2 α).val : ZMod (q' α)), r.2))
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) (Prod.ext (funext fun α => ?_) rfl) <;>
          simp [zmod_shift_add]
      right_inv := by
        rintro ⟨⟨a, c⟩, d⟩
        refine Prod.ext (Prod.ext (funext fun α => ?_) (funext fun α => ?_)) rfl <;>
          simp [zmod_shift_add] }
  let eval_rename_sum_inr_eq_aeval_map : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) :=
    { toFun := fun p => (zmod_shift_add p.1 p.2.1, p.2)
      invFun := fun r => (fun α => r.1 α - ((r.2.1 α).val : ZMod (q α)), r.2)
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [zmod_shift_add]
      right_inv := by
        rintro ⟨b, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [zmod_shift_add] }
  set B : product_finite_type → ∀ α, ZMod (q α) := fun o => zmod_shift_add (C o) (A o) with hB
  set A' : product_finite_type → ∀ α, ZMod (q' α) := fun o => zmod_shift_add (A o) (D o) with hA'
  set C' : product_finite_type → ∀ α, ZMod (q α) := fun o α => B o α - ((A' o α).val : ZMod (q α)) with hC'
  set C'' : product_finite_type → ∀ α, ZMod (q α) := fun o α => C o α - ((D o α).val : ZMod (q α)) with hC''
  have iterated_tower_bounds_2 : uniform_random_variable fun o => ((A' o, C' o), D o) := independent_family_measure.indep_equiv_map hT e2
  obtain ⟨h_indep_pair_11, -, h_prob_bound_16⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 iterated_tower_bounds_2
  have implies_chain_step : uniform_random_variable fun o => (B o, (A o, D o)) := independent_family_measure.indep_equiv_map hT eval_rename_sum_inr_eq_aeval_map
  have h_bounded_2 : uniform_random_variable B := (indep_pair_iff_probabilistic_independence_bounds_3.1 implies_chain_step).1
  have h_analytic_action_8 : uniform_random_variable C' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_indep_pair_11).2.1
  have h_indep_53 : Indep D (shifted_pair A C) := h_indep_bound_2.symm
  have h_indep_shifted_4 : Indep D (shifted_pair A' C') := h_prob_bound_16.symm
  have const_in_poly_filtration : measurable_wrt C (shifted_pair A C) := fun ω ω' h => (Prod.mk.inj h).2
  have spec_inclusion_localization : measurable_wrt A (shifted_pair A C) := fun ω ω' h => (Prod.mk.inj h).1
  have h_shifted_pair_meas_3 : measurable_wrt C' (shifted_pair A' C') := fun ω ω' h => (Prod.mk.inj h).2
  have h_measurable_shifted_pair : measurable_wrt A' (shifted_pair A' C') := fun ω ω' h => (Prod.mk.inj h).1
  have h_irred_poly : Indep D C := h_indep_53.mono (fun _ _ h => h) const_in_poly_filtration
  have indep_d_c_prime : Indep D C' := h_indep_shifted_4.mono (fun _ _ h => h) h_shifted_pair_meas_3
  have h_bound_exponent_eq : (fun o => zmod_shift_add (C' o) (A' o)) = B := by
    funext o α
    simp [zmod_shift_add, hC']
  have spec_inclusion_to_invertible_subalgebra : measurable_wrt B (shifted_pair A C) := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show zmod_shift_add (C ω) (A ω) = zmod_shift_add (C ω') (A ω')
    rw [h1, h2]
  have measurable_shifted_4 : measurable_wrt B (shifted_pair A' C') := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← congrFun h_bound_exponent_eq ω, ← congrFun h_bound_exponent_eq ω']
    show zmod_shift_add (C' ω) (A' ω) = zmod_shift_add (C' ω') (A' ω')
    rw [h1, h2]
  have h_prob_diff_bound : (probability_x fun o => C'' o ≠ C' o) ≤ ∑ α, (q'' α : ℝ) / q' α := by
    refine le_trans (modular_update_probability.entropy_monotone_in_event fun ω kernel_nonzero_2 => ?_) (measure_bound_via_modular_ratios lex_value_group h_indep_result_2)
    by_contra hcon
    push Not at hcon
    apply kernel_nonzero_2
    funext α
    have hlt := hcon α (Finset.mem_univ _)
    have hd : (((D ω α).val : ZMod (q' α))).val = (D ω α).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have boolean_component_weight : (A ω α + ((D ω α).val : ZMod (q' α))).val = (A ω α).val + (D ω α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    show C ω α - ((D ω α).val : ZMod (q α)) =
      (C ω α + ((A ω α).val : ZMod (q α))) - (((A ω α + ((D ω α).val : ZMod (q' α))).val : ℕ) : ZMod (q α))
    rw [boolean_component_weight, Nat.cast_add]
    ring
  have hs0 : 0 ≤ ∑ α, (q'' α : ℝ) / q' α := Finset.sum_nonneg fun α _ => by positivity
  have hcard : Real.log (Fintype.card (∀ α, ZMod (q α)) : ℝ) ≤ S := by
    have : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    rw [this]; exact hS
  have h_loc_pair : Loc C'' := modular_update_probability.loc_pair_fst_snd h_unit_cofactor.1 h_dual_deriv_2.1 fun c d α => c α - ((d α).val : ZMod (q α))
  have v_le_bound_expr := distance_bound_near_codewords (w := w) h_dual_deriv_2.1 h_loc_pair h_analytic_action_8.1 hs0 h_prob_diff_bound hcard
  have h_kernel_bound_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair D C) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair D C'') := by
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hC''] at this
      rw [h1] at this
      exact sub_left_inj.mp this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      simp only [hC'', h1, h2]
  set P := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approximation_data_field_sieve_construction.scaled_cycle ρ : approximation_data_field_sieve_construction w (ZMod (q'' α)))).Y D with h_p_def_3
  have h_agreement : stabilizer_of_coloring D P := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approximation_data_field_sieve_construction.scaled_cycle ρ : approximation_data_field_sieve_construction w (ZMod (q'' α)))).fix D h_dual_deriv_2
  have step_mean_zero_21 : P.step_mean = 0 := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approximation_data_field_sieve_construction.scaled_cycle ρ : approximation_data_field_sieve_construction w (ZMod (q'' α)))).mean D h_dual_deriv_2
  have h_poly_decomp_2 : P = ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D := by
    have hpi := (indep_pi_iff (E := fun α o => D o α)).1 h_dual_deriv_2
    show (span_of_finset_pairwise Finset.univ fun α => ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => D o α)) = ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D
    rw [← entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes, additive_combinatorics_sieve.product_of_local_spaces (A := w.A) hpi.2 (fun α => (hpi.1 α).1)]
  set R := product_structure_qprime_q ρ q' y with hR
  have r_le_a_prime : (injective_reindex ρ q' y).Y A = preserves_truncation A (R.Y (shifted_pair A C)) := push_y_evaluates_component R A C hAC
  have h_restrict_eval : (injective_reindex ρ q' y).Y A' = preserves_truncation A' (R.Y (shifted_pair A' C')) := push_y_evaluates_component R A' C' h_indep_pair_11
  have hu : R.Y (shifted_pair A C) = y.Y B ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C := rfl
  have hu' : R.Y (shifted_pair A' C') = y.Y B ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C' := by
    show y.Y (fun o => zmod_shift_add (C' o) (A' o)) ⊞₂ _ = _
    rw [h_bound_exponent_eq]
  have stabilizer_fixed_point_4 : stabilizer_of_coloring (shifted_pair A C) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) :=
    preservation_of_property_under_map_list_decoding_bounds const_in_poly_filtration (approximation_data_field_sieve_construction.fix_smul_tower (w := w) ρ C h_unit_cofactor)
  have h_stabilizer_14 : stabilizer_of_coloring (shifted_pair A' C') (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C') :=
    preservation_of_property_under_map_list_decoding_bounds h_shifted_pair_meas_3 (approximation_data_field_sieve_construction.fix_smul_tower (w := w) ρ C' h_analytic_action_8)
  have stabilizer_shifted : stabilizer_of_coloring (shifted_pair A C) (y.Y B) := preservation_of_property_under_map_list_decoding_bounds spec_inclusion_to_invertible_subalgebra (y.fix B h_bounded_2)
  have stabilizer_fixed_pt_24 : stabilizer_of_coloring (shifted_pair A' C') (y.Y B) := preservation_of_property_under_map_list_decoding_bounds measurable_shifted_4 (y.fix B h_bounded_2)
  have e_1 : preserves_truncation (shifted_pair D A) (P ⊞₂ R.Y (shifted_pair A C)) = P ⊞₂ preserves_truncation A (R.Y (shifted_pair A C)) :=
    projection_commutes_with_addition (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_53 spec_inclusion_localization (zero_norm_implies_special_property step_mean_zero_21) h_agreement (R.fix _ hAC)
  have e_2 : preserves_truncation (shifted_pair D A') (P ⊞₂ R.Y (shifted_pair A' C')) = P ⊞₂ preserves_truncation A' (R.Y (shifted_pair A' C')) :=
    projection_commutes_with_addition (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_shifted_4 h_measurable_shifted_pair (zero_norm_implies_special_property step_mean_zero_21) h_agreement (R.fix _ h_indep_pair_11)
  have jacobian_eq : ∀ v : w.A.M.F, preserves_truncation (shifted_pair D A') v = preserves_truncation (shifted_pair D A) v := by
    refine barycenter_eq_of_equivalent (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ?_
      show zmod_shift_add (A ω) (D ω) = zmod_shift_add (A ω') (D ω')
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hA', zmod_shift_add, h1] at this
      exact add_right_cancel this
  have hN := (dist_add_indep_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_53 (zero_norm_implies_special_property step_mean_zero_21) h_agreement stabilizer_fixed_point_4 stabilizer_shifted).2
  have hN' := (dist_add_indep_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_shifted_4 (zero_norm_implies_special_property step_mean_zero_21) h_agreement h_stabilizer_14 stabilizer_fixed_pt_24).2
  calc dist ((injective_reindex ρ q' y).Y A ⊞₂ P) ((injective_reindex ρ q' y).Y A' ⊞₂ P)
      = dist (P ⊞₂ (injective_reindex ρ q' y).Y A) (P ⊞₂ (injective_reindex ρ q' y).Y A') := by
        rw [op_commutativity ((injective_reindex ρ q' y).Y A), op_commutativity ((injective_reindex ρ q' y).Y A')]
    _ = dist (preserves_truncation (shifted_pair D A) (P ⊞₂ R.Y (shifted_pair A C))) (preserves_truncation (shifted_pair D A) (P ⊞₂ R.Y (shifted_pair A' C'))) := by
        rw [r_le_a_prime, h_restrict_eval, ← e_1, ← e_2, jacobian_eq]
    _ ≤ dist (P ⊞₂ R.Y (shifted_pair A C)) (P ⊞₂ R.Y (shifted_pair A' C')) := field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds _ _ _
    _ = dist ((P ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ⊞₂ y.Y B) ((P ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C') ⊞₂ y.Y B) := by
        rw [hu, hu', op_commutativity (y.Y B), op_commutativity (y.Y B), hN, hN']
    _ ≤ dist (P ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) (P ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C') + dist (y.Y B) (y.Y B) :=
        normed_smul_metric_space.op_lipschitz _ _ _ _
    _ = ρ * dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair D C'')) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair D C')) := by
        rw [dist_self, add_zero, h_poly_decomp_2, ← normed_smul_metric_space.smul_dist_add, ← normed_smul_metric_space.smul_dist_add,
          ← (indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_irred_poly).1, ← (indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) indep_d_c_prime).1,
          normed_smul_metric_space.dist_smul_nnreal, h_kernel_bound_2]
    _ ≤ ρ * (2 * sqrt_three_tau_power_plus_tau_h (∑ α, (q'' α : ℝ) / q' α) S) := mul_le_mul_of_nonneg_left v_le_bound_expr ρ.2
    _ = 2 * ρ * sqrt_three_tau_power_plus_tau_h (∑ α, (q'' α : ℝ) / q' α) S := by ring

end spectral_character_approximation.list_decoding_bounds
