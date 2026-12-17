import Proofs.fiber_degree_base_case
import Proofs.teichmuller_witt_identities
import Proofs.teichmuller_switch_witt
import Proofs.inductive_prop_chain
import Proofs.matrix_row_update_split

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.frobenius_teichmuller_torsion_free

variable {p : ℕ} [Fact p.Prime]

theorem witt_vector_hom_monotone {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Λ : matrix_step_filtration_foundations.chain_threshold_structure (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : finite_strict_complete_distance.preserves_length φ)
    (c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth Λ M) : (c.hom φ (hφ Unit)).martingale_total_integral ≤ c.martingale_total_integral :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
    exact matrix_step_filtration_foundations.type_c.hom_decreases_rank _ _ _

theorem frobenius_iterated_on_teichmuller (k : ℕ) (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem frobenius_inverse_teichmuller (k : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (inverse_iterate_frobenius k t)) =
        WittVector.teichmuller p t := by
  rw [frobenius_iterated_on_teichmuller, inverse_iterate_frobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem p_adic_limit_unique (lim : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {x y : M.F}
    (h : cauchy_seq_witt_vector p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using witt_congruence_pair.Le_refl x le_rfl⟩ h

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.frobenius_teichmuller_torsion_free

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open frobenius_teichmuller_torsion_free teichmuller_frobenius_witt_identities crosscap_height_bound teichmuller_switch_bilinear_witt

open Classical in
theorem base_case_single_swap_fiber_bound : frobenius_teichmuller_torsion_free := by
  intro lim orbit_action p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ morphism_evaluation_at_points
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (teichmuller_switch_fn Z α γ)
      (teichmuller_switch_preserves_property morphism_evaluation_at_points hαγ)
  set X := b.X ()
  have hX : asymptotic_equidistribution_prop X := orbit_action p _ _ _ X hp
  have T_lower_bound_via_x : ((X.half_module 0).map (b.log_cubed_bound ())).up = map_field_element (b.log_cubed_bound ()) (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) := by
    simp [filtration_pair.map, equivariant_zeta_structure.element_up_equals_zeta, module_map_teichmuller.span_scaled_element]
  have fibre : ∀ t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, map_field_element (b.log_cubed_bound ()) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p t) 1) (indicator_pair_def α γ j) := by
    intro t
    rw [coefficient_decomposition_identity fr morphism_evaluation_at_points hαγ, ← zeta_evaluation_gamma b fr morphism_evaluation_at_points]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : map_field_element (b.log_cubed_bound ()) (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) =
          ξ (teichmuller_switch_fn Z α γ) (single_entry_matrix_algebraic_number_theory_minkowski () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine p_adic_limit_unique lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
        rwa [witt_poly_zero_eq_one, map_one, one_smul, T_lower_bound_via_x] at this
      rw [morphism_0_1_zero_explicit, map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, ← map_field_element, ← map_field_element, h0]
    · obtain ⟨c₁, hc₁⟩ := sum_over_units_teichmuller_bound X hp hX (Units.mk0 t ht)
      refine (p_adic_limit_unique lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (frobenius_inverse_teichmuller (D + j) t)).symm.box (witt_congruence_pair.Le_refl (map_field_element (b.log_cubed_bound ())
        ((b.X ()).ζ (to_subspace_family ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds 1)))) le_rfl)
      have e₁ := (preserved_under_map_module_map_teichmuller_2 (b.log_cubed_bound ())).2 h₁
      rw [map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, ← map_field_element, ← map_field_element, teichmuller_map_commutes_scalar, ← T_lower_bound_via_x] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have mapped_series_eq_zero_iff : single_swap_matrix_update α γ (WittVector.teichmuller p (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (1 : Matrix A A (witt_vector_over_Zp p)) = 1 := by
    ext x l
    simp [single_swap_matrix_update, matrix_row_update_add, WittVector.teichmuller_zero]
  have homogeneous_multivariate_integer_lift : map_field_element (b.log_cubed_bound ()) (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      ξ Z 1 (indicator_pair_def α γ j) := by
    rw [fibre, mapped_series_eq_zero_iff]
  have exists_units_with_galois_and_divisibility : norm_from_origin (crosscap_height_bound.def_X X) = norm_from_origin (ξ Z 1 (indicator_pair_def α γ j)) := by
    rw [← homogeneous_multivariate_integer_lift, map_field_element, map_preserves_module_map_teichmuller_2, ← crosscap_height_bound.X_eval_at_point, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  have h_inner_product_invariant : ∀ x y : (b.Ω ()).F, inner_product_form x y = inner_product_form (map_field_element (b.log_cubed_bound ()) x) (map_field_element (b.log_cubed_bound ()) y) := fun x y =>
    (finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := pairing_values_for_alpha_gamma (j := j) fr morphism_evaluation_at_points hαγ
  have hsum : inner_product_form (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      inner_product_form (X.coordinate_cell 0).eval_composed_with_w_nonzero (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ := by
    have H_dominates_image : inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) (X.coordinate_cell 0).up + inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞)
        (X.coordinate_cell 0).eval_composed_with_w_nonzero ≤ 0 := by
      have := inner_add_le_right (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) (X.coordinate_cell 0).up (X.coordinate_cell 0).eval_composed_with_w_nonzero
      rwa [(X.coordinate_cell 0).H_dominates_image, inner_zero_left_normed_cone_structure_2] at this
    rw [dist_symm_normed_cone_structure (X.coordinate_cell 0).eval_composed_with_w_nonzero, h_inner_product_invariant, equivariant_zeta_structure.coordinate_cell_up_is_zeta, frobenius_twist_single_coeff b fr morphism_evaluation_at_points, homogeneous_multivariate_integer_lift, g₁]
    rw [dist_symm_normed_cone_structure, h_inner_product_invariant (X.coordinate_cell 0).up, equivariant_zeta_structure.coordinate_cell_up_is_zeta, frobenius_twist_single_coeff b fr morphism_evaluation_at_points, morphism_0_1_infinity_explicit, zeta_sum_equals_gamma_alpha_vector b fr morphism_evaluation_at_points,
        g₂] at H_dominates_image
    rw [morphism_0_1_infinity_explicit]
    linarith
  have hgen : ∃ a c : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ norm_from_origin (crosscap_height_bound.def_X X) ^ 2 - inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (teichmuller_bernstein_twists.digit_as_fin X 0 1 (c : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_inner_product_invariant, fibre, fibre, teichmuller_pairing_value fr morphism_evaluation_at_points hαγ (Ne.symm hc.2.2), exists_units_with_galois_and_divisibility, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := crosscap_height_bound.main_bound_conclusion_crosscap_height_bound X (morphism_0_1_infinity_explicit X) hsum hgen
  have h_valuation_bound_2 := witt_vector_hom_monotone (b.φ ()) (b.log_cubed_bound ()) (crosscap_height_bound.def_X X)
  refine ⟨(crosscap_height_bound.def_X X).hom (b.φ ()) (b.log_cubed_bound () Unit), ne_top_of_le_ne_top fin h_valuation_bound_2, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [norm_difference_equals_kappa hαγ]
    exact (ENNReal.toReal_mono fin h_valuation_bound_2).trans dg
  · have hf : ((crosscap_height_bound.def_X X).hom (b.φ ()) (b.log_cubed_bound () Unit)).ef (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
        ξ Z (single_swap_matrix_update α γ t' 1) (indicator_pair_def α γ j) := by
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_map_point, crosscap_height_bound.X_eval_at_point, ← map_field_element, fibre,
          teichmuller_coeff_zero_invariance fr morphism_evaluation_at_points hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : norm_from_origin (crosscap_height_bound.def_X X) ^ 2 ≤
        ((crosscap_height_bound.def_X X).hom (b.φ ()) (b.log_cubed_bound () Unit)).lipschitz_extension t
            (((crosscap_height_bound.def_X X).hom (b.φ ()) (b.log_cubed_bound () Unit)).ef t) := by
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_map_point, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_invariant_under_hom]
      exact con t
    rw [hf, exists_units_with_galois_and_divisibility] at key
    exact key

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace main_prop_chain

variable {n : ℕ} {σ B : Type}

theorem suffix_sum_recurrence (a : Fin n → ℝ≥0) (i : Fin n) : tag_of a i = a i + tag_of a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have boolean_component_weight : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [tag_of, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem suffix_sum_out_of_range (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : tag_of a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def suffix_sum_difference (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  tag_of (fun j => a (top β, j)) l - tag_of (fun j => a (bot β, j)) l

def interleave_map [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, suffix_sum_difference top bot a x.1 x.2 • indicator_pair_def (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem top_branch_index_identity (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : interleave_map top bot a (top β, i) = suffix_sum_difference top bot a β i := by
  simp only [interleave_map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [indicator_pair_def]
  · rintro ⟨β', j⟩ _ kernel_nonzero
    simp only [indicator_pair_def]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact kernel_nonzero (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem bot_branch_index_identity (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : interleave_map top bot a (bot β, i) = suffix_sum_difference top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [interleave_map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have log_height_bound : ∀ x : B × Fin n, suffix_sum_difference top bot a x.1 x.2 * indicator_pair_def (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then suffix_sum_difference top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [indicator_pair_def]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [log_height_bound]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ kernel_nonzero
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact kernel_nonzero (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, suffix_sum_difference, suffix_sum_out_of_range _ (by omega), suffix_sum_out_of_range _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem interleave_map_other_zero (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : interleave_map top bot a (r, i) = 0 := by
  simp only [interleave_map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [indicator_pair_def]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem interlacing_difference_bounds {x y : Fin n → ℝ≥0} (hI : interleave_condition x y) (i : Fin n) :
    tag_of x i - tag_of y i ≤ x i ∧ x i - (tag_of x i - tag_of y i) = tag_of y i - tag_of x ((i : ℕ) + 1) ∧
    tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1) ≤ y i ∧
    y i - (tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1)) = tag_of y i - tag_of x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h_coeff_eq_4, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := suffix_sum_recurrence x i
  have hy := suffix_sum_recurrence y i
  have r1 : ((tag_of x i - tag_of y i : ℝ≥0) : ℝ) = tag_of x i - tag_of y i := NNReal.coe_sub h1
  have r2 : ((tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1) :=
    NNReal.coe_sub h_coeff_eq_4
  have real_inequality_convexity : ((tag_of y i - tag_of x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = tag_of y i - tag_of x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (tag_of x i : ℝ) = x i + tag_of x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (tag_of y i : ℝ) = y i + tag_of y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h_g3_fixed : (tag_of x ((i : ℕ) + 1) : ℝ) ≤ tag_of y i := NNReal.coe_le_coe.mpr h3
  have lift_seq_one : (tag_of y ((i : ℕ) + 1) : ℝ) ≤ tag_of x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h_coeff_eq_4
  have l1 : tag_of x i - tag_of y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have H1_pi_plus_terms_le_exp_T : tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, H1_pi_plus_terms_le_exp_T, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, real_inequality_convexity]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub H1_pi_plus_terms_le_exp_T, r2, real_inequality_convexity]; linarith

theorem interlacing_implies_pointwise_domination (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, interleave_condition (fun i => a (top β, i)) fun i => a (bot β, i)) : interleave_map top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [top_branch_index_identity top bot hinj]
      exact (interlacing_difference_bounds (hI β) i).1
    · rw [bot_branch_index_identity top bot hinj]
      exact (interlacing_difference_bounds (hI β) i).2.2.1
  · push Not at h
    rw [interleave_map_other_zero top bot a r h]
    simp

theorem difference_top_bot_equal (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, interleave_condition (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - interleave_map top bot a) (top β, i) = (a - interleave_map top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, top_branch_index_identity top bot hinj, bot_branch_index_identity top bot hinj]
  exact (interlacing_difference_bounds (hI β) i).2.1.trans (interlacing_difference_bounds (hI β) i).2.2.2.symm

end main_prop_chain

open main_prop_chain

theorem main_proposition_chain_implication : main_prop_chain := by
  intro h_intro_var_22 h_remaining_2 mid_bound h_range_membership h_intro_var_10 intro_hyp h_theta_transform h_intro_var_16 h_intro_6 p _ _ W n ζ ξ κ hn hp2 h_poly_comb_prop h_second_component_9 h_symplectic_invariance h_ring h_complexity_bound
  refine h_intro_var_22 p W n ξ κ ζ h_ring (h_remaining_2 p W n ξ κ ζ h_ring ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have house_one_le_one_house_function_and_theta_polynomials : ∀ x : B × Fin n, ∃ c, fiber_degree_bound_structure ξ κ Z w top bot N s a
      (suffix_sum_difference top bot a x.1 x.2 • indicator_pair_def (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have kernel_nonzero : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := h_theta_transform h_intro_6 p W n ζ ξ κ hn hp2 h_poly_comb_prop h_second_component_9 h_symplectic_invariance h_ring
      (intro_hyp h_intro_6 h_intro_var_16 p W n ζ ξ κ hn hp2 h_poly_comb_prop h_second_component_9 h_symplectic_invariance h_ring h_complexity_bound) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (Finset.univ.image fun v => ((N v : witt_vector_over_Zp p).coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
      kernel_nonzero hU hF
    exact ⟨_, h_intro_var_10 p W n ξ κ ζ h_ring Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using house_one_le_one_house_function_and_theta_polynomials
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, fiber_degree_bound_structure ξ κ Z w top bot N s a
      (∑ x ∈ S, suffix_sum_difference top bot a x.1 x.2 • indicator_pair_def (top x.1) (bot x.1) x.2 +
          (a - interleave_map top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, h_range_membership p W n ξ κ ζ h_ring Z w top bot k N s a _ hU hF hinj
          (difference_top_bot_equal top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, mid_bound p W n ξ κ ζ h_ring Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← interleave_map, add_tsub_cancel_of_le (interlacing_implies_pointwise_domination top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace orthogonal_branch_evaluation

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem matrix_weighted_preservation {A : Type} (t : witt_vector_over_Zp p) {w : Matrix Bool A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) :
    matrix_submodule_retraction (matrix_row_swap t w) := by
  unfold matrix_submodule_retraction at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrix_row_swap t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrix_row_swap, matrix_row_update_add, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have constrained_kernel_image_submodule := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := constrained_kernel_image_submodule false
  have h1 := constrained_kernel_image_submodule true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem indicator_false_case_value {n : ℕ} (j : Fin n) (l : ℕ) :
    tag_of (fun i => indicator_pair_function j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold tag_of indicator_pair_function
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem indicator_true_case_value {n : ℕ} (j : Fin n) (l : ℕ) :
    tag_of (fun i => indicator_pair_function j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold tag_of indicator_pair_function
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have kernel_nonzero : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [kernel_nonzero]

theorem orthogonality_of_branches {n : ℕ} (j : Fin n) :
    interleave_condition (fun i => indicator_pair_function j (false, i)) fun i => indicator_pair_function j (true, i) := by
  intro l
  rw [indicator_false_case_value, indicator_false_case_value, indicator_true_case_value]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem boolean_shift_gives_kappa {n : ℕ} (j : Fin n) (κ : ℝ) :
    measure_minkowski_constructions.top_val n κ (fun i => indicator_pair_function j (false, i)) - measure_minkowski_constructions.top_val n κ
        (fun i => indicator_pair_function j (true, i)) = κ := by
  have hX : measure_minkowski_constructions.top_val n κ (fun i => indicator_pair_function j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold measure_minkowski_constructions.top_val indicator_pair_function
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : measure_minkowski_constructions.top_val n κ (fun i => indicator_pair_function j (true, i)) = (j : ℕ) * κ := by
    unfold measure_minkowski_constructions.top_val indicator_pair_function
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have kernel_nonzero : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [kernel_nonzero]
  rw [hX, hY]; ring

theorem zeta_independent_of_matrix_choice {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n}
    {ξ : morphism_family_type W n} {κ : ℝ}
    (hR : good_morphism_structure ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n))
    {w w' : Matrix Bool A (witt_vector_over_Zp p)} (j : Fin n) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (hw : matrix_submodule_retraction w)
    (hw' : matrix_submodule_retraction w') :
    norm_from_origin (ξ Z w (indicator_pair_function j)) = norm_from_origin (ξ Z w' (indicator_pair_function j)) := by
  have h := hR.gram Z w (indicator_pair_function j) (indicator_pair_function j) morphism_evaluation_at_points hw
  have h' := hR.gram Z w' (indicator_pair_function j) (indicator_pair_function j) morphism_evaluation_at_points hw'
  rw [inner_product_identities.dist_self_eq_norm_sq] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (inner_product_identities.norm_nonneg_normed_cone_structure_2 _) (inner_product_identities.norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 h

theorem dist_scaled_unit_scalar {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * norm_from_origin x := by
  have h := normed_smul_metric_space.dist_smul_eq c 1 x
  rw [one_smul] at h
  rw [h, normed_smul_metric_space.norm_from_origin, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end orthogonal_branch_evaluation

open orthogonal_branch_evaluation in
theorem weighted_convolution_inner_product_lower_bound : orthogonal_branch_evaluation := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s morphism_evaluation_at_points hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (indicator_pair_function j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j)) s morphism_evaluation_at_points hw inj
    (fun _ => orthogonality_of_branches j) hN hs
  have dual_property_10 : ∀ t : witt_vector_over_Zp p, norm_from_origin (ξ Z (matrix_row_swap t w) (indicator_pair_function j)) =
      norm_from_origin (ξ Z w (indicator_pair_function j)) :=
    fun t => zeta_independent_of_matrix_choice hR Z j morphism_evaluation_at_points (matrix_weighted_preservation t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, boolean_shift_gives_kappa]
  change _ = ∑ v, norm_from_origin (ξ Z w (indicator_pair_function j)) * (norm_from_origin (ξ Z w (indicator_pair_function j)) -
    dist (c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j))
        (ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j))) - κ
  simp only [dist_scaled_unit_scalar (hc _), dual_property_10, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end
