module
public import Proofs.witt_vector_modular_forms
public import Proofs.p_adic_approximation_distance
public import Proofs.lattice_projection_contraction
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.compatible_weight_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}


omit [NeZero p] in
private theorem cofinite_event_from_nontrivial_elements {P : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → Prop}
    (h : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 → P ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} :
    Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem commutation_pairing_step (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) {w : W.M.F}
    (hw : (mapped_polynomial_element hφ (X := X) r).good_matrix_predicate w) :
    inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ w) η = inner_product_form w (witt_vector_mf_construction (U := U) (m := m) S ι c) := by
  classical
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hfix : ∀ (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ), units_to_order_iso_sub ((mapped_polynomial_element hφ (X := X) r).tor p D t)⁻¹ • w = w := by
    intro D t
    refine entropy_decomposition_determinant.module_map_teichmuller.unit_action_trivial_on_full_stabilizer fun a => ?_
    rw [← map_inv, filtration_pair.tor_coe]
    exact filtration_pair.stab_of_distinguished (hw a) _
  have unit_ne_one_2 : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 →
      inner_product_form w (η.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) = inner_product_form w (witt_vector_mf_construction (U := U) (m := m) S ι c) := by
    intro s hs
    rw [hη.fib s hs]
    obtain ⟨c', hc'⟩ := cone_evaluation_bound S ι hφ hU hUI ok hξ hX hc s
    have lim : Tendsto (fun D : ℕ => norm_from_origin w * (|c'| / (p : ℝ) ^ D * √(entropy_decomposition_determinant.top_val (W.M.Sub Unit))))
        atTop (𝓝 0) := by
      simpa using ((spectral_character_approximation.witt_vector_p_adic_framework.p_adic_separation_and_convergence.geometric_decay_to_zero p |c'|).mul_const
        (√(entropy_decomposition_determinant.top_val (W.M.Sub Unit)))).const_mul (norm_from_origin w)
    have hle : |inner_product_form w (ξ (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (core_morphism_map (m + 1) c)) -
        inner_product_form w (witt_vector_mf_construction (U := U) (m := m) S ι c)| ≤ 0 := by
      refine ge_of_tendsto lim ?_
      filter_upwards [hc'] with D hD
      have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
      have hd := spectral_character_approximation.witt_vector_p_adic_framework.p_adic_separation_and_convergence.dist_bound_by_epsilon (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
      have he : inner_product_form w (witt_vector_mf_construction (U := U) (m := m) S ι c) =
          inner_product_form w (units_to_order_iso_sub ((mapped_polynomial_element hφ (X := X) r).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • witt_vector_mf_construction (U := U) (m := m) S ι c) := by
        conv_rhs => rw [← hfix D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s)]
        rw [val_preserving_equiv_subgroup.smul_invariant_dist]
      rw [he]
      refine (cross_inner_product_approx _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg_normed_cone_structure_3 _))
      rw [dist_comm]
      exact hd
    have h0 := abs_nonpos_iff.mp hle
    linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in cofinite, inner_product_form ((martingale_type_via_monotone_linear_growth.c_of_sub_eval _ w : linear_recurrence_and_polynomial_bounds p W.M).support_pair s) (η.support_pair s) = inner_product_form w (witt_vector_mf_construction (U := U) (m := m) S ι c) :=
    cofinite_event_from_nontrivial_elements fun s hs => by rw [martingale_type_via_monotone_linear_growth.principal_projection_identity]; exact unit_ne_one_2 s hs
  exact tendsto_nhds_unique (martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ w) η)
    (tendsto_const_nhds.congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun s h => h.symm))

end spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.compatible_weight_decomposition
