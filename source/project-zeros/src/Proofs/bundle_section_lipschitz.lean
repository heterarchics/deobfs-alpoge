module

public import Proofs.zeta_approximation_sieve
public import Proofs.zmod_sieve_equidistribution
public import Proofs.box_coordinate_entropy
public import Proofs.combined_error_bounds
public import Proofs.free_lattice_independence
public import Proofs.independence_measure_action
public import Proofs.valuation_ordering_property
public import Proofs.equidistribution_height_bound

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.box_coordinate_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem bundle_section_ext {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} (h : ∀ X, y.Y X = y'.Y X) : y = y' := by
  obtain ⟨Y, _, _, _⟩ := y
  obtain ⟨Y', _, _, _⟩ := y'
  obtain rfl : Y = Y' := funext h
  rfl

theorem box_covering_lipschitz_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : root_continuity_and_factorization Pl h_pl_type σ} {q : σ → ℕ} [∀ α, NeZero (q α)] (hT : zmod_equidistribution_main.sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {v : ℤ} (boolean_component_weight : 0 ≤ v)
    (h_val_pos : ∀ π, v * q (e.lo π) ≤ q (e.up π)) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    (prod_monic : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q₀ α) (st α)) (y : approximation_data_field_sieve_construction w (Box q)) {d : ℝ}
    (h : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y d) :
    Le zmod_shift_add (preimage_2 (e.rel_update v) (e.box_translation_preserves_uniform_fiber_cardinality v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (e.x_implies_M v y) (d + zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  set P : approximation_data_field_sieve_construction w (Box q) := perturbed_element_construction 1 (e.box_sign_indicator v) zero_2 with hP
  set u : approximation_data_field_sieve_construction w (Box q) := preimage_2 (e.rel_update v) (e.box_translation_preserves_uniform_fiber_cardinality v) y with hu
  have complexification_tensor_lift : e.x_implies_M v y = add u P := bundle_section_ext fun X => by
    change u.Y X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => e.box_sign_indicator v (X o)) =
      u.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => e.box_sign_indicator v (X o)))
    rw [zero_add_eq]
  have hL2 : e.x_implies_M v y = add P u := by
    rw [complexification_tensor_lift]
    exact bundle_section_ext fun X => op_commutativity _ _
  have h1 := le_monotone_under_add_right (le_map_index (le_equiv_reindex h (e.rel_update (q := Q₀) v)) (e.box_translation_preserves_uniform_fiber_cardinality (q := q) v)) P
  rw [← complexification_tensor_lift] at h1
  have h2 := le_monotone_under_add_right (le_equiv_reindex (entropy_bound_with_box e boolean_component_weight h_val_pos prod_monic J) (e.rel_update (q := Q₀) v)) u
  rw [← hL2] at h2
  have h3 := le_compose h1 h2
  set τ' : ℝ := ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) with hτ'
  have hcard : ((Finset.univ.filter fun p : Box Q₀ × Box q => zmod_shift_add p.1 p.2 ≠
      (e.rel_update v).symm (box_offset_by_extraction e v (e.rel_update v ((e.rel_update v).symm
        (zmod_shift_add (e.rel_update v p.1) (e.rel_update v p.2)))) p.2)).card : ℝ) ≤
      τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by
    have hsub : (Finset.univ.filter fun p : Box Q₀ × Box q => zmod_shift_add p.1 p.2 ≠
        (e.rel_update v).symm (box_offset_by_extraction e v (e.rel_update v ((e.rel_update v).symm
          (zmod_shift_add (e.rel_update v p.1) (e.rel_update v p.2)))) p.2)) ⊆
        Finset.univ.biUnion fun π => Finset.univ.filter fun p : Box Q₀ × Box q =>
          Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
      by_contra hno
      push Not at hno
      apply hp
      rw [Equiv.apply_symm_apply, ← box_composition e v p.1 p.2 hno, Equiv.symm_apply_apply]
    calc ((Finset.univ.filter fun p : Box Q₀ × Box q => zmod_shift_add p.1 p.2 ≠
        (e.rel_update v).symm (box_offset_by_extraction e v (e.rel_update v ((e.rel_update v).symm
          (zmod_shift_add (e.rel_update v p.1) (e.rel_update v p.2)))) p.2)).card : ℝ)
        ≤ ∑ π, ((Finset.univ.filter fun p : Box Q₀ × Box q =>
            Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) * (Fintype.card (Box Q₀) * Fintype.card (Box q)) :=
          Finset.sum_le_sum fun π _ => zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (e.lo π)
      _ = τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by rw [hτ', Finset.sum_mul]
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h5 : Function.Injective e.up := fun π π' h5 => by
      have reduction_coordinate_height_dichotomy := e.injective h5
      simp only [Sum.inl.injEq, Prod.mk.injEq] at reduction_coordinate_height_dichotomy
      exact reduction_coordinate_height_dichotomy.1
    exact_mod_cast Fintype.card_le_of_injective _ h5
  have g_nonzero_tau : 0 ≤ τ' := Finset.sum_nonneg fun π _ => by positivity
  have h_tau_bound_8 : τ' ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := by
    have h5 : ∀ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) ≤ (sc.T ^ 10)⁻¹ := fun π => by
      have hQ : (0 : ℝ) < Q₀ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [div_le_iff₀ hQ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact prod_monic (e.lo π)
    calc τ' ≤ ∑ h_perm : Pl, (sc.T ^ 10)⁻¹ := Finset.sum_le_sum fun π _ => h5 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hPl (by positivity)
  have hτ1 : τ' ≤ 1 := by
    have h5 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T ^ 10 := by norm_cast
    have reduction_coordinate_height_dichotomy : (Fintype.card σ : ℝ) * (sc.T ^ 10)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    linarith
  set S : ℝ := ∑ α, Real.log (Q₀ α) with h_s_def_2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
  have hS : S ≤ Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by
    calc S ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_bound α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM := pullback_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality (q := Q₀) v) (zmod_equidistribution_main.product_equidistribution_bound hT hσ h_log_bound J le_rfl)
  refine le_monotone_in_delta (le_approximate_action (act' := fun a d => zmod_shift_add a d) h3
    (fun d => (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q₀ α))).bijective) g_nonzero_tau hτ1 (by convert hcard) hM) ?_
  exact combined_error_bound_box_coordinate_decomposition hT.1 sc.chain_edge_lengths_positive.le hT.2.2 sc.tau_positive_2.le sc.tau_le_bound_2 hσ g_nonzero_tau h_tau_bound_8 hS0 hS

end spectral_character_approximation.canonical_submodule_pair.box_coordinate_decomposition
