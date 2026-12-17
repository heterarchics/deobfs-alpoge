module

public import Proofs.cone_decomposition_validity
import Proofs.equidistribution_independence_2
import Proofs.conditional_expectation
import Proofs.event_probability_bounds
import Proofs.kernel_equivariance_local
import Proofs.finprod_independent_family
import Proofs.independent_family_props

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem convolution_shift_commute (S : zeta_measure_structure D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A α)) (ϱ : ℝ≥0) {G : product_finite_type → σ → ZMod (p ^ n)}
    {T : product_finite_type → Θ} (hG : uniform_random_variable G) (subordinate_pair : Indep G T) {y : W.M.F} (hy : stabilizer_of_coloring T y) :
    (y ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n A G) ⊞₂ ϱ • kernel_quotient_path_construction W T = y ⊞₂ (additive_combinatorics_sieve.Cone.cone_module_from_family S n A G ⊞₂ ϱ • kernel_quotient_path_construction W T) := by
  set c : product_finite_type → Unit := fun _ => () with hc
  have h_loc_shifted : Loc T := subordinate_pair.2.1
  have h_shifted_loc_2 : Loc (shifted_pair G T) := Loc.shifted_pair subordinate_pair.1 h_loc_shifted
  have h_pow_le_pow_8 : Indep c (shifted_pair G T) := (modular_update_probability.indep_trivial h_shifted_loc_2).symm
  have h_case : Indep c T := (modular_update_probability.indep_trivial h_loc_shifted).symm
  have h_indep_shifted_19 : Indep G (shifted_pair c T) := (Indep.associativity_x h_pow_le_pow_8 subordinate_pair).2
  have hm := (additive_combinatorics_sieve.Cone.transform_preserves_validity S hA).apply_satisfies G hG
  have hmf : stabilizer_of_coloring G (additive_combinatorics_sieve.Cone.cone_module_from_family S n A G) := additive_combinatorics_sieve.Cone.transform_output_property S hA hG
  have h0 : is_nonpositive_on_special_set (0 : W.M.F) := conditional_lift_independence.zero_is_in_cone
  have h_taylor_error : stabilizer_of_coloring c (0 : W.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  have hF : stabilizer_of_coloring T (ϱ • kernel_quotient_path_construction W T) := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate h_loc_shifted) ϱ
  have e1 := iterated_step.indep_rearrangement_equidistribution_approximation h_indep_shifted_19 h_case hm hmf h0 h_taylor_error hy hF
  have e2 := iterated_step.indep_rearrangement_equidistribution_approximation h_pow_le_pow_8 subordinate_pair h0 h_taylor_error hm hmf hy hF
  simp only [op_zero_right, midpoint_zero_left] at e1 e2
  rw [op_commutativity y, ← e1, e2]

theorem affine_cone_convolution_invariance (S : zeta_measure_structure D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0} (h_kernel_cond : ∀ α, ∀ μ ∈ open_interval_one_to_p p, A α 0 μ ≤ ϱ)
    {F : product_finite_type → σ → ZMod (p ^ n)} {T : product_finite_type → Θ} (hU : uniform_random_variable (shifted_pair F T)) {y : W.M.F} (hy : stabilizer_of_coloring T y)
    (u : σ → (ZMod (p ^ n))ˣ) (φ : σ → Θ → ZMod (p ^ n)) :
    (y ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • kernel_quotient_path_construction W T =
      (y ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n A F) ⊞₂ ϱ • kernel_quotient_path_construction W T := by
  classical
  obtain ⟨h_im_pos, -, h_obtain_5⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  set e : Θ → (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) := fun t =>
    (Equiv.piCongrRight fun α => Units.mulLeft (u α)).trans (Equiv.addRight fun α => φ α t) with he
  obtain ⟨h_proper_analytic_31, h_upper_unipotent_7⟩ := h_obtain_5.rel_update h_im_pos e
  have hF' : (fun ω => e (T ω) (F ω)) = fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω) := by
    funext ω α
    rfl
  rw [hF'] at h_proper_analytic_31 h_upper_unipotent_7
  have hshift : additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • kernel_quotient_path_construction W T =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n A F ⊞₂ ϱ • kernel_quotient_path_construction W T := by
    obtain ⟨h_k_exists_2, hi'⟩ := h_obtain_5.rel_update h_im_pos fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
    have key := le_implies_shift_invariance (additive_combinatorics_sieve.Cone.transform_preserves_validity S hA).eqv (additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S hA h_kernel_cond) h_k_exists_2 hi'
      fun d α => φ α d
    have hypothesis_name_2 : ∀ α, uniform_random_variable fun ω => F ω α := fun α =>
      h_im_pos.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
    have g_lt_encard : additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (F ω)) =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n A F :=
      finset_sum_congr_modular_pair_constructions fun α _ => additive_combinatorics_sieve.Cone.cone_unit_scalar_invariance S (hA α) (u α) (hypothesis_name_2 α)
    rw [g_lt_encard] at key
    exact key
  rw [convolution_shift_commute S hA ϱ h_proper_analytic_31 h_upper_unipotent_7 hy, convolution_shift_commute S hA ϱ h_im_pos h_obtain_5 hy, hshift]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
