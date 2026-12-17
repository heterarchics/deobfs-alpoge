module
public import Proofs.dense_orbit_bracket_invariance
public import Proofs.measurable_log_normalize_bounds
public import Proofs.cone_height_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space dense_module_embedding

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

theorem second_moment_decomposition {e e' : saturation_set → ZMod p} (he : proper_analytic_action_data (pair_height_add e e')) {Δ : Type} {Z : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Indep (pair_height_add e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, measurable_bdd_above_on_Ico p (d v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (D.convolution_decomposition_under_partition (d v) (one_point_linear_combo e e' v) ⊞₂ (D.convolution_decomposition_under_partition (c v) e ⊞₂ D.convolution_decomposition_under_partition (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * limiting_density N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2 := by
  classical
  set E : Fin 2 → saturation_set → ZMod p := ![e, e']
  have h_idempotent : proper_analytic_action_data fun ω α => E α ω := by
    have h := independent_family_measure.equiv_preserves_valid_config he (finTwoArrowEquiv (ZMod p)).symm
    convert h using 2 with ω
    funext α
    fin_cases α <;> simp [E, pair_height_add]
  obtain ⟨B, block_exists, h_field_membership_2⟩ := proper_analytic_action_data.dep_surjective_index he one_point_weighted_sum_probabilistic_independence_bounds
  have hB : B.Is fun ω α => E α ω := by
    unfold partition_block.Is at block_exists ⊢
    rw [← block_exists]
    ext a b
    change (fun α => E α a) = (fun α => E α b) ↔ pair_height_add e e' a = pair_height_add e e' b
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro h
      have h1 : e a = e b := congrArg Prod.fst h
      have h2 : e' a = e' b := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [E, h1, h2]
  obtain ⟨B', hm, hF, -, hH⟩ := D.exists_base_prime_decomposition h_idempotent hB
  have h_support_bounded : ∀ v : OnePoint (ZMod p), mem_support_pair p 2 (one_point_to_finsupp v) := by
    intro v l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [Finset.mem_range]
    by_contra h2
    apply hl
    have h0 : l ≠ 0 := by omega
    have h1 : l ≠ 1 := by omega
    induction v using OnePoint.rec with
    | infty => simp [one_point_to_finsupp, entropy_decomposition_determinant.probabilistic_independence_bounds.e, Finsupp.single_apply, Ne.symm h1]
    | coe s => simp [one_point_to_finsupp, entropy_decomposition_determinant.probabilistic_independence_bounds.e, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
  have h_linear_map : ∀ γ, measurable_bdd_above_on_Ico p γ → ∀ v, B'.F γ (one_point_to_finsupp v) = D.convolution_decomposition_under_partition γ (one_point_linear_combo e e' v) := by
    intro γ hγ v
    rw [hF γ (one_point_to_finsupp v) hγ (one_point_embedding_nonzero v) (h_support_bounded v)]
    congr 1
    funext ω
    induction v using OnePoint.rec with
    | infty => simp [one_point_to_finsupp, one_point_linear_combo, Fin.sum_univ_two, E, entropy_decomposition_determinant.probabilistic_independence_bounds.e]
    | coe s => simp [one_point_to_finsupp, one_point_linear_combo, Fin.sum_univ_two, E, entropy_decomposition_determinant.probabilistic_independence_bounds.e, ZMod.natCast_zmod_val]
  have hV : ∀ γ, measurable_bdd_above_on_Ico p γ → lipschitz_homomorphism_fiber_function.V B' γ = D.convolution_decomposition_under_partition γ e ⊞₂ D.convolution_decomposition_under_partition γ e' := by
    intro γ hγ
    unfold lipschitz_homomorphism_fiber_function.V
    have i0 : mem_support_pair p 2 (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0) := by
      intro l hl
      simp [entropy_decomposition_determinant.probabilistic_independence_bounds.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    have i_two_ge_one : mem_support_pair p 2 (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 1) := by
      intro l hl
      simp [entropy_decomposition_determinant.probabilistic_independence_bounds.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    rw [hF γ _ hγ (basis_ne_zero_x 0) i0, hF γ _ hγ (basis_ne_zero_x 1) i_two_ge_one]
    congr 2 <;> funext ω <;> simp [Fin.sum_univ_two, E, entropy_decomposition_determinant.probabilistic_independence_bounds.e]
  have hunif : ∀ s : OnePoint (ZMod p), proper_analytic_action_data (one_point_linear_combo (p := p) e e' s) := by
    intro s
    induction s using OnePoint.rec with
    | infty => exact independent_family_measure.pairwise_indep_proj_right he
    | coe s =>
      let f : ZMod p × ZMod p →+ ZMod p :=
        AddMonoidHom.fst _ _ + (AddMonoidHom.mulLeft ((s.val : ZMod p))).comp (AddMonoidHom.snd _ _)
      have hf : Function.Surjective f := fun a => ⟨(a, 0), by simp [f]⟩
      have h := proper_analytic_action_data.comp he (surjective_add_hom_is_measurable f hf)
      convert h using 1
      funext ω
      simp [f, one_point_linear_combo, pair_height_add]
  have hon : ∀ s : OnePoint (ZMod p), ∀ γ, measurable_bdd_above_on_Ico p γ →
      is_nonpositive_on_special_set (D.convolution_decomposition_under_partition γ (one_point_linear_combo e e' s)) ∧ B.is_pull_family (D.convolution_decomposition_under_partition γ (one_point_linear_combo e e' s)) := by
    intro s γ hγ
    have hu : proper_analytic_action_data fun ω (_ : Unit) => one_point_linear_combo (p := p) e e' s ω := by
      have h := independent_family_measure.equiv_preserves_valid_config (hunif s) (Equiv.funUnique Unit (ZMod p)).symm
      convert h using 2 with ω
      funext u
      simp
    obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) => one_point_linear_combo (p := p) e e' s) hu
    have hx := hK _ (hmem γ () hγ)
    refine ⟨hx.1, stabilizer_of_coloring.on hx.2 ?_⟩
    unfold partition_block.kernel_refines_block_move
    rw [← block_exists]
    intro a b hab
    change pair_height_add e e' a = pair_height_add e e' b at hab
    have h1 : e a = e b := congrArg Prod.fst hab
    have h2 : e' a = e' b := congrArg Prod.snd hab
    change (fun _ : Unit => one_point_linear_combo (p := p) e e' s a) = fun _ : Unit => one_point_linear_combo (p := p) e e' s b
    induction s using OnePoint.rec with
    | infty => simp [one_point_linear_combo, h2]
    | coe s => simp [one_point_linear_combo, h1, h2]
  have group_convolution_form : ∀ s : OnePoint (ZMod p), (∀ l, 2 ≤ l → one_point_embedding s (Finsupp.single l 1) = 0) ∧ one_point_embedding s ≠ 0 := by
    intro s
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · have h0 : l ≠ 0 := by omega
      have h1 : l ≠ 1 := by omega
      induction s using OnePoint.rec with
      | infty => simp [one_point_embedding, dual_eval_map, Finsupp.single_apply, Ne.symm h0]
      | coe s => simp [one_point_embedding, dual_eval_map, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
    · have h1 := (bilinear_form_vanishes_iff_eq_public (s := s) (t := OnePoint.infty)).1 (by rw [h]; rfl)
      have h2 := (bilinear_form_vanishes_iff_eq_public (s := s) (t := ((0 : ZMod p) : OnePoint (ZMod p)))).1 (by rw [h]; rfl)
      rw [h1] at h2
      exact OnePoint.infty_ne_coe _ h2
  have hpos : ∀ v ∈ N, ∀ γ, measurable_bdd_above_on_Ico p γ → lipschitz_homomorphism_fiber_function.transcendence_setup_transcendence_approximation_main B' γ (y v) := by
    intro v boolean_component_weight γ hγ s
    have hoff : B.bounded_prime_predicate W (y v) := stabilizer_of_coloring.identity_lift_in_equivalence_class (hy v boolean_component_weight) h_field_membership_2
    constructor
    · have h := hon s γ hγ
      change 0 ≤ fin_sum_inclusion (y v) (B'.F γ (one_point_to_finsupp s))
      rw [h_linear_map γ hγ s, hermitian_trace_form_symmetric, inner_orthogonal_complement_zero h.1 h.2 hoff]
    · have h := hH γ (one_point_embedding s) hγ (group_convolution_form s).1 (group_convolution_form s).2
      change 0 ≤ fin_sum_inclusion (y v) (B'.H γ (one_point_embedding s))
      rw [hermitian_trace_form_symmetric, inner_orthogonal_complement_zero h.1 h.2 hoff]
  have h_separation_4 : fibonacci_map_zmod_p p N (fun v => (D.convolution_decomposition_under_partition (d v) (one_point_linear_combo e e' v) ⊞₂ (D.convolution_decomposition_under_partition (c v) e ⊞₂ D.convolution_decomposition_under_partition (c v) e')) ⊞₂ y v) s =
      fibonacci_map_zmod_p p N (fun v => (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B' (d v) v ⊞₂ lipschitz_homomorphism_fiber_function.V B' (c v)) ⊞₂ y v) s := by
    congr 1
    funext v
    rw [hV (c v) (hc v)]
    change _ = (B'.F (d v) (one_point_to_finsupp v) ⊞₂ _) ⊞₂ y v
    rw [h_linear_map (d v) (hd v) v]
  rw [h_separation_4, cone_height_one_integral_identity B' N d c hd hc hpos s, hm]

end additive_combinatorics_sieve.Cone
