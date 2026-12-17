module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.bracket_norm_bounds
public import Proofs.product_sieve_decomposition
public import Proofs.crt_distance_bound
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.projection_norm_lipschitz
public import Proofs.good_regime_bounds
public import Proofs.conditional_expectation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem independent_product_pairing {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)]
    {A : product_finite_type → ∀ α, Γ α} {X : product_finite_type → ∀ α, Δ α} (h : uniform_random_variable (shifted_pair A X)) :
    (∀ α, uniform_random_variable fun o => (A o α, X o α)) ∧ mutually_independent fun α o => (A o α, X o α) := by
  have hu : uniform_random_variable (fun o (α : σ) => (A o α, X o α)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (f := fun p α => (p.1 α, p.2 α))
      (matrix_word_data.equiv_is_valid
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact indep_pi_iff.1 hu

theorem multi_dim_equipollide_bound {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.field_sieve_data sc (Q α) (a α))
    {ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (a α)} {ζ' : ∀ α, structure_with_cell_distance_bound w sc (q' α) (a α)} (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α))
    (hζ' : ∀ α, approximation_structure_zmod_equidistribution_main (ζ' α)) :
    corner_distance_structure (injective_reindex 1 q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)
      (sieve_decay_power sc 2 * √(Fintype.card σ)) := by
  intro X hX
  obtain ⟨A, hA, h_mul_le_16⟩ := exists_independent_rename (∀ α, ZMod (q α)) hX.1
  have h_analytic_2 : uniform_random_variable (shifted_pair X A) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hA, h_mul_le_16.symm⟩
  have shifted_pair_action_2 : uniform_random_variable (shifted_pair A X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hX, h_mul_le_16⟩
  obtain ⟨hcu, hci⟩ := independent_product_pairing shifted_pair_action_2
  have hXs := (indep_pi_iff (E := fun α o => X o α)).1 hX
  have hAs := (indep_pi_iff (E := fun α o => A o α)).1 hA
  have h_stabilizer_24 : stabilizer_of_coloring X ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X) := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).fix X hX
  have h_weight_cond : is_nonpositive_on_special_set ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X) := zero_norm_implies_special_property ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).mean X hX)
  have left_cancellation_x : preserves_truncation X ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) =
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X :=
    spectral_character_approximation.jacobian_chart_compatibility_lifting.bracket_projection_recovers_original w.A.toadmissible_structure_entropy_decomposition_determinant hX.1 hA.1 h_mul_le_16.symm h_weight_cond h_stabilizer_24 1
  show dist ((push (product_structure_qprime_q 1 q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))).Y X) _ ≤ _
  rw [push_y_evaluates_component _ X A h_analytic_2, ← left_cancellation_x]
  refine (field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds X _ _).trans ?_
  show dist (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ α).toapproximation_data_field_sieve_construction) (fun o => zmod_shift_add (A o) (X o)) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A)
    (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ' α).toapproximation_data_field_sieve_construction) X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ≤ _
  have hF : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => A o α :=
    (product_of_local_spaces w.A hAs.2 fun α => (hAs.1 α).1).symm
  rw [one_smul, hF]
  set set_mapped_x : ∀ α, product_finite_type → ZMod (q α) × ZMod (q' α) := fun α o => (A o α, X o α) with four_k_eq
  set x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => A o α + ((X o α).val : ZMod (q α))) with hx
  set x' : σ → w.A.M.F := fun α => (ζ' α).Y fun o => X o α with hx'
  set f : σ → w.A.M.F := fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => A o α with hf
  have left_kernel_of_one_minus_eps : approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ α).toapproximation_data_field_sieve_construction) (fun o => zmod_shift_add (A o) (X o)) = span_of_finset_pairwise Finset.univ x := by
    unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
    refine congrArg _ (funext fun α => ?_)
    show (ζ α).Y _ = _
    congr 1
  have one_point_weighted_sum_probabilistic_independence_bounds : approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ' α).toapproximation_data_field_sieve_construction) X = span_of_finset_pairwise Finset.univ x' := rfl
  rw [left_kernel_of_one_minus_eps, one_point_weighted_sum_probabilistic_independence_bounds]
  have hmem : ∀ α, x α ∈ zero_valued_set w.A (set_mapped_x α) ∧ x' α ∈ zero_valued_set w.A (set_mapped_x α) ∧
      f α ∈ zero_valued_set w.A (set_mapped_x α) := by
    intro α
    have h_weight_drop : uniform_random_variable fun o => A o α := hAs.1 α
    have proper_analytic_action_4 : uniform_random_variable fun o => X o α := hXs.1 α
    have hind : Indep (fun o => A o α) (lift_vec_to_O fun o => X o α) :=
      ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => A o α) (E' := fun o => X o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lift_vec_to_O, h])
    have hS2 : (fun o => A o α + ((X o α).val : ZMod (q α))) = shift_label (fun o => A o α) (lift_vec_to_O fun o => X o α) := by
      funext o
      simp [shift_label, lift_vec_to_O]
    have cover_by_balls : uniform_random_variable (fun o => A o α + ((X o α).val : ZMod (q α))) := by
      rw [hS2]
      exact entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.independent_shift_preserves_property h_weight_drop hind
    have h_finite_4 : measurable_wrt (fun o => A o α + ((X o α).val : ZMod (q α))) (set_mapped_x α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [h1, h2]
    refine ⟨⟨((ζ α).fix _ cover_by_balls).mono h_finite_4, (ζ α).mean _ cover_by_balls⟩,
      ⟨((ζ' α).fix _ proper_analytic_action_4).mono fun o o' h => (Prod.mk.inj h).2, (ζ' α).mean _ proper_analytic_action_4⟩,
      ⟨(W_Z_satisfies_predicate h_weight_drop.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using approximation_data_field_sieve_construction.mean_zero_smul_tower (w := w) (1 : ℝ≥0) _ h_weight_drop
  have hxf : ∀ α, x α ⊞₂ f α ∈ zero_valued_set w.A (set_mapped_x α) := fun α =>
    ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_add_mem (hmem α).1.1 (hmem α).2.2.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have eval_extension : ∀ α, x' α ⊞₂ f α ∈ zero_valued_set w.A (set_mapped_x α) := fun α =>
    ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_add_mem (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(product_dist_and_shift w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (product_dist_and_shift w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (product_dist_and_shift w.A hci hxf eval_extension).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ sieve_decay_power sc 2 := fun α =>
    dist_bound_crt (hq α) (hQ α) (pair_second_component α) hT (_J α) (hζ α) (hζ' α) (hcu α)
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_kronecker : 0 ≤ sieve_decay_power sc 2 := by
    unfold sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral.le _
  have modular_difference_expression_derivative : dist (span_of_finset_pairwise Finset.univ fun α => x α ⊞₂ f α) (span_of_finset_pairwise Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (sieve_decay_power sc 2 * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (sieve_decay_power sc 2) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (sieve_decay_power sc 2) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt modular_difference_expression_derivative
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

end spectral_character_approximation.zmod_equidistribution_main
