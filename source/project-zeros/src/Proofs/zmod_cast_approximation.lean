module

public import Proofs.diophantine_sieve_data
public import Proofs.crt_zmod_pair_embedding
public import Proofs.convex_finsum_properties
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.finset_sum_cone_lemmas
public import Proofs.independent_family_props

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_technical_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace zmod_cast_value

theorem zmod_cast_val_eq {a b : ℕ} (h : a = b) (x : ZMod b) :
    ((Equiv.cast (congrArg ZMod h)).symm x).val = x.val := by
  subst h; rfl

end zmod_cast_value

theorem main_approximation_existence_main_technical_estimates {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {P : σ → grid_function_type}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (J : ∀ α, w.field_sieve_data sc (q α) (approx_bound_fn h η P α))
    (ζ' : ∀ α, α ∈ (Finset.univ : Finset σ) → structure_with_cell_distance_bound w sc (q' α) (approx_bound_fn h η P α))
    (hζ : ∀ α (hα : α ∈ (Finset.univ : Finset σ)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ' α hα))
    (Y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (combined_modulus N Finset.univ q q' k))) {R D o d ε' : ℝ}
    (hY : ∀ Z : product_finite_type → ∀ k : σ × Fin N, ZMod (combined_modulus N Finset.univ q q' k), uniform_random_variable Z →
      dist (Y.Y Z)
          (((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
            (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toapproximation_data_field_sieve_construction)).preimage_2
            (zmod_pair_embedding N Finset.univ q q') (preserves_coprime_condition N Finset.univ q q')).Y Z) ≤ d ∧
        w.approximation_sequence (Y.Y Z) R D o)
    (hd : d ≤ ε' * Real.sqrt (Fintype.card (σ × Fin N))) :
    Nonempty (approximation_data_admissible_function_sieve w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => q' p.1) D R o ε') := by
  have hbq : ∀ k : σ × Fin N, combined_modulus N Finset.univ q q' k = q' k.1 := fun k => if_pos (Finset.mem_univ _)
  let e : (∀ k : σ × Fin N, ZMod (combined_modulus N Finset.univ q q' k)) ≃ (∀ k : σ × Fin N, ZMod (q' k.1)) :=
    Equiv.piCongrRight fun k => Equiv.cast (congrArg ZMod (hbq k))
  have hu : ∀ X : product_finite_type → (∀ k : σ × Fin N, ZMod (q' k.1)), uniform_random_variable X → uniform_random_variable fun o => e.symm (X o) :=
    fun X hX => independent_family_measure.indep_equiv_map hX e.symm
  refine ⟨⟨fun p => ζ' p.1 (Finset.mem_univ p.1), fun p => hζ p.1 (Finset.mem_univ p.1), Y.preimage_2 e.symm hu,
    fun X hX => (hY _ (hu X hX)).2, fun X hX => ?_⟩⟩
  set combined_structural_conditions_analytic_coordinate_subalgebra : product_finite_type → ∀ k : σ × Fin N, ZMod (combined_modulus N Finset.univ q q' k) := fun o => e.symm (X o) with h_combined_conditions
  have h1 := (hY combined_structural_conditions_analytic_coordinate_subalgebra (hu X hX)).1
  set Z₂ := fun o => (zmod_pair_embedding N Finset.univ q q' (combined_structural_conditions_analytic_coordinate_subalgebra o)).1 with h_decay
  set Z₃ := fun o => (zmod_pair_embedding N Finset.univ q q' (combined_structural_conditions_analytic_coordinate_subalgebra o)).2 with h_z3_ne_top
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair Z₂ Z₃) := preserves_coprime_condition N Finset.univ q q' combined_structural_conditions_analytic_coordinate_subalgebra (hu X hX)
  obtain ⟨h_indep_pair_29, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 one_point_weighted_sum_probabilistic_independence_bounds
  have h_approx_bound_23 : ∀ o (k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)}), Z₂ o k = X o k.1 := by
    intro o k
    show (((e.symm (X o)) k.1).val : ZMod (q' k.1.1)) = X o k.1
    rw [show ((e.symm (X o)) k.1).val = (X o k.1).val from
      zmod_cast_value.zmod_cast_val_eq (hbq k.1) (X o k.1), ZMod.natCast_zmod_val]
  have hempty : IsEmpty {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} :=
    ⟨fun k => k.2 (Finset.mem_univ _)⟩
  have h0 : (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toapproximation_data_field_sieve_construction).Y Z₃ = 0 := by
    change span_of_finset_pairwise Finset.univ _ = 0
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.finset_sum_eq_zero_of_all_zero fun i _ => (IsEmpty.false i).elim
  obtain ⟨hypothesis_name_2, hindep⟩ := indep_pi_iff.1 h_indep_pair_29
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hindep (x := fun k => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction.Y fun o => Z₂ o k)
    fun k => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction.mean _ (hypothesis_name_2 k)), (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction.fix _ (hypothesis_name_2 k)⟩
  have hpi : (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction).Y Z₂ =
      (approximation_data_field_sieve_construction.iInf_mem_x fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toapproximation_data_field_sieve_construction).Y X := by
    change span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [← Finset.map_univ_equiv (Equiv.subtypeUnivEquiv (fun k : σ × Fin N => Finset.mem_univ k.1)).symm,
      convex_finset_sum_and_digit_independence.sum_embedding_map cone_indep_bounds _ fun k _ => hmem _]
    refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
    simp only [h_approx_bound_23]
    rfl
  have v_le_bound_expr : ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
      (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toapproximation_data_field_sieve_construction)).preimage_2
      (zmod_pair_embedding N Finset.univ q q') (preserves_coprime_condition N Finset.univ q q')).Y combined_structural_conditions_analytic_coordinate_subalgebra =
      (approximation_data_field_sieve_construction.iInf_mem_x fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toapproximation_data_field_sieve_construction).Y X := by
    change (approximation_data_field_sieve_construction.iInf_mem_x _).Y Z₂ ⊞₂ (approximation_data_field_sieve_construction.iInf_mem_x _).Y Z₃ = _
    rw [h0, op_zero_right, hpi]
  rw [v_le_bound_expr] at h1
  exact le_trans h1 hd

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_technical_estimates
