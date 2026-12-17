import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem automorphic_data_construction_for_embedding {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 b ω) := by
  have h := probabilistic_independence_bounds.proper_analytic_action_data.comp (coordinate_expansion_is_polynomial (ι := ι) (1 : transfer_structure_congruence p o) 2)
    (probabilistic_independence_bounds.equiv_is_measurable (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, Equiv.arrowCongr, probabilistic_independence_bounds.apply_group_element_at_index] <;> rfl

theorem witt_transfer_initial_condition_holds : witt_transfer_initial_condition := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have bound_monotone_exponent : ((X.lift_additivity_formula 0).map hφ).up = S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) := by
    show transported_element hφ (X.lift_additivity_formula 0).up = _
    rw [X.up_lift_formula, zero_smul, add_zero]
    refine (hX _ (.inl (is_fg_module_map_teichmuller_3 _ _))).trans ?_
    rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _), S.constructed_object_at_coordinate_equals_G ok.pf single_finsupp_is_initial_value le_rfl]
  rw [bound_monotone_exponent]
  have hE : proper_analytic_action_data fun ω (_ : Unit) => theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) ω :=
    probabilistic_independence_bounds.proper_analytic_action_data.comp (coordinate_of_element_is_polynomial single_finsupp_is_initial_value) (probabilistic_independence_bounds.equiv_is_measurable (Equiv.funUnique Unit _).symm)
  have h_homogeneous : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 β ω) =
      fun _ => theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) := by
    funext α ω
    simp [bool_indexed_family_zmod]
  have hframe : matrix_factorization_of_submodule (1 : Matrix Unit Unit (witt_vector_over_Zp p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have pullback_pos_def_instance := hξ.2.pull (A := Unit) (σ := Unit)
    (bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (automorphic_data_construction_for_embedding ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_homogeneous α) ω]; exact hE) hframe
  have height_bound_bilinear : (1 : Matrix Unit Unit (witt_vector_over_Zp p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → witt_vector_over_Zp p) = embedding_matrix 0 := by
    ext _ b
    cases b <;> simp [embedding_matrix]
  have hbase : ξ (fun _ : Unit => theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (1 : Matrix Unit Unit (witt_vector_over_Zp p)) (Pi.single ((), Fin.last o) 1) =
      S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.single_support_cone_pairing_decomposition ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → saturation_set → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (witt_vector_over_Zp p)) (Pi.single ((), Fin.last o) 1)) h_homogeneous.symm).trans (pullback_pos_def_instance.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (witt_vector_over_Zp p) =>
    ξ (bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0) w (Pi.single ((), Fin.last o) 1)) height_bound_bilinear

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
