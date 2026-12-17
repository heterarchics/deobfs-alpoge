import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem automorphic_data_construction_for_embedding {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 b ω) := by
  have h := probabilistic_independence_bounds.proper_analytic_action_data.comp (coordinate_eval_is_measurable (ι := ι) (1 : transfer_structure_congruence p o) 2)
    (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, Equiv.arrowCongr, probabilistic_independence_bounds.adjugate_matrix_from_b] <;> rfl

theorem witt_transfer_initial_condition_holds : witt_transfer_initial_condition := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have homogeneous_poly_norm_bound_variety_ideal_tools : ((X.half_module 0).map hφ).up = S.G (norm_tuple U) (o + 1) (o + 1) (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) := by
    show map_field_element hφ (X.half_module 0).up = _
    rw [X.element_up_equals_zeta, zero_smul, add_zero]
    refine (hX _ (.inl (component_is_fg _ _))).trans ?_
    rw [S.fg_s_implies_s_eq (component_is_fg _ _), S.lift_of_component ok.pf holds_for_l le_rfl]
  rw [homogeneous_poly_norm_bound_variety_ideal_tools]
  have hE : proper_analytic_action_data fun ω (_ : Unit) => G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) ω :=
    probabilistic_independence_bounds.proper_analytic_action_data.comp (single_eval_is_measurable holds_for_l) (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds (Equiv.funUnique Unit _).symm)
  have h_homogeneous_2 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 β ω) =
      fun _ => G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) := by
    funext α ω
    simp [bool_indexed_family_zmod]
  have hframe : matrix_submodule_retraction (1 : Matrix Unit Unit (witt_vector_over_Zp p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have pullback_pos_def_instance := hξ.2.pull (A := Unit) (σ := Unit)
    (bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (automorphic_data_construction_for_embedding ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_homogeneous_2 α) ω]; exact hE) hframe
  have height_bound_bilinear : (1 : Matrix Unit Unit (witt_vector_over_Zp p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → witt_vector_over_Zp p) = embedding_matrix 0 := by
    ext _ b
    cases b <;> simp [embedding_matrix]
  have hbase : ξ (fun _ : Unit => G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (1 : Matrix Unit Unit (witt_vector_over_Zp p)) (Pi.single ((), Fin.last o) 1) =
      S.G (norm_tuple U) (o + 1) (o + 1) (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.fst_divisor_height_single ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → product_finite_type → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (witt_vector_over_Zp p)) (Pi.single ((), Fin.last o) 1)) h_homogeneous_2.symm).trans (pullback_pos_def_instance.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (witt_vector_over_Zp p) =>
    ξ (bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0) w (Pi.single ((), Fin.last o) 1)) height_bound_bilinear

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
