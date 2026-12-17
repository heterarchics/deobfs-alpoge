import Proofs.lattice_approximation_construction_2

noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem independent_transform_existence : indep_loc_exists_transform := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.computable_pair_computable_function_closure_5_2 h.2.1).computable_pair_computable_function_closure_5_2 hE
  have formal_derivative_coeffwise : DependsOn T (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have single_derivation : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_depends_on : DependsOn (computable_pair_computable_function_closure_5_2 E T) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', exists_independent_single_family, hσ⟩ := exists_disjoint_renaming I ∅
  have h_dep_4 : DependsOn (loc_rename σ Z) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
    simpa using hσ.depends_on_renaming_transfer (Finset.disjoint_empty_left _) (Z := Z) (by simpa using single_derivation)
  have disjoint_spans_preserved : Disjoint I I' := (exists_independent_single_family.mono_right Finset.subset_union_left).symm
  have law : vector_disagreement_negligible (computable_pair_computable_function_closure_5_2 T (loc_rename σ Z)) (computable_pair_computable_function_closure_5_2 T Z) :=
    independent_family_measure.independent_pair_equivalence (indep_of_disjoint_supports_probabilistic_independence_bounds formal_derivative_coeffwise h_dep_4 disjoint_spans_preserved) h (fun _ => rfl)
      (independent_family_measure.local_transform_preserves_independence h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.computable_pair_computable_function_closure_5_2 (h.2.1.loc_rename σ)) (h.1.computable_pair_computable_function_closure_5_2 h.2.1) law
  have hT : loc_rename g T = T := congrArg (fun W ω => (W ω).1) hg
  have morphism_evaluation_at_points : loc_rename g (loc_rename σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep_of_disjoint_supports_probabilistic_independence_bounds h_depends_on h_dep_4 disjoint_spans_preserved).loc_rename g
  rwa [show loc_rename g (computable_pair_computable_function_closure_5_2 E T) = computable_pair_computable_function_closure_5_2 (loc_rename g E) (loc_rename g T) from rfl, hT, morphism_evaluation_at_points] at key

end bounded_height_framework_2.E.lattice_approximation_construction
