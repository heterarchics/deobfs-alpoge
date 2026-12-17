import Proofs.lattice_approximation_construction_2

noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem independent_transform_existence : indep_loc_exists_transform := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.pair_height_add h.2.1).pair_height_add hE
  have formal_derivative_coeffwise : DependsOn T (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have single_derivation : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_depends_on : DependsOn (pair_height_add E T) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', entropy_dual_neg, hσ⟩ := exists_disjoint_extension I ∅
  have h_dep_5 : DependsOn (loc_action σ Z) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
    simpa using hσ.depends_on_transfer_disjoint (Finset.disjoint_empty_left _) (Z := Z) (by simpa using single_derivation)
  have disjoint_spans_preserved : Disjoint I I' := (entropy_dual_neg.mono_right Finset.subset_union_left).symm
  have law : vector_disagreement_negligible (pair_height_add T (loc_action σ Z)) (pair_height_add T Z) :=
    independent_family_measure.measurable_pair_preservation (indep_of_disjoint_index_sets formal_derivative_coeffwise h_dep_5 disjoint_spans_preserved) h (fun _ => rfl)
      (independent_family_measure.loc_implies_measurable_transform h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.pair_height_add (h.2.1.loc_action σ)) (h.1.pair_height_add h.2.1) law
  have hT : loc_action g T = T := congrArg (fun W ω => (W ω).1) hg
  have one_point_weighted_sum_probabilistic_independence_bounds : loc_action g (loc_action σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep_of_disjoint_index_sets h_depends_on h_dep_5 disjoint_spans_preserved).loc_action g
  rwa [show loc_action g (pair_height_add E T) = pair_height_add (loc_action g E) (loc_action g T) from rfl, hT, one_point_weighted_sum_probabilistic_independence_bounds] at key

end bounded_height_framework.E.lattice_approximation_construction
