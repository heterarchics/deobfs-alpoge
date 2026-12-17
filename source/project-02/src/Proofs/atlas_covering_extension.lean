module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

theorem exists_cover_index {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ} (𝒜 : V.extended_polynomial_valuation_conditions q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (hP : ∃ i, P.pt ∈ (𝒜.U i).1) (w : valuation_subring_data_reduced_basis_valuation F) :
    ∃ i, 𝒜.norm_dominance P w i := by
  classical
  obtain ⟨i, hi, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1)
    (fun i => Finset.univ.fold max 1 fun j => w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)))
    (by obtain ⟨i, h⟩ := hP; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB hb j => ?_⟩
  have h1 : w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)) ≤ Finset.univ.fold max 1 fun j => w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)) :=
    (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h2 := exists_orthogonal_nilpotent_element i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
  have h3 : (Finset.univ.fold max 1 fun j => w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i' j))) ≤ B :=
    (Finset.fold_max_le _).2 ⟨hB, fun j _ => hb j⟩
  linarith

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
