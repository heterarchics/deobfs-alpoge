module
public import Proofs.height_bound_descent

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field

namespace exists_good_structure

abbrev pair_def : IntermediateField ℚ ℚ := IntermediateField.adjoin ℚ (Set.range fun e : Empty => e.elim)

theorem adjoin_membership_trivial_field_base_case (s : Set ℚ) (x : ℚ) : x ∈ IntermediateField.adjoin ℚ s := by
  simpa using (IntermediateField.adjoin ℚ s).algebraMap_mem x

theorem empty_is_transcendence_basis_trivial_field_base_case : IsTranscendenceBasis pair_def (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun x => ?_⟩⟩
  have h := Subalgebra.algebraMap_mem (Algebra.adjoin pair_def (Set.range (Fin.elim0 : Fin 0 → ℚ)))
    (⟨x, adjoin_membership_trivial_field_base_case _ x⟩ : pair_def)
  exact isAlgebraic_algebraMap (⟨x, h⟩ : Algebra.adjoin pair_def (Set.range (Fin.elim0 : Fin 0 → ℚ)))

theorem top_intermediate_field_fg_trivial_field_base_case : (⊤ : IntermediateField pair_def ℚ).FG := by
  refine ⟨∅, ?_⟩
  rw [Finset.coe_empty, IntermediateField.adjoin_empty, eq_comm, eq_bot_iff]
  intro x _
  exact (⊥ : IntermediateField pair_def ℚ).algebraMap_mem ⟨x, adjoin_membership_trivial_field_base_case _ x⟩

abbrev trivial_field_data : transcendence_data_diophantine_approximation_framework_2 where
  K := ℚ
  κ := pair_def
  fg_condition := ⟨∅, by
    show _ = IntermediateField.adjoin ℚ _
    rw [Finset.coe_empty, Set.range_eq_empty, IntermediateField.adjoin_empty]⟩
  fg := top_intermediate_field_fg_trivial_field_base_case
  s := 0
  T := Fin.elim0
  basis := empty_is_transcendence_basis_trivial_field_base_case
  D := Fin.elim0
  vertical := fun i => i.elim0
  dual := fun i => i.elim0

abbrev adjoin_subalgebra : filtration_data_structure_submodule_filtration_floor_decomposition where
  totranscendence_data_diophantine_approximation_framework_2 := trivial_field_data
  γ := Empty
  ι := Empty
  c := fun e => e.elim
  w := fun e => e.elim
  m := 0
  j := Fin.elim0
  z := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  isLocal := fun f _ _ => Subring.mem_top f⁻¹
  mem := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem aeval_injective_below_degree {σ R : Type} [CommRing R] [Algebra R ℚ] [IsEmpty σ] (H : MvPolynomial σ R)
    (t : σ → ℚ) (hR : Function.Injective (algebraMap R ℚ)) (h : aeval t H = 0) : H = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty H] at h ⊢
  rw [aeval_C] at h
  rw [hR (h.trans (map_zero _).symm), map_zero]

theorem size (g : ℕ) : adjoin_subalgebra.bounded_complexity_framework g where
  indep := algebraicIndependent_empty_type
  base := rfl
  top := by
    rw [eq_top_iff]
    intro x _
    exact adjoin_membership_trivial_field_base_case _ x
  card_le := by simp
  size := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem not_approximation_property (e : ℕ) (r : ℝ) : ¬ adjoin_subalgebra.local_approximation e r := by
  rintro (⟨H, hH, -, h⟩ | ⟨H, hH, -, -, h⟩)
  · exact hH (aeval_injective_below_degree (σ := Fin 0 ⊕ Fin 0) H _ (algebraMap ℤ ℚ).injective_int h)
  · exact hH (aeval_injective_below_degree (σ := Fin 0) H _ (algebraMap ℚ ℚ).injective h)

end exists_good_structure

open exists_good_structure in
theorem exists_good_structure_at_base_point : exists_good_structure :=
  ⟨adjoin_subalgebra, fun _ g _ left_kernel_of_one_minus_eps => ⟨size g, ⟨fun e => e.elim, fun i => i.elim0⟩, g, le_rfl, ⟨left_kernel_of_one_minus_eps, fun e => e.elim⟩,
    not_approximation_property _ _⟩⟩

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
