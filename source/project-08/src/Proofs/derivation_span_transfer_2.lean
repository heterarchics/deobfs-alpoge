module
public import Proofs.matrix_block_valuation_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.filtration_data_structure_submodule_filtration_floor_decomposition

private def trivial_self_map_construction (X : filtration_data_structure_submodule_filtration_floor_decomposition) : filtration_data_structure_submodule_filtration_floor_decomposition.ramification_data_heights_valuations_kahler X X where
  j := RingHom.id X.K
  e := Function.Embedding.refl _
  coord _ := rfl
  const _ hx := hx
  size _ _ hx := hx
  val _ hx := ⟨hx, rfl⟩

private theorem span_derivations_vanish {K ι : Type} [Field K] [CharZero K] {S : Set K}
    {v : ι → Derivation ℚ K K} (boolean_component_weight : ∀ a, ∀ x ∈ S, v a x = 0) {u : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) : ∀ x ∈ S, u x = 0 := by
  intro x hx
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact boolean_component_weight a x hx
  | zero => exact Derivation.zero_apply x
  | add y z _ _ hy hz => rw [Derivation.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [Derivation.smul_apply, hy, smul_zero]

private theorem trivial_map_preserves_derivation_span_transfer (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
    (boolean_component_weight : X.vertical_independent g v) : derivation_submodule_compatibility (trivial_self_map_construction X) v v := by
  intro u
  constructor
  · intro hu
    refine ⟨span_derivations_vanish (S := (X.κ : Set X.K)) boolean_component_weight.1 hu, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hu
    exact ⟨c, fun x => by simp [trivial_self_map_construction]⟩
  · rintro ⟨-, c, hc⟩
    have hu : u = ∑ a, c a • v a := by
      ext x
      have hx := hc x
      simp only [trivial_self_map_construction, RingHom.id_apply] at hx
      simp [hx]
    rw [hu]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem valuation_bound_implies_derivation_measure_monotone : prop_universal_implication := by
  intro G sum_elim_reindex X E Φ Φ' r g v J hX hΦ diagonalize_cover_result hsub boolean_component_weight
  exact sum_elim_reindex X X (trivial_self_map_construction X) E Φ Φ' r r g g v v J le_rfl hX hX hΦ diagonalize_cover_result
    (fun f hf => hsub hf) boolean_component_weight boolean_component_weight (trivial_map_preserves_derivation_span_transfer X g r v boolean_component_weight)

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
