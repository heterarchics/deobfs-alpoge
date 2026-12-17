module

public import Proofs.empty_module_placeholder_7
import Proofs.indicator_matrix_submodule

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_matrix_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2 Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure matrix_submodule_retraction (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  matrix_image_in_submodule : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem exists_matrix_submodule_retraction (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), matrix_submodule_retraction b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v boolean_component_weight => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, boolean_component_weight⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section group_action_on_matroid
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem linear_map_matrix_scalar (t : Matrix κ ι K) (v : ι → K) (w : W) : base_tag_true W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [mulVec_apply_x, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem linear_map_matrix_sum_decomposition (t : Matrix κ ι K) (y : ι → W) : base_tag_true W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [mulVec_apply_x]

theorem dual_commutes_with_matrix_action (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (base_tag_true W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [mulVec_apply_x, mulVec, dotProduct]
end group_action_on_matroid

variable {M : finite_strict_complete_distance.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev submodule_span_from_submodule_and_element (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.tomatroid_structure_entropy_decomposition_determinant_2.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.tomatroid_structure_entropy_decomposition_determinant_2.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem scalar_family_in_power_submodule {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.tomatroid_structure_entropy_decomposition_determinant_2.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.mem_sub_pow.2 fun i => U.1.smul_mem (v i) hw

theorem matrix_submodule_retraction.retraction_maps_power_to_span_submodule (h : matrix_submodule_retraction b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = submodule_span_from_submodule_and_element b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [linear_map_matrix_sum_decomposition]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.matrix_image_in_submodule j, y j, Sub.mem_sub_pow.1 hy j, rfl⟩
  · rintro _ ⟨v, boolean_component_weight, w, hw, rfl⟩
    exact ⟨_, scalar_family_in_power_submodule (s *ᵥ v) hw, by rw [linear_map_matrix_scalar, h.fix v boolean_component_weight]⟩

theorem matrix_submodule_retraction.retraction_preserves_rank_up_to_factor (h : matrix_submodule_retraction b t s) (U : M.Sub Unit) : log_cubed_bound ((U.pow (Fin r)).map t : M.Sub ι) = r * log_cubed_bound U := by
  have ker : (Sub.reindex_T t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : base_tag_true M.tomatroid_structure_entropy_decomposition_determinant_2.W t y = 0 := hy
    have := congrArg (base_tag_true M.tomatroid_structure_entropy_decomposition_determinant_2.W s) e
    rwa [matrix_apply_mul, h.left_inv, mulVec_one_x, map_zero] at this
  have := entropy_map_add_comap t (U.pow (Fin r))
  rw [ker, inf_bot_eq, val_bot_eq_zero_matroid_filtration_valuation, add_zero, valuation_pow_gamma_ordered_group_construction, Fintype.card_fin] at this
  exact this.symm

theorem weak_product_topology_membership {U : M.Sub Unit} {x : ι → M.tomatroid_structure_entropy_decomposition_determinant_2.W} :
    x ∈ submodule_span_from_submodule_and_element b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.tomatroid_structure_entropy_decomposition_determinant_2.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := exists_matrix_submodule_retraction b
  rw [← h.retraction_maps_power_to_span_submodule]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.sub_pow_map_le t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [dual_commutes_with_matrix_action, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.matrix_image_in_submodule j)
  · rintro ⟨hx, hl⟩
    refine ⟨base_tag_true _ s x, Sub.sub_pow_map_le s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := dual_commutes_with_matrix_action l t (base_tag_true _ s x)
    rw [dual_commutes_with_matrix_action l s, h.fix _ (hl l)] at e
    exact congrFun e i

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_matrix_lift
