module

public import Proofs.empty_module_placeholder_3
import Proofs.indicator_matrix_lattice

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_matrix_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4 Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure matrix_factorization_of_submodule (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K)
    (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  matrix_image_in_submodule : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem exists_matrix_factorization_of_submodule (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K)
      (s : Matrix (Fin (Module.finrank K b)) ι K), matrix_factorization_of_submodule b t s := by
  classical
  let T := b.subtype ∘ₗ (Module.finBasis K b).equivFun.symm.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.injective_subtype.comp (LinearEquiv.injective _)))
  refine ⟨T.toMatrix', S.toMatrix', ⟨?_, fun j => ?_, fun v boolean_component_weight => ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · simp only [LinearMap.toMatrix'_apply]
    exact ((Module.finBasis K b).equivFun.symm _).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v :=
      ⟨(Module.finBasis K b).equivFun ⟨v, boolean_component_weight⟩, by simp [T]⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS]
    rfl

section group_action_on_matroid
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem tensor_action_on_pure_tensor (t : Matrix κ ι K) (v : ι → K) (w : W) :
    multiplicative_action_instance W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k; simp [mulVec_apply_x, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem dual_map_matrix_vector_action (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (multiplicative_action_instance W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k; simp [mulVec_apply_x, mulVec, dotProduct]
end group_action_on_matroid

variable {M : finite_strict_complete_distance.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K}
  {s : Matrix (Fin r) ι K}

abbrev submodule_span_from_basis_and_vector (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :=
  Submodule.span K
    {x | ∃ v ∈ b, ∃ w : M.tomatroid_structure_entropy_decomposition_determinant_4.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem matrix_factorization_of_submodule.pow_map_equals_submodule_span (h : matrix_factorization_of_submodule b t s) (U : M.Sub Unit) :
    ((U.pow (Fin r)).map t).1 = submodule_span_from_basis_and_vector b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [show multiplicative_action_instance _ t y = ∑ j, fun i => t i j • y j by funext; simp [mulVec_apply_x]]
    exact sum_mem fun j _ =>
      Submodule.subset_span ⟨_, h.matrix_image_in_submodule j, y j, Sub.mem_sub_pow.1 hy j, rfl⟩
  · rintro _ ⟨v, boolean_component_weight, w, hw, rfl⟩
    exact ⟨fun j => (s *ᵥ v) j • w, Sub.mem_sub_pow.2 fun j => U.1.smul_mem _ hw,
      by rw [tensor_action_on_pure_tensor, h.fix v boolean_component_weight]⟩

theorem matrix_factorization_of_submodule.dimension_scales_by_rank (h : matrix_factorization_of_submodule b t s) (U : M.Sub Unit) :
    theta_log_map ((U.pow (Fin r)).map t : M.Sub ι) = r * theta_log_map U := by
  have hk : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t (⊥ : M.Sub ι) = ⊥ := bot_unique fun x hx => by
    rw [Sub.sub_bot_coe, Submodule.mem_bot, ← gl_rep_one (R := K) x, ← h.left_inv, action_composition_group_action_height_bounds_2,
      (Submodule.mem_bot K).1 hx, map_zero]
  have e := rank_map_decomposition t (U.pow (Fin r))
  rw [hk, inf_bot_eq, rank_bot_zero, add_zero, sub_measure_pow_scaling, Fintype.card_fin] at e
  exact e.symm

theorem membership_characterization_submodule_span {U : M.Sub Unit} {x : ι → M.tomatroid_structure_entropy_decomposition_determinant_4.W} :
    x ∈ submodule_span_from_basis_and_vector b U ↔
      x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.tomatroid_structure_entropy_decomposition_determinant_4.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := exists_matrix_factorization_of_submodule b
  rw [← h.pow_map_equals_submodule_span U]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.pow_map_le_pow_interval_module_maps t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    rw [dual_map_matrix_vector_action, show t *ᵥ _ = ∑ j, (l (y j)) • fun i => t i j by
      funext; simp [mulVec, dotProduct, mul_comm]]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.matrix_image_in_submodule j)
  · rintro ⟨hx, hl⟩
    refine ⟨multiplicative_action_instance _ s x, Sub.pow_map_le_pow_interval_module_maps s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := congrFun (dual_map_matrix_vector_action l t (multiplicative_action_instance _ s x)) i
    simp only [Module.Dual.eval_apply] at e ⊢
    rw [e, dual_map_matrix_vector_action, h.fix _ (hl l)]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_matrix_lift
