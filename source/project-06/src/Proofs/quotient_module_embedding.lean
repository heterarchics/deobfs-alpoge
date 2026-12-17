module

public import Proofs.orthogonal_idempotent_decomp_2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {κ : Type} [Fintype κ]

structure structure_submodule_embedding_data (A : M.Sub κ) (c : ℝ) where
  N : finite_strict_complete_distance.{0} K
  rep : N.tomatroid_structure_entropy_decomposition_determinant_2.W →ₗ[K] (κ → M.tomatroid_structure_entropy_decomposition_determinant_2.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  lift_measure_two_sided_bound_frobenius_weighted_sandwich_2 : ∀ S, log_cubed_bound (lift S) = c * log_cubed_bound (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, A.sub_matrix_map t ≤ A → ∃ g : N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, ∀ y, rep (g.1 y) = matrix_linear_map_algebraic_endomorphism_submodule t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev quotient_module_def_quotient_projection_lift : finite_strict_complete_distance.{0} K := M.tostrict_complete_distance.product_matroid A ⊥ bot_le (rank_relation_finite _ _)

def quotient_to_function_linear_map : (quotient_module_def_quotient_projection_lift A).tomatroid_structure_entropy_decomposition_determinant_2.W →ₗ[K] (κ → M.tomatroid_structure_entropy_decomposition_determinant_2.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem quotient_element_lifted (y : (quotient_module_def_quotient_projection_lift A).tomatroid_structure_entropy_decomposition_determinant_2.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem quotient_map_injective_quotient_projection_lift : Function.Injective (quotient_to_function_linear_map A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := quotient_element_lifted A y
  obtain ⟨x', rfl⟩ := quotient_element_lifted A y'
  exact congrArg _ (Subtype.ext e)

def lift_submodule_to_quotient (S : M.Sub Unit) : (quotient_module_def_quotient_projection_lift A).Sub Unit := strict_complete_distance.project_x bot_le (rank_relation_finite _ _) ((S.pow κ).row_at_label Unit)

theorem lift_of_sub_unit_eq_pow_inf (S : M.Sub Unit) : strict_complete_distance.lift (lift_submodule_to_quotient A S) = (S.pow κ ⊓ A).row_at_label Unit := by
  have bot : (⊥ : M.Sub κ).row_at_label Unit ≤ (S.pow κ).row_at_label Unit ⊓ A.row_at_label Unit := fun x hx =>
    ⟨Sub.mem_kernel_matrix_iff.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.mem_kernel_matrix_iff.1 hx i),
      Sub.mem_kernel_matrix_iff.2 fun i => (bot_le : ⊥ ≤ A) (Sub.mem_kernel_matrix_iff.1 hx i)⟩
  rw [lift_submodule_to_quotient, strict_complete_distance.lift_galois_connection_eq_inf_sup, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.mem_kernel_matrix_iff, forall_and]

theorem mem_lift_iff_forall (S : M.Sub Unit) (y : Unit → (quotient_module_def_quotient_projection_lift A).tomatroid_structure_entropy_decomposition_determinant_2.W) :
    y ∈ (lift_submodule_to_quotient A S).1 ↔ ∀ k, (fun _ : Unit => quotient_to_function_linear_map A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := quotient_element_lifted A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (lift_submodule_to_quotient A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (strict_complete_distance.lift (lift_submodule_to_quotient A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [lift_of_sub_unit_eq_pow_inf, Sub.mem_kernel_matrix_iff]
  exact ⟨fun h => Sub.mem_sub_pow.1 (h ()).1, fun h _ => ⟨Sub.mem_sub_pow.2 h, x.2⟩⟩

theorem norm_lift_eq_norm_pow_inf (S : M.Sub Unit) : log_cubed_bound (lift_submodule_to_quotient A S) = log_cubed_bound (S.pow κ ⊓ A) := by
  rw [strict_complete_distance.rank_eq_rel_toReal, lift_of_sub_unit_eq_pow_inf, M.rel_copy_card_scaling, log_cubed_bound]
  simp

theorem exists_g_repr_matrix (t : Matrix κ κ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (ht : A.sub_matrix_map t ≤ A) :
    ∃ g : (quotient_module_def_quotient_projection_lift A).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, ∀ y, quotient_to_function_linear_map A (g.1 y) = matrix_linear_map_algebraic_endomorphism_submodule t (quotient_to_function_linear_map A y) := by
  have bot : (⊥ : M.Sub κ).sub_matrix_map t ≤ ⊥ := (Submodule.map_bot (matrix_linear_map_algebraic_endomorphism_submodule t)).le
  obtain ⟨g, hg⟩ := quotient_module_map_of_matrix bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := quotient_element_lifted A y
  exact congrArg (quotient_to_function_linear_map A) (hg x)

theorem nonempty_lift_construction (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (structure_submodule_embedding_data A c) :=
  ⟨{ N := (quotient_module_def_quotient_projection_lift A).scale_matroid c hc
     rep := quotient_to_function_linear_map A
     inj := quotient_map_injective_quotient_projection_lift A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := quotient_element_lifted A y
       exact x.2
     lift := lift_submodule_to_quotient A
     mem_lift := mem_lift_iff_forall A
     lift_measure_two_sided_bound_frobenius_weighted_sandwich_2 S := (rank_of_scaled_matroid _ c hc _).trans (congrArg _ (norm_lift_eq_norm_pow_inf A S))
     op := exists_g_repr_matrix A }⟩
end Construction

namespace structure_submodule_embedding_data
variable {A : M.Sub κ} {c : ℝ} (Z : structure_submodule_embedding_data A c)

theorem lift_inf_2 (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem lift_top_2 : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem lift_injective_on_rep {g g' : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem norm_lift_upper_bound (hc : 0 ≤ c) (S : M.Sub Unit) : log_cubed_bound (Z.lift S) ≤ c * (Fintype.card κ * log_cubed_bound S) := by
  rw [Z.lift_measure_two_sided_bound_frobenius_weighted_sandwich_2, ← entropy_pow_eq_card_mul]
  exact mul_le_mul_of_nonneg_left (val_strictMono_x.monotone inf_le_left) hc

theorem norm_lift_lower_bound (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * log_cubed_bound S) ≤ log_cubed_bound (Z.lift S) := by
  have surjective_cover : S.pow ι ≤ (S.pow κ ⊓ A).map (if_then_pick K f) := fun x hx => by
    refine Sub.sub_map_of_linearMap_mem.2 ⟨Function.extend f x 0, ⟨Sub.mem_sub_pow.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.mem_sub_pow.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.lift_measure_two_sided_bound_frobenius_weighted_sandwich_2, ← entropy_pow_eq_card_mul]
  exact mul_le_mul_of_nonneg_left ((val_strictMono_x.monotone surjective_cover).trans (rank_le_of_map _ _)) hc
end structure_submodule_embedding_data

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
