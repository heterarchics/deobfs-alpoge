module

public import Proofs.idempotent_support_lattice
public import Proofs.cone_isometry_preserves
import Proofs.step_function_infimum

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_support
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance normed_smul_metric_space

variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inner_product_scaling_by_card (x y : M.F) : step_function_structure_entropy_decomposition_determinant.joint_step_measure (sub_module_finite_indexed ι x) (sub_module_finite_indexed ι y) = (Fintype.card ι : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.joint_step_measure x y :=
  step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula, sub_module_step_eq_pow_step, sub_module_step_eq_pow_step, ← submodule_unit_pow_inf_distrib, val_unfold, val_unfold, entropy_pow_eq_card_mul,
      NNReal.coe_natCast]

theorem norm_scaling_by_card (x : M.F) : (sub_module_finite_indexed ι x).ad_equiv_t_scalar_action = (Fintype.card ι : ℝ≥0) • x.ad_equiv_t_scalar_action := by
  rw [step_function_structure_entropy_decomposition_determinant.ad_equiv_t_scalar_action, inner_product_scaling_by_card, Measure.map_smul _ (by fun_prop), step_function_structure_entropy_decomposition_determinant.ad_equiv_t_scalar_action]

theorem map_preserves_addition_submodule_rank_support (x y : M.F) : sub_module_finite_indexed ι (x ⊞₂ y) = sub_module_finite_indexed ι x ⊞₂ sub_module_finite_indexed ι y := by
  have law : (sub_module_finite_indexed ι (x ⊞₂ y)).ad_equiv_t_scalar_action = (sub_module_finite_indexed ι x ⊞₂ sub_module_finite_indexed ι y).ad_equiv_t_scalar_action := by
    rw [norm_scaling_by_card, step_function_structure_entropy_decomposition_determinant.sup_convolution_vdistribution_formula, step_function_structure_entropy_decomposition_determinant.sup_convolution_vdistribution_formula, inner_product_scaling_by_card, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (valued_lattice.val_antisymm ?_ (by rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, law])).symm
  refine step_function_structure_entropy_decomposition_determinant.inf_step_le_z_step (fun a b => ?_) c
  rw [sub_module_step_eq_pow_step, sub_module_step_eq_pow_step, sub_module_step_eq_pow_step, ← submodule_unit_pow_inf_distrib]
  exact submodule_unit_pow_mono (step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step x y a b)

theorem map_preserves_zero_submodule_rank_support : sub_module_finite_indexed ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [sub_module_step_eq_pow_step, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs
  exacts [submodule_unit_pow_top, submodule_unit_pow_bot]

theorem equivalence_preserved_under_map_submodule_rank_support {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (sub_module_finite_indexed ι x) (sub_module_finite_indexed ι x') := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← map_preserves_addition_submodule_rank_support, h, map_preserves_zero_submodule_rank_support]

theorem lift_unit_trivial (x : M.F) : sub_module_finite_indexed Unit x = x := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => sub_pow_unit_eq_id (x.step a))

theorem equivalence_characterized_by_set {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : ∃ E : Set M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι x) (sub_module_finite_indexed ι x') S ↔ ∀ e ∈ E, S.map_algEndo e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.ad_equiv_t_scalar_action {a} = 0) => compl_submodules_from_idempotent (h.ker_range_is_compl ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.map_algEndo (e a ha) ≤ S ↔ S = S ⊓ (sub_module_finite_indexed ι x).step a ⊔ S ⊓ (sub_module_finite_indexed ι x').step (-a) := fun ι _ S a ha => by
    rw [submodule_decompose_by_idempotent (he a ha), support_pow_relation, support_pow_relation (1 - e a ha), h₁, h₂, sub_module_step_eq_pow_step, sub_module_step_eq_pow_step]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((equivalence_preserved_under_map_submodule_rank_support h).stab_iff_stabilizes_all_pi S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [norm_scaling_by_card, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [norm_scaling_by_card, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem equivalence_forward_matrix_map {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι x) (sub_module_finite_indexed ι x') S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed κ x) (sub_module_finite_indexed κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := equivalence_characterized_by_set h
  refine (hE κ _).2 fun e he => ?_
  rw [sub_map_commute_with_idempotent]
  exact Sub.sub_map_mono t ((hE ι S).1 hS e he)

theorem equivalence_backward_matrix_map {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed κ x) (sub_module_finite_indexed κ x') S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι x) (sub_module_finite_indexed ι x') (S.reindex_T t) := by
  obtain ⟨E, hE⟩ := equivalence_characterized_by_set h
  refine (hE ι _).2 fun e he => ?_
  rw [← sub_map_le_iff_le_comap, ← sub_map_commute_with_idempotent]
  exact (sub_map_le_of_le e (sub_comap_map_le_submodule_lattice_operations t S)).trans ((hE κ S).1 hS e he)

theorem filter_convergence_preservation {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U)
    {S : M.Sub ι} (hS : sub_module_closure_inductive 𝒰 ι S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι x) (sub_module_finite_indexed ι x') S := by
  induction hS with
  | gen hU => rw [lift_unit_trivial, lift_unit_trivial]; exact h𝒰 _ hU
  | bot => exact (equivalence_preserved_under_map_submodule_rank_support h).mirror_set_closure_properties.1
  | inf _ _ a b => exact (equivalence_preserved_under_map_submodule_rank_support h).mirror_set_closure_properties.2.2.2.1 a b
  | sup _ _ a b => exact (equivalence_preserved_under_map_submodule_rank_support h).mirror_set_closure_properties.2.2.1 a b
  | map t _ a => exact equivalence_forward_matrix_map h t a
  | comap t _ a => exact equivalence_backward_matrix_map h t a

end entropy_decomposition_determinant.submodule_rank_support
