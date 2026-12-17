module

public import Proofs.idempotent_decomposition

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {κ : Type} [Fintype κ]

structure structure_quotient_projection_lift (A : M.Sub κ) (c : ℝ) where
  N : finite_strict_complete_distance.{0} K
  rep : N.tomatroid_structure_entropy_decomposition_determinant_4.W →ₗ[K] (κ → M.tomatroid_structure_entropy_decomposition_determinant_4.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  lift_measure_two_sided_bound_frobenius_weighted_sandwich_3 : ∀ S, theta_log_map (lift S) = c * theta_log_map (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, A.sub_map_matrix t ≤ A →
    ∃ g : N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, ∀ y, rep (g.1 y) = matrix_linear_map_algebraic_endomorphism_submodule t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev double_bracket_vanishes : finite_strict_complete_distance.{0} K := M.tostrict_complete_distance.e_is_idempotent A ⊥ bot_le (rel_C_L_finite _ _)

def quotient_to_function_linear_map : (double_bracket_vanishes A).tomatroid_structure_entropy_decomposition_determinant_4.W →ₗ[K] (κ → M.tomatroid_structure_entropy_decomposition_determinant_4.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem quotient_surjectivity (y : (double_bracket_vanishes A).tomatroid_structure_entropy_decomposition_determinant_4.W) : ∃ x : A.1, Submodule.Quotient.mk x = y := by
  exact Submodule.Quotient.mk_surjective _ y

theorem map_injective_quotient_projection_lift : Function.Injective (quotient_to_function_linear_map A) := by
  rintro ⟨x⟩ ⟨_⟩ e
  exact congrArg _ (Subtype.ext e)

def extend_v_to_sum_type (S : M.Sub Unit) : (double_bracket_vanishes A).Sub Unit :=
  strict_complete_distance.lift_zmod_equidistribution_approximation bot_le (rel_C_L_finite _ _) ((S.pow κ).row_at_label Unit)

theorem lift_identity_quotient_projection_lift (S : M.Sub Unit) : strict_complete_distance.lift (extend_v_to_sum_type A S) = (S.pow κ ⊓ A).row_at_label Unit := by
  have e : (S.pow κ).row_at_label Unit ⊓ A.row_at_label Unit = (S.pow κ ⊓ A).row_at_label Unit :=
    Sub.ext fun x => by simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.mem_kernel_matrix_iff, forall_and]
  rw [extend_v_to_sum_type, strict_complete_distance.lift_formula, e, sup_eq_left.2 fun _ hx =>
    Sub.mem_kernel_matrix_iff.2 fun i => bot_le (a := S.pow κ ⊓ A) (Sub.mem_kernel_matrix_iff.1 hx i)]

theorem membership_quotient_projection_lift (S : M.Sub Unit) (y : Unit → (double_bracket_vanishes A).tomatroid_structure_entropy_decomposition_determinant_4.W) :
    y ∈ (extend_v_to_sum_type A S).1 ↔ ∀ k, (fun _ : Unit => quotient_to_function_linear_map A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := quotient_surjectivity A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have e : (fun p : Unit × κ => x.1 p.2) ∈ (strict_complete_distance.lift (extend_v_to_sum_type A S)).1 ↔
      (fun _ : Unit => Submodule.Quotient.mk x) ∈ (extend_v_to_sum_type A S).1 :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => x.2, h⟩⟩
  refine e.symm.trans ?_
  rw [lift_identity_quotient_projection_lift, Sub.mem_kernel_matrix_iff]
  simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.mem_sub_pow, x.2, and_true, forall_const]
  rfl

theorem measure_equality (S : M.Sub Unit) : theta_log_map (extend_v_to_sum_type A S) = theta_log_map (S.pow κ ⊓ A) := by
  rw [strict_complete_distance.volume_eq_rel_toReal, lift_identity_quotient_projection_lift, distance_structure_entropy_decomposition_determinant.rel_scaled_by_card, Fintype.card_unit, Nat.cast_one, one_mul]
  rfl

theorem matrix_action_lift (t : Matrix κ κ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (ht : A.sub_map_matrix t ≤ A) :
    ∃ g : (double_bracket_vanishes A).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, ∀ y, quotient_to_function_linear_map A (g.1 y) = matrix_linear_map_algebraic_endomorphism_submodule t (quotient_to_function_linear_map A y) := by
  obtain ⟨g, hg⟩ := induced_quotient_map_exists bot_le t ht (by rintro _ ⟨x, rfl : x = 0, rfl⟩; exact map_zero _)
  exact ⟨g, by rintro ⟨x⟩; exact congrArg (quotient_to_function_linear_map A) (hg x)⟩

theorem structure_nonempty_quotient_projection_lift (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (structure_quotient_projection_lift A c) := by
  refine ⟨{
    N := (double_bracket_vanishes A).scale_module c hc
    rep := quotient_to_function_linear_map A
    inj := map_injective_quotient_projection_lift A
    rep_mem := fun y => ?_
    lift := extend_v_to_sum_type A
    mem_lift := membership_quotient_projection_lift A
    lift_measure_two_sided_bound_frobenius_weighted_sandwich_3 := fun S => (finite_strict_complete_distance.scale_module_volume_scales _ c hc _).trans (by rw [measure_equality])
    op := matrix_action_lift A }⟩
  obtain ⟨x, rfl⟩ := quotient_surjectivity A y
  exact x.2
end Construction

namespace structure_quotient_projection_lift
variable {A : M.Sub κ} {c : ℝ} (Z : structure_quotient_projection_lift A c)

theorem lift_preserves_inf_product_matroid_lift (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' := by
  exact Sub.ext fun y => by simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem lift_top_2 : Z.lift ⊤ = ⊤ := by
  exact Sub.ext fun y => by simp [Z.mem_lift]

theorem rep_injective_lift_norm_properties {g g' : Z.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' := by
  exact Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem norm_lift_upper_bound (hc : 0 ≤ c) (S : M.Sub Unit) : theta_log_map (Z.lift S) ≤ c * (Fintype.card κ * theta_log_map S) := by
  rw [Z.lift_measure_two_sided_bound_frobenius_weighted_sandwich_3, ← sub_measure_pow_scaling]
  exact mul_le_mul_of_nonneg_left (val_strictMono_x.monotone inf_le_left) hc

theorem lift_card_bound (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * theta_log_map S) ≤ theta_log_map (Z.lift S) := by
  rw [Z.lift_measure_two_sided_bound_frobenius_weighted_sandwich_3, ← sub_measure_pow_scaling]
  refine mul_le_mul_of_nonneg_left ((val_strictMono_x.monotone fun y hy =>
    (Sub.sub_map_pi_index_mem_iff (A := S.pow κ ⊓ A)).2
    ⟨Function.extend f y 0, ⟨Sub.mem_sub_pow.2 fun k => ?_, hA _ fun k => Function.extend_apply' _ _ _⟩,
      funext (hf.extend_apply y 0)⟩).trans (rank_map_leq (ite_choice K f) _)) hc
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hk
    rw [hf.extend_apply]
    exact Sub.mem_sub_pow.1 hy i
  · rw [Function.extend_apply' _ _ _ hk]
    exact S.1.zero_mem
end structure_quotient_projection_lift

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
