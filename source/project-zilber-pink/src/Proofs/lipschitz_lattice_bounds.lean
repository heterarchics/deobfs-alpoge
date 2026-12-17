module

public import Proofs.restricted_basis_properties
public import Proofs.step_indicator_integrals
public import Proofs.lattice_step_functions
public import Proofs.joint_measure_shifts

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem distance_is_lipschitz {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) :
    LipschitzWith (Real.toNNReal (p_adic_norm_formula x)) fun y : step_function_structure_entropy_decomposition_determinant L => fin_sum_inclusion x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (norm_nonneg_normed_cone_structure_3 x)]
  exact cross_inner_product_approx x y y'


theorem const_le_top {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M) : 𝔟 ≤ integral_element_structure.const (⊤ : M.Sub Unit) :=
  integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_top_eval e]; exact le_top

theorem bot_le_const {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M) : integral_element_structure.const (⊥ : M.Sub Unit) ≤ 𝔟 :=
  integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_bot_eval_is_bot e]; exact bot_le

theorem one_point_coord_nonzero {K : Type} [Field K] (s : OnePoint K) : matrix_step_filtration_foundations.scaled_y0 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem step_function_eventually_constant {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

end additive_combinatorics_sieve
