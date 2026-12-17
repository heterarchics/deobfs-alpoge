module

public import Proofs.weighted_representation_data
public import Proofs.toeplitz_weighted_evaluation
public import Proofs.sl2_group_action_map
import Proofs.step_function_infimum
import Proofs.step_function_copair_integral

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
open matrix_step_filtration_foundations normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {m : ℕ}

theorem stab_iff_preserves_submodule {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ submodule_of_sub T, f.1 x ∈ submodule_of_sub T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem mem_comap_image_iff {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {T : M.Sub Unit} {y : M.W} :
    y ∈ submodule_of_sub (T.map_algEndo f) ↔ ∃ x ∈ submodule_of_sub T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : orthogonal_decomposition_probabilistic_independence_bounds M}
theorem pi_vanishes_outside_range_filtration_weighted_representation (hG : G.specialized_witness_weighted_valuation_3 m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem tower_function_as_sum_of_projections (hG : G.specialized_witness_weighted_valuation_3 m) (f : ℤ → K) : G.over_of_apply f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.right_cancellation_x fun j => ?_
  rw [G.lift_right_action, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.greedy_orthogonal_outside i j hi, _root_.smul_zero]
  · intro hj
    rw [pi_vanishes_outside_range_filtration_weighted_representation hG hj, mul_zero]
theorem projections_sum_to_identity (hG : G.specialized_witness_weighted_valuation_3 m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra => f.1 x) ((tower_function_as_sum_of_projections hG 1).symm.trans G.lift_one_x)
  simpa [LinearMap.sum_apply] using h
theorem projection_image_in_step (i : ℤ) (x : M.W) : (G.π i).1 x ∈ submodule_of_sub (G.upper_tail_sup i) :=
  sub_unit_le_implies_mem (le_iSup₂ (f := fun l (_ : l ≥ i) => sub_of_unit (G.π l)) i le_rfl) (mem_comap_image_iff.2 ⟨x, trivial, rfl⟩)
theorem projection_vanishes_on_higher_step {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ submodule_of_sub (G.upper_tail_sup j)) : (G.π i).1 x = 0 := by
  have : (G.upper_tail_sup j).map_algEndo (G.π i) ≤ ⊥ := by
    rw [G.upper_filter_eval]
    refine iSup₂_le fun l hl => submodule_le_imp_sub_le fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := mem_comap_image_iff.1 hy
    rw [G.greedy_orthogonal_outside i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from sub_unit_le_implies_mem this (mem_comap_image_iff.2 ⟨x, hx, rfl⟩)) ()
theorem step_of_scaled_generator_filtration_weighted_representation_2 {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.step_filtration_upper).step a = G.upper_tail_sup ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by positivity)]
  push_cast
  rfl
theorem projection_in_scaled_step (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ submodule_of_sub ((((2 * n : ℕ) : ℝ≥0) • G.step_filtration_upper).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, mem_constant_submodule_iff]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [step_of_scaled_generator_filtration_weighted_representation_2 hn, this, Int.ceil_intCast]
    exact projection_image_in_step i x
theorem step_bound_from_nonzero_projection {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ submodule_of_sub ((((2 * n : ℕ) : ℝ≥0) • G.step_filtration_upper).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2] at ha hx
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [step_of_scaled_generator_filtration_weighted_representation_2 hn] at hx
    refine hi (projection_vanishes_on_higher_step (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : graded_ring_structure_probabilistic_independence_bounds M} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m)
include hS
theorem u_from (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toorthogonal_decomposition_probabilistic_independence_bounds.right_cancellation_x fun j => S.toorthogonal_decomposition_probabilistic_independence_bounds.left_cancellation_filtration_shift_and_stabilization fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.natDegree_le_bound, mul_assoc, S.greedy_orthogonal_outside _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.update_preserves_domain α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.pi_mul_u_pi, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.natDegree_le_bound, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem v_as_polynomial_in_V (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toorthogonal_decomposition_probabilistic_independence_bounds.right_cancellation_x fun j => S.toorthogonal_decomposition_probabilistic_independence_bounds.left_cancellation_filtration_shift_and_stabilization fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.pi_commute, ← mul_assoc, S.greedy_orthogonal_outside _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.h_cross_term_zero β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.pi_mul_v_pi_eq, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.pi_commute,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : sl2_compatible_structure M)
def tower_to_module_structure (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) : sl2_representation_data K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra.val.toRingHom.toMonoidHom).comp S.ρ
  h_rho_lower_tri α := (congrArg Subtype.val ((S.h_rho_lower_tri α).trans (u_from hS α))).trans (by simp)
  upper_unipotent_action_eq β := (congrArg Subtype.val ((S.upper_unipotent_action_eq β).trans (v_as_polynomial_in_V hS β))).trans (by simp)
  diag_unit_action t := (congrArg Subtype.val ((S.diag_unit_action t).trans (tower_function_as_sum_of_projections hS _))).trans (by simp)

theorem Lp_has_measurable_rep [Infinite K] (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) : ∃ R : homogeneous_eval_membership_relation K M.W m, R.tosl2_representation_data = tower_to_module_structure S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (tower_to_module_structure S hS).existence_bounded_section
  exact ⟨⟨tower_to_module_structure S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.greedy_orthogonal_outside i j h),
    fun i hi => congrArg Subtype.val (pi_vanishes_outside_range_filtration_weighted_representation hS hi), fun i l => congrArg Subtype.val (S.pi_commute i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem preserves_step_filtration (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) {T : M.Sub Unit} (hT : S.filter_structure_shift_lift_convexity T) : (tower_to_module_structure S hS).filter_structure_shift_lift_convexity (submodule_of_sub T) :=
  fun l => ⟨stab_iff_preserves_submodule.1 (hT.2 l).1, stab_iff_preserves_submodule.1 (hT.2 l).2⟩

theorem rho_action_preserves_step (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.filter_structure_shift_lift_convexity (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ submodule_of_sub (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      submodule_of_sub ((((2 * n : ℕ) : ℝ≥0) • unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine sub_unit_le_implies_mem (step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step _ _ _ _) ⟨?_, stab_iff_preserves_submodule.1 (S.stabilizer_of_group_action hy g) _ (stab_iff_preserves_submodule.1 (hy.1 i) x hx)⟩
  rw [← unit_action_smul, unit_action_step_eq_mul]
  exact mem_comap_image_iff.2 ⟨_, projection_in_scaled_step n i x, rfl⟩

theorem preserves_filtration_weighted_representation (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (x : M.F) : (unit_action_on_F u x).step_mean = x.step_mean := by
  rw [unit_action_on_F, finite_strict_complete_distance.cone_maps_to_cone, step_function_structure_entropy_decomposition_determinant.map_mean_preserved]
theorem one_point_is_zero (s : OnePoint K) : (S.one_point_to_flag s).step_mean = 0 := by
  have h : S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper.step_mean + S.toorthogonal_decomposition_probabilistic_independence_bounds.w'.step_mean = 0 := by rw [← step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, S.toorthogonal_decomposition_probabilistic_independence_bounds.filtration_pair_exists, step_function_structure_entropy_decomposition_determinant.mass_zero]
  rw [← S.map_of_infinity, sl2_compatible_structure.one_point_to_flag, preserves_filtration_weighted_representation] at h
  rw [sl2_compatible_structure.one_point_to_flag, preserves_filtration_weighted_representation]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
