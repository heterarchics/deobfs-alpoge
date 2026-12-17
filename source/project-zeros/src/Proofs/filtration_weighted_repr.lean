module
public import Proofs.weighted_representation_filtration
public import Proofs.polynomial_weighted_map
public import Proofs.sl2_filtration_cover
import Proofs.step_function_convolution_2
import Proofs.step_function_integration

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
open matrix_step_filtration_foundations normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {m : ℕ}

theorem stab_iff_preserves_sub {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ submodule_of_sub T, f.1 x ∈ submodule_of_sub T := by
  simp only [Stab, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_le_iff, mem_constant_submodule_iff]
  exact ⟨fun h x hx => h _ hx, fun h x hx => h (x ()) hx⟩
theorem image_mem_iff_preimage {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {T : M.Sub Unit} {y : M.W} :
    y ∈ submodule_of_sub (T.sub_map_by_endomorphism f) ↔ ∃ x ∈ submodule_of_sub T, f.1 x = y := by
  rw [mem_constant_submodule_iff]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x (), mem_constant_submodule_iff.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨_, mem_constant_submodule_iff.1 hx, funext fun _ => e⟩⟩

private theorem f_maps_into_ker (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (x : M.W) : f.1 x ∈ submodule_of_sub (sub_of_unit f) :=
  mem_constant_submodule_iff.2 ⟨fun _ => x, Submodule.mem_top, rfl⟩

section Cells
variable {G : orthogonal_decomposition_probabilistic_independence_bounds M}
theorem pi_vanishes_outside_range_filtration_weighted_representation (hG : G.pi_vanishes_outside_range_filtration_shift_and_stabilization m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem coeff_decomposition_filtration_weighted_representation (hG : G.pi_vanishes_outside_range_filtration_shift_and_stabilization m) (f : ℤ → K) : G.of_Over_pair f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i :=
  G.right_cancellation_generators fun j => by
    simp only [orthogonal_decomposition_probabilistic_independence_bounds.right_mul_pi_as_smul, Finset.sum_mul, smul_mul_assoc, orthogonal_decomposition_probabilistic_independence_bounds.pi_mul_orthogonality_filtration_shift_and_stabilization_3, smul_ite, _root_.smul_zero,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [pi_vanishes_outside_range_filtration_weighted_representation hG h, _root_.smul_zero]
theorem partition_of_identity_filtration_weighted_representation (hG : G.pi_vanishes_outside_range_filtration_shift_and_stabilization m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra => f.1 x) ((coeff_decomposition_filtration_weighted_representation hG 1).symm.trans G.operator_preserves_one)
theorem pi_maps_into_sub (i : ℤ) (x : M.W) : (G.π i).1 x ∈ submodule_of_sub (G.upper_tail_sup i) := sub_le_implies_sub_le (G.pi_le_upper_tail le_rfl) (f_maps_into_ker _ x)
theorem pi_annihilates_higher {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ submodule_of_sub (G.upper_tail_sup j)) : (G.π i).1 x = 0 := by
  rw [orthogonal_decomposition_probabilistic_independence_bounds.upper_tail_eq_indicator_icci, mem_constant_submodule_iff] at hx
  obtain ⟨y, -, hy⟩ := hx
  have e : G.π i * G.probability_x (Set.Ici j) = 0 := by
    rw [orthogonal_decomposition_probabilistic_independence_bounds.probability_x, orthogonal_decomposition_probabilistic_independence_bounds.left_mul_pi_as_smul, Set.indicator_of_notMem (fun h' => absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
  rw [← congrFun hy ()]
  simpa using congrArg (fun z : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra => z.1 (y ())) e
theorem step_of_scaled_generator_filtration_weighted_representation_3 {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.step_filtration_upper).step a = G.upper_tail_sup ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by exact_mod_cast Nat.mul_ne_zero two_ne_zero hn), orthogonal_decomposition_probabilistic_independence_bounds.upper_step_eval]
  simp
private theorem zero_scaled_generator_is_zero : (((2 * 0 : ℕ) : ℝ≥0) • G.step_filtration_upper) = 0 := by simp
theorem pi_image_in_step (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ submodule_of_sub ((((2 * n : ℕ) : ℝ≥0) • G.step_filtration_upper).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_scaled_generator_is_zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs with h
    · exact mem_constant_submodule_iff.2 Submodule.mem_top
    · simp at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [step_of_scaled_generator_filtration_weighted_representation_3 hn, e, Int.ceil_intCast]
    exact pi_maps_into_sub i x
theorem step_membership_bound {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ submodule_of_sub ((((2 * n : ℕ) : ℝ≥0) • G.step_filtration_upper).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_scaled_generator_is_zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset] at hx
    split_ifs at hx with h
    · simpa using h
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (mem_constant_submodule_iff.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [step_of_scaled_generator_filtration_weighted_representation_3 hn] at hx
    have hc : ⌈a / (2 * n) - 1 / 2⌉ ≤ i := not_lt.1 fun h => hi (pi_annihilates_higher h hx)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at hc
    linarith
end Cells

section Pre
variable {S : filtered_module_structure M} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_vanishes_outside_range_filtration_shift_and_stabilization m)
include hS
theorem u_expansion (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toorthogonal_decomposition_probabilistic_independence_bounds.right_cancellation_generators fun j => S.toorthogonal_decomposition_probabilistic_independence_bounds.left_cancellation_generators fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge j i with h | h
  · rw [S.update_preserves_domain α i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, S.natDegree_le_bound, mul_assoc, S.main_inequality_decay _ _ (by omega), mul_zero, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.pi_mul_u_pi, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, S.natDegree_le_bound, mul_assoc, S.main_inequality_decay _ _ (by omega), mul_zero, _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, S.natDegree_le_bound, mul_assoc, S.idem]
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul, zero_mul]
    · rw [hS (i + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), mul_zero]
theorem v_expansion (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toorthogonal_decomposition_probabilistic_independence_bounds.right_cancellation_generators fun j => S.toorthogonal_decomposition_probabilistic_independence_bounds.left_cancellation_generators fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge i j with h | h
  · rw [S.h_cross_term_zero β i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.pi_commute, ← mul_assoc, S.main_inequality_decay _ _ (by omega), zero_mul, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.pi_mul_v_pi_eq, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.pi_commute, ← mul_assoc, S.main_inequality_decay _ _ (by omega), zero_mul,
          _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.pi_commute, ← mul_assoc, S.idem, S.pi_commute]
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero]
    · rw [hS (j + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), zero_mul, zero_mul]
end Pre

variable (S : sl2f_structure M)
def tower_to_module_structure (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_vanishes_outside_range_filtration_shift_and_stabilization m) : sl2_representation_data K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra.val.toRingHom.toMonoidHom).comp S.ρ
  h_rho_lower_tri α := (congrArg Subtype.val ((S.h_rho_lower_tri α).trans (u_expansion hS α))).trans (by simp)
  upper_unipotent_action_eq β := (congrArg Subtype.val ((S.upper_unipotent_action_eq β).trans (v_expansion hS β))).trans (by simp)
  diag_unit_action t := (congrArg Subtype.val ((S.diag_unit_action t).trans (coeff_decomposition_filtration_weighted_representation hS _))).trans (by simp)

theorem tov_nonempty [Infinite K] (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_vanishes_outside_range_filtration_shift_and_stabilization m) : ∃ R : homogeneous_eval_membership_relation K M.W m, R.tosl2_representation_data = tower_to_module_structure S hS := by
  obtain ⟨ϱ, hc, boolean_component_weight, hd, hl, complex_sign_to_zmod2⟩ := (tower_to_module_structure S hS).rep_ratfunc_extension
  exact ⟨{ tower_to_module_structure S hS with
    idem := fun i => congrArg Subtype.val (S.idem i)
    main_inequality_decay := fun i j h => congrArg Subtype.val (S.main_inequality_decay i j h)
    out := fun i hi => congrArg Subtype.val (pi_vanishes_outside_range_filtration_weighted_representation hS hi)
    pi_commute := fun i l => congrArg Subtype.val (S.pi_commute i l)
    ϱ := ϱ, eval_base_change := hc, eval_eq_sum_2 := boolean_component_weight, eval_eq_2 := hd
    h_preserves_span := fun s g hg => hl s g fun i j => mem_subalgebra_at_point_iff.1 (hg i j)
    eval_membership_cond := complex_sign_to_zmod2 }, rfl⟩

theorem stable_iff_mem_forall (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_vanishes_outside_range_filtration_shift_and_stabilization m) {T : M.Sub Unit} (hT : S.descent_target_property T) : (tower_to_module_structure S hS).descent_target_property (submodule_of_sub T) :=
  fun l => ⟨stab_iff_preserves_sub.1 (hT.2 l).1, stab_iff_preserves_sub.1 (hT.2 l).2⟩

theorem rho_pi_step_membership (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.descent_target_property (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ submodule_of_sub (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      submodule_of_sub ((((2 * n : ℕ) : ℝ≥0) • unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  have h₁ : (S.ρ g).1.1 ((S.π i).1 x) ∈ submodule_of_sub ((((2 * n : ℕ) : ℝ≥0) • unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper).step (n * (2 * i + 1))) := by
    rw [← equiv_smul_compat, equiv_step_commutes]
    exact image_mem_iff_preimage.2 ⟨_, pi_image_in_step n i x, rfl⟩
  have h₂ : (S.ρ g).1.1 ((S.π i).1 x) ∈ submodule_of_sub (y.step a) := stab_iff_preserves_sub.1 (S.stab_under_special_linear_action hy g) _ (stab_iff_preserves_sub.1 (hy.1 i) x hx)
  exact sub_le_implies_sub_le (step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step _ _ _ _) (mem_constant_submodule_iff.2 ⟨mem_constant_submodule_iff.1 h₁, mem_constant_submodule_iff.1 h₂⟩)

theorem scaling_preserves_filtration_weighted_representation (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (x : M.F) : (unit_action_on_F u x).step_mean = x.step_mean := by
  unfold unit_action_on_F finite_strict_complete_distance.lift_filter_from_submodule
  exact step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ x
theorem one_point_zero (s : OnePoint K) : (S.sl2f_apply_one_point s).step_mean = 0 := by
  have h := S.toorthogonal_decomposition_probabilistic_independence_bounds.compatible_pair_filtration_shift_and_stabilization.step_mean
  rw [← S.map_infinity_is_wprime, sl2f_structure.sl2f_apply_one_point, scaling_preserves_filtration_weighted_representation] at h
  rw [sl2f_structure.sl2f_apply_one_point, scaling_preserves_filtration_weighted_representation]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
