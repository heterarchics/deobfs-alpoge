module

public import Proofs.canonical_energy_state
public import Proofs.entropy_weight_construction
import Proofs.pairwise_inequality_additivity
import Proofs.approximation_minimal_set
import Proofs.move_invariance
import Proofs.height_data_construction

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

private theorem eventually_all_satisfied_at_top {ι : Type} [Finite ι] {x : ι → path_2 Nat_index_type} (hx : ∀ i, (x i).chain_of_boxes) :
    ∀ᶠ I in atTop, ∀ i, is_valid_indexed_element I (x i) :=
  eventually_all.2 fun i => let ⟨J, left_kernel_of_one_minus_eps⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => is_valid_indexed_element.mono ⟨hx i, left_kernel_of_one_minus_eps⟩ hI

variable {F : Flat} {r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)} (h : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r)
include h

theorem flat_limit_convergence_indexed_norm_entropy_fiber_2.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (coordinate_function_space Nat_index_type)) (hb : ∀ k, (b k).c.chain_of_boxes) (ha : ∀ i, (a i).c.chain_of_boxes)
    (hg : is_renaming_perm g) :
    r.N (Tag.map (path_2.move g) ∘ b) (Tag.map (path_2.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((eventually_all_satisfied_at_top hb).and (eventually_all_satisfied_at_top ha))).exists
  have hg := renaming_subset_extension left_kernel_of_one_minus_eps hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := renaming_preserves hg j
  refine Eq.trans ?_ (invariant_under_relabeling F e ..)
  exact le_antisymm
    ((entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => (height_data_witness_construction.moved_structure_equivalent he _).2.up le_rfl) (fun _ => (height_data_witness_construction.moved_structure_equivalent he _).2.up le_rfl) m).ex_upper_bound_probabilistic_independence_bounds_2 F
      one_pos)
    ((entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => (height_data_witness_construction.moved_structure_equivalent he _).1.up le_rfl) (fun _ => (height_data_witness_construction.moved_structure_equivalent he _).1.up le_rfl) m).ex_upper_bound_probabilistic_independence_bounds_2 F
      one_pos)

private theorem flat_limit_convergence_indexed_norm_entropy_fiber_2.r_value_positivity {I : Finset Nat_index_type} {x : path_2 Nat_index_type} (hx : is_valid_indexed_element I x) (y : ℝ≥0) (β : ℝ) :
    0 < r.one_2 ⟨path_2.zero_2, 0⟩ ⟨truncated_shift x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.parametrized_family_existence I (fun _ => x) (fun _ => hx.1) hx.supported_implies_self_comparable
  have h₁ := hN (fun _ : Unit => (true, 0, 0)) (fun _ : Unit => (true, y, β)) 1
  have h₂ := hr'.commutation_preserves_relation.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩) (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y : ℝ) • ξ true) (((0 : ℝ≥0) : ℝ) • ξ true)
  have h₀ : truncated_shift x ((0 : ℝ≥0) : ℝ) = path_2.zero_2 := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [norm_structure_indexed_norm_entropy_fiber.one_2, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)

private theorem flat_limit_convergence_indexed_norm_entropy_fiber_2.positivity_indexed_norm_entropy_fiber {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s : graded_system Nat_index_type ρ κ} {I : Finset Nat_index_type} (hs : s.good_hypotheses (is_valid_indexed_element I)) {a : ℝ} (ha : 0 ≤ a) : 0 < norm_eval_with_scaling r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v : Matrix ρ κ ℚ := s.v.map (↑)
  have e : (1 : Matrix Unit Unit ℚ) = (p * v : Matrix Unit κ ℚ) * q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.r_value_positivity (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [norm_structure_indexed_norm_entropy_fiber.one_2, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨truncated_shift (s.x i) a, a * s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl : i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem flat_limit_convergence_indexed_norm_entropy_fiber_2.pairing_map (hF : F.diophantine_approximation_main_2) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s : graded_system Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (hs : s.good_hypotheses (modular_action_structure I E)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)).sup_valuation_ratio (pairing_map s I E j) (beta_minus_scaled_x_function s I E j) - L * relation_module I j) preserved_under_map_commutation_under_algebra_map
      (𝓝 (L * Real.log (norm_eval_with_scaling r s (1 / L)))) := by
  have hon (i) : is_valid_indexed_element I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.positivity_indexed_norm_entropy_fiber ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (height_data_witness_construction.construct_height_data_variant s I j L fun i => commutator_span (s.x i)).ex F L) preserved_under_map_commutation_under_algebra_map (𝓝 (norm_eval_with_scaling r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨path_2.zero_2, 0⟩) (fun i => ⟨truncated_shift (s.x i) (1 / L), 1 / L * s.β i⟩) _ (fun _ => zero_step_function I)
      fun i => (hon i).truncated_shift _).congr fun j => (height_data_witness_construction.expectation_scaling_identity I j F hL hF fun i => (hon i).1.1).symm
  have hR : Tendsto (fun j => (∑ e ∈ E, e) * eval_option_pl_u j) preserved_under_map_commutation_under_algebra_map (𝓝 0) := by
    simpa using (delta_kernel_encoding.tendsto_second_component_zero.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have homogeneous_poly_norm_bound_variety_ideal_tools := hP.mul ((hR.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at homogeneous_poly_norm_bound_variety_ideal_tools
  have hW : Tendsto (fun j => (height_data_witness_construction.construct_height_data s I E j L).ex F L) preserved_under_map_commutation_under_algebra_map (𝓝 (norm_eval_with_scaling r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP homogeneous_poly_norm_bound_variety_ideal_tools (fun j => height_data_witness_construction.ex_bound_with_cover I j F hL fun i => (hs.1 i).2.2)
      fun j => height_data_witness_construction.exponential_bound_for_counting_function I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (delta_kernel_encoding.positivity_entropy_determinant_bounds j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (delta_kernel_encoding.positivity_entropy_determinant_bounds j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [flat_instance_indexed_norm_entropy_fiber.ex_formula_nonzero F L fun h0 => hj.ne' (flat_instance_indexed_norm_entropy_fiber.ex_formula_zero F L h0), Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
