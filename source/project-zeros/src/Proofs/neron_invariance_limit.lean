module

public import Proofs.energy_set_equivalence
public import Proofs.weighted_objective_case_split
import Proofs.rank_one_bound_additivity
import Proofs.adherence_kernel_valuation
import Proofs.energy_move_invariance
import Proofs.witness_selector_construction

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

private theorem eventually_all_satisfied {ι : Type} [Finite ι] {x : ι → path_x Nat_index_type}
    (hx : ∀ i, (x i).filtration_data_field_galois_approximation) : ∀ᶠ I in atTop, ∀ i, is_valid_indexed_element I (x i) :=
  eventually_all.2 fun i => (hx i).1.elim fun J left_kernel_of_one_minus_eps =>
    (eventually_ge_atTop J).mono fun _ hJI => is_valid_indexed_element.mono ⟨hx i, left_kernel_of_one_minus_eps⟩ hJI

variable {F : Flat} {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)} (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r)
include h

theorem flat_limit_convergence_indexed_norm_entropy_fiber_3.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_x Nat_index_type))
    (a : ι → Tag (path_x Nat_index_type)) (m : Matrix κ ι ℚ) (g : Equiv.Perm (coordinate_function_space Nat_index_type))
    (hb : ∀ k, (b k).c.filtration_data_field_galois_approximation) (ha : ∀ i, (a i).c.filtration_data_field_galois_approximation) (hg : is_renaming_perm g) :
    r.N (Tag.map (path_x.move g) ∘ b) (Tag.map (path_x.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hg
  obtain ⟨I, hJI, h_b_in_ideal, haI⟩ :=
    ((eventually_ge_atTop J).and ((eventually_all_satisfied hb).and (eventually_all_satisfied ha))).exists
  have hg := renaming_superset left_kernel_of_one_minus_eps hJI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (h_b_in_ideal k).move hg)
    fun i => (haI i).move hg) ((h I b a m h_b_in_ideal haI).congr fun j => ?_))
  obtain ⟨e, he⟩ := renaming_equiv_preserves_agreement hg j
  have hp := fun x => height_data_witness_construction.equivariant_under_move (I := I) (j := j) he x
  refine Eq.trans (le_antisymm ?_ ?_) (matrix_form_equiv_invariance F e ..)
  · exact (matrix_form_congr (fun _ => (hp _).2.up le_rfl) (fun _ => (hp _).2.up le_rfl) m).dominates_ex_le F
      one_pos
  · exact (matrix_form_congr (fun _ => (hp _).1.up le_rfl) (fun _ => (hp _).1.up le_rfl) m).dominates_ex_le F
      one_pos

private theorem flat_limit_convergence_indexed_norm_entropy_fiber_3.positive_inner_product {I : Finset Nat_index_type} {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (y : ℝ≥0)
    (β : ℝ) : 0 < r.stab_one ⟨path_x.zero_2, 0⟩ ⟨supported_smul x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.Z_F_property I (fun _ => x) (fun _ => hx.1) hx.supported_self_pairing
  have hz : supported_smul x ((0 : ℝ≥0) : ℝ) = path_x.zero_2 := ite_eq_left le_rfl
  have hcol := hr'.integral_scaling_preserves_relation.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩)
    (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  simp only [Function.comp_def, Tag.up, zero_add] at hcol
  rw [matrix_norm_structure_indexed_norm_entropy_fiber.stab_one, ← hz, hN (fun _ : Unit => (true, 0, 0)) (fun _ => (true, y, β)) 1, hcol]
  exact mul_pos (Real.exp_pos _)
    ((Real.exp_pos _).trans_eq (hr'.pair ((y : ℝ) • ξ true) ((0 : ℝ≥0) • ξ true)).symm)

private theorem flat_limit_convergence_indexed_norm_entropy_fiber_3.positive_weighted_sum {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] {s : zeta_measure_structure Nat_index_type ρ κ} {I : Finset Nat_index_type} (hs : s.is_basis_x (is_valid_indexed_element I)) {a : ℝ} (ha : 0 ≤ a) :
    0 < eval_N_with_scaled_tags r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  have hpq : (1 : Matrix Unit Unit ℚ) = p * (s.v.map (↑) : Matrix ρ κ ℚ) * q := by
    ext; simp [p, q, Matrix.mul_apply, hi]
  refine (h.positive_inner_product (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [matrix_norm_structure_indexed_norm_entropy_fiber.stab_one, hpq]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨supported_smul (s.x i) a, a * s.β i⟩) _ _ q
    fun i' _ hq => ?_).trans (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  cases (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem flat_limit_convergence_indexed_norm_entropy_fiber_3.pairing_map (hF : F.diophantine_approximation_main_4) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (hs : s.is_basis_x (modular_action_structure I E))
    {L : ℝ} (hL : 0 < L) : Tendsto (fun j => (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)).sup_valuation_ratio
      (pairing_map s I E j) (extract_beta_minus_correction s I E j) - L * fiber_weighted_sum I j) ultrafilter_on_naturals
      (𝓝 (L * Real.log (eval_N_with_scaled_tags r s (1 / L)))) := by
  have hon (i) : is_valid_indexed_element I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.positive_weighted_sum ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (height_data_witness_construction.construct_witness_structure s I j L fun i => common_energy_set_of_element (s.x i)).ex F L) ultrafilter_on_naturals
      (𝓝 (eval_N_with_scaled_tags r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨path_x.zero_2, 0⟩) (fun i => ⟨supported_smul (s.x i) (1 / L), 1 / L * s.β i⟩) _
      (fun _ => constant_is_step_function I) fun i => (hon i).supported_smul _).congr
      fun j => (height_data_witness_construction.ext_measure_scaling_identity I j F hL hF fun i => (hon i).1.1).symm
  have hw : Tendsto (fun j => (∑ e ∈ E, e) * log_ratio_expr j) ultrafilter_on_naturals (𝓝 0) := by
    simpa using (delta_kernel_encoding.tends_zero.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have bound_monotone_exponent := hP.mul ((hw.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at bound_monotone_exponent
  have hW : Tendsto (fun j => (height_data_witness_construction.construct_height_data s I E j L).ex F L) ultrafilter_on_naturals
      (𝓝 (eval_N_with_scaled_tags r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP bound_monotone_exponent
      (fun j => height_data_witness_construction.ext_measure_inequality_lower I j F hL fun i => (hs.1 i).2.2) fun j =>
      height_data_witness_construction.ext_measure_inequality_upper I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (delta_kernel_encoding.positivity_entropy_determinant_bounds j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he)
          (delta_kernel_encoding.positivity_entropy_determinant_bounds j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F L fun h0 => hj.ne' (flat_instance_indexed_norm_entropy_fiber.ex_eq_zero_when_T_zero F L h0), Real.log_exp,
    mul_div_cancel₀ _ hL.ne']
  rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
