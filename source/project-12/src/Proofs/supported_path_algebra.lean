module

public import Proofs.indexed_extension_data
import Proofs.monotone_map_invariance
import Proofs.valuation_read_pairing_bounds
import Proofs.submodule_valuation_bounds

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open normed_smul_metric_space
variable {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)}

theorem zero_step_function (I : Finset Nat_index_type) : is_valid_indexed_element I path_x.zero_2 := step_function_valuation.zero_step_function I
theorem is_valid_indexed_element.truncated_shift {I : Finset Nat_index_type} {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) (y : ℝ) : is_valid_indexed_element I (truncated_shift x y) := step_function_valuation.step_function_translation h y
theorem is_valid_indexed_element.add {I I' : Finset Nat_index_type} {x x' : path_x Nat_index_type} (h : is_valid_indexed_element I x) (h' : is_valid_indexed_element I' x') : is_valid_indexed_element (I ∪ I') (x.add x') :=
  step_function_valuation.step_function_add_union_I h h'
theorem is_valid_indexed_element.mono {I J : Finset Nat_index_type} {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) (left_kernel_of_one_minus_eps : I ⊆ J) : is_valid_indexed_element J x := step_function_valuation.step_function_monotone_in_I h left_kernel_of_one_minus_eps
theorem is_valid_indexed_element.move {I : Finset Nat_index_type} {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) :
    is_valid_indexed_element I (x.move g) := step_function_valuation.step_function_rename_step_function_valuation_2 h hg
theorem add_zero_right (x : path_x Nat_index_type) : x.add path_x.zero_2 = x ∧ path_x.zero_2.add x = x := step_function_valuation.zero_add_identity x
theorem scalar_mul_distributes_over_add (x x' : path_x Nat_index_type) (y : ℝ) : truncated_shift (x.add x') y = (truncated_shift x y).add (truncated_shift x' y) := step_function_valuation.scalar_mul_distributes_over_add x x' y
theorem is_valid_indexed_element.supported_implies_self_comparable {I : Finset Nat_index_type} {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) : path_x.comparable_admissible_path_inner_product I x x := step_function_valuation.coupling_reflexive h.2
theorem self_inner_nonneg (I : Finset Nat_index_type) (x : path_x Nat_index_type) : 0 ≤ path_x.step_repr_inner_product_formula I x x :=
  step_function_valuation.self_inner_nonneg I x

namespace compatible_relation
variable (h : compatible_relation r) (ρ : relation_data_indexed_norm_entropy_fiber r)
include h

private theorem mk_val_x {I : Finset Nat_index_type} {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) :
    gaussian_embedding_chernoff r (fun _ : Bool => truncated_shift x) (fun _ => truncated_shift x) fun _ _ => path_x.step_repr_inner_product_formula I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.supported_implies_self_comparable

theorem nonempty_rho : Nonempty (step_readability_data ρ) := by
  classical
  obtain ⟨W⟩ := exists_sup_shift ρ.M _ _ le_sup_right
    ((step_function_valuation.rel_measure_origin_eq_one (h.mk_val_x (zero_step_function ∅)) (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have step_props_of_structure : ∀ x : path_x Nat_index_type, x.shift_admissible_point → step_function_props fun b => W.read Unit (sub_shifted_pair ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    step_function_valuation.read_is_well_defined (h.mk_val_x ⟨hx, on⟩) (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) W true
  exact ⟨⟨W, fun x => if hx : x.shift_admissible_point then .of_fintype_sum _ (step_props_of_structure x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : step_readability_data ρ)

theorem top_val : m.W.N.top_val = 1 :=
  step_function_valuation.m_invariant_equals_one_step_function_valuation (h.mk_val_x (zero_step_function ∅)) (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) m.W true

theorem perm_invariant_step_sum {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → path_x Nat_index_type) (a : κ → ℝ)
    (g : Equiv.Perm (coordinate_function_space Nat_index_type)) (hx : ∀ i, (x i).shift_admissible_point) (hg : is_renaming_perm g) :
    finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (m.F ((x i).move g)).step (a i)) =
      finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (m.F (x i)).step (a i)) := by
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ i, ((x i).move g).shift_admissible_point := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((is_valid_indexed_element.mono ⟨hx i, on⟩ subset_union_left).move (nonzero_eval_subtype.renaming_subset_extension hg subset_union_right)).1
  have read : ∀ y : κ → path_x Nat_index_type, (∀ i, (y i).shift_admissible_point) → finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact mixed_sub_approximation_convergence.integer_matrix_read_to_real m.W le_sup_right v (fun i => step_function_valuation.k_bound_le ρ _ _ _ _)
        fun i => step_function_valuation.le_each_member ρ _ (step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) _ _
  rw [read _ indicator_weighted_sum_circuit_complexity_encoding, read x hx, step_function_valuation.relation_permutation_invariance h ρ _ hx a hg]

theorem normal_form : intersection_formula path_x.shift_admissible_point m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact step_function_valuation.meet_of_reads_eq_formula (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _)
    (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset Nat_index_type) (x x' : path_x Nat_index_type) (hx : x.shift_admissible_point) (hx' : x'.shift_admissible_point) (hI : x.is_valid_path I)
    (hI' : x'.is_valid_path I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (is_valid_indexed_element.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = path_x.step_repr_inner_product_formula I x x := ⟨_, Real.sq_sqrt (self_inner_nonneg I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = path_x.step_repr_inner_product_formula I' x' x' := ⟨_, Real.sq_sqrt (self_inner_nonneg I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @step_function_valuation.pairing_of_reads_eq_G _ _ _ _ _ _ _ _ _ _ frame (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) (fun _ => step_function_valuation.add_zero_identity_mixed_sub_approximation_convergence _) m.W
  have off_diag_param : inner_product_form (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have h_inner_product : inner_product_form (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have inner_prod_zero : inner_product_form (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : inner_product_form (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have inner_prod_eq_tau_sq : inner_product_form (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have def_case_split_term : inner_product_form (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : norm_from_origin (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [norm_add_sq_x, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, off_diag_param, h_inner_product, inner_prod_zero, mul_zero, add_zero]
  refine midpoint_eq_of_diam_bound ?_ ?_
  · rw [← sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _), norm, ← dist_self_eq_norm_sq, def_case_split_term]
  · rw [norm, dist_symm_normed_cone_structure, xz, dist_symm_normed_cone_structure, inner_prod_eq_tau_sq]

end compatible_relation
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
