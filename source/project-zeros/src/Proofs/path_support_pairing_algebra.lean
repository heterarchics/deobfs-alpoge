module

public import Proofs.indexed_norm_and_extensions
import Proofs.tag_morphism_invariance
import Proofs.step_function_pairing_bounds
import Proofs.submodule_valuation_norm

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open normed_smul_metric_space
variable {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)}

theorem constant_is_step_function (I : Finset Nat_index_type) : is_valid_indexed_element I path_x.zero_2 := step_function_valuation.constant_is_step_function I

theorem is_valid_indexed_element.supported_smul {I : Finset Nat_index_type} {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) (y : ℝ) : is_valid_indexed_element I (supported_smul x y) :=
  step_function_valuation.step_function_shift_step_function_valuation h y

theorem is_valid_indexed_element.add {I I' : Finset Nat_index_type} {x x' : path_x Nat_index_type} (h : is_valid_indexed_element I x) (h' : is_valid_indexed_element I' x') :
    is_valid_indexed_element (I ∪ I') (x.add x') := step_function_valuation.step_function_add_union_I h h'

theorem is_valid_indexed_element.mono {I J : Finset Nat_index_type} {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) (left_kernel_of_one_minus_eps : I ⊆ J) : is_valid_indexed_element J x :=
  step_function_valuation.step_function_monotone_in_I h left_kernel_of_one_minus_eps

theorem is_valid_indexed_element.move {I : Finset Nat_index_type} {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) {g : Equiv.Perm (coordinate_function_space Nat_index_type)}
    (hg : Renaming g I) : is_valid_indexed_element I (x.move g) := step_function_valuation.step_function_rename_step_function_valuation_3 h hg

theorem add_zero_eq (x : path_x Nat_index_type) : x.add path_x.zero_2 = x ∧ path_x.zero_2.add x = x :=
  step_function_valuation.zero_path_is_additive_identity x

theorem smul_add_distributes (x x' : path_x Nat_index_type) (y : ℝ) : supported_smul (x.add x') y = (supported_smul x y).add (supported_smul x' y) :=
  step_function_valuation.smul_add_distributes x x' y

theorem is_valid_indexed_element.supported_self_pairing {I : Finset Nat_index_type} {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) : path_x.comparable_admissible_path_inner_product I x x :=
  step_function_valuation.implies_refl_public h.2

theorem self_inner_nonneg (I : Finset Nat_index_type) (x : path_x Nat_index_type) : 0 ≤ path_x.pairing_formula_via_coefficients I x x :=
  step_function_valuation.self_inner_nonneg I x

private theorem smul_zero_is_zero {J : Type} {x : J → path_x Nat_index_type} : ∀ j, supported_smul (x j) 0 = path_x.zero_2 :=
  fun _ => step_function_valuation.eval_zero_eq_default _

namespace rank_function_axioms
variable (h : rank_function_axioms r) (ρ : relation_data_indexed_norm_entropy_fiber r)
include h

private theorem make_val_from_sign_int {I : Finset Nat_index_type} {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) :
    gaussian_embedding_chernoff r (fun _ : Bool => supported_smul x) (fun _ => supported_smul x) fun _ _ => path_x.pairing_formula_via_coefficients I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.supported_self_pairing

theorem nonempty_type_exists : Nonempty (step_readability_data ρ) := by
  have h0 := make_val_from_sign_int h (constant_is_step_function ∅)
  obtain ⟨W⟩ := exists_b_join ρ.M _ _ le_sup_right
    (by rw [step_function_valuation.rel_U_zero_join_K_eq_one h0 smul_zero_is_zero smul_zero_is_zero ρ true]; simp)
  classical
  let F : path_x Nat_index_type → W.N.F := fun x => if hx : x.filtration_data_field_galois_approximation then
    step_function_structure_entropy_decomposition_determinant.intro_2 _ (step_function_valuation.read_rho_well_defined (make_val_from_sign_int h ⟨hx, hx.1.choose_spec⟩) smul_zero_is_zero smul_zero_is_zero W true) else 0
  exact ⟨⟨W, F, fun x hx b => by simp [F, hx]⟩⟩

variable {ρ} (m : step_readability_data ρ)

theorem top_val : m.W.N.top_val = 1 := step_function_valuation.sub_module_dim_one (make_val_from_sign_int h (constant_is_step_function ∅)) smul_zero_is_zero smul_zero_is_zero m.W true

theorem perm_invariant_sum {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → path_x Nat_index_type)
    (a : κ → ℝ) (g : Equiv.Perm (coordinate_function_space Nat_index_type)) (hx : ∀ i, (x i).filtration_data_field_galois_approximation) (hg : is_renaming_perm g) :
    finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (m.F ((x i).move g)).step (a i)) =
      finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (m.F (x i)).step (a i)) := by
  have hc : ∀ i, ((x i).move g).filtration_data_field_galois_approximation := fun i => by
    obtain ⟨I, hI⟩ := (hx i).1
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hg
    exact ((is_valid_indexed_element.mono ⟨hx i, hI⟩ subset_union_left).move
      (nonzero_eval_subtype.renaming_superset left_kernel_of_one_minus_eps subset_union_right)).1
  have read := fun y : κ → path_x Nat_index_type => mixed_sub_approximation_convergence.integer_matrix_read_rel_to_real m.W le_sup_right v
    (fun i => step_function_valuation.rho_K_lower_bound ρ _ (supported_smul (y i)) 0 (a i))
    (fun i => step_function_valuation.le_each_member ρ _ (step_function_valuation.eval_zero_eq_default (y i)) 0 (a i))
  simp only [m.step _ (hc _), m.step _ (hx _)]
  rw [read, read, step_function_valuation.relation_invariance_under_permutation h ρ _ hx a hg]

theorem normal_form_exists : intersection_formula path_x.filtration_data_field_galois_approximation m.F := by
  intro I x x' hx hx' hI p q s hp hq hs a b
  rw [m.step x hx, m.step x' hx']
  have hF := h.chain I (fun j => cond j x' x) (fun j => by cases j <;> assumption) hI
  exact step_function_valuation.meet_of_reads_eq hF smul_zero_is_zero smul_zero_is_zero m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset Nat_index_type) (x x' : path_x Nat_index_type) (hx : x.filtration_data_field_galois_approximation) (hx' : x'.filtration_data_field_galois_approximation) (hI : x.is_valid_path I)
    (hI' : x'.is_valid_path I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have hF := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hc : ∀ j, (![x, x', x.add x'] j).filtration_data_field_galois_approximation := by
    have := (is_valid_indexed_element.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
    intro j; fin_cases j <;> assumption
  have g := fun j j' p q s hp hq hs => step_function_valuation.pairing_of_reads_eq_G hF smul_zero_is_zero smul_zero_is_zero m.W (j := j) (j' := j')
    (p := p) (q := q) (s := s) hp hq hs (m.step _ (hc j)) (m.step _ (hc j'))
  have h0 := self_inner_nonneg I x
  have h1 := self_inner_nonneg I' x'
  have h2 := add_nonneg h0 h1
  set u := path_x.pairing_formula_via_coefficients I x x
  set w := path_x.pairing_formula_via_coefficients I' x' x'
  have off_diag_param : inner_product_form (m.F x) (m.F x) = u := g 0 0 (√u) (√u) 0 (by simp [h0]) (by simp [h0]) (by simp [h0])
  have indexed_scalar_family : inner_product_form (m.F x') (m.F x') = w := g 1 1 (√w) (√w) 0 (by simp [h1]) (by simp [h1])
    (by simp [h1])
  have image_of_X_in_quotient : inner_product_form (m.F x) (m.F x') = 0 := g 0 1 (√u) 0 (√w) (by simp [h0]) (by simp) (by simp [h1])
  have xz : inner_product_form (m.F x) (m.F (x.add x')) = u := g 0 2 (√u) (√u) (√w) (by simp [h0]) (by simp [h0])
    (by simp [h0, h1])
  have yz : inner_product_form (m.F x') (m.F (x.add x')) = w := g 1 2 (√w) (√w) (√u) (by simp [h1])
    (by simp [h1]) (by simp [h0, h1, add_comm])
  have off_diagonal_block : inner_product_form (m.F (x.add x')) (m.F (x.add x')) = u + w := g 2 2 (√(u + w)) (√(u + w)) 0
    (by simp [h2]) (by simp [h2]) (by simp [h2])
  have hb : norm_from_origin (m.F x ⊞₂ m.F x') ^ 2 = u + w := by
    rw [norm_sq_expansion, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, off_diag_param, indexed_scalar_family, image_of_X_in_quotient]; ring
  refine op_characterization ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 ?_) ?_
  · rw [hb, ← norm_sq_eq_sq_norm, off_diagonal_block]
  · rw [hb, inner_symm_normed_cone_structure _ (m.F x), inner_symm_normed_cone_structure _ (m.F x'), xz, yz]

end rank_function_axioms
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
