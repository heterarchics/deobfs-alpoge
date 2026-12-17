module

public import Proofs.bilinear_sum_valuation
public import Proofs.submodule_matrix_map
import Proofs.submodule_rank_invariance

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace step_data_invariance_submodule
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k k' : ℕ}

def approximation_step_frobenius_approximation_convergence (D : matrix_step_function_data_structure M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem step_from_data_monotone (D : matrix_step_function_data_structure M k) (v : Fin k) : Monotone (approximation_step_frobenius_approximation_convergence D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem membership_iff_all_components {D : matrix_step_function_data_structure M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.step_infimum_submodule e).1 ↔ ∀ v, x ∈ (submodule_map_by_matrix (D.g v) (approximation_step_frobenius_approximation_convergence D v) e).1 := finite_strict_complete_distance.mem_iinf_iff_forall

def update_R_field (D : matrix_step_function_data_structure M k) (R : Fin k → ℕ) (h : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v)) : matrix_step_function_data_structure M k := { D with R := R, int := h }

theorem data_eq_of_fields_eq {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem common_R_exists {N : finite_strict_complete_distance.{0} K} (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k) :
    ∃ R : Fin k → ℕ, (∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v)) ∧ ∀ v, is_step_function_matrix_step_filtration_foundations (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem succ_step_step_data_invariance_submodule {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (boolean_component_weight : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.step_infimum_submodule (e + 1) = (D.step_infimum_submodule e).map (bidiagonal_matrix (D.g v 0 0) (D.g v 0 1) e) := by
  have node : submodule_map_by_matrix (D'.g v) (approximation_step_frobenius_approximation_convergence D' v) (e + 1) =
      (submodule_map_by_matrix (D.g v) (approximation_step_frobenius_approximation_convergence D v) e).map (bidiagonal_matrix (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine submodule_map_recursion ?_ (fun j => ?_) e
    · simpa [approximation_step_frobenius_approximation_convergence, hz, boolean_component_weight] using (D.int v).2.2
    · simp [approximation_step_frobenius_approximation_convergence, hz, boolean_component_weight]
  have other : ∀ w ≠ v, (submodule_map_by_matrix (D'.g w) (approximation_step_frobenius_approximation_convergence D' w) (e + 1)).reindex_T (bidiagonal_matrix (D.g v 0 0) (D.g v 0 1) e) =
      submodule_map_by_matrix (D.g w) (approximation_step_frobenius_approximation_convergence D w) e := fun w h => by
    have : approximation_step_frobenius_approximation_convergence D' w = approximation_step_frobenius_approximation_convergence D w := funext fun j => by rw [approximation_step_frobenius_approximation_convergence, approximation_step_frobenius_approximation_convergence, hz, hw w h]
    rw [hg, this, general_pullback_invariance (D.det w) (D.reduced_matrix_construction h) (step_from_data_monotone D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (membership_iff_all_components.1 hx v)
    refine ⟨y, membership_iff_all_components.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (membership_iff_all_components.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine membership_iff_all_components.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, membership_iff_all_components.1 hy w, rfl⟩, (other w h).ge (membership_iff_all_components.1 hy w)]

variable [Infinite K]

theorem le_iff_b_le {D : matrix_step_function_data_structure M k} {e : ℕ} {𝔟 : integral_element_structure M} : D.make_bound_element e ≤ 𝔟 ↔ D.step_infimum_submodule e ≤ 𝔟.b e :=
  ⟨fun h => (D.single_lower_le_upper_bound le_rfl).trans (h e), D.lower_bound_implies_bound_le⟩

theorem congr_of_eq {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure M k'} {e : ℕ} (h : D'.step_infimum_submodule e = D.step_infimum_submodule e) : D'.make_bound_element e = D.make_bound_element e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [le_iff_b_le, le_iff_b_le, h]

private theorem step_a_invariant_under_R_increment {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (boolean_component_weight : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.total_rank_sum = D.total_rank_sum + 1) (a : ℝ) :
    D'.mk_step_function_data.step a = D.mk_step_function_data.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.make_bound_element (D'.top_index a) = D.make_bound_element (D.top_index a)
  obtain h | ⟨h, h'⟩ : D'.top_index a = D.top_index a + 1 ∨ D'.top_index a = 0 ∧ D.top_index a = 0 := by
    simp only [matrix_step_function_data_structure.top_index, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, le_iff_b_le, le_iff_b_le, succ_step_step_data_invariance_submodule hg hz boolean_component_weight hw, sub_map_le_iff_le_comap, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact congr_of_eq (Sub.submodule_eq_of_isEmpty _ _)

private theorem step_a_invariant_under_R_increase {D' : matrix_step_function_data_structure M k} (a : ℝ) (n : ℕ) : ∀ D : matrix_step_function_data_structure M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.total_rank_sum = D.total_rank_sum + n → D'.mk_step_function_data.step a = D.mk_step_function_data.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [data_eq_of_fields_eq hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := update_R_field D _ fun w => (D.int w).mono (up w)
    have sum : D₁.total_rank_sum = D.total_rank_sum + 1 := by simp [D₁, update_R_field, matrix_step_function_data_structure.total_rank_sum, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (step_a_invariant_under_R_increment (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, update_R_field]) (fun w h => by simp [D₁, update_R_field, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, update_R_field] using boolean_component_weight
    · simpa [D₁, update_R_field, h] using le w

theorem step_a_invariant_under_R_update (D : matrix_step_function_data_structure M k) (R : Fin k → ℕ) (h : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v)) (a : ℝ) :
    (update_R_field D R h).mk_step_function_data.step a = D.mk_step_function_data.step a := by
  have up : ∀ {D D' : matrix_step_function_data_structure M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.mk_step_function_data.step a = D.mk_step_function_data.step a :=
    fun hg hz le => step_a_invariant_under_R_increase a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := update_R_field D _ int) (D := update_R_field D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem invariant_under_R_update (D : matrix_step_function_data_structure M k) (R : Fin k → ℕ) (h : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v)) (p : K × K) :
    (update_R_field D R h).mk_step_function_data.support_pair p = D.mk_step_function_data.support_pair p :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => congrArg (integral_element_structure.support_pair · p) (step_a_invariant_under_R_update D R h a))

end step_data_invariance_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
