module
public import Proofs.step_function_subunit
public import Proofs.submodule_rank_reindex

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

theorem trunc_cast_identity (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    multiplicative_action_instance M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [mulVec_apply_x]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i, h⟩ fun j hj => ?_] <;> simp [trunc]
    exact fun e => absurd (Fin.ext e.symm) hj
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem cons_zero_shift_identity (q : ℕ) (x : Fin q → M.W) :
    multiplicative_action_instance M.W (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [mulVec_apply_x, poly_coeff_matrix_matrix_step_filtration_foundations, Polynomial.coeff_X_pow, Fin.val_eq_val]

namespace integral_element_structure
variable (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K}

def bounded_function_def (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  finite_strict_complete_distance.theta_log_map (M := M) (𝔟.cons_vector g q ⊓ singletons_iInf fun i : Fin q => X i)

theorem basis_zero_index (X : ℕ → M.Sub Unit) : 𝔟.bounded_function_def g 0 X = 0 := by
  rw [bounded_function_def, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty (_ ⊓ _) ⊤, finite_strict_complete_distance.rank_top_formula]
  simp

theorem basis_top_increment (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.bounded_function_def g (q + 1) X = 𝔟.bounded_function_def g q X + 𝔟.rank_in_subset := by
  have hD : (singletons_iInf fun i : Fin (q + 1) => X i) =
      (singletons_iInf fun i : Fin q => X i).preimage_2 (trunc K q (q + 1)) := by
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, pi_mem_iff_forall, pi_mem_iff_forall, Fin.forall_fin_succ']
    simp [trunc_cast_identity, h]
    rfl
  have left_kernel_of_one_minus_eps := finite_strict_complete_distance.rank_map_decomposition (trunc K q (q + 1)) (𝔟.cons_vector g (q + 1))
  rw [𝔟.map_trunc_compatibility_filtration_winding_number_lattice_3 hg q.le_succ, 𝔟.degree_of_group_action hg, 𝔟.degree_of_group_action hg] at left_kernel_of_one_minus_eps
  unfold bounded_function_def
  rw [hD, finite_strict_complete_distance.rank_map_decomposition (trunc K q (q + 1)) (𝔟.cons_vector g (q + 1) ⊓ _), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq,
    𝔟.map_trunc_compatibility_filtration_winding_number_lattice_3 hg q.le_succ, inf_assoc, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, inf_bot_eq]
  push_cast at left_kernel_of_one_minus_eps
  linarith

theorem basis_bot_shift (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.bounded_function_def g (q + 1) X = 𝔟.bounded_function_def g q fun i => X (i + 1) := by
  have hinj : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ 1 : K[X]) q (q + 1)) (⊥ : M.Sub (Fin (q + 1))) =
      ⊥ :=
    eq_bot_iff.2 fun x hx => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 <| funext fun i => by
      simpa only [cons_zero_shift_identity, Fin.cons_succ, Pi.zero_apply] using congrFun (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 hx) i.succ
  have hD : (singletons_iInf fun i : Fin q => X (i + 1)) =
      (singletons_iInf fun i : Fin (q + 1) => X i).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ 1 : K[X]) q (q + 1)) := by
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, pi_mem_iff_forall, pi_mem_iff_forall, cons_zero_shift_identity, Fin.forall_fin_succ]
    simp
    exact fun _ => (X 0).1.zero_mem
  have hle : (singletons_iInf fun i : Fin (q + 1) => X i) ≤
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ 1 : K[X]) q (q + 1)) ⊤ := fun y hy => by
    have h0 : (fun _ : Unit => y 0) = 0 := by simpa [h, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x] using (pi_mem_iff_forall _ _).1 hy 0
    replace h0 : y 0 = 0 := congrFun h0 ()
    exact ⟨Fin.tail y, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _, by rw [cons_zero_shift_identity, ← h0, Fin.cons_self_tail]⟩
  unfold bounded_function_def
  rw [hD, ← 𝔟.shift_index_identity hg q 1, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, ← finite_strict_complete_distance.rank_map_of_ker_trivial hinj,
    matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_eq_right.2 (inf_le_right.trans hle)]

theorem basis_top_linear_increment (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.bounded_function_def g (q + n) X = 𝔟.bounded_function_def g q X + n * 𝔟.rank_in_subset := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.basis_top_increment hg (h _ (by omega)), ih]
    push_cast
    ring

theorem basis_bot_linear_shift (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.bounded_function_def g (q + n) X = 𝔟.bounded_function_def g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, 𝔟.basis_bot_shift hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    simp only [add_assoc]

theorem basis_one_step (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.bounded_function_def g 1 X = finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set (matrix_to_pair g) ⊓ X 0) := by
  have hact (x : Fin 1 → M.W) : multiplicative_action_instance M.W (submodule_finite_support_basis K 1 0) x = fun _ => x 0 := by
    funext u
    simp [mulVec_apply_x, submodule_finite_support_basis]
  have hinj : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (submodule_finite_support_basis K 1 0) (⊥ : M.Sub Unit) = ⊥ := eq_bot_iff.2 fun x hx =>
    matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 (funext fun i => by
      simpa [hact, Subsingleton.elim i 0] using congrFun (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 hx) ())
  have hD : (singletons_iInf fun i : Fin 1 => X i) = (X 0).preimage_2 (submodule_finite_support_basis K 1 0) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => by simp [pi_mem_iff_forall, hact, Fin.forall_fin_one]
  unfold bounded_function_def
  rw [← finite_strict_complete_distance.rank_map_of_ker_trivial hinj, hD, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, 𝔟.map_one_action_eq hg]

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
