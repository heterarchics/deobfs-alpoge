module

public import Proofs.step_function_energy_density
public import Proofs.submodule_rank_invariance

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

theorem trunc_cast_le_explicit (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    base_tag_true M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [mulVec_apply_x]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem cons_embedding_eval (q : ℕ) (x : Fin q → M.W) :
    base_tag_true M.W (poly_shift_matrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [mulVec_apply_x]
  simp only [poly_shift_matrix, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace integral_element_structure
variable (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K}

def bounded_function_def (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.truncation_submodule g q ⊓ singletons_iInf fun i : Fin q => X i)

theorem bounded_function_zero_eq_zero (X : ℕ → M.Sub Unit) : 𝔟.bounded_function_def g 0 X = 0 := by
  rw [bounded_function_def, submodule_eq_of_isEmpty (_ ⊓ _) ⊥, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]

theorem bounded_function_top_step (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.bounded_function_def g (q + 1) X = 𝔟.bounded_function_def g q X + 𝔟.rank_in_subset := by
  have pre : (singletons_iInf fun i : Fin (q + 1) => X i) = (singletons_iInf fun i : Fin q => X i).reindex_T (trunc K q (q + 1)) := by
    refine sub_ext_iff_mem fun x => ?_
    simp only [Sub.mem_sub_comap, pi_sub_mem_iff, trunc_cast_le_explicit, Fin.forall_fin_succ', Fin.val_last, h, Sub.top_sub_contains_all, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have fueter_polya_integer_implies_full := finite_strict_complete_distance.entropy_map_add_comap (trunc K q (q + 1)) (𝔟.truncation_submodule g (q + 1))
  rw [𝔟.map_trunc_compatibility_filtration_winding_number_lattice_2 hg q.le_succ, 𝔟.basis_map_formula hg, 𝔟.basis_map_formula hg] at fueter_polya_integer_implies_full
  rw [bounded_function_def, bounded_function_def, finite_strict_complete_distance.entropy_map_add_comap (trunc K q (q + 1)), pre, sub_map_inf_comap, 𝔟.map_trunc_compatibility_filtration_winding_number_lattice_2 hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.sub_comap_mono _ bot_le)]
  push_cast at fueter_polya_integer_implies_full
  linarith

theorem bounded_function_bot_shift (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.bounded_function_def g (q + 1) X = 𝔟.bounded_function_def g q fun i => X (i + 1) := by
  rw [bounded_function_def, bounded_function_def, ← finite_strict_complete_distance.rank_map_eq_rank_of_ker_trivial (companion_matrix_kernel_trivial (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.eval_X_pow_trunc hg q 1, inf_comm (Sub.reindex_T _ _), sub_map_inf_comap, inf_comm]
  congr 2
  refine sub_ext_iff_mem fun x => ?_
  simp only [Sub.mem_sub_map, pi_sub_mem_iff, cons_embedding_eval, Fin.forall_fin_succ, Fin.val_zero, h, Sub.mem_submodule_bot_iff, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem bounded_function_full_tail (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.bounded_function_def g (q + n) X = 𝔟.bounded_function_def g q X + n * 𝔟.rank_in_subset := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.bounded_function_top_step hg (h _ (by omega)), ih]; push_cast; ring

theorem bounded_function_trivial_prefix (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.bounded_function_def g (q + n) X = 𝔟.bounded_function_def g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.bounded_function_bot_shift hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem bounded_function_one_step (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.bounded_function_def g 1 X = finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.ef (matrix_to_pair g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, base_tag_true M.W (mv_polynomial_var_image K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [mulVec_apply_x, mv_polynomial_var_image]
  have ker : matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (mv_polynomial_var_image K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.mem_sub_comap, co] at hx
    exact Sub.mem_submodule_bot_iff.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.mem_submodule_bot_iff.1 hx) ())
  rw [bounded_function_def, ← finite_strict_complete_distance.rank_map_eq_rank_of_ker_trivial ker, ← 𝔟.basis_map_one_eq hg, ← sub_map_inf_comap]
  congr 3
  exact sub_ext_iff_mem fun x => by simp [pi_sub_mem_iff, co]

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
