module

public import Proofs.step_filtration_swap

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def shift_join (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := singletons_iInf fun i : Fin n => s (N - i)

theorem shifted_submodule_membership {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (shift_join s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).submodule_of_sub := pi_sub_mem_iff _ x

theorem shifted_submodule_monotone {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    shift_join s n N ≤ shift_join s' n N' := pi_submodule_mono fun i => h i

theorem shifted_submodule_antitone_decreasing {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : shift_join s n (N + 1) ≤ shift_join s n N :=
  shifted_submodule_monotone fun _ => hs (by omega)

theorem ball_as_shifted_submodule (z : M.F) (R : ℕ) : reverse_window_sequence z R = shift_join (step_at_integer z) (2 * R) R := by
  simp only [reverse_window_sequence, shift_join, step_at_integer, Int.cast_sub, Int.cast_natCast]

theorem cons_embedding_eval {n : ℕ} (x : Fin n → M.W) :
    base_tag_true M.W (poly_shift_matrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [mulVec_apply_x, poly_shift_matrix]
  · simp [mulVec_apply_x, poly_shift_matrix, coeff_X_pow, Fin.val_inj]

theorem trunc_cast_le_explicit {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    base_tag_true M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  matrix_vecMul_of_selection_matrix (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem eval_index_apply {e : ℕ} (j : Fin e) (x : Fin e → M.W) : base_tag_true M.W (mv_polynomial_var_image K e j) x () = x j :=
  congrFun (matrix_vecMul_of_selection_matrix (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : integral_element_structure M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def submodule_map_by_matrix (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.truncation_submodule g n ⊓ shift_join s n N

theorem hilbert_sieve_le_sieve : submodule_map_by_matrix 𝔟 s g n N ≤ shift_join s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem cons_mem_hilbert_series_iff {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.truncation_submodule g (n + 1)).1 ↔ x ∈ (𝔟.truncation_submodule g n).1 := by
  rw [← cons_embedding_eval, ← mem_sub_comap, 𝔟.eval_X_pow_trunc hg]

theorem hilbert_sieve_succ_eq_map (h : s (N + 1) = ⊥) :
    submodule_map_by_matrix 𝔟 s g (n + 1) (N + 1) = (submodule_map_by_matrix 𝔟 s g n N).map (poly_shift_matrix (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, mem_bot_sub_unit_to_submodule_iff] using shifted_submodule_membership.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(cons_mem_hilbert_series_iff 𝔟 hg).1 (e.symm ▸ hy.1), shifted_submodule_membership.2 fun i => ?_⟩, (cons_embedding_eval _).trans e⟩
    rw [← idx]
    exact shifted_submodule_membership.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [cons_embedding_eval]
    refine ⟨(cons_mem_hilbert_series_iff 𝔟 hg).2 hx.1, shifted_submodule_membership.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact shifted_submodule_membership.1 hx.2 i

theorem hilbert_sieve_trunc_eq (h : s (N - n) = ⊤) :
    (submodule_map_by_matrix 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = submodule_map_by_matrix 𝔟 s g n N := by
  have e : shift_join s (n + 1) N = (shift_join s n N).reindex_T (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [mem_sub_comap, trunc_cast_le_explicit n.le_succ, shifted_submodule_membership, shifted_submodule_membership, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, mem_top_iff_x, and_true]
    rfl
  rw [submodule_map_by_matrix, e, sub_map_inf_comap, 𝔟.map_trunc_compatibility_filtration_winding_number_lattice_2 hg n.le_succ, submodule_map_by_matrix]

theorem hilbert_sieve_degree_succ_eq (h : s (N + 1) = ⊥) : finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 s g (n + 1) (N + 1)) = finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 s g n N) := by
  rw [hilbert_sieve_succ_eq_map 𝔟 s hg h, finite_strict_complete_distance.entropy_map_add_comap (poly_shift_matrix (X ^ 1) n (n + 1)) (submodule_map_by_matrix 𝔟 s g n N),
    companion_matrix_kernel_trivial (by simp) n 1 (by simp), inf_bot_eq, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero]

theorem hilbert_sieve_degree_trunc_add (h : s (N - n) = ⊤) : finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 s g (n + 1) N) = finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 s g n N) + 𝔟.rank_in_subset := by
  have ker : Sub.reindex_T (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ shift_join s (n + 1) N := fun x hx => by
    rw [mem_sub_comap, trunc_cast_le_explicit n.le_succ, mem_submodule_bot_iff] at hx
    refine shifted_submodule_membership.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, mem_top_iff_x]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := finite_strict_complete_distance.entropy_map_add_comap (trunc K n (n + 1)) (submodule_map_by_matrix 𝔟 s g (n + 1) N)
  have h₂ := finite_strict_complete_distance.entropy_map_add_comap (trunc K n (n + 1)) (𝔟.truncation_submodule g (n + 1))
  rw [hilbert_sieve_trunc_eq 𝔟 s hg h, submodule_map_by_matrix, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.map_trunc_compatibility_filtration_winding_number_lattice_2 hg n.le_succ, 𝔟.basis_map_formula hg, 𝔟.basis_map_formula hg] at h₂
  push_cast at h₂
  rw [submodule_map_by_matrix]
  linarith

theorem hilbert_sieve_degree_difference (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 s g (n + 1) N) - finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 s g (n + 1) (N + 1)) = 𝔟.rank_in_subset := by
  rw [hilbert_sieve_degree_succ_eq 𝔟 s hg h₀, hilbert_sieve_degree_trunc_add 𝔟 s hg h₁, add_sub_cancel_left]

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
