module
public import Proofs.step_filtration_swap

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def shift_join (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := singletons_iInf fun i : Fin n => s (N - i)

theorem mem_geometric_grid {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (shift_join s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).submodule_of_sub := pi_mem_iff_forall _ x

theorem shifted_submodule_monotone {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    shift_join s n N ≤ shift_join s' n N' := pi_map_mono fun i => h i

theorem shifted_submodule_antitone_decreasing {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : shift_join s n (N + 1) ≤ shift_join s n N :=
  shifted_submodule_monotone fun _ => hs (by omega)

theorem eq_double (z : M.F) (R : ℕ) : reverse_window_sequence z R = shift_join (step_at_integer z) (2 * R) R := by
  simp [reverse_window_sequence, shift_join, step_at_integer]

theorem cons_zero_shift_identity {n : ℕ} (x : Fin n → M.W) :
    base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  cases r using Fin.cases <;> simp [mulVec_apply_x, poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_succ', coeff_X_pow, Fin.val_inj]

theorem trunc_cast_identity {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    base_tag_true M.W (trunc K q q') x = fun i => x (Fin.castLE h i) := by
  funext i
  rw [mulVec_apply_x, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [trunc]
  · intro j _ hj
    simp [trunc, Fin.ext_iff] at hj ⊢
    omega
  · simp

theorem matrix_transform_commutes_with_pointwise_evaluation {e : ℕ} (j : Fin e) (x : Fin e → M.W) : base_tag_true M.W (crt_push_filter K e j) x () = x j := by
  simp [mulVec_apply_x, crt_push_filter, Fin.val_inj]

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : integral_element_structure M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def submodule_map_by_matrix (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.truncation_submodule g n ⊓ shift_join s n N

theorem hilbert_sieve_le_sieve : submodule_map_by_matrix 𝔟 s g n N ≤ shift_join s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem cons_zero_membership_equiv {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.truncation_submodule g (n + 1)).1 ↔ x ∈ (𝔟.truncation_submodule g n).1 := by
  rw [← 𝔟.shift_index_identity hg n 1, mem_preimage_iff_x, cons_zero_shift_identity]

theorem bottom_step_map_identity (h : s (N + 1) = ⊥) :
    submodule_map_by_matrix 𝔟 s g (n + 1) (N + 1) = (submodule_map_by_matrix 𝔟 s g n N).map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ 1) n (n + 1)) := by
  refine sub_ext_submodule_lattice_operations fun y => ?_
  simp only [submodule_map_by_matrix, mem_map_iff_exists, submodule_inf_membership, mem_geometric_grid, cons_zero_shift_identity]
  constructor
  · rintro ⟨hj, hw⟩
    have h' := hw 0
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, h] at h'
    have hy : y = Fin.cons 0 (Fin.tail y) := by
      rw [← show y 0 = 0 from congrFun (mem_bot_iff_x.1 h') ()]
      exact (Fin.cons_self_tail y).symm
    rw [hy] at hj
    exact ⟨Fin.tail y, ⟨(cons_zero_membership_equiv 𝔟 hg).1 hj, fun i => by simpa [Fin.tail] using hw i.succ⟩, hy.symm⟩
  · rintro ⟨x, ⟨hj, hw⟩, rfl⟩
    refine ⟨(cons_zero_membership_equiv 𝔟 hg).2 hj, Fin.cases (zero_mem _) fun j => ?_⟩
    simpa using hw j

theorem top_step_trunc_identity (h : s (N - n) = ⊤) :
    (submodule_map_by_matrix 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = submodule_map_by_matrix 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine sub_ext_submodule_lattice_operations fun y => ?_
  rw [mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [submodule_map_by_matrix, submodule_inf_membership, mem_geometric_grid] at hx ⊢
    rw [← 𝔟.map_trunc_compatibility_filtration_winding_number_lattice_3 hg ht, mem_map_iff_exists]
    refine ⟨⟨x, hx.1, rfl⟩, fun i => ?_⟩
    rw [trunc_cast_identity ht]
    exact hx.2 (Fin.castLE ht i)
  · intro hy
    rw [submodule_map_by_matrix, submodule_inf_membership, mem_geometric_grid, ← 𝔟.map_trunc_compatibility_filtration_winding_number_lattice_3 hg ht, mem_map_iff_exists] at hy
    obtain ⟨⟨x, hx, rfl⟩, hw⟩ := hy
    refine ⟨x, submodule_inf_membership.2 ⟨hx, mem_geometric_grid.2 fun i => ?_⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      have := hw j
      rwa [trunc_cast_identity ht] at this

theorem bottom_step_invariant (h : s (N + 1) = ⊥) : finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 s g (n + 1) (N + 1)) = finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 s g n N) :=
  by
  have hk : preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := by
    refine sub_ext_submodule_lattice_operations fun x => ?_
    simp only [mem_preimage_iff_x, mem_bot_iff_x, cons_zero_shift_identity]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [bottom_step_map_identity 𝔟 s hg h, finite_strict_complete_distance.rank_map_decomposition (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ 1) n (n + 1)) (submodule_map_by_matrix 𝔟 s g n N), hk, inf_bot_eq,
    finite_strict_complete_distance.rank_bot_zero, add_zero]

theorem top_step_invariant_increment (h : s (N - n) = ⊤) : finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 s g (n + 1) N) = finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 s g n N) + 𝔟.rank_in_subset :=
  by
  have ht := Nat.le_succ n
  have hw : preimage_2 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ shift_join s (n + 1) N := by
    intro x hx
    rw [mem_preimage_iff_x, mem_bot_iff_x, trunc_cast_identity ht] at hx
    refine mem_geometric_grid.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      rw [show x (Fin.castSucc j) = 0 from congrFun hx j]
      exact zero_mem _
  have e2 := finite_strict_complete_distance.rank_map_decomposition (trunc K n (n + 1)) (submodule_map_by_matrix 𝔟 s g (n + 1) N)
  have eval_rename_sum_inr_eq_aeval_map := finite_strict_complete_distance.rank_map_decomposition (trunc K n (n + 1)) (𝔟.truncation_submodule g (n + 1))
  rw [top_step_trunc_identity 𝔟 s hg h] at e2
  rw [𝔟.map_trunc_compatibility_filtration_winding_number_lattice_3 hg ht, 𝔟.degree_of_group_action hg, 𝔟.degree_of_group_action hg] at eval_rename_sum_inr_eq_aeval_map
  simp only [submodule_map_by_matrix, inf_assoc, inf_eq_right.2 hw] at e2 ⊢
  push_cast at eval_rename_sum_inr_eq_aeval_map
  linarith

theorem telescoping_step_equality (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 s g (n + 1) N) - finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 s g (n + 1) (N + 1)) = 𝔟.rank_in_subset := by
  rw [bottom_step_invariant 𝔟 s hg h₀, top_step_invariant_increment 𝔟 s hg h₁]
  ring

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
