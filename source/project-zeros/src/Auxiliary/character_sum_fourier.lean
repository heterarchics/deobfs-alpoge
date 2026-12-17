module
public import Auxiliary.indicator_negation_zero
public import Auxiliary.molin_kernel_orthogonality
public import Auxiliary.sorting_network

@[expose] public section

namespace cone_color_count
open Finset

variable {k : ℕ}
lemma main_inequality_decay (x y : bool_vec k) : ∑ t, molin_kernel_matrix ℝ k x t * molin_kernel_matrix ℝ k y t = of_submodule (x = y) * 2 ^ k := by
  rw [← orthogonality_relation_cone_color_count two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ => by rw [symmetric_cone_color_count_3 t y]; field_simp
lemma character_at_zero_cone_color_count (x : bool_vec k) : molin_kernel_matrix ℝ k 0 x = 1 := by
  simp [molin_kernel_matrix]
lemma fourier_inversion (f : bool_vec k → ℝ) : ∃ c : bool_vec k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v * ((2 ^ k)⁻¹ * molin_kernel_matrix ℝ k v ξ), by
    rw [sum_mul]; simp [symmetric_cone_color_count_3 _ 0, character_at_zero_cone_color_count], fun u => ?_⟩
  rw [← indicator_delta_right u f]
  simp only [← orthogonality_relation_cone_color_count (K := ℝ) two_ne_zero, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma conv (c : bool_vec k → ℝ) (g : bool_vec k) :
    ∑ u, (∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ u) * (∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * molin_kernel_matrix ℝ k ξ g := by
  have h ξ η : ∑ u, c ξ * molin_kernel_matrix ℝ k ξ u * (c η * (molin_kernel_matrix ℝ k η u * molin_kernel_matrix ℝ k η g)) =
      of_submodule (ξ = η) * (2 ^ k * (c ξ * c η * molin_kernel_matrix ℝ k η g)) := by
    rw [← mul_assoc, ← main_inequality_decay, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  simp only [sum_mul_sum, add_second_arg_cone_color_count]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ξ _ => by rw [sum_comm]; simp only [h, indicator_delta_left]; ring

lemma def_dense_subspace_set (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → bool_vec k, ∀ ξ ≠ 0,
    2 * ∑ p, molin_kernel_matrix ℝ k ξ (g p) ≤ 4 ^ a := by
  have e : Fin k ↪ Fin a × Fin a := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  have E : Fin (4 ^ a) ≃ bool_vec a × bool_vec a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (E p).1 (e s).1 * (E p).2 (e s).2, fun ξ hξ => ?_⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  let w : bool_vec a → bool_vec a := fun u j => ∑ i, u i * ∑ t, if e t = (i, j) then ξ t else 0
  let δ : bool_vec a := Pi.single (e s).1 1
  have hw u : w (u + δ) (e s).2 = w u (e s).2 + ξ s := by
    simp [w, δ, add_mul, sum_add_distrib, Pi.single_apply]
  have hg u v : molin_kernel_matrix ℝ k ξ (fun t => u (e t).1 * v (e t).2) = molin_kernel_matrix ℝ a (w u) v := by
    simp only [molin_kernel_matrix, w, mul_sum, sum_mul]
    rw [sum_comm, ← Fintype.sum_prod_type', sum_comm]
    simp [mul_ite, ite_mul, mul_comm, mul_left_comm]
  have hp u : of_submodule (w u = 0) + of_submodule (w (u + δ) = 0) ≤ (1 : ℝ) := by
    by_cases h0 : w u = 0 <;> by_cases h1 : w (u + δ) = 0 <;> simp [h0, h1]
    exact (hs (by simpa [h0, h1] using (hw u).symm)).elim
  have hS : 2 * ∑ u, (of_submodule (w u = 0) : ℝ) ≤ 2 ^ a := by
    have := Fintype.sum_equiv (Equiv.addRight δ) (fun u => (of_submodule (w (u + δ) = 0) : ℝ))
      (fun u => of_submodule (w u = 0)) fun _ => rfl
    calc _ = ∑ u, (of_submodule (w u = 0) + of_submodule (w (u + δ) = 0)) := by
          rw [sum_add_distrib, this]; ring
      _ ≤ ∑ _u : bool_vec a, 1 := sum_le_sum fun u _ => hp u
      _ = 2 ^ a := by simp
  rw [E.sum_comp fun q => molin_kernel_matrix ℝ k ξ fun t => q.1 (e t).1 * q.2 (e t).2, Fintype.sum_prod_type]
  have boolean_component_weight u : ∑ v, molin_kernel_matrix ℝ a (w u) v = of_submodule (w u = 0) * 2 ^ a := by simpa [character_at_zero_cone_color_count] using main_inequality_decay (w u) 0
  simp only [hg, boolean_component_weight, ← sum_mul]
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

end cone_color_count
