module
public import Auxiliary.false_prop_cast_zero
public import Auxiliary.walsh_orthonormality
public import Auxiliary.sorting_network

@[expose] public section

namespace cone_color_count
open Finset

variable {k : ℕ}
lemma greedy_orthogonal_outside (x y : bool_vec k) : ∑ t, molin_kernel_matrix ℝ k x t * molin_kernel_matrix ℝ k y t = is_unit_of_is_unit_submodule (x = y) * 2 ^ k := by
  rw [← waself_orthonormality two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [symmetric_cone_color_count_2 t]; field_simp
lemma character_at_zero_eq_one (x : bool_vec k) : molin_kernel_matrix ℝ k 0 x = 1 := by simp [molin_kernel_matrix]
lemma step_5a17_reduction (f : bool_vec k → ℝ) : ∃ c : bool_vec k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * molin_kernel_matrix ℝ k ξ v, by simp [character_at_zero_eq_one, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, symmetric_cone_color_count_2 _ u]
  rw [← sum_ite_eq_right u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [symmetric_cone_color_count_2 _ v, greedy_orthogonal_outside]; field_simp
lemma conv (c : bool_vec k → ℝ) (g : bool_vec k) :
    ∑ u, (∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ u) * (∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * molin_kernel_matrix ℝ k ξ g := by
  simp only [sum_mul_sum, additive_second_arg]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => is_unit_of_is_unit_submodule (ξ = η) * (2 ^ k * (c ξ * c η * molin_kernel_matrix ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← greedy_orthogonal_outside, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sum_ite_eq_left, sq]

lemma coeff_invert_map (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → bool_vec k, ∀ ξ ≠ 0,
    2 * ∑ p, molin_kernel_matrix ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ bool_vec a × bool_vec a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : bool_vec a → bool_vec a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => molin_kernel_matrix ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => is_unit_of_is_unit_submodule (w u = 0) * 2 ^ a) fun u _ => by
      rw [← greedy_orthogonal_outside]
      refine sum_congr rfl fun v _ => ?_
      simp only [character_at_zero_eq_one, mul_one]
      simp only [molin_kernel_matrix, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [indicator_of_false (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [indicator_of_false h0, prop_to_field_indicator_unfold]; split_ifs <;> simp

end cone_color_count
