import Proofs.endomorphism_coeff_recurrence

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

theorem disjoint_sum.growth_bound_finset_sum (n : ℤ) (m : ℕ) : 6 * ∑ l ∈ Finset.range (m + 1),
    ((l : ℤ) + n * (neg_index_shift (m - l) - l + 1)) * (neg_index_shift (m - l) + n * (l - neg_index_shift (m - l) + 1)) =
      -(((m + 1) ^ 3 - (m + 1)) * quadratic_integer_function n) := by
  have gen : ∀ (a b : ℤ) (r : ℕ), 6 * ∑ l ∈ Finset.range r, ((l : ℤ) + a) * (l + b) =
      (r - 1) * r * (2 * r - 1) + 3 * (a + b) * r * (r - 1) + 6 * a * b * r := fun a b r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [Finset.sum_congr rfl (g := fun l : ℕ => ((l : ℤ) + -(n * m)) * (l + (n * (m + 2) - m - 1))) fun l hl => by
    rw [show neg_index_shift (m - l) = l - m - 1 by have := Finset.mem_range.1 hl; rw [neg_index_shift]; omega]
    ring, gen, quadratic_integer_function]
  push_cast
  ring

theorem witt_vector_cons : graded_commutator_scalar_identity_implication := by
  intro interleaved_element_construction co k A B _ _ _ Y s n T T' α α' hs h h'
  obtain ⟨D, N, b⟩ := h.convolution_identity_D
  obtain ⟨D', N', b'⟩ := h'.convolution_identity_D
  obtain ⟨E, M, hE⟩ : ∃ (E : Finset B) (M : ℕ), ∀ β (m : ℕ), β ∉ E ∨ M < m → ((m : k) ^ 3 - m) * α β (1 - m) = 0 ∧
      ((m : k) ^ 3 - m) * α' β (1 - m) = 0 ∧ (M < m → α β (1 - m) = 0 ∧ α' β (1 - m) = 0) := by
    refine ⟨(h.fin.toFinset ∪ h'.fin.toFinset).image Prod.fst, (h.fin.toFinset ∪ h'.fin.toFinset).sup Prod.snd + 2,
      fun β m c => ?_⟩
    rcases m with _ | _ | m
    · simp
    · simp
    have : (β, m) ∉ h.fin.toFinset ∪ h'.fin.toFinset := fun e => c.elim (· (Finset.mem_image_of_mem _ e)) fun c => by
      have := Finset.le_sup (f := Prod.snd) e
      omega
    rw [show (1 : ℤ) - (m + 1 + 1 : ℕ) = neg_index_shift m by rw [neg_index_shift]; omega]
    have z : α β (neg_index_shift m) = 0 ∧ α' β (neg_index_shift m) = 0 := by simpa using this
    simp [z]
  rw [(co k A B Y s T T' (D ∪ D' ∪ E) (N + N' + M) hs
    (((interleaved_element_construction k A B Y).2.2 _ _ _ b).1 _ _ (fun x hx => by simp [hx]) (by omega))
    (((interleaved_element_construction k A B Y).2.2 _ _ _ b').1 _ _ (fun x hx => by simp [hx]) (by omega))).2, determinant_wronskian_lattice_reduction_core,
    finsum_eq_sum_of_support_subset (s := (D ∪ D' ∪ E) ×ˢ Finset.range (M + 1)) _ fun x hx => by
      by_contra c
      obtain ⟨derivation_pair_in_closure, total_scale, -⟩ := hE x.1 x.2 (by simp at c; by_contra! e; exact absurd (c.2.2 e.1) (by omega))
      exact Function.mem_support.1 hx (by rw [mul_sub, ← mul_assoc, ← mul_assoc, derivation_pair_in_closure, total_scale]; simp), Finset.sum_product, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have := double_sum_reindexing_lattice_reduction_core (fun m => α' β (1 - m) * α β (1 + m) - α β (1 - m) * α' β (1 + m))
    (fun j l => ((((l : ℤ) + n * (neg_index_shift j - l + 1)) * (neg_index_shift j + n * (l - neg_index_shift j + 1)) : ℤ) : k)) (N + N' + M) M (by omega)
    fun m hm => by simp [(hE β m (Or.inr hm)).2.2 hm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_, this, Finset.sum_range_succ', mul_add,
    Finset.mul_sum, Finset.mul_sum]
  · simp only [Nat.cast_zero, zero_pow three_ne_zero, sub_self, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e := congrArg (Int.cast : ℤ → k) (disjoint_sum.growth_bound_finset_sum n m)
    rw [Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at e
    rw [← mul_assoc, e]
    push_cast
    ring
  · rw [h.entry, h.entry, h'.entry, h'.entry, show 1 - ((l : ℤ) - neg_index_shift j) = neg_index_shift j - l + 1 by ring, add_comm 1]
    push_cast
    ring

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
