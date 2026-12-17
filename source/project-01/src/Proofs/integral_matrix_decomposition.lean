import Proofs.adelic_height_polynomial
set_option autoImplicit false

open Matrix
namespace ideal_saturation_main_theorems.K

namespace approximation_hypotheses_valuation_definitions
variable {K ι Λ R : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {κ : ι → Λ}

omit [DecidableEq ι] in
theorem banded_product_preserves_banded {a b : Matrix ι ι R} (p : partition_block κ a) (q : partition_block κ b) : partition_block κ (a * b) := fun i j h => Finset.sum_eq_zero fun l _ => by
  by_cases e : κ i = κ l
  · exact mul_eq_zero_of_right _ (q l j (e ▸ h))
  · exact mul_eq_zero_of_left (p i l e) _
omit [Fintype ι] in
theorem identity_matrix_integral : partition_block κ (1 : Matrix ι ι R) := fun _ _ h => one_apply_ne fun e => h (congrArg κ e)

theorem mod_index (i₀ : ι) (x : ι → R) (M : Matrix ι ι R) (i j : ι) :
    ((1 : Matrix ι ι R).updateCol i₀ x * M) i j = x i * M i₀ j + if i = i₀ then 0 else M i j := by
  rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), updateCol_self,
    Finset.sum_congr rfl fun l m => by rw [updateCol_ne (Finset.ne_of_mem_erase m), one_apply, ite_mul, one_mul, zero_mul]]
  simp

variable (O κ) in
def Q (g : Matrix ι ι K) : Prop := ∃ (k k' : Matrix ι ι O) (c : ι → K), partition_block κ k ∧ partition_block κ k' ∧ IsUnit k.det ∧ IsUnit k'.det ∧
  g = k.map O.subtype * diagonal c * k'.map O.subtype

theorem Q.mul {g : Matrix ι ι K} (h : Q O κ g) {a : Matrix ι ι O} (p : partition_block κ a) (u : IsUnit a.det) : Q O κ (a.map O.subtype * g) := by
  obtain ⟨k, k', c, b, b', v, v', rfl⟩ := h
  exact ⟨a * k, k', c, banded_product_preserves_banded p b, b', by rw [det_mul]; exact u.mul v, v', by simp only [Matrix.map_mul, mul_assoc]⟩
theorem Q.sqrt_eight_lambda_eta {g : Matrix ι ι K} (h : Q O κ gᵀ) : Q O κ g := by
  obtain ⟨k, k', c, b, b', v, v', e⟩ := h
  refine ⟨k'ᵀ, kᵀ, c, fun i j n => b' j i n.symm, fun i j n => b j i n.symm, by rwa [det_transpose], by rwa [det_transpose], ?_⟩
  rw [← transpose_transpose g, e, transpose_mul, transpose_mul, diagonal_transpose, transpose_map, transpose_map, mul_assoc]

theorem Q.mod_index {g : Matrix ι ι K} (b : partition_block κ g) {i₀ : ι} (z : g i₀ i₀ ≠ 0) (l : ∀ i, O.valuation (g i i₀) ≤ O.valuation (g i₀ i₀))
    (h : Q O κ (of fun i j => if i = i₀ then g i j else g i j - g i i₀ / g i₀ i₀ * g i₀ j)) : Q O κ g := by
  have m : ∀ i, g i i₀ / g i₀ i₀ ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 z)]; exact l i
  have := h.mul (a := (1 : Matrix ι ι O).updateCol i₀ fun i => ⟨_, m i⟩) (fun i j n => by
    rw [updateCol_apply]
    split_ifs with e
    · exact Subtype.ext (by simp [b i i₀ (e ▸ n)])
    · exact identity_matrix_integral i j n) (by
    rw [← cramer_apply, cramer_one]
    exact isUnit_iff_exists_inv.2 ⟨1, Subtype.ext (by simp [z])⟩)
  convert this
  ext i j
  rw [map_updateCol, Matrix.map_one _ (map_zero _) (map_one _), approximation_hypotheses_valuation_definitions.mod_index]
  by_cases e : i = i₀
  · simp [e, z]
  · simp [e]

theorem hensel_derivative_val_one_factorization (S : Finset ι) : ∀ g : Matrix ι ι K, partition_block κ g → (∀ i j, i ≠ j → i ∉ S ∨ j ∉ S → g i j = 0) → Q O κ g := by
  induction S using Finset.strongInduction with
  | H S ih =>
  have h_partition_block : ∀ g : Matrix ι ι K, partition_block κ g → (∀ i j, i ≠ j → i ∉ S ∨ j ∉ S → g i j = 0) → ∀ i₀ ∈ S, g i₀ i₀ ≠ 0 →
      (∀ i ∈ S, ∀ j ∈ S, O.valuation (g i j) ≤ O.valuation (g i₀ i₀)) → Q O κ g := fun g b o i₀ m z l => by
    have x : ∀ i j, κ i ≠ κ j → g i i₀ / g i₀ i₀ * g i₀ j = 0 := fun i j n => by
      by_cases e : κ i = κ i₀
      · rw [b i₀ j (e ▸ n), mul_zero]
      · rw [b i i₀ e, zero_div, zero_mul]
    refine Q.mod_index b z (fun i => ?_) (Q.sqrt_eight_lambda_eta (Q.mod_index (i₀ := i₀) (fun i j n => ?_) (by simpa using z) (fun j => ?_)
      (ih _ (Finset.erase_ssubset m) _ (fun i j n => ?_) fun i j n c => ?_)))
    · by_cases e : i ∈ S
      · exact l i e i₀ m
      · rw [o i i₀ (fun t => e (t ▸ m)) (.inl e), map_zero]; exact zero_le
    · simp [b j i n.symm, x j i n.symm]
    · by_cases e : j ∈ S
      · simpa using l i₀ m j e
      · simp [o i₀ j (fun t => e (t ▸ m)) (.inr e)]
    · by_cases e : i = i₀
      · subst e
        simp [b j i n.symm]
      · by_cases e' : j = i₀
        · simp [e, e', z]
        · simp [e, e', z, b j i n.symm, x j i n.symm]
    · by_cases e : i = i₀
      · subst e
        simp [n.symm, z]
      · by_cases e' : j = i₀
        · simp [e, e', z]
        · rcases c with c | c
          · have c' : i ∉ S := fun t => c (Finset.mem_erase.2 ⟨e, t⟩)
            simp [e, e', o j i n.symm (.inr c'), o i₀ i (Ne.symm e) (.inr c')]
          · have c' : j ∉ S := fun t => c (Finset.mem_erase.2 ⟨e', t⟩)
            simp [e, e', o j i n.symm (.inl c'), o j i₀ e' (.inl c')]
  intro g b o
  by_cases z : ∀ i ∈ S, ∀ j ∈ S, g i j = 0
  · refine ⟨1, 1, fun i => g i i, identity_matrix_integral, identity_matrix_integral, by simp, by simp, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]
    ext i j
    by_cases e : i = j
    · rw [e, diagonal_apply_eq]
    · rw [diagonal_apply_ne _ e]
      by_contra n
      exact n (z i (by_contra fun c => n (o i j e (.inl c))) j (by_contra fun c => n (o i j e (.inr c))))
  push Not at z
  obtain ⟨i, sigma_fst_is_nat_fn, j, three_p_pow_j_pos, n⟩ := z
  obtain ⟨⟨a, c⟩, m, l⟩ := (S ×ˢ S).exists_max_image (fun t => O.valuation (g t.1 t.2)) ⟨(i, j), Finset.mk_mem_product sigma_fst_is_nat_fn three_p_pow_j_pos⟩
  obtain ⟨upper_half_digit, relation_compose⟩ := Finset.mem_product.1 m
  have z : g a c ≠ 0 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 n).trans_le (l (i, j) (Finset.mk_mem_product sigma_fst_is_nat_fn three_p_pow_j_pos)))
  have k : κ a = κ c := by_contra fun n => z (b a c n)
  have k' : ∀ i, κ (Equiv.swap a c i) = κ i := Equiv.apply_swap_eq_self k
  have s' : ∀ i, (Equiv.swap a c i ∈ S) = (i ∈ S) := Equiv.apply_swap_eq_self (v := (· ∈ S)) (propext (iff_of_true upper_half_digit relation_compose))
  have fx : ∀ i ∉ S, Equiv.swap a c i = i := fun i h => Equiv.swap_apply_of_ne_of_ne (fun t => h (t ▸ upper_half_digit)) fun t => h (t ▸ relation_compose)
  have := (h_partition_block (g.submatrix (Equiv.swap a c) id) (fun i j n => b _ j (by rwa [k'])) (fun i j n c => o _ j (fun t => n (c.elim
    (fun c => (fx i c).symm.trans t) fun c => (Equiv.swap a _).injective (t.trans (fx j c).symm))) (by rwa [s'])) c relation_compose (by simpa using z) fun i sigma_fst_is_nat_fn j three_p_pow_j_pos => by
      simpa using l (Equiv.swap a c i, j) (Finset.mk_mem_product (by rwa [s']) three_p_pow_j_pos)).mul (a := (1 : Matrix ι ι O).submatrix (Equiv.swap a c) id)
    (fun i j n => identity_matrix_integral (κ := κ) _ j (by rwa [k'])) (by
      rw [det_permute, det_one, mul_one]
      exact (Units.isUnit _).map (Int.castRingHom O))
  convert this
  ext i j
  simp [mul_apply, one_apply, apply_ite]

end approximation_hypotheses_valuation_definitions

theorem matrix_valuation_subring_factorization_derivation_valuation_framework_3 : covering_interval_codimension_generators := fun _ _ _ _ _ _ _ _ g b =>
  approximation_hypotheses_valuation_definitions.hensel_derivative_val_one_factorization Finset.univ g b fun i j _ c => c.elim (absurd (Finset.mem_univ i)) (absurd (Finset.mem_univ j))

end ideal_saturation_main_theorems.K
