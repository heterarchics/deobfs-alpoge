import Mathlib

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.aeval_quadratic_endomorphism

variable {L : Type} [Field L]

private noncomputable def row_add_scaled (t : L) : MvPolynomial (Fin 3) L :=
  C (t ^ 2) * X 0 + C t * X 1 + X 2

private noncomputable def aeval_endomorphism_x (t : L) : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i

private lemma aeval_on_variables (t : L) (i : Fin 3) :
    aeval_endomorphism_x t (X i) = if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i := by
  simp [aeval_endomorphism_x]

private lemma aeval_on_constants (t a : L) : aeval_endomorphism_x t (C a) = C a := by
  simp [aeval_endomorphism_x, algebraMap_eq]

private lemma aeval_kills_quadratic (t : L) : aeval_endomorphism_x t (row_add_scaled t) = 0 := by
  simp only [row_add_scaled, map_add, map_mul, aeval_on_constants, aeval_on_variables]
  simp

private lemma aeval_idempotent (t : L) (p : MvPolynomial (Fin 3) L) :
    aeval_endomorphism_x t (aeval_endomorphism_x t p) = aeval_endomorphism_x t p := by
  have h : (aeval_endomorphism_x t).comp (aeval_endomorphism_x t) = aeval_endomorphism_x t := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply]
    match i with
    | 0 => simp [aeval_on_variables]
    | 1 => simp [aeval_on_variables]
    | 2 => simp [aeval_on_variables]
  exact DFunLike.congr_fun h p

private lemma difference_in_ideal_span (t : L) (p : MvPolynomial (Fin 3) L) :
    p - aeval_endomorphism_x t p ∈ Ideal.span {row_add_scaled t} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : p + q - aeval_endomorphism_x t (p + q) = (p - aeval_endomorphism_x t p) + (q - aeval_endomorphism_x t q) := by
      rw [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : X i - aeval_endomorphism_x t (X i) ∈ Ideal.span {row_add_scaled t} := by
      match i with
      | 0 => simp [aeval_on_variables]
      | 1 => simp [aeval_on_variables]
      | 2 =>
        have e : X (2 : Fin 3) - aeval_endomorphism_x t (X 2) = row_add_scaled t := by
          rw [aeval_on_variables]; simp only [↓reduceIte, row_add_scaled]; ring
        rw [e]
        exact Ideal.mem_span_singleton_self _
    have e : p * X i - aeval_endomorphism_x t (p * X i) =
        (p - aeval_endomorphism_x t p) * X i + aeval_endomorphism_x t p * (X i - aeval_endomorphism_x t (X i)) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)

private lemma aeval_preserves_homogeneity_aeval_quadratic_endomorphism (t : L) {A : MvPolynomial (Fin 3) L} {m : ℕ}
    (hA : A.IsHomogeneous m) : (aeval_endomorphism_x t A).IsHomogeneous m := by
  have := hA.aeval (fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i) (n := 1)
    (fun i => by
      split_ifs
      · exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).neg
      · exact isHomogeneous_X _ _)
  simpa [aeval_endomorphism_x] using this

theorem ideal_membership_from_common_zero
    (hz : ∀ {a b : ℕ} {G H : MvPolynomial (Fin 3) L}, 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0)
    (hcop : ∀ {a b c : ℕ} {A B E : MvPolynomial (Fin 3) L}, A.IsHomogeneous a → B.IsHomogeneous b →
      E.IsHomogeneous c → 0 < c → A ≠ 0 →
      (∀ x, eval x A = 0 → eval x B = 0 → eval x E = 0 → x = 0) → IsRelPrime A B)
    {m : ℕ} (hm : 0 < m) {A B : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m)
    (hB : B.IsHomogeneous m) (t : L)
    (h : ∀ x, eval x (C (t ^ 2) * X 0 + C t * X 1 + X 2) = 0 → eval x A = 0 → eval x B = 0 → x = 0)
    {g : MvPolynomial (Fin 3) L} (hg : (C (t ^ 2) * X 0 + C t * X 1 + X 2) * g ∈ Ideal.span {A, B}) :
    g ∈ Ideal.span {A, B} := by
  have diophantine_approximation_height_bound_3 : (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L) = row_add_scaled t := rfl
  rw [diophantine_approximation_height_bound_3] at h hg
  have l_ne_one : (row_add_scaled t).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_X _ _)
  have h_last_bound : row_add_scaled t ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp [row_add_scaled] at this
  have h_frobenius_defect_eq : ∀ p, ∃ k, p = aeval_endomorphism_x t p + row_add_scaled t * k := by
    intro p
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (difference_in_ideal_span t p)
    exact ⟨k, by rw [← hk]; ring⟩
  have heval : ∀ p x, eval x (row_add_scaled t) = 0 → eval x p = eval x (aeval_endomorphism_x t p) := by
    intro p x hx
    obtain ⟨k, hk⟩ := h_frobenius_defect_eq p
    conv_lhs => rw [hk]
    simp [hx]
  have aeval_ne_zero_10 : aeval_endomorphism_x t A ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxB⟩ := hz one_pos hm l_ne_one hB
    exact hx (h x hxl (by rw [heval A x hxl, h0, map_zero]) hxB)
  have aeval_ne_zero_5 : aeval_endomorphism_x t B ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxA⟩ := hz one_pos hm l_ne_one hA
    exact hx (h x hxl hxA (by rw [heval B x hxl, h0, map_zero]))
  have hrel : IsRelPrime (aeval_endomorphism_x t A) (aeval_endomorphism_x t B) :=
    hcop (aeval_preserves_homogeneity_aeval_quadratic_endomorphism t hA) (aeval_preserves_homogeneity_aeval_quadratic_endomorphism t hB) l_ne_one one_pos aeval_ne_zero_10
      (fun x hxA hxB hxl => h x hxl (by rw [heval A x hxl, hxA]) (by rw [heval B x hxl, hxB]))
  obtain ⟨exponential_size_bound, product_le_exponential, hb⟩ := Ideal.mem_span_pair.mp hg
  have hσ : aeval_endomorphism_x t exponential_size_bound * aeval_endomorphism_x t A + aeval_endomorphism_x t product_le_exponential * aeval_endomorphism_x t B = 0 := by
    have := congrArg (aeval_endomorphism_x t) hb
    rwa [map_add, map_mul, map_mul, map_mul, aeval_kills_quadratic, zero_mul] at this
  obtain ⟨c0, hc0⟩ := hrel.symm.dvd_of_dvd_mul_right
    (⟨-aeval_endomorphism_x t product_le_exponential, by linear_combination hσ⟩ : aeval_endomorphism_x t B ∣ aeval_endomorphism_x t exponential_size_bound * aeval_endomorphism_x t A)
  have hb1 : aeval_endomorphism_x t exponential_size_bound = aeval_endomorphism_x t B * aeval_endomorphism_x t c0 := by
    have := congrArg (aeval_endomorphism_x t) hc0
    rwa [aeval_idempotent, map_mul, aeval_idempotent] at this
  have hb2 : aeval_endomorphism_x t product_le_exponential = -(aeval_endomorphism_x t c0 * aeval_endomorphism_x t A) := by
    have e : aeval_endomorphism_x t B * (aeval_endomorphism_x t product_le_exponential + aeval_endomorphism_x t c0 * aeval_endomorphism_x t A) = 0 := by
      rw [hb1] at hσ; linear_combination hσ
    linear_combination (mul_eq_zero.mp e).resolve_left aeval_ne_zero_5
  have hc : aeval_endomorphism_x t (aeval_endomorphism_x t c0) = aeval_endomorphism_x t c0 := aeval_idempotent t c0
  have hu : aeval_endomorphism_x t (exponential_size_bound - aeval_endomorphism_x t c0 * B) = 0 := by
    rw [map_sub, map_mul, hc, hb1]; ring
  have frame_derivative_formula : aeval_endomorphism_x t (product_le_exponential + aeval_endomorphism_x t c0 * A) = 0 := by
    rw [map_add, map_mul, hc, hb2]; ring
  obtain ⟨u, hu'⟩ := h_frobenius_defect_eq (exponential_size_bound - aeval_endomorphism_x t c0 * B)
  obtain ⟨v, hv'⟩ := h_frobenius_defect_eq (product_le_exponential + aeval_endomorphism_x t c0 * A)
  rw [hu, zero_add] at hu'
  rw [frame_derivative_formula, zero_add] at hv'
  have hg' : row_add_scaled t * g = row_add_scaled t * (u * A + v * B) := by
    rw [← hb]
    linear_combination A * hu' + B * hv'
  rw [mul_left_cancel₀ h_last_bound hg']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.aeval_quadratic_endomorphism
