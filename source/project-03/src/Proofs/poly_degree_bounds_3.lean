module

public import Proofs.derivation_localization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
namespace degree_constraint_predicates

open Polynomial omega_dual_trace alg_hom_evaluation derivation_localization_and_maximal_ideal

section tendsto_cubic_bound

variable {L : Type} [Field L]

def tendsto_cubic_bound (c : L[X]) (d N : ℕ) : Prop := c = 0 ∨ c.natDegree + d ≤ N

theorem degree_le_or_zero_zero_poly (d N : ℕ) : tendsto_cubic_bound (0 : L[X]) d N := Or.inl rfl

theorem tendsto_cubic_bound.mono {c : L[X]} {d d' N N' : ℕ} (h : tendsto_cubic_bound c d N) (hd : d' ≤ d) (hN : N ≤ N') : tendsto_cubic_bound c d' N' :=
  h.imp id fun h => by omega

theorem tendsto_cubic_bound.add {a b : L[X]} {d N : ℕ} (ha : tendsto_cubic_bound a d N) (hb : tendsto_cubic_bound b d N) : tendsto_cubic_bound (a + b) d N := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right
  have := (natDegree_add_le a b).trans (max_le (Nat.le_sub_of_add_le ha) (Nat.le_sub_of_add_le hb))
  omega

theorem tendsto_cubic_bound.int_neg_primrec {a : L[X]} {d N : ℕ} (ha : tendsto_cubic_bound a d N) : tendsto_cubic_bound (-a) d N := by
  rcases ha with rfl | ha
  · simp [degree_le_or_zero_zero_poly]
  · exact Or.inr (by rwa [natDegree_neg])

theorem tendsto_cubic_bound.sub_2 {a b : L[X]} {d N : ℕ} (ha : tendsto_cubic_bound a d N) (hb : tendsto_cubic_bound b d N) : tendsto_cubic_bound (a - b) d N := by
  rw [sub_eq_add_neg]; exact ha.add hb.int_neg_primrec

theorem tendsto_cubic_bound.finsum_x {α : Type} (s : Finset α) (f : α → L[X]) {d N : ℕ} (h : ∀ i ∈ s, tendsto_cubic_bound (f i) d N) :
    tendsto_cubic_bound (∑ i ∈ s, f i) d N :=
  Finset.sum_induction _ (fun c => tendsto_cubic_bound c d N) (fun _ _ => tendsto_cubic_bound.add) (degree_le_or_zero_zero_poly d N) h

theorem tendsto_cubic_bound.le_mul_left_mono {c : L[X]} {d N : ℕ} (Q : L[X]) (h : tendsto_cubic_bound c d N) : tendsto_cubic_bound (Q * c) d (Q.natDegree + N) := by
  rcases h with rfl | h
  · simp [degree_le_or_zero_zero_poly]
  · exact Or.inr (by have := natDegree_mul_le (p := Q) (q := c); omega)

theorem tendsto_cubic_bound.mul {a b : L[X]} {d₁ d₂ N₁ N₂ d : ℕ} (ha : tendsto_cubic_bound a d₁ N₁) (hb : tendsto_cubic_bound b d₂ N₂) (r : L[X])
    (hr : r = 0 ∨ r.natDegree + d ≤ d₁ + d₂) : tendsto_cubic_bound (a * b * r) d (N₁ + N₂) := by
  rcases ha with rfl | ha
  · simp [degree_le_or_zero_zero_poly]
  rcases hb with rfl | hb
  · simp [degree_le_or_zero_zero_poly]
  rcases hr with rfl | hr
  · simp [degree_le_or_zero_zero_poly]
  right
  have h1 := natDegree_mul_le (p := a * b) (q := r)
  have h2 := natDegree_mul_le (p := a) (q := b)
  omega

theorem tendsto_cubic_bound.cancel_mul {c Q : L[X]} {d N : ℕ} (hQ : Q ≠ 0) (h : tendsto_cubic_bound (Q * c) d (Q.natDegree + N)) :
    tendsto_cubic_bound c d N := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact degree_le_or_zero_zero_poly d N
  rcases h with h | h
  · exact absurd h (mul_ne_zero hQ hc)
  · rw [natDegree_mul hQ hc] at h
    exact Or.inr (by omega)

end tendsto_cubic_bound

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)

theorem bilinear_degree_constraint_predicates {a b : Fin (𝓑.m + 1) → P.L[X]} {N N' : ℕ} (ha : ∀ l, tendsto_cubic_bound (a l) (𝓑.d l) N)
    (hb : ∀ l, tendsto_cubic_bound (b l) (𝓑.d l) N') (c : Fin (𝓑.m + 1)) : tendsto_cubic_bound (bilinear_product_poly 𝓑 a b c) (𝓑.d c) (N + N') := by
  refine tendsto_cubic_bound.finsum_x _ _ fun l _ => tendsto_cubic_bound.finsum_x _ _ fun l' _ => tendsto_cubic_bound.mul (ha l) (hb l') _ ?_
  by_cases h : 𝓑.table l l' c = 0
  · left; simp [h]
  · right
    rw [natDegree_map_eq_of_injective (algebraMap k P.L).injective]
    exact 𝓑.hermite_degree_bound l l' c h

def subalgebra_2 : Subalgebra P.L Y.E where
  carrier := {f | ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, tendsto_cubic_bound (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = lifted_linear_combination 𝓑 Y.y c}
  mul_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', bilinear_product_poly 𝓑 c c', fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']; exact bilinear_degree_constraint_predicates hc hc' l
    · rw [← eval_single_mul, ← hf, ← hg, map_mul]; ring
  add_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', fun l => Q' * c l + Q * c' l, fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']
      exact (((hc l).le_mul_left_mono Q').add (((hc' l).le_mul_left_mono Q).mono le_rfl (by omega))).mono le_rfl (by omega)
    · rw [show (fun l => Q' * c l + Q * c' l) = (fun l => Q' * c l) + (fun l => Q * c' l) from rfl, construction_additive,
        mul_compat_derivation_localization_and_maximal_ideal, mul_compat_derivation_localization_and_maximal_ideal, ← hf, ← hg, map_mul]
      ring
  algebraMap_mem' c := ⟨1, one_ne_zero, fun l => if l = 0 then C c else 0, fun l => by
      by_cases h : l = 0
      · subst h; right; simp [𝓑.d_zero]
      · left; simp [h],
    by rw [eval_single_const_eq_algebraMap, map_one, one_mul]⟩

theorem mem_iff_degree_constraint_predicates {f : Y.E} : f ∈ subalgebra_2 Y ↔ ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, tendsto_cubic_bound (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = lifted_linear_combination 𝓑 Y.y c := Iff.rfl

theorem pderivation_preserves (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) {f : Y.E} (hf : f ∈ subalgebra_2 Y) : Y.pd j f ∈ subalgebra_2 Y := by
  obtain ⟨Q, hQ, c, hc, hf⟩ := hf
  refine ⟨Q * Q, mul_ne_zero hQ hQ, fun l => Q * apply_derivation_to_poly (P.pd j) (c l) - apply_derivation_to_poly (P.pd j) Q * c l,
    fun l => ?_, ?_⟩
  · rw [natDegree_mul hQ hQ]
    refine tendsto_cubic_bound.sub_2 (tendsto_cubic_bound.le_mul_left_mono Q ?_) (((hc l).le_mul_left_mono _).mono le_rfl ?_)
    · rcases hc l with h | h
      · left; rw [h]; ext n; simp [apply_derivation_coeff]
      · right; have := apply_derivation_degree_le (P.pd j) (c l); omega
    · have := apply_derivation_degree_le (P.pd j) Q; omega
  · have e := congrArg (Y.pd j) hf
    rw [Derivation.leibniz, pd_commutes_with_vmap, pd_aeval_in_span, smul_eq_mul, smul_eq_mul] at e
    rw [show (fun l => Q * apply_derivation_to_poly (P.pd j) (c l) - apply_derivation_to_poly (P.pd j) Q * c l) =
      (fun l => Q * apply_derivation_to_poly (P.pd j) (c l)) - (fun l => apply_derivation_to_poly (P.pd j) Q * c l) from rfl, eval_single_sub,
      mul_compat_derivation_localization_and_maximal_ideal, mul_compat_derivation_localization_and_maximal_ideal, ← e, ← hf, map_mul]
    ring

end degree_constraint_predicates
end valuation_height_bounds_3.heights_valuations_kahler
