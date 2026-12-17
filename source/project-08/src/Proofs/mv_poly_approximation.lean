module
public import Proofs.valuation_structure_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open MvPolynomial

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} {J : Type}

private def weighted_sum_of_finsupp_heights_valuations_kahler (wt : J → M → ℤ) (β : J →₀ ℕ) : M → ℤ := β.sum fun j k => k • wt j

private theorem weighted_sum_additive_heights_valuations_kahler (wt : J → M → ℤ) (β β' : J →₀ ℕ) :
    weighted_sum_of_finsupp_heights_valuations_kahler wt (β + β') = weighted_sum_of_finsupp_heights_valuations_kahler wt β + weighted_sum_of_finsupp_heights_valuations_kahler wt β' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private theorem weighted_sum_zero_heights_valuations_kahler (wt : J → M → ℤ) : weighted_sum_of_finsupp_heights_valuations_kahler wt (0 : J →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

private inductive mv_poly_approximation_relation (S : subadditive_monotone_functional R M L) (wt : J → M → ℤ) :
    (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
  | term (α : M → ℤ) (ρ : ℝ) (l : ℕ) (β : J →₀ ℕ) (c : R) :
      c ∈ S.V (α + weighted_sum_of_finsupp_heights_valuations_kahler wt β) ρ l → mv_poly_approximation_relation S wt α ρ l (monomial β c)
  | add (α : M → ℤ) (ρ : ℝ) (l : ℕ) (a b : MvPolynomial J R) :
      mv_poly_approximation_relation S wt α ρ l a → mv_poly_approximation_relation S wt α ρ l b → mv_poly_approximation_relation S wt α ρ (l + 1) (a + b)
  | mono (α : M → ℤ) (ρ ρ' : ℝ) (l l' : ℕ) (a : MvPolynomial J R) :
      ρ ≤ ρ' → l ≤ l' → mv_poly_approximation_relation S wt α ρ l a → mv_poly_approximation_relation S wt α ρ' l' a

variable {S : subadditive_monotone_functional R M L} {wt : J → M → ℤ}

private theorem mv_poly_approximation_zero (α : M → ℤ) (ρ : ℝ) (l : ℕ) : mv_poly_approximation_relation S wt α ρ l 0 := by
  simpa using mv_poly_approximation_relation.term (S := S) (wt := wt) (α := α) ρ l 0 0 (S.zero_mem _ _ _)

private theorem mv_poly_approximation_neg {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : mv_poly_approximation_relation S wt α ρ l a) : mv_poly_approximation_relation S wt α ρ l (-a) := by
  induction h with
  | term ρ l β c hc =>
    rw [← map_neg]
    exact mv_poly_approximation_relation.term _ ρ l β (-c) (S.neg_mem _ _ _ _ hc)
  | add ρ l a b _ _ iha ihb =>
    rw [neg_add]
    exact mv_poly_approximation_relation.add _ ρ l _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact mv_poly_approximation_relation.mono _ ρ ρ' l l' _ hρ hl ih

private theorem valuation_mul_monomial {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a : MvPolynomial J R}
    {γ : J →₀ ℕ} {c : R} (h : mv_poly_approximation_relation S wt α ρ l a) (hc : c ∈ S.V (β + weighted_sum_of_finsupp_heights_valuations_kahler wt γ) ρ' l') :
    mv_poly_approximation_relation S wt (α + β) (ρ + ρ') (l + l') (a * monomial γ c) := by
  induction h with
  | term ρ l δ d hd =>
    rw [monomial_mul_monomial]
    refine mv_poly_approximation_relation.term _ _ _ _ _ ?_
    have hw : α + β + weighted_sum_of_finsupp_heights_valuations_kahler wt (δ + γ) = (α + weighted_sum_of_finsupp_heights_valuations_kahler wt δ) + (β + weighted_sum_of_finsupp_heights_valuations_kahler wt γ) := by
      rw [weighted_sum_additive_heights_valuations_kahler]; abel
    rw [hw]
    exact S.mul_mem _ _ _ _ _ _ _ _ hd hc
  | add ρ l a b _ _ iha ihb =>
    rw [add_mul, Nat.add_right_comm]
    exact mv_poly_approximation_relation.add _ _ _ _ _ iha ihb
  | mono ρ ρ₁ l l₁ a hρ hl _ ih =>
    exact mv_poly_approximation_relation.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem valuation_mul_heights_valuations_kahler_4 {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a b : MvPolynomial J R}
    (ha : mv_poly_approximation_relation S wt α ρ l a) (hb : mv_poly_approximation_relation S wt β ρ' l' b) :
    mv_poly_approximation_relation S wt (α + β) (ρ + ρ') (l + l') (a * b) := by
  induction hb with
  | term ρ' l' γ c hc => exact valuation_mul_monomial ha hc
  | add ρ' l' b₁ b₂ _ _ ih₁ ih₂ =>
    rw [mul_add, ← Nat.add_assoc]
    exact mv_poly_approximation_relation.add _ _ _ _ _ ih₁ ih₂
  | mono ρ' ρ₁ l' l₁ b hρ hl _ ih =>
    exact mv_poly_approximation_relation.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem valuation_coeff_heights_valuations_kahler {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : mv_poly_approximation_relation S wt α ρ l a) (β : J →₀ ℕ) : a.coeff β ∈ S.V (α + weighted_sum_of_finsupp_heights_valuations_kahler wt β) ρ l := by
  classical
  induction h with
  | term ρ l γ c hc =>
    rw [coeff_monomial]
    split_ifs with hγ
    · subst hγ; exact hc
    · exact S.zero_mem _ _ _
  | add ρ l a b _ _ iha ihb =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact S.add_mem _ _ _ _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact S.mono _ _ _ _ _ hρ hl ih

private theorem valuation_C_heights_valuations_kahler {α : M → ℤ} {ρ : ℝ} {l : ℕ} {c : R} (hc : c ∈ S.V α ρ l) :
    mv_poly_approximation_relation S wt α ρ l (C c) := by
  rw [C_apply]
  exact mv_poly_approximation_relation.term α ρ l 0 c (by rwa [weighted_sum_zero_heights_valuations_kahler, add_zero])

private def mv_polynomial_valuation_structure (S : subadditive_monotone_functional R M L) (wt : J → M → ℤ) : subadditive_monotone_functional (MvPolynomial J R) M L where
  V α ρ l := {a | mv_poly_approximation_relation S wt α ρ l a}
  mono α ρ ρ' l l' hρ hl a ha := mv_poly_approximation_relation.mono α ρ ρ' l l' a hρ hl ha
  zero_mem α ρ l := mv_poly_approximation_zero α ρ l
  one_mem := by
    rw [← C_1]
    exact valuation_C_heights_valuations_kahler S.one_mem
  neg_mem _ _ _ _ ha := mv_poly_approximation_neg ha
  add_mem α ρ l a b ha hb := mv_poly_approximation_relation.add α ρ l a b ha hb
  mul_mem _ _ _ _ _ _ _ _ ha hb := valuation_mul_heights_valuations_kahler_4 ha hb
  inv_mem j hj := by
    rw [MvPolynomial.algebraMap_apply]
    exact valuation_C_heights_valuations_kahler (S.inv_mem j hj)

private theorem mv_polynomial_valuation_iff {S : subadditive_monotone_functional R M L} {wt : J → M → ℤ} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    {a : MvPolynomial J R} : a ∈ (mv_polynomial_valuation_structure S wt).V α ρ l ↔ mv_poly_approximation_relation S wt α ρ l a :=
  Iff.rfl

theorem valuation_sum_det_implies_polynomial_extension_heights_valuations_kahler_3 : valuation_sum_det_implies_polynomial_extension_heights_valuations_kahler_2 := by
  intro global_height R M _ _ L S n J wt
  refine ⟨mv_polynomial_valuation_structure S wt, fun α ρ l a ha => valuation_C_heights_valuations_kahler ha, fun j => ?_, ?_,
    fun α ρ l H hH β => valuation_coeff_heights_valuations_kahler hH β⟩
  · refine mv_poly_approximation_relation.term _ _ _ _ _ ?_
    have hw : -wt j + weighted_sum_of_finsupp_heights_valuations_kahler wt (Finsupp.single j 1) = 0 := by
      simp [weighted_sum_of_finsupp_heights_valuations_kahler, Finsupp.sum_single_index]
    rw [hw]
    exact S.one_mem
  · intro α ρ l H hH hcard
    classical
    have hsum := (global_height (MvPolynomial J R) M L (mv_polynomial_valuation_structure S wt)).1 (J →₀ ℕ) H.support
      (fun β => monomial β (H.coeff β)) α ρ l n hcard
      (fun β _ => mv_polynomial_valuation_iff.2 (mv_poly_approximation_relation.term α ρ l β _ (hH β)))
    rwa [← H.as_sum] at hsum

end valuation_height_bounds_4.heights_valuations_kahler
