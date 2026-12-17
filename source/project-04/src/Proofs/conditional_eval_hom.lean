import Proofs.poly_coefficient_norms
import Proofs.diophantine_approx_bound_3

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds.conditional_aeval_evaluation

open MvPolynomial NumberField Height diophantine_approximation_height_bounds V.algebraic_independence_bounding Module Classical

variable {K : Type} [Field K] {M : ℕ} (x : Fin (M + 1) → K)

def conditional_value {R : Type} [One R] (y : Fin (M + 1) → R) (b : Fin (M + 1)) : R := if x b = 0 then 1 else y b

def power_product_in : MvPolynomial (Fin (M + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (M + 1)) ℤ :=
  aeval fun b => if x b = 0 then 0 else X b

variable {x}

theorem conditional_value_active_case {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b ≠ 0) : conditional_value x y b = y b :=
  if_neg h

theorem at_zero_index {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b = 0) : conditional_value x y b = 1 :=
  if_pos h

theorem x_x_nonzero (b : Fin (M + 1)) : conditional_value x x b ≠ 0 := by
  unfold conditional_value
  split_ifs with h
  exacts [one_ne_zero, h]

theorem exists_coefficient (hx : x 0 = 1) (b : Fin (M + 1)) :
    ∃ c, x c ≠ 0 ∧ ∀ (R : Type) [One R] (y : Fin (M + 1) → R), y 0 = 1 → conditional_value x y b = y c := by
  by_cases h : x b = 0
  · exact ⟨0, hx ▸ one_ne_zero, fun _ _ y hy => (at_zero_index y h).trans hy.symm⟩
  · exact ⟨b, h, fun _ _ y _ => conditional_value_active_case y h⟩

theorem aeval_eq_aeval_conditional_aeval_evaluation_2 {R : Type} [CommRing R] {y z : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (hz : ∀ b, x b ≠ 0 → z b = y b) (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval z (power_product_in x p) = aeval y p := by
  rw [power_product_in, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext b
  split_ifs with hb
  · rw [map_zero, h b hb]
  · rw [aeval_X, hz b hb]

theorem aeval_eq_aeval_conditional_aeval_evaluation_3 {R : Type} [CommRing R] {y : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval (conditional_value x y) (power_product_in x p) = aeval y p :=
  aeval_eq_aeval_conditional_aeval_evaluation_2 h (fun _ hb => conditional_value_active_case y hb) p

theorem preserves_homogeneity_conditional_aeval_evaluation {p : MvPolynomial (Fin (M + 1)) ℤ} {e : ℕ} (h : p.IsHomogeneous e) :
    (power_product_in x p).IsHomogeneous e := by
  have := h.aeval (n := 1) (fun b => if x b = 0 then (0 : MvPolynomial (Fin (M + 1)) ℤ) else X b) fun b => by
    split_ifs
    exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  rwa [one_mul] at this

theorem bounded_on_compact_set {p : MvPolynomial (Fin (M + 1)) ℤ} {g : ℕ} (h : main_estimates_and_descent g p) : main_estimates_and_descent (g + g * 1) (power_product_in x p) :=
  (bounded_poly_closure_properties_holds _ _ g 1 p 0).2.2.2.2.2.2.2.2.2.2.2.1 h _ fun b => by
    split_ifs
    exacts [(bounded_poly_closure_properties_holds _ Unit 1 1 0 0).2.1, (bounded_poly_closure_properties_holds _ Unit 1 1 0 0).2.2.1 b]

variable {F : Type} [Field F] {y : Fin (M + 1) → F}

theorem implies_zero_preservation (h : val_in_adjoin x y) (b : Fin (M + 1)) (hb : x b = 0) : y b = 0 := by
  simpa using h (X b) (by simpa using hb)

theorem preserves_unit (h : val_in_adjoin x y) (hx : x 0 = 1) : y 0 = 1 := by
  have := h (X 0 - 1) (by simp [hx])
  simpa [sub_eq_zero] using this

theorem evaluation_ratio_identity (h : val_in_adjoin x y) : val_in_adjoin (conditional_value x x) (conditional_value x y) := fun f hf => by
  have key : ∀ (R : Type) [CommRing R] (z : Fin (M + 1) → R),
      aeval z (aeval (conditional_value x (X : _ → MvPolynomial (Fin (M + 1)) ℤ)) f) = aeval (conditional_value x z) f := fun R _ z => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext b
    unfold conditional_value
    split_ifs <;> simp
  rw [← key] at hf ⊢
  exact h _ hf

theorem logHeight_eq_logHeight [NumberField F] (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) :
    logHeight (conditional_value x y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : conditional_value x y = y ∘ fun b => if x b = 0 then 0 else b := funext fun b => by
      simp only [conditional_value, Function.comp]
      split_ifs <;> simp [hy]
    rw [this]
    exact logHeight_comp_le _ _
  · have : y = Matrix.vecCons 0 (conditional_value x y) ∘ fun b => if x b = 0 then 0 else b.succ := funext fun b => by
      simp only [Function.comp]
      split_ifs with hb
      · simp [h₀ b hb]
      · simp [conditional_value_active_case y hb]
    calc logHeight y = _ := congrArg logHeight this
      _ ≤ _ := logHeight_comp_le _ _
      _ = _ := logHeight_cons_zero _

theorem valuation_equiv_conditional_aeval_evaluation {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (hx : x 0 = 1)
    (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) (a : Γ) (e : ℕ) :
    (∃ b, a < v (conditional_value x y b) ^ e) ↔ ∃ b, a < v (y b) ^ e := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, hb.trans_le (pow_le_pow_left' ?_ e)⟩⟩
  · obtain ⟨c, -, hc⟩ := exists_coefficient hx b
    exact ⟨c, by rwa [hc F y hy] at hb⟩
  · by_cases h : x b = 0
    · simp [h₀ b h]
    · rw [conditional_value_active_case y h]

abbrev shifted_pair [CharZero K] (hx : x 0 = 1) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {n r : ℕ}
    (D : Basis (Fin n) K (Derivation ℚ K K)) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
    (hB : ∀ j, (B j).IsHomogeneous (e j)) (ne : ∃ j, aeval x (B j) ≠ 0) : Pair where
  K := K
  M := M
  x := conditional_value x x
  x_zero := (conditional_value_active_case x (hx ▸ one_ne_zero)).trans hx
  x_ne := x_x_nonzero
  adjoin_eq_top_3 := by
    refine top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨b, rfl⟩
    by_cases h : x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, conditional_value_active_case x h⟩
  n := n
  shift_deriv := D
  r := r
  g j := power_product_in x (B j)
  deg := e
  homogeneous j := preserves_homogeneity_conditional_aeval_evaluation (hB j)
  proper := ne.imp fun j hj => by rwa [aeval_eq_aeval_conditional_aeval_evaluation_3 fun _ h => h]

theorem invert_coordinate (hx : x 0 = 1) (O : ValuationSubring K) (b : Fin (M + 1)) (h : ∀ i, conditional_value x x i / conditional_value x x b ∈ O) :
    ∃ c, x c ≠ 0 ∧ conditional_value x x b = x c ∧ (∀ i, x i / x c ∈ O) ∧
      ∀ p, aeval (fun i => conditional_value x x i / conditional_value x x b) (power_product_in x p) = aeval (fun i => x i / x c) p := by
  obtain ⟨c, hc, e⟩ := exists_coefficient hx b
  replace e := e K x hx
  refine ⟨c, hc, e, fun i => ?_, aeval_eq_aeval_conditional_aeval_evaluation_2 (fun i hi => by rw [hi, zero_div]) fun i hi => by rw [conditional_value_active_case x hi, e]⟩
  by_cases hi : x i = 0
  · rw [hi, zero_div]
    exact zero_mem _
  · simpa only [conditional_value_active_case x hi, e] using h i

end bounded_height_framework.transcendence_height_bounds.conditional_aeval_evaluation
