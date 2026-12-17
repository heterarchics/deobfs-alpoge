module

public import Proofs.low_rank_approximation_transfer

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace cardinality_exponential_bound

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem multilinear_form_bounded_by_M_pow_n {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ)
    (z : ∀ v, Fin n → X v) :
    |(power_2 n x z : ℝ)| ≤ M ^ n := by
  simp only [power_2, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exists_exponential_bound (x : (∀ v, X v) → ℚ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, by positivity, fun z => ?_⟩
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|),
    single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)]

omit [DecidableEq V] in
theorem product_bound_from_log_sum {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  exact (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => Real.le_exp_log _).trans
    ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.2 hX))

theorem function_space_card_bound {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, show 2 * B * l = l * (B + B) by ring, Real.exp_nat_mul,
    Real.exp_add]
  gcongr
  exacts [product_bound_from_log_sum hX, product_bound_from_log_sum hY]

omit [DecidableEq V] in
theorem function_type_log_sum_bound {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  gcongr

end cardinality_exponential_bound

namespace valuation_class_entropy_decomposition_determinant_3.corner_distance_structure

variable {F : valuation_class_entropy_decomposition_determinant_3 P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem shift_mul_compat {l : ℕ} (H : F.corner_distance_structure (power_2 l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.corner_distance_structure (power_2 l (entropy_decomposition_determinant.of_product x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (mk_problem_instance b y)) := by
  have := (H.of_product (hb.power_2 l) (cardinality_exponential_bound.multilinear_form_bounded_by_M_pow_n hβ l)).comp_2 (S := power_2 l (entropy_decomposition_determinant.of_product x b))
    (fun v w => (Prod.fst ∘ w, Prod.snd ∘ w)) fun z => by
      simp [power_2, entropy_decomposition_determinant.of_product, prod_mul_distrib]
  rwa [F.pow] at this

theorem box_expand {m r l ϱ : ℕ} (H : F.corner_distance_structure (power_2 m x) y θ δ h s) (hx : Integral x) {M : ℝ}
    (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) :
    F.corner_distance_structure (power_2 l (power_2 ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (mk_problem_instance x y)) := by
  have e := (finSumFinEquiv.trans (finCongr hm)).trans finProdFinEquiv.symm
  have := (H.of_product (hx.power_2 r) (cardinality_exponential_bound.multilinear_form_bounded_by_M_pow_n hM r)).comp_2 (S := power_2 l (power_2 ϱ x))
    (fun v w => (Function.uncurry w ∘ e ∘ .inl, Function.uncurry w ∘ e ∘ .inr)) fun z => by
      simp only [power_2, entropy_decomposition_determinant.of_product, Function.comp_apply, Function.uncurry_def]
      rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]
  rwa [F.pow] at this

theorem accumulation_bound {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : approximation_condition_entropy_decomposition_determinant θ acc J S x)
    (H : ∀ θ', F.corner_distance_structure x y θ' δ h s) :
    F.corner_distance_structure S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := hS
  simpa only [Fintype.card_fin] using corner_distance_structure.marginalize (x := S) (fun j => (H (2 ^ k j)⁻¹).tensor_scaling (A j))
    (H θ).s_nonneg fun z => by simpa only [inv_mul_eq_div] using one_point_weighted_sum_probabilistic_independence_bounds z

end valuation_class_entropy_decomposition_determinant_3.corner_distance_structure

end entropy_decomposition_determinant
