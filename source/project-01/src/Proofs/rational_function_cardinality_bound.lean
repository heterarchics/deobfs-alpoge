module

public import Proofs.approximation_predicate_transfer

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace cardinality_exponential_bound

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem multilinear_form_bounded_by_power {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ) (z : ∀ v, Fin n → X v) :
    |(power_sum_product_bound n x z : ℝ)| ≤ M ^ n := by
  rw [power_sum_product_bound, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exponential_bound_exists (x : (∀ v, X v) → ℚ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  have := single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|)]

omit [DecidableEq V] in
theorem product_of_cardinals_bounded_by_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  refine le_trans ?_ (Real.exp_le_exp.2 hX)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun v _ => Real.le_exp_log _

theorem card_product_bound_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, mul_comm _ (l : ℝ), Real.exp_nat_mul, two_mul, Real.exp_add]
  gcongr
  exacts [product_of_cardinals_bounded_by_exp hX, product_of_cardinals_bounded_by_exp hY]

omit [DecidableEq V] in
theorem card_function_type_log_bound {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hN l.cast_nonneg

end cardinality_exponential_bound

namespace valuation_class_entropy_decomposition_determinant_2.witt_congruence_pair

variable {F : valuation_class_entropy_decomposition_determinant_2 P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem shift_mul_compat {l : ℕ} (H : F.witt_congruence_pair (power_sum_product_bound l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.witt_congruence_pair (power_sum_product_bound l (entropy_decomposition_determinant.kronecker_2 x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (approx_of_leq_R b y)) := by
  rw [← F.pow]
  exact (H.kronecker_2 (hb.power_sum_product_bound l) (cardinality_exponential_bound.multilinear_form_bounded_by_power hβ l)).sub_2 (fun _ w => (fun i => (w i).1, fun i => (w i).2))
    fun _ => prod_mul_distrib

theorem pad_prefix {m r l ϱ : ℕ} (H : F.witt_congruence_pair (power_sum_product_bound m x) y θ δ h s) (hx : Integral x) {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) : F.witt_congruence_pair (power_sum_product_bound l (power_sum_product_bound ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (approx_of_leq_R x y)) := by
  let e : Fin m ⊕ Fin r ≃ Fin l × Fin ϱ := Fintype.equivOfCardEq (by simpa using hm)
  rw [← F.pow]
  refine (H.kronecker_2 (hx.power_sum_product_bound r) (cardinality_exponential_bound.multilinear_form_bounded_by_power hM r)).sub_2
    (fun _ w => (fun i => w (e (.inl i)).1 (e (.inl i)).2, fun i => w (e (.inr i)).1 (e (.inr i)).2)) fun z => ?_
  simp only [power_sum_product_bound, entropy_decomposition_determinant.kronecker_2]
  rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]

theorem accumulate_predicate_bound {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : approximation_property_entropy_decomposition_determinant_2 θ acc J S x)
    (H : ∀ θ', F.witt_congruence_pair x y θ' δ h s) : F.witt_congruence_pair S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, hA⟩ := hS
  simpa only [Fintype.card_fin] using G_sum (fun j => (H (2 ^ k j)⁻¹).sign_type_apply (A j)) (H 0).nonneg_s (Z₀ := Z)
    fun z => by simpa only [div_eq_inv_mul] using hA z

end valuation_class_entropy_decomposition_determinant_2.witt_congruence_pair

end entropy_decomposition_determinant
