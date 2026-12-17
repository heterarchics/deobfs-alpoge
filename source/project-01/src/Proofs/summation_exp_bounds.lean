module

public import Proofs.binary_bit_approximation
public import Proofs.transfer_bound_preservation
public import Proofs.eventually_dominated

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace summation_exp_bounds

noncomputable def parameter_q_positive (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem sum_abs_nonneg_summation_exp_bounds (T : (∀ v, Y v) → ℚ) : 0 ≤ parameter_q_positive T := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_sum_abs (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ parameter_q_positive T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem sum_abs_power_multiplicative (n : ℕ) (T : (∀ v, Y v) → ℚ) : parameter_q_positive (power_sum_product_bound n T) = parameter_q_positive T ^ n := by
  rw [parameter_q_positive, parameter_q_positive, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [power_sum_product_bound, abs_prod, Equiv.piComm]

theorem sum_abs_power_exp_bound (n : ℕ) (T : (∀ v, Y v) → ℚ) : parameter_q_positive (power_sum_product_bound n T) ≤ Real.exp (parameter_q_positive T * n) :=
  (sum_abs_power_multiplicative n T).trans_le (pow_le_exp_mul (sum_abs_nonneg_summation_exp_bounds T) n)

theorem card_pi_fin_arrow (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def fin_curry_equiv (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem mult_summation_lemma (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    power_sum_product_bound l (power_sum_product_bound m T) z = power_sum_product_bound (l * m) T fun v => fin_curry_equiv l m _ (z v) := by
  simp only [power_sum_product_bound]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [fin_curry_equiv]

theorem split_summation_decomposition (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v) (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, power_sum_product_bound (l * m + r) S x = power_sum_product_bound r S (fun v => g₀ v (x v)) * power_sum_product_bound l (power_sum_product_bound m S) fun v => g₁ v (x v) := by
  refine ⟨fun v x i => x (Fin.natAdd _ i), fun v x => (fin_curry_equiv l m _).symm fun i => x (Fin.castAdd r i), fun x => ?_⟩
  rw [mult_summation_lemma, mul_comm (power_sum_product_bound r S _)]
  simp only [Equiv.apply_symm_apply, power_sum_product_bound, Fin.prod_univ_add]

theorem summation_product_distributivity (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin n → X v × Y v) :
    power_sum_product_bound n (kronecker_2 S T) z = kronecker_2 (power_sum_product_bound n S) (power_sum_product_bound n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [power_sum_product_bound, kronecker_2, prod_mul_distrib]

theorem summation_of_indicator_eq_card {A : Type} [DecidableEq A] (n : ℕ) :
    power_sum_product_bound n (constant_on_finset_indicator (A := A) (univ : Finset V)) = constant_on_finset_indicator (A := Fin n → A) univ := by
  funext z
  simp only [power_sum_product_bound, constant_on_finset_indicator, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end summation_exp_bounds

open summation_exp_bounds

variable {O : growth_class_entropy_decomposition_determinant_2} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem approximation_property_entropy_decomposition_determinant_2.mono {θ acc acc' : ℝ} {J : ℕ} (h : approximation_property_entropy_decomposition_determinant_2 θ acc J S T) (ha : acc ≤ acc') :
    approximation_property_entropy_decomposition_determinant_2 θ acc' J S T :=
  let ⟨A, e, W, h⟩ := h
  ⟨A, e, W, fun x => (h x).trans ha⟩

theorem subexponential_approximation.integral_convergence_criterion (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n))) (power_sum_product_bound n S) (power_sum_product_bound n T)) :
    subexponential_approximation O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with eta_bound
  have h_eta_pos_2 : 0 < η' := by positivity
  refine ((growth_class_entropy_decomposition_determinant_2.lift_chain_structure.eventually_dominated_scale_arg (h η' h_eta_pos_2) one_le_two).holds_for_and (O.eventually_dominated_bound ((9 + 4 / η' ^ 2) / η'))).mono ?_
  rintro C hC n ⟨⟨hc_le_n, h⟩, hn⟩ θ
  obtain ⟨a, ha, h_sum_bound_4⟩ := exp_tower_bound h_eta_pos_2 hC (by linarith) hn
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := (h θ).discrepancy_bound_with_increasing_precision (hT.power_sum_product_bound n) a
  refine ⟨J, left_kernel_of_one_minus_eps.trans ?_, hA.mono ?_⟩
  · calc _ ≤ Real.exp (η' * n) * Real.exp (2 * (η' * n)) ^ (Fintype.card V + 1) := by gcongr
      _ = Real.exp (η * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, eta_bound]
        congr 1
        push_cast
        field_simp
        ring
  · have h1 : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC (by linarith)
    rw [neg_mul, neg_mul]
    exact (add_le_add le_rfl h_sum_bound_4).trans (exp_neg_sum_bound (by linarith) le_rfl)

theorem subexponential_approximation.integral_convergence_criterion_polynomial (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.lift_chain_structure fun C n => ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (power_sum_product_bound n S) (power_sum_product_bound n T)) : subexponential_approximation O S T :=
  subexponential_approximation.integral_convergence_criterion hT fun η hη => ((h η hη).holds_for_and (O.eventually_dominated_bound (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
    (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (x_le_exp_x_over_40 hη hn.2))

theorem subexponential_approximation.approx (h : subexponential_approximation O S T) : ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (power_sum_product_bound n S) (power_sum_product_bound n T) := by
  refine ⟨parameter_q_positive T, sum_abs_nonneg_summation_exp_bounds T, fun η hη => growth_class_entropy_decomposition_determinant_2.lift_chain_structure.mono (h η hη) fun C _ n hn θ => ?_⟩
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hn θ
  exact (hA.approximation_from_relation (Real.one_le_exp (mul_nonneg (sum_abs_nonneg_summation_exp_bounds T) n.cast_nonneg)) (sum_abs_power_exp_bound n T)).mono le_rfl left_kernel_of_one_minus_eps le_rfl

end entropy_decomposition_determinant
