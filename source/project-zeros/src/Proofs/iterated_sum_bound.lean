module

public import Proofs.binary_expansion_approx
public import Proofs.transfer_relation_pushforward
public import Proofs.filter_event_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace summation_exp_bounds

noncomputable def sum_le_sqrt_bound (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem iterated_sum_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ sum_le_sqrt_bound T :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_sum_abs (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ sum_le_sqrt_bound T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem iterated_sum_power (n : ℕ) (T : (∀ v, Y v) → ℚ) : sum_le_sqrt_bound (power_2 n T) = sum_le_sqrt_bound T ^ n := by
  simp only [sum_le_sqrt_bound, power_2, Rat.cast_prod, abs_prod, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem iterated_sum_exp_bound (n : ℕ) (T : (∀ v, Y v) → ℚ) : sum_le_sqrt_bound (power_2 n T) ≤ Real.exp (sum_le_sqrt_bound T * n) :=
  (iterated_sum_power n T).le.trans (pow_bound_exp (iterated_sum_nonneg T) n)

theorem card_pi_fin_arrow (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def fin_curry_equiv (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem mult_summation_lemma (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    power_2 l (power_2 m T) z = power_2 (l * m) T fun v => fin_curry_equiv l m _ (z v) := by
  simp only [power_2]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [fin_curry_equiv]

theorem iterated_sum_decomposition (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v)
      (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, power_2 (l * m + r) S x =
        power_2 r S (fun v => g₀ v (x v)) * power_2 l (power_2 m S) fun v => g₁ v (x v) := by
  refine ⟨fun _ x i => x (Fin.natAdd (l * m) i),
    fun _ x i j => x (Fin.castAdd r (finProdFinEquiv (i, j))), fun x => ?_⟩
  simp only [power_2, Fin.prod_univ_add]
  refine (mul_comm _ _).trans (congrArg (_ * ·) ?_)
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]

theorem iterated_sum_product_rule (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ)
    (z : ∀ v, Fin n → X v × Y v) :
    power_2 n (of_product S T) z =
      of_product (power_2 n S) (power_2 n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [power_2, of_product, prod_mul_distrib, Equiv.arrowProdEquivProdArrow]

theorem summation_of_indicator_eq_card {A : Type} [DecidableEq A] (n : ℕ) :
    power_2 n (of_finset_x (A := A) (univ : Finset V)) = of_finset_x (A := Fin n → A) univ := by
  funext z
  simp only [power_2, of_finset_x, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end summation_exp_bounds

open summation_exp_bounds

variable {O : growth_class_entropy_decomposition_determinant_3} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

theorem approximation_condition_entropy_decomposition_determinant.mono {θ acc acc' : ℝ} {J : ℕ} (h : approximation_condition_entropy_decomposition_determinant θ acc J S T)
    (ha : acc ≤ acc') :
    approximation_condition_entropy_decomposition_determinant θ acc' J S T :=
  h.imp fun _ ⟨e, W, hx⟩ => ⟨e, W, fun x => (hx x).trans ha⟩

theorem sign_type_approximation_property.approx_implies_limit (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (power_2 n S) (power_2 n T)) :
    sign_type_approximation_property O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with eta_bound
  have h0 : 0 < η' := by positivity
  obtain ⟨n₀, hn₀, hh⟩ :=
    (growth_class_entropy_decomposition_determinant_3.lift_chain_structure.filter_event_scale_K_simple (h η' h0) one_le_two).and_complexity (O.filter_contains_threshold ((9 + 4 / η' ^ 2) / η'))
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨⟨h2C, hA⟩, hl⟩ := hh C hC n hn
  obtain ⟨a, ha, hd⟩ := exp_double_exp_bound h0 hC (by linarith) hl
  obtain ⟨J, left_kernel_of_one_minus_eps, hap⟩ := (hA θ).approximation_with_adjusted_error (hT.power_2 n) a
  refine ⟨J, left_kernel_of_one_minus_eps.trans ?_, hap.mono ?_⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.cast_nonneg ha _)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, eta_bound]
    congr 1
    field_simp
    push_cast
    ring
  · simp only [neg_mul]
    linarith [exp_sum_bound_summation_exp_bounds (a := 2 * C * n) (b := C * n) (by nlinarith) le_rfl]

theorem sign_type_approximation_property.integral_approx_from_filter_bound (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.lift_chain_structure fun C n => ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (power_2 n S) (power_2 n T)) :
    sign_type_approximation_property O S T :=
  sign_type_approximation_property.approx_implies_limit hT fun η hη =>
    ((h η hη).and_complexity (growth_class_entropy_decomposition_determinant_3.filter_contains_threshold O (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
      (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (linear_le_exp_summation_exp_bounds_3 hη hn.2))

theorem sign_type_approximation_property.approx (h : sign_type_approximation_property O S T) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (power_2 n S) (power_2 n T) := by
  exact ⟨sum_le_sqrt_bound T, iterated_sum_nonneg T, fun η hη => growth_class_entropy_decomposition_determinant_3.lift_chain_structure.mono (h η hη) fun _ _ n hn θ =>
    let ⟨_, left_kernel_of_one_minus_eps, hA⟩ := hn θ
    (hA.bounded_family_satisfies (Real.one_le_exp (mul_nonneg (iterated_sum_nonneg T) n.cast_nonneg))
      (iterated_sum_exp_bound n T)).mono le_rfl left_kernel_of_one_minus_eps le_rfl⟩

end entropy_decomposition_determinant
