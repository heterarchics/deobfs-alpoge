module

public import Proofs.iterated_sum_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

variable {O : growth_class_entropy_decomposition_determinant_3} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem sign_type_approximation_property.existence_from_fintype_bound (hT : Integral T) (h : approximation_data_structure_inner_product_convergence S T) : sign_type_approximation_property O S T := by
  obtain ⟨H, hH⟩ := h.relation_existence_entropy_decomposition_determinant
  have := hH.one_le_of_nonzero_T
  refine sign_type_approximation_property.integral_approx_from_filter_bound hT (H + sum_le_sqrt_bound S) fun η hη =>
    (growth_class_entropy_decomposition_determinant_3.filter_contains_threshold O 0).mono fun C _ n hn θ => ?_
  have := iterated_sum_nonneg S
  refine (((hH.power_2 n).mono ((pow_bound_exp (by linarith) n).trans
    (Real.exp_le_exp.2 (by nlinarith)))).bounded_family_satisfies (fun x => ?_) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg hη.le hn)) le_rfl
  exact (abs_le_sum_abs _ x).trans ((iterated_sum_exp_bound n S).trans (Real.exp_le_exp.2 (by nlinarith)))

protected theorem sign_type_approximation_property.trans (hU : Integral U) (h : sign_type_approximation_property O S T) (h' : sign_type_approximation_property O T U) : sign_type_approximation_property O S U := by
  obtain ⟨r, -, h'⟩ := h'.approx
  set b := (Fintype.card (∀ v, Y v) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine sign_type_approximation_property.integral_approx_from_filter_bound hU (b + r) fun η hη => ?_
  set K := 2 + η + b with h_compact_covering
  have hK : (1 : ℝ) ≤ K := by linarith
  refine ((growth_class_entropy_decomposition_determinant_3.lift_chain_structure.filter_event_scale_K_simple (h _ (half_pos hη)) hK).and_complexity
    (growth_class_entropy_decomposition_determinant_3.lift_chain_structure.filter_event_scale_K_simple (h' _ (half_pos hη)) hK)).mono fun C hC n ⟨⟨is_min_on_point, hA⟩, _, hB⟩ θ => ?_
  obtain ⟨J, left_kernel_of_one_minus_eps, A, e, W, hW⟩ := hA θ
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have key := approximation_property_entropy_decomposition_determinant_3.approx_sum_finite_index (θ := θ) (S := power_2 n S) (c := fun j => ((2 : ℝ) ^ e j)⁻¹)
    (S' := fun j => tensor_scaling (A j) (power_2 n T)) (W := W)
    (fun x => by simpa only [div_eq_inv_mul] using hW x) fun j =>
    (hB (2 ^ e j)⁻¹).tensor_scaling (A j) (Real.one_le_exp (mul_nonneg hb n.cast_nonneg))
      (by rw [card_pi_fin_arrow, Nat.cast_pow]; exact pow_bound_exp hb n) (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  refine key.mono ?_ ((mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps (Real.exp_pos _).le).trans_eq ?_)
    (by rw [← Real.exp_add, add_mul])
  · have two_pow_le_ack_three : (η + b) * n ≤ (η + b) * (C * n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hC) (by linarith)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps (by positivity))).trans ?_
    simp only [← Real.exp_add, neg_mul]
    convert exp_sum_bound_summation_exp_bounds (a := K * C * n) (a' := K * C * n - η / 2 * n - b * n) (b := C * n)
      (by nlinarith) (by nlinarith) using 3
    ring
  · rw [← Real.exp_add]; congr 1; ring

theorem sign_type_approximation_property.relation_smul_left (h : sign_type_approximation_property O S T) (c : ℚ) : sign_type_approximation_property O (c • S) T := by
  intro η hη
  obtain ⟨n₀, hn₀, h⟩ := h η hη
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨J, left_kernel_of_one_minus_eps, A, e, W, hW⟩ := h C hC n hn (θ * c ^ n)
  refine ⟨J, left_kernel_of_one_minus_eps, A, e, W, fun x => ?_⟩
  have hx : (power_2 n (c • S) x : ℝ) = (c : ℝ) ^ n * power_2 n S x := by
    simp [power_2, Finset.prod_mul_distrib]
  rw [hx, ← mul_assoc]
  exact hW x

theorem sign_type_approximation_property.dominates_add_le (hU : Integral U) (h : approximation_data_structure_inner_product_convergence S T) (h' : sign_type_approximation_property O T U) : sign_type_approximation_property O S U := by
  obtain ⟨q, hq, h_q_exists_3⟩ := exists_positive_scalar_integral T
  have hT := approximation_data_structure_inner_product_convergence.smul ((q : ℚ)⁻¹) ((q : ℚ) • T)
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')] at hT
  exact (sign_type_approximation_property.existence_from_fintype_bound h_q_exists_3 (h.trans hT)).trans hU (h'.relation_smul_left q)

theorem sign_type_approximation_property.relation_via_integral_equivalence_reverse (hU : Integral U) (h : sign_type_approximation_property O S T) (h' : approximation_data_structure_inner_product_convergence T U) : sign_type_approximation_property O S U := by
  exact h.trans hU (sign_type_approximation_property.existence_from_fintype_bound hU h')

protected theorem sign_type_approximation_property.of_product (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : sign_type_approximation_property O S T) :
    sign_type_approximation_property O (of_product S U) (of_product T U) := by
  intro η hη
  refine (growth_class_entropy_decomposition_determinant_3.lift_chain_structure.filter_event_scale_K_simple (h η hη) (le_add_of_nonneg_right (iterated_sum_nonneg U))).mono
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hA θ
  refine ⟨J, left_kernel_of_one_minus_eps, ((hA.of_product (hU.power_2 n) fun z => (abs_le_sum_abs _ z).trans (iterated_sum_exp_bound n U)).rename
    (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    (iterated_sum_product_rule n S U) (iterated_sum_product_rule n T U)).mono ?_⟩
  rw [← Real.exp_add]
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (iterated_sum_nonneg U)
  exact Real.exp_le_exp.2 (by nlinarith)

protected theorem sign_type_approximation_property.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : sign_type_approximation_property O S T) :
    sign_type_approximation_property O (push f S) (push f T) := by
  intro η hη
  refine growth_class_entropy_decomposition_determinant_3.lift_chain_structure.mono (h η hη) fun C _ n hA θ => ?_
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hA θ
  exact ⟨J, left_kernel_of_one_minus_eps, (hA.push f).rename (fun _ => Equiv.piComm fun (_ : Fin n) v => X v)
    (fun _ => Equiv.piComm fun (_ : Fin n) v => Y v) (fun _ => rfl) fun _ => rfl⟩

protected theorem sign_type_approximation_property.power_2 (h : sign_type_approximation_property O S T) (k : ℕ) : sign_type_approximation_property O (power_2 k S) (power_2 k T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact sign_type_approximation_property.existence_from_fintype_bound (fun x => ⟨1, by simp [power_2]⟩) ⟨fun _ _ _ => 1, fun x => by simp [factor_sum_product, power_2]⟩
  intro η hη
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine growth_class_entropy_decomposition_determinant_3.lift_chain_structure.mono (growth_class_entropy_decomposition_determinant_3.lift_chain_structure.scaling (h (η / k) (div_pos hη (by linarith))) le_rfl)
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hA (n * k) (by push_cast; nlinarith) θ
  refine ⟨J, left_kernel_of_one_minus_eps.trans_eq (by rw [Nat.cast_mul]; congr 1; field_simp), (hA.rename
    (fun _ => fin_curry_equiv n k _) (fun _ => fin_curry_equiv n k _) (mult_summation_lemma n k S)
    (mult_summation_lemma n k T)).mono ?_⟩
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left from_membership (mul_nonneg (zero_le_one.trans hC) n.cast_nonneg)]

private theorem scaling_accumulator_bound {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, approximation_property_entropy_decomposition_determinant_3 θ acc J H (power_2 l (power_2 m S)) T) (θ : ℝ) :
    approximation_property_entropy_decomposition_determinant_3 θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (power_2 (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := iterated_sum_decomposition l m r S
  refine (approximation_property_entropy_decomposition_determinant_3.approx_sum_finite_index (W := 0) (acc := 0)
    (c := fun k : ∀ v, Fin r → X v => θ * power_2 r S k)
    (S' := fun k x => (∏ v, ((if k v = g₀ v (x v) then 1 else 0 : SignType) : ℚ)) *
      power_2 l (power_2 m S) fun v => g₁ v (x v))
    (fun x => by
      rw [hg x, Fintype.sum_eq_single (fun v => g₀ v (x v))]
      · simp [mul_assoc]
      · intro k hk
        have : ¬ ∀ v, k v = g₀ v (x v) := fun h => hk (funext h)
        simp [apply_ite (fun s : SignType => (s : ℚ)), Fintype.prod_boole, this])
    fun k => (h (θ * power_2 r S k)).comp_2 (fun v y => if k v = g₀ v y then 1 else 0) g₁ fun _ => rfl).mono
    (by rw [card_pi_fin_arrow, Nat.cast_pow, zero_add]) (by rw [card_pi_fin_arrow, Nat.cast_pow]) le_rfl

theorem sign_type_approximation_property.relation_limit_criterion (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      sign_type_approximation_property O (power_2 m S) (of_product (of_finset_x (A := Fin J) univ) (power_2 m T))) : sign_type_approximation_property O S T := by
  have l_ne_one : 1 ≤ sum_le_sqrt_bound T := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := hT y
    refine (abs_le_sum_abs T y).trans' ?_
    rw [hk] at hy ⊢
    exact_mod_cast Int.one_le_abs (by rintro rfl; simp at hy)
  refine sign_type_approximation_property.integral_approx_from_filter_bound hT (sum_le_sqrt_bound T) fun η hη => ?_
  have h_fourth_component_4 : 0 < η / 3 := by linarith
  obtain ⟨m, J₀, hm, hJ₀, hle⟩ := h _ h_fourth_component_4
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (Fintype.card (∀ v, X v) : ℝ)
  refine (((growth_class_entropy_decomposition_determinant_3.lift_chain_structure.scaling (hle _ h_fourth_component_4) (by linarith : (1 : ℝ) ≤ 4 * m)).and_complexity
    (growth_class_entropy_decomposition_determinant_3.filter_contains_threshold O ((c + 1) ^ m))).and_complexity (growth_class_entropy_decomposition_determinant_3.filter_contains_threshold O ((c + 1) ^ m / (η / 3)))).mono
    fun C hC n ⟨⟨⟨is_min_on_point, hA⟩, hN1⟩, hN2⟩ θ => ?_
  obtain ⟨l, r, hn, hr⟩ : ∃ l r, l * m + r = n ∧ r < m :=
    ⟨_, _, Nat.div_add_mod' n m, Nat.mod_lt n hm⟩
  have hnn : (n : ℝ) = l * m + r := by rw [← hn]; push_cast; ring
  rw [hnn] at is_min_on_point hN1 hN2
  have hrR : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
  have hl : (1 : ℝ) ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at is_min_on_point; nlinarith
    · exact_mod_cast hl
  have hlm : (l : ℝ) * m + r ≤ 2 * l * m := by nlinarith
  have v_lm_nonneg : (0 : ℝ) ≤ l * m := by positivity
  have block_diagonal_matrix_house_bound_infrastructure : ∀ θ, approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-(4 * m * C) * l))
      (Real.exp (η / 3 * n) * Real.exp (η / 3 * n)) (Real.exp (sum_le_sqrt_bound T * n)) (power_2 l (power_2 m S))
      (power_2 n T) := fun θ => by
    obtain ⟨J₁, hJ₁, hB⟩ := hA l (by rw [hnn]; nlinarith) θ
    have hB' := hB.rename (T' := of_product (power_2 l (of_finset_x (A := Fin J₀) univ)) (power_2 l (power_2 m T)))
      (fun _ => id)
      (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
      fun y => by simp only [iterated_sum_product_rule, Equiv.apply_symm_apply]
    rw [summation_of_indicator_eq_card] at hB'
    have hH : 1 ≤ sum_le_sqrt_bound (power_2 l (power_2 m T)) := by
      rw [iterated_sum_power, iterated_sum_power]; exact one_le_pow₀ (one_le_pow₀ l_ne_one)
    refine ((hB'.push_relation_implies_bound hH le_rfl).right ((power_multiplicative_equiv T l m).2.compose_second_bound
      (bounded_approximation_entropy_decomposition_determinant.relation_between_shifted_sequences hT h0 (abs_le_sum_abs T) (Nat.le.intro hn)))).mono le_rfl ?_ ?_
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      refine mul_le_mul (hJ₁.trans (Real.exp_le_exp.2 (by
        rw [hnn]; exact mul_le_mul_of_nonneg_left (by nlinarith) h_fourth_component_4.le)))
        ((pow_le_pow_left₀ J₀.cast_nonneg hJ₀ l).trans ?_) (by positivity) (by positivity)
      rw [← Real.exp_nat_mul, hnn]
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [iterated_sum_power, iterated_sum_power, ← pow_mul, ← pow_add, mul_comm m l, Nat.add_sub_of_le (Nat.le.intro hn)]
      exact pow_bound_exp (iterated_sum_nonneg T) n
  subst hn
  have h_basis_ext : c ^ r ≤ (c + 1) ^ m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
  have hN : (c + 1) ^ m ≤ η / 3 * ((l * m + r : ℕ) : ℝ) :=
    ((div_le_iff₀ h_fourth_component_4).1 hN2).trans_eq (by rw [hnn]; ring)
  refine (scaling_accumulator_bound block_diagonal_matrix_house_bound_infrastructure θ).mono ?_ ((mul_le_mul_of_nonneg_right (h_basis_ext.trans
    (hN.trans (subadditive_exp_bound _))) (by positivity)).trans_eq ?_) le_rfl
  · refine (mul_le_mul_of_nonneg_right (h_basis_ext.trans (hN1.trans (subadditive_exp_bound _)))
      (Real.exp_pos _).le).trans ?_
    have := mul_le_mul_of_nonneg_left hlm (by linarith : (0 : ℝ) ≤ 1 + C)
    rw [← Real.exp_add, hnn]
    exact Real.exp_le_exp.2 (by nlinarith [le_mul_of_one_le_left v_lm_nonneg hC])
  · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem valuation_class_entropy_decomposition_determinant_3.valuation_ordering_property.le {P : Type} {F : valuation_class_entropy_decomposition_determinant_3 P} (hF : F.valuation_ordering_property O) (hT : Integral T) (h0 : T ≠ 0)
    (h : sign_type_approximation_property O S T) (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) :
    F.val (mk_problem_instance S y) ≤ F.val (mk_problem_instance T y) := by
  exact hF S T y hS hT hS0 h0 h

end entropy_decomposition_determinant
