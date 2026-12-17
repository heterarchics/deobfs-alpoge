module

public import Proofs.summation_exp_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : growth_class_entropy_decomposition_determinant_2} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem subexponential_approximation.integral_subrelation_of_dominates (hT : Integral T) (h : approximation_data_structure_inner_product_convergence S T) : subexponential_approximation O S T := by
  obtain ⟨H, h⟩ := h.approx_has_bounded_height
  have hH := zero_le_one.trans h.lam_ge_1
  refine subexponential_approximation.integral_convergence_criterion_polynomial hT (H + parameter_q_positive S) fun η hη => (O.eventually_dominated_bound 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + parameter_q_positive S) * n) :=
    (pow_le_exp_mul hH n).trans (by gcongr; linarith [sum_abs_nonneg_summation_exp_bounds S])
  have h2 : parameter_q_positive (power_sum_product_bound n S) ≤ Real.exp ((H + parameter_q_positive S) * n) := (sum_abs_power_exp_bound n S).trans (by gcongr; linarith)
  exact (((h.power_sum_product_bound n).mono h1).approximation_from_relation (fun x => (abs_le_sum_abs _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem subexponential_approximation.trans (hU : Integral U) (h : subexponential_approximation O S T) (h' : subexponential_approximation O T U) : subexponential_approximation O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have corollary_Q : 0 ≤ b := Nat.cast_nonneg _
  refine subexponential_approximation.integral_convergence_criterion_polynomial hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (growth_class_entropy_decomposition_determinant_2.lift_chain_structure.eventually_dominated_scale_arg (growth_class_entropy_decomposition_determinant_2.lift_chain_structure.holds_for_and (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨hc_le_n, h, h'⟩ θ
  obtain ⟨J, left_kernel_of_one_minus_eps, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [card_pi_fin_arrow, Nat.cast_pow]
    exact pow_le_exp_mul corollary_Q n
  have key := approximation_property_entropy_decomposition_determinant_3.G_bind (S' := fun j => sign_type_apply (A j) (power_sum_product_bound n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).sign_type_apply (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans hc_le_n
  have h_n_le_c_n : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have eta_bound : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have h_cc_nonzero : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact exp_neg_sum_bound (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem subexponential_approximation.subrelation_scalar_mult (h : subexponential_approximation O S T) (c : ℚ) : subexponential_approximation O (c • S) T := by
  refine fun η hη => growth_class_entropy_decomposition_determinant_2.lift_chain_structure.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, left_kernel_of_one_minus_eps, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, left_kernel_of_one_minus_eps, A, e, W, fun x => ?_⟩
  have : power_sum_product_bound n (c • S) x = c ^ n * power_sum_product_bound n S x := by simp [power_sum_product_bound, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem subexponential_approximation.approx_le_add_right (hU : Integral U) (h : approximation_data_structure_inner_product_convergence S T) (h' : subexponential_approximation O T U) : subexponential_approximation O S U := by
  obtain ⟨q, hq, hT⟩ := exists_positive_scalar_integral T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := approximation_data_structure_inner_product_convergence.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (subexponential_approximation.integral_subrelation_of_dominates hT (h.trans h1)).trans hU (h'.subrelation_scalar_mult q)

theorem subexponential_approximation.subrelation_via_subordinate_and_dominates (hU : Integral U) (h : subexponential_approximation O S T) (h' : approximation_data_structure_inner_product_convergence T U) : subexponential_approximation O S U :=
  h.trans hU (subexponential_approximation.integral_subrelation_of_dominates hU h')

protected theorem subexponential_approximation.kronecker_2 (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : subexponential_approximation O S T) :
    subexponential_approximation O (kronecker_2 S U) (kronecker_2 T U) := by
  have hu := sum_abs_nonneg_summation_exp_bounds U
  refine fun η hη => (growth_class_entropy_decomposition_determinant_2.lift_chain_structure.eventually_dominated_scale_arg (h η hη) (K := 1 + parameter_q_positive U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hn θ
  have h1 := hA.kronecker_2 (hU.power_sum_product_bound n) fun z => (abs_le_sum_abs _ z).trans (sum_abs_power_exp_bound n U)
  refine ⟨J, left_kernel_of_one_minus_eps, (h1.rename _ _ (summation_product_distributivity n S U) (summation_product_distributivity n T U)).mono ?_⟩
  have : parameter_q_positive U * n ≤ parameter_q_positive U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem subexponential_approximation.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : subexponential_approximation O S T) :
    subexponential_approximation O (push f S) (push f T) := by
  refine fun η hη => growth_class_entropy_decomposition_determinant_2.lift_chain_structure.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hn θ
  exact ⟨J, left_kernel_of_one_minus_eps, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem subexponential_approximation.power_sum_product_bound (h : subexponential_approximation O S T) (k : ℕ) : subexponential_approximation O (power_sum_product_bound k S) (power_sum_product_bound k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact subexponential_approximation.integral_subrelation_of_dominates (fun _ => ⟨1, by simp [power_sum_product_bound]⟩) (approximation_data_structure_inner_product_convergence.sub' (fun _ _ => Fin.elim0) fun _ => by simp [power_sum_product_bound])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (growth_class_entropy_decomposition_determinant_2.lift_chain_structure.loc_scale (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, left_kernel_of_one_minus_eps.trans_eq ?_, (hA.rename _ _ (mult_summation_lemma n k S) (mult_summation_lemma n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem scaling_preserves_bound_under_iteration {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, approximation_property_entropy_decomposition_determinant_3 θ acc J H (power_sum_product_bound l (power_sum_product_bound m S)) T) (θ : ℝ) :
    approximation_property_entropy_decomposition_determinant_3 θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (power_sum_product_bound (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := split_summation_decomposition l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := approximation_property_entropy_decomposition_determinant_3.G_bind (θ := θ) (acc := 0) (S := power_sum_product_bound (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * power_sum_product_bound l (power_sum_product_bound m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * power_sum_product_bound r S x₀) (fun x => ?_) fun x₀ => (h _).sub_2 (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, card_pi_fin_arrow, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, ratio_le_sum_cross⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, ratio_le_sum_cross])]
      simp

theorem subexponential_approximation.subrelation_via_exponential_bound (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      subexponential_approximation O (power_sum_product_bound m S) (kronecker_2 (constant_on_finset_indicator (A := Fin J) univ) (power_sum_product_bound m T))) : subexponential_approximation O S T := by
  have ht := sum_abs_nonneg_summation_exp_bounds T
  refine subexponential_approximation.integral_convergence_criterion_polynomial hT (parameter_q_positive T) fun η hη => ?_
  have eta_bound : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, left_kernel_of_one_minus_eps, h⟩ := h _ eta_bound
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have valuation_bound_submodule : 0 ≤ N := by positivity
  refine ((growth_class_entropy_decomposition_determinant_2.lift_chain_structure.loc_scale (h _ eta_bound) (K := 4 * m) (by linarith)).holds_for_and
    ((O.eventually_dominated_bound N).holds_for_and (O.eventually_dominated_bound (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨hc_le_n, h⟩, h_n_inl, h_last_component_29⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h_pos_expr : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have h_basis_ext : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have h_claim : ∀ θ, approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (parameter_q_positive T * n)) (power_sum_product_bound l (power_sum_product_bound m S)) (power_sum_product_bound n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : approximation_property_entropy_decomposition_determinant_2 θ _ J' (power_sum_product_bound l (power_sum_product_bound m S)) (kronecker_2 (constant_on_finset_indicator (A := Fin l → Fin J) univ) (power_sum_product_bound l (power_sum_product_bound m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [summation_product_distributivity, Equiv.apply_symm_apply, summation_of_indicator_eq_card]
    have h2 : parameter_q_positive (power_sum_product_bound l (power_sum_product_bound m T)) ≤ Real.exp (parameter_q_positive T * (l * m : ℕ)) := by
      rw [sum_abs_power_multiplicative, sum_abs_power_multiplicative, ← pow_mul']
      exact pow_le_exp_mul ht _
    have h3 : bounded_approximation_entropy_decomposition_determinant (parameter_q_positive T ^ r) (power_sum_product_bound l (power_sum_product_bound m T)) (power_sum_product_bound n T) := by
      simpa [hn] using (submodule_power_mul T l m).2.bounded_approx_left_compose (bounded_approximation_entropy_decomposition_determinant.relation_pow_monotone hT h0 (abs_le_sum_abs T) (Nat.le_add_right _ r))
    refine ((h1.relation_bound_transfer (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) eta_bound.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg left_kernel_of_one_minus_eps l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_exp_mul ht r) (Real.exp_pos _).le
  refine (scaling_preserves_bound_under_iteration h_claim θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (h_basis_ext.trans (h_n_inl.trans (cubic_dominated_exp_bound _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' eta_bound] at h_last_component_29
    refine (mul_le_mul_of_nonneg_right (h_basis_ext.trans (h_last_component_29.trans (cubic_dominated_exp_bound _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem valuation_class_entropy_decomposition_determinant_2.cell_lifting_data.le {P : Type} {F : valuation_class_entropy_decomposition_determinant_2 P} (hF : F.cell_lifting_data O) (hT : Integral T) (h0 : T ≠ 0) (h : subexponential_approximation O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (approx_of_leq_R S y) ≤ F.val (approx_of_leq_R T y) := hF S T y hS hT hS0 h0 h

end entropy_decomposition_determinant
