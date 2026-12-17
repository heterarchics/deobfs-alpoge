module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.polynomial_specialize_rename

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_degree_bounds
open MvPolynomial bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat

section section_context_2_2

variable {G : ℕ → ℕ}

theorem gt_self_of_growth (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (gt_self_of_growth hG b).le) h b

theorem le_iterate_self (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (gt_self_of_growth hG _))

theorem iterate_upper_bound_transitivity_teichmuller_lift_construction (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG h b)

theorem add_mul_pow_le_iterate_succ (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem c_plus_8_le_C (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (add_mul_pow_le_iterate_succ hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j))
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j))).1

theorem entropy_subadditive (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (add_mul_pow_le_iterate_succ hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j))
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j))).2.1

theorem two_pow_q_le_C (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (add_mul_pow_le_iterate_succ hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j))
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j))).2.2

theorem factorial_leq_growth (hG : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (add_mul_pow_le_iterate_succ hG hx hx).2.2

theorem iterate_bound_apply_g (hG : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem iterate_le_bounded_iterate (hG : good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ iterated_99_composition G b :=
  iterate_monotone_teichmuller_lift_construction_3 hG (hi.trans (le_iterate_self hG 99 b)) b

end section_context_2_2

section Norms

variable {σ τ : Type*}

def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem sum_abs_coeffs_over_superset_bounded_complexity_framework {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [sum_abs_coeffs_over_superset_bounded_complexity_framework support_add,
    sum_abs_coeffs_over_superset_bounded_complexity_framework (Finset.subset_union_left (s₂ := Q.support)),
    sum_abs_coeffs_over_superset_bounded_complexity_framework (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem neg_algebraic_independence_bounding (P : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (-P) = sum_abs_coeffs_bounded_complexity_framework P := by
  simp [sum_abs_coeffs_bounded_complexity_framework, support_neg]

theorem coeff_sum_sub_le (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P - Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  rw [sub_eq_add_neg, ← neg_algebraic_independence_bounding Q]
  exact nat_abs_sum_add_le_number_field_approximation_and_witt_vectors P (-Q)

theorem weight_sum_le_sum_weight_bounded_complexity_framework {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) :=
  Finset.le_sum_of_subadditive sum_abs_coeffs_bounded_complexity_framework (by simp [sum_abs_coeffs_bounded_complexity_framework]) nat_abs_sum_add_le_number_field_approximation_and_witt_vectors s f

theorem nat_abs_sum_monomial_bound (a : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial a c) ≤ c.natAbs := by
  classical
  rw [sum_abs_coeffs_over_superset_bounded_complexity_framework support_monomial_subset]
  simp [coeff_monomial]

theorem coeff_sum_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial a c * Q) ≤ c.natAbs * sum_abs_coeffs_bounded_complexity_framework Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact nat_abs_sum_monomial_bound _ _

theorem maxCoeff_mul_le (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans ((Finset.sum_le_sum fun a _ =>
    coeff_sum_monomial_mul_le _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem coeff_sum_rename_le (f : σ → τ) (P : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (rename f P) ≤ sum_abs_coeffs_bounded_complexity_framework P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact nat_abs_sum_monomial_bound _ _

theorem height_X_pow_le_one (i : σ) (m : ℕ) : sum_abs_coeffs_bounded_complexity_framework (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact nat_abs_sum_monomial_bound _ _

theorem coeff_sum_X_le_one (i : σ) : sum_abs_coeffs_bounded_complexity_framework (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using height_X_pow_le_one i 1

end Norms

section Relations

variable {γ α β σ μ : Type}

theorem preserves_degree_bound_under_construction (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h_root_set : a + E ≤ g)
    (hκ : κ ≤ g) (h_nat_degree_bound : ∀ i, (mon i).degree = κ) (hden : bounded_height_number_field_structure g den)
    (hnum : ∀ l, bounded_height_number_field_structure g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    bounded_height_number_field_structure (g + 1) (generator_system den num e u a E mon q) := by
  have house_pow_le_pow_house : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h_deriv_continuous : ∀ v, (X v : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have h_n_plus_one_x_lt_one : ∀ v, sum_abs_coeffs_bounded_complexity_framework (X v : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ) ≤ 1 := coeff_sum_X_le_one
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, bounded_height_number_field_structure g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) P).totalDegree ≤ g ∧
      sum_abs_coeffs_bounded_complexity_framework (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (coeff_sum_rename_le _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ, (X v : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ).totalDegree = 1 ∧
      sum_abs_coeffs_bounded_complexity_framework (X v : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ) ≤ 1 := fun v => ⟨h_deriv_continuous v, h_n_plus_one_x_lt_one v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [generator_system]
    obtain ⟨d2, shift_two⟩ := hrd (num l) (hnum l)
    obtain ⟨standard_derivative_on_ratfunc, iterate_99⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (coeff_sum_sub_le _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ)
      omega
    · have h1 := (maxCoeff_mul_le (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 iterate_99)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨valuation_ring_result, h_self_of_nhds⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, shift_two⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [generator_system]
      refine ⟨(totalDegree_sub _ _).trans ?_, (coeff_sum_sub_le _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (maxCoeff_mul_le
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [generator_system]
      refine ⟨(totalDegree_sub _ _).trans ?_, (coeff_sum_sub_le _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) E
        omega
      · have h1 := (maxCoeff_mul_le
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (height_X_pow_le_one _ a) (height_X_pow_le_one _ E))
        omega
  · simp only [generator_system]
    set deg_lex_monomial_order : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have half_rank : deg_lex_monomial_order.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (h_nat_degree_bound i).le
    have nm : sum_abs_coeffs_bounded_complexity_framework deg_lex_monomial_order ≤ 1 := (coeff_sum_rename_le _ _).trans (nat_abs_sum_monomial_bound _ _)
    set x₁ : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := h_deriv_continuous _
    have e2 : x₂.totalDegree = 1 := h_deriv_continuous _
    have eval_rename_sum_inr_eq_aeval_map : x₃.totalDegree = 1 := h_deriv_continuous _
    have bounded_rational_projection_from_linear_map : x₄.totalDegree = 1 := h_deriv_continuous _
    have f1 : sum_abs_coeffs_bounded_complexity_framework x₁ ≤ 1 := h_n_plus_one_x_lt_one _
    have f2 : sum_abs_coeffs_bounded_complexity_framework x₂ ≤ 1 := h_n_plus_one_x_lt_one _
    have parametric_hypotheses_imply_cardinality_bound : sum_abs_coeffs_bounded_complexity_framework x₃ ≤ 1 := h_n_plus_one_x_lt_one _
    have pair_four_eq_and : sum_abs_coeffs_bounded_complexity_framework x₄ ≤ 1 := h_n_plus_one_x_lt_one _
    refine ⟨(totalDegree_sub x₁ (x₂ * deg_lex_monomial_order + x₃ * x₄)).trans ?_,
      (coeff_sum_sub_le x₁ (x₂ * deg_lex_monomial_order + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * deg_lex_monomial_order) (x₃ * x₄)
      have := totalDegree_mul x₂ deg_lex_monomial_order
      have := totalDegree_mul x₃ x₄
      omega
    · have := nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (x₂ * deg_lex_monomial_order) (x₃ * x₄)
      have h1 := (maxCoeff_mul_le x₂ deg_lex_monomial_order).trans (Nat.mul_le_mul f2 nm)
      have h2 := (maxCoeff_mul_le x₃ x₄).trans (Nat.mul_le_mul parametric_hypotheses_imply_cardinality_bound pair_four_eq_and)
      omega

end Relations

abbrev bounded_degree_exponent_type_iterate_growth_coefficient (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_bounded_degree_exponents (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem quartic_bound_inequality_two (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have zero_le_w_mul_d : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have h_geom_sum : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, h_geom_sum]
        ring

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_degree_bounds
