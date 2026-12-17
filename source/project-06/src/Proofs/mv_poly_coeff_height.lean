import Proofs.height_bound_statements

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds Lift main_estimates_and_descent has_small_degree_annihilator trivial_square_zero_spec cauchy_determinant height_bound_from_witness)
open Fintype (card)

private def sum_nat_abs_coeffs_height_bounds_transfer {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_nat_abs_coeffs_extend_finset {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_nat_abs_coeffs_height_bounds_transfer P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  rw [sum_nat_abs_coeffs_extend_finset (support_add (p := P) (q := Q)),
    sum_nat_abs_coeffs_extend_finset (Finset.subset_union_left (s₂ := Q.support)),
    sum_nat_abs_coeffs_extend_finset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    simp only [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem sum_nat_abs_coeffs_neg {σ : Type} (P : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (-P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer, support_neg, Int.natAbs_neg]

private theorem sum_nat_abs_coeffs_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) : sum_nat_abs_coeffs_height_bounds_transfer (P * X i) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  unfold sum_nat_abs_coeffs_height_bounds_transfer
  rw [support_mul_X, Finset.sum_map]
  simp only [addRightEmbedding_apply, coeff_mul_X]

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem degree_bound_rename_injective {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : sum_nat_abs_coeffs_height_bounds_transfer (rename f P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
    unfold sum_nat_abs_coeffs_height_bounds_transfer
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  exact (le_of_eq h).trans hP.2

private theorem degree_bound_QX_minus_P {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (i : σ) (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g Q) : main_estimates_and_descent (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (Nat.le_succ g))), ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · calc sum_nat_abs_coeffs_height_bounds_transfer (Q * X i - P) ≤ sum_nat_abs_coeffs_height_bounds_transfer (Q * X i) + sum_nat_abs_coeffs_height_bounds_transfer (-P) := by
          rw [sub_eq_add_neg]; exact mvpoly_coeff_sum_triangle _ _
      _ = sum_nat_abs_coeffs_height_bounds_transfer Q + sum_nat_abs_coeffs_height_bounds_transfer P := by rw [sum_nat_abs_coeffs_mul_X, sum_nat_abs_coeffs_neg]
      _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hQ.2 hP.2
      _ = 2 ^ (g + 1) := by ring

private theorem g_lower_bound_linear {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  ((Nat.pow_one (b + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

private theorem lift_growth_at_least_2b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private theorem iterate_monotone_in_exponent_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (by have := g_lower_bound_linear hG b; omega) h

private theorem lift_double_iterate_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g N : ℕ} (h : g ≤ N) :
    (g + 1) * (1 + g * G g) + N ≤ G (G N) := by
  have h_vec_mul_zero_2 : G g ≤ G N := hG.1 h
  have hNM : N + 2 ≤ G N := g_lower_bound_linear hG N
  have h3 : (G N + 2) ^ 3 ≤ G (G N) :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ G N + 2)).trans (hG.2 (G N))
  have exp_nilpotent_intertiner : (G N + 2) ^ 3 = (G N + 1) * (1 + G N * G N) + G N + (5 * G N * G N + 10 * G N + 7) := by ring
  have hm : (g + 1) * (1 + g * G g) ≤ (G N + 1) * (1 + G N * G N) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul (by omega) h_vec_mul_zero_2) 1)
  omega

private theorem lift_double_growth_bound {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * G ((g + 1) * (1 + g * G g)) ≤ G' g := by
  have h1 : G ((g + 1) * (1 + g * G g)) ≤ G^[3] g := hL.1.1 (by have := lift_double_iterate_lower_bound hL.1 (le_refl g); omega)
  have h2 : 2 * G^[3] g ≤ G^[4] g := lift_growth_at_least_2b hL.1 _ |>.trans_eq (Function.iterate_succ_apply' _ _ _).symm
  have h3 := iterate_monotone_in_exponent_height_bounds_transfer hL.1 (by norm_num : 4 ≤ 99) g
  have h4 := hL.2 g
  omega

private theorem iterated_lift_v_bound (hT : properties_algebraic_number_theory_minkowski) {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ)
    (F : Type) [Field F] [NumberField F] :
    1 + height_error_bound (G ((g + 1) * (1 + g * G g))) F ≤ height_error_bound (G' g) F := by
  obtain ⟨-, hmono, independent_on_Z, -, hmul⟩ := hT F
  set B := G ((g + 1) * (1 + g * G g))
  have hB : 1 ≤ B := by have := g_lower_bound_linear hL.1 ((g + 1) * (1 + g * G g)); omega
  have h1 : (1 : ℝ) ≤ height_error_bound B F := (by exact_mod_cast hB : (1 : ℝ) ≤ B).trans (independent_on_Z B)
  have h2 : ((2 : ℕ) : ℝ) * height_error_bound B F ≤ height_error_bound (2 * B) F := hmul B 2
  have h3 : height_error_bound (2 * B) F ≤ height_error_bound (G' g) F := hmono _ _ (lift_double_growth_bound hL g)
  push_cast at h2
  linarith

section section_local
variable {σ ν κ : Type}

private def sum_inr_left_assoc (σ ν κ : Type) : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem sum_inr_left_assoc_injective : Function.Injective (sum_inr_left_assoc σ ν κ) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩

private theorem sum_decompose_sigma_inr_inr [Fintype σ] [Fintype ν] [Fintype κ] {R : Type} [AddCommMonoid R] (f : σ ⊕ (ν ⊕ κ) → R) :
    ∑ l, f l = ∑ l, f (sum_inr_left_assoc σ ν κ l) + ∑ k, f (.inr (.inr k)) := by
  simp [Fintype.sum_sum_type, sum_inr_left_assoc, add_assoc]

private def extend_linear_system (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename (sum_inr_left_assoc σ ν κ) (ρ i))
    fun k => rename (sum_inr_left_assoc σ ν κ) (q k) * X (.inr (.inr k)) - rename (sum_inr_left_assoc σ ν κ) (p k)

private theorem pderiv_inr_inr_rename_zero (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (sum_inr_left_assoc σ ν κ) P) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm => ?_
  obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ hm
  cases i <;> simp [sum_inr_left_assoc] at hi

private theorem solution_extension_preserved [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {F : Type} [Field F] {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F}
    (hT : trivial_square_zero_spec ρ x v) (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (boolean_component_weight : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    trivial_square_zero_spec (extend_linear_system ρ p q) (Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u))
      (fun s => Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) := by
  set y : σ ⊕ (ν ⊕ κ) → F := Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)
  have hyx : y ∘ sum_inr_left_assoc σ ν κ = x := by
    funext l; cases l <;> rfl
  have h_y_le_u_sq : ∀ k, y (.inr (.inr k)) = u k := fun k => rfl
  have heval : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, aeval y (rename (sum_inr_left_assoc σ ν κ) P) = aeval x P := fun P => by
    rw [aeval_rename, hyx]
  have germ_weighted_count : ∀ l (P : MvPolynomial (σ ⊕ ν) ℤ),
      pderiv (sum_inr_left_assoc σ ν κ l) (rename (sum_inr_left_assoc σ ν κ) P) = rename (sum_inr_left_assoc σ ν κ) (pderiv l P) :=
    fun l P => pderiv_rename sum_inr_left_assoc_injective l P
  have h_sum_k_property : ∀ (l : σ ⊕ ν) (k : κ),
      pderiv (sum_inr_left_assoc σ ν κ l) (X (.inr (.inr k)) : MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ) = 0 := fun l k =>
    pderiv_X_of_ne (by cases l <;> simp [sum_inr_left_assoc])
  have hnew : ∀ k k', aeval y (pderiv (.inr (.inr k)) (extend_linear_system ρ p q (.inr k'))) =
      if k' = k then aeval x (q k) else 0 := fun k k' => by
    by_cases h : k' = k
    · subst h; simp [extend_linear_system, pderiv_inr_inr_rename_zero, heval]
    · simp [extend_linear_system, pderiv_inr_inr_rename_zero, h, pderiv_X_of_ne (fun e => h (Sum.inr_injective (Sum.inr_injective e)))]
  refine ⟨fun i => ?_, ?_, fun s t => hT.2.2.1 s t, fun s i => ?_⟩
  · cases i with
    | inl i => simp [extend_linear_system, heval, hT.1 i]
    | inr k => simp [extend_linear_system, heval, h_y_le_u_sq, (hu k).2]
  · let C : Matrix κ ν F := Matrix.of fun k j => aeval y (pderiv (.inr (.inl j)) (extend_linear_system ρ p q (.inr k)))
    have left_kernel_of_one_minus_eps : (Matrix.of fun i j => aeval y (pderiv (.inr j) (extend_linear_system ρ p q i))) =
        Matrix.fromBlocks (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) 0 C
          (Matrix.diagonal fun k => aeval x (q k)) := by
      ext i j
      rcases i with i | k <;> rcases j with j | j
      · exact (congrArg (aeval y) (germ_weighted_count (.inr j) (ρ i))).trans (heval _)
      · simp [extend_linear_system, pderiv_inr_inr_rename_zero]
      · rfl
      · rw [Matrix.of_apply, hnew, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        by_cases h : k = j
        · subst h; simp
        · simp [h]
    rw [left_kernel_of_one_minus_eps, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.mpr fun k _ => (hu k).1)
  · rw [sum_decompose_sigma_inr_inr]
    cases i with
    | inl i =>
      have h := hT.2.2.2 s i
      simp only [extend_linear_system, Sum.elim_inl, pderiv_inr_inr_rename_zero, map_zero, mul_zero, Finset.sum_const_zero,
        add_zero, germ_weighted_count, heval]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases l <;> rfl
    | inr k =>
      have hk := boolean_component_weight s k
      have hsum : ∑ k', (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (.inr (.inr k')) *
          aeval y (pderiv (.inr (.inr k')) (extend_linear_system ρ p q (.inr k))) = v' s k * aeval x (q k) := by
        simp only [hnew]
        simp
      rw [hsum]
      have hold' : ∀ l, aeval y (pderiv (sum_inr_left_assoc σ ν κ l) (extend_linear_system ρ p q (.inr k))) =
          aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k)) := fun l => by
        simp [extend_linear_system, germ_weighted_count, heval, h_sum_k_property, h_y_le_u_sq]
        ring
      simp only [hold']
      have global_presentation_existence_conjecture_trivial : ∀ l, (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (sum_inr_left_assoc σ ν κ l) = v s l := by
        intro l; cases l <;> rfl
      simp only [global_presentation_existence_conjecture_trivial]
      have : ∑ l, v s l * (aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k))) =
          -∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hk]
      ring

end section_local

theorem growth_bound_main_theorem : implication_chain_step_2 := by
  intro valuation_subring_integral_2 G G' hL hQ hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu boolean_component_weight
  classical
  have card_kappa_le_g : card κ ≤ g := by omega
  have hgg' : g + 1 ≤ (g + 1) * (1 + g * G g) := Nat.le_mul_of_pos_right _ (by omega)
  have hc : card (σ ⊕ (ν ⊕ κ)) ≤ (g + 1) * (1 + g * G g) := by
    simp only [Fintype.card_sum] at hcard ⊢; omega
  have hb : ∀ i, main_estimates_and_descent ((g + 1) * (1 + g * G g)) (extend_linear_system ρ p q i) := by
    rintro (i | k)
    · exact integrality_degree_monotone_polynomial_homogenization_lift (by omega) (degree_bound_rename_injective sum_inr_left_assoc_injective (hρ i))
    · exact integrality_degree_monotone_polynomial_homogenization_lift hgg' (degree_bound_QX_minus_P _ (degree_bound_rename_injective sum_inr_left_assoc_injective (hpq k).1)
        (degree_bound_rename_injective sum_inr_left_assoc_injective (hpq k).2))
  rcases hF _ σ (ν ⊕ κ) (extend_linear_system ρ p q) hc hb F _ _ (solution_extension_preserved hT hu boolean_component_weight) with hE | hF'
  · exact Or.inl (eval_vanishes_monotone ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (lift_double_growth_bound hL g)) hE)
  refine Or.inr fun a b ha hb' => (hF' (fun w t => .inr (.inr (a w t))) (fun w t => .inr (.inr (b w t))) ha hb').trans ?_
  set d := finrank ℚ F with hd
  set S := ∑ l, logHeight₁ (x l) with hS
  have finrank_pos_3 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hu1 : ∀ k, logHeight₁ (u k) ≤ G g * (d + S) := fun k => by
    have h := hQ g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [diophantine_approximation_height_bounds.ht, ← Finset.sum_div] at h
    rw [← hd, ← hS] at h
    have h2 : logHeight₁ (u k) / d * d ≤ G g * (1 + S / d) * d := mul_le_mul_of_nonneg_right h finrank_pos_3.le
    rw [div_mul_cancel₀ _ finrank_pos_3.ne'] at h2
    calc logHeight₁ (u k) ≤ G g * (1 + S / d) * d := h2
      _ = G g * (d + S) := by field_simp
  have hU : ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      S + card κ * (G g * (d + S)) := by
    rw [sum_decompose_sigma_inr_inr]
    refine add_le_add (le_of_eq ?_) ?_
    · exact Finset.sum_congr rfl fun l _ => by cases l <;> rfl
    · calc ∑ k, logHeight₁ (u k) ≤ ∑ _k : κ, (G g * (d + S) : ℝ) := Finset.sum_le_sum fun k _ => hu1 k
        _ = card κ * (G g * (d + S)) := by simp
  have hm1 : ((1 + card κ * G g : ℕ) : ℝ) * (g + 1) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : (1 + card κ * G g) * (g + 1) ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) card_kappa_le_g
      nlinarith
    exact_mod_cast this
  have exponential_inverse_for_level_two : ((card κ * G g : ℕ) : ℝ) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : card κ * G g ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) card_kappa_le_g
      nlinarith
    exact_mod_cast this
  have hθ := mul_le_mul_of_nonneg_left (iterated_lift_v_bound valuation_subring_integral_2 hL g F) finrank_pos_3.le
  set g' := (g + 1) * (1 + g * G g)
  have hpos : (0 : ℝ) < g' + 1 := by positivity
  have first_map_eq : 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      1 / ((g : ℝ) + 1) * S + d := by
    push_cast at hm1 exponential_inverse_for_level_two
    have h1 : (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith
    have h2 : ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      exact exponential_inverse_for_level_two
    calc 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l)
        ≤ 1 / ((g' : ℝ) + 1) * ((1 + (card κ : ℝ) * G g) * S + (card κ : ℝ) * G g * d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) * S + ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) * d := by
          ring
      _ ≤ 1 / ((g : ℝ) + 1) * S + 1 * d :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hS0) (mul_le_mul_of_nonneg_right h2 finrank_pos_3.le)
      _ = 1 / ((g : ℝ) + 1) * S + d := by ring
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
