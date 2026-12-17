module
public import Proofs.homogeneous_derivation_gluing
public import Proofs.poly_substitution_law
public import Proofs.absolute_value_height_bound
public import Proofs.place_growth_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.power_derivative_property
open NumberField Height Module MvPolynomial

private theorem aeval_total_degree_bound_galois_descent_height_bounds {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have H_product_rule : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact H_product_rule.trans (Nat.mul_le_mul_right D this)

private def option_sum_swap_galois_descent_height_bounds {r : ℕ} : Option (Fin (r + 1) ⊕ Fin (r + 1)) → Fin (r + 1) ⊕ Option (Fin (r + 1))
  | none => Sum.inr none
  | some (Sum.inl i) => Sum.inl i
  | some (Sum.inr j) => Sum.inr (some j)

private def rename_polynomial_option {r : ℕ} (q : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ) :
    MvPolynomial (Fin (r + 1) ⊕ Option (Fin (r + 1))) ℤ :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (X (Sum.inr none)) fun l => rename option_sum_swap_galois_descent_height_bounds (ql l)) q

private theorem aeval_sum_alg_equiv_eq_map {σ τ L : Type} [CommRing L] (b : τ → L) (P : MvPolynomial (σ ⊕ τ) ℤ) :
    aeval (Sum.elim X fun o => C (b o)) P =
      map (aeval b : MvPolynomial τ ℤ →ₐ[ℤ] L).toRingHom (sumAlgEquiv ℤ σ τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sumAlgEquiv_C_inl, MvPolynomial.algebraMap_apply]
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p o hp => rcases o with i | j <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

private theorem aeval_composition_lift {k L : Type} [Field k] [CommRing L] [Algebra k L] {θ : k} {r : ℕ}
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    substitute_law_into_polynomial (derivations_and_power_series_independence.eval_poly_ring_hom θ q)
        (fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l)) y =
      aeval (Sum.elim X fun o : Option (Fin (r + 1)) => C (o.elim (algebraMap k L θ) y)) (rename_polynomial_option q ql) := by
  set H : Fin (r + 1) ⊕ Option (Fin (r + 1)) → MvPolynomial (Fin (r + 1)) L :=
    Sum.elim X fun o => C (o.elim (algebraMap k L θ) y)
  have h1 : ∀ p : MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ,
      aeval (Sum.elim X fun l' => C (y l'))
          (aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) p :
            MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) = aeval (H ∘ option_sum_swap_galois_descent_height_bounds) p := by
    intro p
    have := congrArg (fun φ => φ p) (MvPolynomial.comp_aeval (R := ℤ)
      (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) =>
        (o.elim (C θ) X : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k))
      ((aeval (Sum.elim X fun l' => C (y l')) :
        MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) L).restrictScalars ℤ))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    rw [this]
    refine congrArg (fun f => (aeval f : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L) p) (funext fun o => ?_)
    rcases o with _ | i | j <;> simp [H, option_sum_swap_galois_descent_height_bounds, MvPolynomial.algebraMap_apply]
  have h2 := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := ℤ)
    (fun o : Option (Fin (r + 1)) => (o.elim (C θ) X : MvPolynomial (Fin (r + 1)) k))
    ((aeval fun l => aeval (Sum.elim X fun l' => C (y l'))
      (aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :
        MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
      MvPolynomial (Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) L).restrictScalars ℤ))
  have h3 := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := ℤ)
    (fun o : Option (Fin (r + 1)) => o.elim (X (Sum.inr none)) fun l => rename option_sum_swap_galois_descent_height_bounds (ql l))
    (aeval H : MvPolynomial (Fin (r + 1) ⊕ Option (Fin (r + 1))) ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2 h3
  simp only [substitute_law_into_polynomial, derivations_and_power_series_independence.eval_poly_ring_hom, rename_polynomial_option]
  rw [h2, h3]
  refine congrArg (fun f => (aeval f : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L) q) (funext fun o => ?_)
  rcases o with _ | l
  · simp [H, MvPolynomial.algebraMap_apply]
  · simp only [Option.elim_some, aeval_X, aeval_rename]
    exact h1 (ql l)

private theorem mvpoly_bound_monotone {τ : Type} {a b : ℕ} {p : MvPolynomial τ ℤ} (h : a ≤ b)
    (hp : bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure a p) : bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure b p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem g_times_max_g_one (g : ℕ) : g * max g 1 = g ^ 2 := by
  rcases Nat.eq_zero_or_pos g with rfl | h
  · simp
  · rw [max_eq_left h, sq]

private theorem composed_poly_degree_bound_galois_descent_height_bounds {g r : ℕ} {q : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ} (hq : bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q)
    (q_ne_zero_2 : ∀ l, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g (ql l)) : bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (g ^ 2 + g) (rename_polynomial_option q ql) := by
  have hf : ∀ o : Option (Fin (r + 1)), bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (max g 1)
      (o.elim (X (Sum.inr none)) fun l => rename option_sum_swap_galois_descent_height_bounds (ql l)) := by
    rintro (_ | l)
    · exact mvpoly_bound_monotone (le_max_right g 1) ((bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Fin (r + 1) ⊕ Option (Fin (r + 1)))
        (Fin (r + 1) ⊕ Option (Fin (r + 1))) 0 0 0 0).2.2.1 _)
    · obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_20, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _
        (Fin (r + 1) ⊕ Option (Fin (r + 1))) g g (ql l) (ql l)
      exact mvpoly_bound_monotone (le_max_left g 1) (h_aeval_eq_20 (q_ne_zero_2 l) option_sum_swap_galois_descent_height_bounds)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_aeval_zero_9, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ _ g (max g 1) q q
  have := h_aeval_zero_9 hq _ hf
  rwa [g_times_max_g_one, add_comm] at this

theorem total_degree_bound_g_squared {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {σ : MvPolynomial (Fin (r + 1)) k}
    {law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hσ : field_extension_data g θ σ)
    (analyticity_hyp : ∀ l, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law l)
    {L : Type} [Field L] [Algebra k L] (y : Fin (r + 1) → L) : (substitute_law_into_polynomial σ law y).totalDegree ≤ g ^ 2 := by
  obtain ⟨q, hq, rfl⟩ := hσ
  choose ql h_ql_exists q_ne_zero_2 using analyticity_hyp
  obtain rfl : law = fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :=
    funext fun l => (q_ne_zero_2 l).symm
  rw [aeval_composition_lift]
  refine (aeval_total_degree_bound_galois_descent_height_bounds (D := 1) _ (fun o => ?_) _).trans ?_
  · rcases o with i | o <;> simp [totalDegree_X]
  · rw [mul_one, rename_polynomial_option]
    refine (aeval_total_degree_bound_galois_descent_height_bounds (D := max g 1) _ (fun o => ?_) _).trans ?_
    · rcases o with _ | l
      · simp [totalDegree_X]
      · exact (totalDegree_rename_le _ _).trans ((h_ql_exists l).1.trans (le_max_left _ _))
    · rw [← g_times_max_g_one]
      exact Nat.mul_le_mul_right _ hq.1

theorem log_height_coeff_bound_galois_descent_height_bounds {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ}
    {σ : MvPolynomial (Fin (r + 1)) k} {law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (mu_factor : bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : field_extension_data g θ σ)
    (analyticity_hyp : ∀ l, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law l)
    {L : Type} [Field L] [NumberField L] [Algebra k L] (y : Fin (r + 1) → L) (b : Fin (r + 1)) (hb : y b = 1)
    {β : Type} [Finite β] (m : β → Fin (r + 1) →₀ ℕ) :
    logHeight (fun e => (substitute_law_into_polynomial σ law y).coeff (m e)) ≤
      (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ L := by
  have := Fintype.ofFinite β
  obtain ⟨q, hq, rfl⟩ := hσ
  choose ql h_ql_exists q_ne_zero_2 using analyticity_hyp
  obtain rfl : law = fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :=
    funext fun l => (q_ne_zero_2 l).symm
  set t := algebraMap k L θ
  set w : Option (Fin (r + 1)) → L := fun o => o.elim t y
  set Q : (Fin (r + 1) →₀ ℕ) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun a => (sumAlgEquiv ℤ (Fin (r + 1)) (Option (Fin (r + 1))) (rename_polynomial_option q ql)).coeff a
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, -, -, -, -, -, -, -, -, -, -, -, -, hsplit, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Fin (r + 1))
    (Option (Fin (r + 1))) (g ^ 2 + g) 0 0 0
  set E := (Fintype.equivFinOfCardEq (Fintype.card_option (α := β))).symm
  have hQb : ∀ j, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (g ^ 2 + g) ((E j).elim 0 fun e => Q (m e)) := by
    intro j
    rcases E j with _ | e
    · exact house_zero_eq_zero_house_function_and_theta_polynomials
    · exact hsplit _ (composed_poly_degree_bound_galois_descent_height_bounds hq h_ql_exists) _
  have hy0 : y ≠ 0 := fun h => by simp [h] at hb
  have hmul : logHeight (fun o : Option (Option (Fin (r + 1))) => o.elim 1 w) ≤ logHeight₁ t + logHeight y := by
    rw [logHeight₁_eq_logHeight, ← logHeight_fun_mul_eq (by simp) hy0]
    have : (fun o : Option (Option (Fin (r + 1))) => o.elim 1 w) =
        (fun a : Fin 2 × Fin (r + 1) => ![t, 1] a.1 * y a.2) ∘
          fun o => o.elim ((1 : Fin 2), b) fun o' => o'.elim ((0 : Fin 2), b) fun j => ((1 : Fin 2), j) := by
      funext o
      rcases o with _ | _ | j <;> simp [w, hb]
    rw [this]
    exact logHeight_comp_le _ _
  have height_eq_one_when_in_ring : logHeight₁ t ≤ finrank ℚ L * g :=
    derivations_and_power_series_independence.algebraic_independence_bounding.log_height_bound_from_polynomial hμ mu_factor hθ L
  have complex_sign_to_zmod2 := derivations_and_power_series_independence.schmidt_bunnell_jacobian.log_height_bound_schmidt_bunnell_jacobian_2 (S := g ^ 2 + g)
    (fun j => (E j).elim 0 fun e => Q (m e)) hQb w
  calc logHeight (fun e => (substitute_law_into_polynomial (derivations_and_power_series_independence.eval_poly_ring_hom θ q)
        (fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l)) y).coeff (m e))
      = logHeight (fun e => aeval w (Q (m e))) := by
        congr 1
        funext e
        rw [aeval_composition_lift, aeval_sum_alg_equiv_eq_map, coeff_map]
        rfl
    _ ≤ logHeight (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e))) :=
        logHeight_comp_le (some : β → Option β) (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e)))
    _ = logHeight (fun j => aeval w ((E j).elim 0 fun e => Q (m e))) :=
        (logHeight_comp_equiv E (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e)))).symm
    _ ≤ _ := complex_sign_to_zmod2
    _ ≤ (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ L := by
        have hS : (0 : ℝ) ≤ (g : ℝ) ^ 2 + g := by positivity
        have hd : (0 : ℝ) ≤ finrank ℚ L := by positivity
        have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        have e1 := mul_le_mul_of_nonneg_left (hmul.trans (add_le_add height_eq_one_when_in_ring (le_refl (logHeight y)))) hS
        have e2 := mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg hS hd)
        push_cast
        nlinarith [e1, e2]

end valuation_height_bounds_3.derivation_height_main.power_derivative_property
