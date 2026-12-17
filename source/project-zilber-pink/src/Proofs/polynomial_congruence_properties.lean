import Proofs.minkowski_aux_polynomials

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.polynomial_congruence_approximation
open NumberField Module MvPolynomial

section combinatorial_structure_probabilistic_independence_bounds_3
variable {R : Type} [CommRing R] {r : ℕ}

theorem congruent_mod_iff_sub_zero {m : ℕ} {η η' : MvPolynomial (Fin r) R} : polynomial_truncation_agreement m η η' ↔ polynomial_truncation_agreement m (η - η') 0
    := by
  unfold polynomial_truncation_agreement
  simp [sub_eq_zero]

theorem polynomial_truncation_agreement.trans' {m : ℕ} {η η' η'' : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m η η') (h' : polynomial_truncation_agreement m
    η' η'') :
    polynomial_truncation_agreement m η η'' := fun μ hμ => (h μ hμ).trans (h' μ hμ)

theorem polynomial_truncation_agreement.symm' {m : ℕ} {η η' : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m η η') : polynomial_truncation_agreement m η' η :=
  fun μ hμ => (h μ hμ).symm

theorem polynomial_truncation_agreement.mono {m k : ℕ} {η η' : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m η η') (hk : k ≤ m) :
    polynomial_truncation_agreement k η η' :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hk)

theorem polynomial_truncation_agreement.add {m : ℕ} {α β γ ε : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m α β) (h' : polynomial_truncation_agreement m γ ε) :
    polynomial_truncation_agreement m (α + γ) (β + ε) := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]

theorem polynomial_truncation_agreement.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {m : ℕ} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R}
    (h : ∀ i ∈ t, polynomial_truncation_agreement m (α i) (β i)) : polynomial_truncation_agreement m (∑ i ∈ t, α i) (∑ i ∈ t, β i) := by
  intro μ hμ
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi μ hμ

theorem polynomial_truncation_agreement.degree_bound_smul {m : ℕ} {α β : MvPolynomial (Fin r) R} (c : R) (h : polynomial_truncation_agreement m α β) :
    polynomial_truncation_agreement m (C c * α) (C c * β) := by
  intro μ hμ
  rw [coeff_C_mul, coeff_C_mul, h μ hμ]

theorem mul_add_degree {m k : ℕ} {α β : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m α 0) (h' : polynomial_truncation_agreement k β
    0) :
    polynomial_truncation_agreement (m + k) (α * β) 0 := by
  intro μ hμ
  have e : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by simp
  rw [coeff_mul, e]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree < m + k := by rw [← map_add, hx]; exact hμ
  by_cases h1 : x.1.degree < m
  · simp [h x.1 h1]
  · simp [h' x.2 (by omega)]

theorem polynomial_truncation_agreement.mul {m k : ℕ} {α β α' β' : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement (m + 1) α β) (h0 :
    polynomial_truncation_agreement m α 0)
    (h' : polynomial_truncation_agreement (k + 1) α' β') (k_nonneg : polynomial_truncation_agreement k α' 0) : polynomial_truncation_agreement (m + k + 1) (α * α') (β * β') := by
  have hβ : polynomial_truncation_agreement m β 0 := polynomial_truncation_agreement.trans' (polynomial_truncation_agreement.symm' (polynomial_truncation_agreement.mono h (Nat.le_succ m))) h0
  rw [congruent_mod_iff_sub_zero] at h h' ⊢
  have e : α * α' - β * β' = (α - β) * α' + β * (α' - β') := by ring
  rw [e]
  have h1 := mul_add_degree h k_nonneg
  have h2 := mul_add_degree hβ h'
  have h3 := polynomial_truncation_agreement.add (polynomial_truncation_agreement.mono h1 (show m + k + 1 ≤ m + 1 + k by omega))
    (polynomial_truncation_agreement.mono h2 (show m + k + 1 ≤ m + (k + 1) by omega))
  rwa [add_zero] at h3

theorem polynomial_truncation_agreement.pow {k : ℕ} {α β : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement (k + 1) α β) (h0 : polynomial_truncation_agreement k α
    0) (n : ℕ) :
    polynomial_truncation_agreement (n * k + 1) (α ^ n) (β ^ n) ∧ polynomial_truncation_agreement (n * k) (α ^ n) 0 := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ⟨polynomial_truncation_agreement.mul ih.1 ih.2 h h0, mul_add_degree ih.2 h0⟩

theorem polynomial_truncation_agreement.approx_prod {ι : Type} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R} (n : ι → ℕ)
    (h : ∀ i ∈ t, polynomial_truncation_agreement 2 (α i) (β i)) (h0 : ∀ i ∈ t, polynomial_truncation_agreement 1 (α i) 0) :
    polynomial_truncation_agreement (∑ i ∈ t, n i + 1) (∏ i ∈ t, α i ^ n i) (∏ i ∈ t, β i ^ n i) ∧
      polynomial_truncation_agreement (∑ i ∈ t, n i) (∏ i ∈ t, α i ^ n i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | insert i t hi ih =>
    have hp := polynomial_truncation_agreement.pow (h i (Finset.mem_insert_self i t)) (h0 i (Finset.mem_insert_self i t)) (n
        i)
    simp only [mul_one] at hp
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨polynomial_truncation_agreement.mul hp.1 hp.2 ih'.1 ih'.2, mul_add_degree hp.2 ih'.2⟩

theorem approx_truncation {a : ℕ} {η : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement a η 0) :
    polynomial_truncation_agreement (a + 1) η (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η.coeff μ)) := by
  intro ν hν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | heq
  · rw [h ν hlt, show (0 : MvPolynomial (Fin r) R).coeff ν = 0 by simp]
    refine (Finset.sum_eq_zero fun μ hμ => ite_eq_right_iff.mpr fun hμν => ?_).symm
    subst hμν
    exfalso
    rw [Finset.mem_finsuppAntidiag] at hμ
    have : μ.degree = a := by rw [Finsupp.degree_eq_sum]; exact hμ.1
    omega
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ kernel_nonzero
      exact ite_eq_right_iff.mpr fun h => absurd h kernel_nonzero
    · intro hν'
      exfalso
      apply hν'
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [← Finsupp.degree_eq_sum]; exact heq, Finset.subset_univ _⟩

end combinatorial_structure_probabilistic_independence_bounds_3

section Taylor
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
theorem eval_map_approx_constant (s : Fin r → 𝓞 F) (Q : MvPolynomial (Fin r) ℤ) :
    polynomial_truncation_agreement 1 (polynomial_evaluation_shift s Q) (C (aeval s Q)) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    exact hμ
  subst hμ0
  rw [coeff_zero_C, ← constantCoeff_eq]
  unfold polynomial_evaluation_shift
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [NumberField F] in
theorem eval_map_additive (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    polynomial_evaluation_shift s (P + Q) = polynomial_evaluation_shift s P + polynomial_evaluation_shift s Q := map_add _ P Q

omit [NumberField F] in
theorem approximable_mul_image (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    polynomial_evaluation_shift s (P * Q) = polynomial_evaluation_shift s P * polynomial_evaluation_shift s Q := map_mul _ P Q

omit [NumberField F] in
theorem eval_map_sum {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    polynomial_evaluation_shift s (∑ i ∈ t, P i) = ∑ i ∈ t, polynomial_evaluation_shift s (P i) := map_sum _ P t

omit [NumberField F] in
theorem eval_map_prod_pow {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin
    r) ℤ)
    (n : ι → ℕ) : polynomial_evaluation_shift s (∏ i ∈ t, P i ^ n i) = ∏ i ∈ t, polynomial_evaluation_shift s (P i) ^ n i := by
  simp only [polynomial_evaluation_shift, map_prod, map_pow]

omit [NumberField F] in
theorem eval_map_prod {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    polynomial_evaluation_shift s (∏ i ∈ t, P i) = ∏ i ∈ t, polynomial_evaluation_shift s (P i) := map_prod _ P t

omit [NumberField F] in
theorem ideal_power_approximation_2 {ι : Type} [Fintype ι] (s : Fin r → 𝓞 F)
    (κ : ι → MvPolynomial (Fin r) ℤ) (hκ : ∀ j, aeval s (κ j) = 0) (n : ℕ) (x : MvPolynomial (Fin
        r) ℤ)
    (hx : x ∈ Ideal.span (Set.range κ) ^ n) : ∃ q : (Fin n → ι) → 𝓞 F,
      polynomial_truncation_agreement (n + 1) (polynomial_evaluation_shift s x) (∑ f, C (q f) * polynomial_evaluation_shift s (∏ k, κ (f k))) := by
  classical
  have h_kappa_ge_one : ∀ j, polynomial_truncation_agreement 1 (polynomial_evaluation_shift s (κ j)) 0 := fun j => by
    have h := eval_map_approx_constant s (κ j)
    rwa [hκ j, map_zero] at h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ α : MvPolynomial (Fin r) (𝓞 F), polynomial_truncation_agreement 0 α 0 := fun _ μ hμ => absurd hμ
      (Nat.not_lt_zero _)
  have H_product_rule : ∀ (i : ℕ) (f : Fin i → ι), polynomial_truncation_agreement i (polynomial_evaluation_shift s (∏ k, κ (f k))) 0 := by
    intro i
    induction i with
    | zero => exact fun _ => house_zero_eq_zero_house_function_and_theta_polynomials _
    | succ i ih =>
      intro f
      have h := mul_add_degree (h_kappa_ge_one (f 0)) (ih (fun k => f k.succ))
      rw [show 1 + i = i + 1 by omega] at h
      simpa only [Fin.prod_univ_succ, polynomial_evaluation_shift, map_mul] using h
  have log_height_bound_2 : ∀ (i : ℕ) (q : (Fin i → ι) → 𝓞 F),
      polynomial_truncation_agreement i (∑ f, C (q f) * polynomial_evaluation_shift s (∏ k, κ (f k))) 0 := by
    intro i q
    have h := polynomial_truncation_agreement.height_sum_le_bounded_arithmetic_instances_3 (m := i) (Finset.univ : Finset (Fin i → ι))
      (α := fun f => C (q f) * polynomial_evaluation_shift s (∏ k, κ (f k))) (β := fun _ => 0)
      (fun f _ => by simpa only [zero_add] using mul_add_degree (house_zero_eq_zero_house_function_and_theta_polynomials (C (q f))) (H_product_rule i f))
    simpa only [Finset.sum_const_zero] using h
  refine Submodule.pow_induction_on_left' (M := Ideal.span (Set.range κ))
    (C := fun n x _ => ∃ q : (Fin n → ι) → 𝓞 F,
      polynomial_truncation_agreement (n + 1) (polynomial_evaluation_shift s x) (∑ f, C (q f) * polynomial_evaluation_shift s (∏ k, κ (f k)))) ?_ ?_ ?_ hx
  · intro Q
    refine ⟨fun _ => aeval s Q, ?_⟩
    simpa [polynomial_evaluation_shift] using eval_map_approx_constant s Q
  · rintro x y i - - ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h := polynomial_truncation_agreement.add hq hq'
    rw [← Finset.sum_add_distrib] at h
    simpa only [polynomial_evaluation_shift, map_add, Pi.add_apply, add_mul] using h
  · rintro m hm i x - ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    set A : MvPolynomial (Fin r) (𝓞 F) := ∑ j, C (aeval s (c j)) * polynomial_evaluation_shift s (κ j) with ha_def_2
    set bounded_strip_region : MvPolynomial (Fin r) (𝓞 F) := ∑ f, C (q f) * polynomial_evaluation_shift s (∏ k, κ (f k)) with b_def
    have hA : polynomial_truncation_agreement 2 (polynomial_evaluation_shift s (∑ j, c j * κ j)) A := by
      have h := polynomial_truncation_agreement.height_sum_le_bounded_arithmetic_instances_3 (m := 2) (Finset.univ : Finset ι)
        (α := fun j => polynomial_evaluation_shift s (c j) * polynomial_evaluation_shift s (κ j))
        (β := fun j => C (aeval s (c j)) * polynomial_evaluation_shift s (κ j))
        (fun j _ => polynomial_truncation_agreement.mul (m := 0) (k := 1) (eval_map_approx_constant s (c j)) (house_zero_eq_zero_house_function_and_theta_polynomials _)
          (fun μ _ => rfl) (h_kappa_ge_one j))
      rw [ha_def_2]
      simpa only [polynomial_evaluation_shift, map_sum, map_mul] using h
    have h_poly_coeff_nonneg : polynomial_truncation_agreement 1 A 0 := by
      have h := polynomial_truncation_agreement.height_sum_le_bounded_arithmetic_instances_3 (m := 1) (Finset.univ : Finset ι)
        (α := fun j => C (aeval s (c j)) * polynomial_evaluation_shift s (κ j)) (β := fun _ => 0)
        (fun j _ => by simpa only [zero_add] using mul_add_degree (house_zero_eq_zero_house_function_and_theta_polynomials (C (aeval s (c j)))) (h_kappa_ge_one
            j))
      rw [ha_def_2]
      simpa only [Finset.sum_const_zero] using h
    have hm0 : polynomial_truncation_agreement 1 (polynomial_evaluation_shift s (∑ j, c j * κ j)) 0 := polynomial_truncation_agreement.trans' (polynomial_truncation_agreement.mono hA (by
        norm_num)) h_poly_coeff_nonneg
    have hx0 : polynomial_truncation_agreement i (polynomial_evaluation_shift s x) 0 := polynomial_truncation_agreement.trans' (polynomial_truncation_agreement.mono hq (Nat.le_succ i)) (log_height_bound_2 i q)
    have h := polynomial_truncation_agreement.mul (m := 1) (k := i) hA hm0 hq hx0
    rw [show 1 + i + 1 = i.succ + 1 by omega] at h
    refine ⟨fun g => aeval s (c (g 0)) * q (fun k => g k.succ), ?_⟩
    have hsum : A * bounded_strip_region = ∑ g : Fin (i + 1) → ι,
        C (aeval s (c (g 0)) * q (fun k => g k.succ)) * polynomial_evaluation_shift s (∏ k, κ (g k)) := by
      rw [ha_def_2, b_def, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (i + 1) => ι) _ _ ?_
      rintro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
        polynomial_evaluation_shift, map_mul]
      ring
    rw [← hsum]
    simpa only [polynomial_evaluation_shift, map_mul] using h

end Taylor


section Bounds
variable {r : ℕ} {ℓ : ℝ}

theorem bounded_degree_coeff_condition.mono {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : bounded_degree_coeff_condition ℓ k P B) (hk :
    k ≤ k')
    (hB : B ≤ B') : bounded_degree_coeff_condition ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

theorem bounded_degree_coeff_condition.add {k : ℕ} {P P' : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : bounded_degree_coeff_condition ℓ k P B)
    (h' : bounded_degree_coeff_condition ℓ k P' B') : bounded_degree_coeff_condition ℓ k (P + P') (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans (max_le (h.1 i) (h'.1 i)), fun μ => ?_⟩
  rw [show (P + P').coeff μ = P.coeff μ + P'.coeff μ by simp, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ
        * μ.degree) :=
        add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)

theorem bounded_degree_coeff_condition.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {k : ℕ} (t : Finset ι) {P : ι → MvPolynomial (Fin r) ℤ} {B : ι → ℝ}
    (h : ∀ i ∈ t, bounded_degree_coeff_condition ℓ k (P i) (B i)) : bounded_degree_coeff_condition ℓ k (∑ i ∈ t, P i) (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact bounded_degree_coeff_condition.add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i
        (Finset.mem_insert_of_mem hi))

theorem bound_one : bounded_degree_coeff_condition (r := r) ℓ 0 1 1 := by
  classical
  refine ⟨fun i => by simp [degreeOf_one], fun μ => ?_⟩
  rw [coeff_one]
  split_ifs with hμ
  · subst hμ
    simp
  · simp

theorem bounded_degree_coeff_condition.pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), bounded_degree_coeff_condition ℓ k P B → bounded_degree_coeff_condition ℓ k'
        P' B' →
      bounded_degree_coeff_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {p : MvPolynomial (Fin r) ℤ} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : bounded_degree_coeff_condition ℓ k p b) (n : ℕ) :
    bounded_degree_coeff_condition ℓ (n * k) (p ^ n) (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2)) := by
  induction n with
  | zero => simpa using (bound_one (r := r) (ℓ := ℓ))
  | succ n ih =>
    have h1 := hmul (n * k) k (p ^ n) p _ _ ih h
    rw [← pow_succ] at h1
    refine bounded_degree_coeff_condition.mono h1 (le_of_eq (by ring)) ?_
    have h_ker_finrank_eq : (0 : ℝ) ≤ k * r := by positivity
    calc Real.exp (((n * k : ℕ) : ℝ) * r) * (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2) * b)
        = b ^ (n + 1) * Real.exp (((n * k : ℕ) : ℝ) * r + k * r * (n : ℝ) ^ 2) := by
          rw [Real.exp_add, pow_succ]; ring
      _ ≤ b ^ (n + 1) * Real.exp (k * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
          push_cast
          nlinarith [mul_nonneg h_ker_finrank_eq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

theorem bounded_degree_coeff_condition.approx_prod
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), bounded_degree_coeff_condition ℓ k P B → bounded_degree_coeff_condition ℓ k'
        P' B' →
      bounded_degree_coeff_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {ι : Type} (t : Finset ι) (p : ι → MvPolynomial (Fin r) ℤ) (n : ι → ℕ) {k : ℕ} {b : ℝ} (hb : 0
        ≤ b)
    (h : ∀ i ∈ t, bounded_degree_coeff_condition ℓ k (p i) b) :
    bounded_degree_coeff_condition ℓ ((∑ i ∈ t, n i) * k) (∏ i ∈ t, p i ^ n i)
      (b ^ (∑ i ∈ t, n i) * Real.exp (k * r * ((∑ i ∈ t, n i : ℕ) : ℝ) ^ 2)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (bound_one (r := r) (ℓ := ℓ))
  | @insert j t hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    set N := ∑ i ∈ t, n i
    set m := n j
    have hp := bounded_degree_coeff_condition.pow hmul hb (h j (Finset.mem_insert_self j t)) m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, pow_zero, one_mul, zero_add]
      exact ih'
    · have h1 := hmul (N * k) (m * k) _ _ _ _ ih' hp
      rw [mul_comm (∏ i ∈ t, p i ^ n i)] at h1
      refine bounded_degree_coeff_condition.mono h1 (le_of_eq (by ring)) ?_
      have h_ker_finrank_eq : (0 : ℝ) ≤ k * r := by positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ N := by positivity
      calc Real.exp (((N * k : ℕ) : ℝ) * r) * (b ^ N * Real.exp (k * r * (N : ℝ) ^ 2) *
            (b ^ m * Real.exp (k * r * (m : ℝ) ^ 2)))
          = b ^ (m + N) * Real.exp (((N * k : ℕ) : ℝ) * r + k * r * (N : ℝ) ^ 2 + k * r * (m : ℝ)
              ^ 2) := by
            rw [Real.exp_add, Real.exp_add, pow_add]; ring
        _ ≤ b ^ (m + N) * Real.exp (k * r * ((m + N : ℕ) : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
            push_cast
            nlinarith [mul_nonneg (mul_nonneg h_ker_finrank_eq hN) (by linarith : (0 : ℝ) ≤ 2 * m - 1)]

end Bounds

end bounded_height_framework.algebraic_number_theory_minkowski.polynomial_congruence_approximation
