import Proofs.integral_trace_approximation

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField MvPolynomial

section section_scope_7
variable {R : Type} [CommRing R] {r : ℕ}

private def ideal_of_degree_lt (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    simp [ha μ hμ, hb μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    classical
    intro c η hη μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp
    rw [map_add] at h
    have h2 : p.2.degree < m := by omega
    simp [hη _ h2]

private theorem mem_ideal_of_degree_lt_iff {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ ideal_of_degree_lt R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem mem_ideal_of_degree_lt_zero (η : MvPolynomial (Fin r) R) : η ∈ ideal_of_degree_lt R r 0 :=
  mem_ideal_of_degree_lt_iff.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem ideal_of_degree_lt_antitone {a b : ℕ} (h : a ≤ b) : ideal_of_degree_lt R r b ≤ ideal_of_degree_lt R r a :=
  fun _ hη => mem_ideal_of_degree_lt_iff.2 fun μ hμ => mem_ideal_of_degree_lt_iff.1 hη μ (lt_of_lt_of_le hμ h)

private theorem ideal_of_degree_lt_mul {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ ideal_of_degree_lt R r a) (hy : y ∈ ideal_of_degree_lt R r b) : x * y ∈ ideal_of_degree_lt R r (a + b) := by
  classical
  refine mem_ideal_of_degree_lt_iff.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [mem_ideal_of_degree_lt_iff.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [mem_ideal_of_degree_lt_iff.1 hy _ h2]

private theorem variable_in_ideal_of_degree_lt_one (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ ideal_of_degree_lt R r 1 := by
  refine mem_ideal_of_degree_lt_iff.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem monomial_in_ideal_of_degree_lt (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ ideal_of_degree_lt R r ν.degree := by
  classical
  refine mem_ideal_of_degree_lt_iff.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem sub_constant_in_ideal_of_degree_lt_one {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ ideal_of_degree_lt R r 1 := by
  refine mem_ideal_of_degree_lt_iff.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem equiv_mod_degree_lt_iff {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    polynomial_truncation_agreement m η η' ↔ η - η' ∈ ideal_of_degree_lt R r m := by
  simp only [polynomial_truncation_agreement, mem_ideal_of_degree_lt_iff, coeff_sub, sub_eq_zero]

private theorem product_difference_in_ideal {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ ideal_of_degree_lt R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ ideal_of_degree_lt R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ ideal_of_degree_lt R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ ideal_of_degree_lt R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨mem_ideal_of_degree_lt_zero _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have from_membership := hx k (Finset.mem_insert_self k S)
    have transfer_prop_a := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨ideal_of_degree_lt_mul from_membership h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := ideal_of_degree_lt_mul transfer_prop_a h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ ideal_of_degree_lt R r (a k) := by
        have h4 := Ideal.sub_mem _ from_membership (ideal_of_degree_lt_antitone (Nat.le_succ _) transfer_prop_a)
        simpa using h4
      have h5 := ideal_of_degree_lt_mul hyk h2
      rwa [← add_assoc] at h5

private theorem degree_at_least_pow_diff {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ ideal_of_degree_lt R r a) (hxy : x - y ∈ ideal_of_degree_lt R r (a + 1)) (n : ℕ) :
    x ^ n ∈ ideal_of_degree_lt R r (n * a) ∧ x ^ n - y ^ n ∈ ideal_of_degree_lt R r (n * a + 1) := by
  have h := product_difference_in_ideal (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end section_scope_7

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem eval_map_additive (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    polynomial_evaluation_shift s (P + Q) = polynomial_evaluation_shift s P + polynomial_evaluation_shift s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem approximable_mul_image (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    polynomial_evaluation_shift s (P * Q) = polynomial_evaluation_shift s P * polynomial_evaluation_shift s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem shifted_eval_preserves_polynomial_power (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    polynomial_evaluation_shift s (P ^ n) = polynomial_evaluation_shift s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem eval_map_prod {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : polynomial_evaluation_shift s (∏ k ∈ S, P k) = ∏ k ∈ S, polynomial_evaluation_shift s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem shifted_eval_sends_zero_to_zero (s : Fin r → 𝓞 F) : polynomial_evaluation_shift s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem eval_map_zero_coeff (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (polynomial_evaluation_shift s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem aeval_surjective (s : Fin r → 𝓞 F) (hs : Function.Surjective (pullback_section_to_ring s)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a := by
  obtain ⟨c, rfl⟩ := hs a
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [pullback_section_to_ring, subset_product_x]

private def approximable_algebraic_number_theory_minkowski (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - polynomial_evaluation_shift s P ∈ ideal_of_degree_lt (𝓞 F) r m

private theorem mem_implies_approximable (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ ideal_of_degree_lt (𝓞 F) r m) : approximable_algebraic_number_theory_minkowski s m η :=
  ⟨0, by rwa [shifted_eval_sends_zero_to_zero, sub_zero]⟩

private theorem approximable_algebraic_number_theory_minkowski.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : approximable_algebraic_number_theory_minkowski s m η) (h' : approximable_algebraic_number_theory_minkowski s m η') : approximable_algebraic_number_theory_minkowski s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [eval_map_additive, show η + η' - (polynomial_evaluation_shift s P + polynomial_evaluation_shift s P') =
    (η - polynomial_evaluation_shift s P) + (η' - polynomial_evaluation_shift s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem approximable_finset_sum {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, approximable_algebraic_number_theory_minkowski s m (η k)) :
    approximable_algebraic_number_theory_minkowski s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (approximable_algebraic_number_theory_minkowski s m) (fun _ _ => approximable_algebraic_number_theory_minkowski.add)
    (mem_implies_approximable s (Submodule.zero_mem _)) h

private theorem approximable_algebraic_number_theory_minkowski.approximable_mul_image {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : approximable_algebraic_number_theory_minkowski s m η) (Q : MvPolynomial (Fin r) ℤ) : approximable_algebraic_number_theory_minkowski s m (polynomial_evaluation_shift s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [bounded_height_framework_2.algebraic_number_theory_minkowski.approximable_mul_image, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

private theorem approximable_monomial_power {s : Fin r → 𝓞 F} (hs : Function.Surjective (pullback_section_to_ring s))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - polynomial_evaluation_shift s (Q i) ∈ ideal_of_degree_lt (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    approximable_algebraic_number_theory_minkowski s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨valuation_derivation_degree, hPa⟩ := aeval_surjective s hs a
  have h_deriv_continuous_2 : ∀ i, d * X i ∈ ideal_of_degree_lt (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (variable_in_ideal_of_degree_lt_one i)
  have house_pow_le_pow_house : ∀ i, (d * X i) ^ μ i ∈ ideal_of_degree_lt (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - polynomial_evaluation_shift s (Q i) ^ μ i ∈ ideal_of_degree_lt (𝓞 F) r (μ i + 1) := fun i => by
    simpa using degree_at_least_pow_diff (h_deriv_continuous_2 i) (hQ i) (μ i)
  have H_product_rule := product_difference_in_ideal μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => polynomial_evaluation_shift s (Q i) ^ μ i) (fun i _ => (house_pow_le_pow_house i).1) (fun i _ => (house_pow_le_pow_house i).2)
  rw [← Finsupp.degree_apply] at H_product_rule
  have degree_upper_bound : C a - polynomial_evaluation_shift s valuation_derivation_degree ∈ ideal_of_degree_lt (𝓞 F) r 1 := by
    have h := sub_constant_in_ideal_of_degree_lt_one (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := sub_constant_in_ideal_of_degree_lt_one (R := 𝓞 F) (η := polynomial_evaluation_shift s valuation_derivation_degree)
      ((eval_map_zero_coeff s valuation_derivation_degree).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨valuation_derivation_degree * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, bounded_height_framework_2.algebraic_number_theory_minkowski.approximable_mul_image, eval_map_prod]
  simp only [shifted_eval_preserves_polynomial_power]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      polynomial_evaluation_shift s valuation_derivation_degree * ∏ i ∈ μ.support, polynomial_evaluation_shift s (Q i) ^ μ i =
      (C a - polynomial_evaluation_shift s valuation_derivation_degree) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        polynomial_evaluation_shift s valuation_derivation_degree * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, polynomial_evaluation_shift s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ H_product_rule.2)
  have h := ideal_of_degree_lt_mul degree_upper_bound H_product_rule.1
  rwa [add_comm 1] at h

private theorem approximable_ideal_element_power {s : Fin r → 𝓞 F} (hs : Function.Surjective (pullback_section_to_ring s))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - polynomial_evaluation_shift s (Q i) ∈ ideal_of_degree_lt (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ ideal_of_degree_lt (𝓞 F) r j) :
    approximable_algebraic_number_theory_minkowski s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine approximable_finset_sum _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [mem_ideal_of_degree_lt_iff.1 hη ν h, monomial_zero, mul_zero]
    exact mem_implies_approximable s (Submodule.zero_mem _)
  · subst h
    exact approximable_monomial_power hs hQ ν _
  · exact mem_implies_approximable s (Ideal.mul_mem_left _ _
      (ideal_of_degree_lt_antitone (by omega) (monomial_in_ideal_of_degree_lt ν _)))

private theorem approximable_integer_poly_power {s : Fin r → 𝓞 F} (hs : Function.Surjective (pullback_section_to_ring s))
    {poly_var : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, polynomial_evaluation_shift s poly_var * X i - polynomial_evaluation_shift s (Q i) ∈ ideal_of_degree_lt (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : approximable_algebraic_number_theory_minkowski s k (polynomial_evaluation_shift s poly_var ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact mem_implies_approximable s (mem_ideal_of_degree_lt_zero _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := approximable_ideal_element_power hs hQ k hP
    refine ⟨poly_var ^ (2 * k + 1) * P + poly_var ^ (k + 1) * Q', ?_⟩
    rw [eval_map_additive, bounded_height_framework_2.algebraic_number_theory_minkowski.approximable_mul_image, bounded_height_framework_2.algebraic_number_theory_minkowski.approximable_mul_image, shifted_eval_preserves_polynomial_power,
      shifted_eval_preserves_polynomial_power]
    rw [show polynomial_evaluation_shift s poly_var ^ ((k + 1) ^ 2) * η -
        (polynomial_evaluation_shift s poly_var ^ (2 * k + 1) * polynomial_evaluation_shift s P + polynomial_evaluation_shift s poly_var ^ (k + 1) * polynomial_evaluation_shift s Q') =
        polynomial_evaluation_shift s poly_var ^ (k + 1) * (polynomial_evaluation_shift s poly_var ^ k * (polynomial_evaluation_shift s poly_var ^ (k ^ 2) * η -
          polynomial_evaluation_shift s P) - polynomial_evaluation_shift s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem cube_bound_implies_square_le {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega

end Taylor

theorem main_ideal_surjectivity_theorem : power_of_different_ideal_surjectivity := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨poly_var, h_deg_le_delta_2⟩ := aeval_surjective s hs δ
  set d := polynomial_evaluation_shift s poly_var with hd
  have hε : C δ - d ∈ ideal_of_degree_lt (𝓞 F) r 1 := by
    have h := sub_constant_in_ideal_of_degree_lt_one (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := sub_constant_in_ideal_of_degree_lt_one (R := 𝓞 F) (η := d) ((eval_map_zero_coeff s poly_var).trans h_deg_le_delta_2)
    simpa using Ideal.sub_mem _ h h'
  have h_diff_at_zero : ∀ i, d * X i - polynomial_evaluation_shift s (Q i) ∈ ideal_of_degree_lt (𝓞 F) r 2 := fun i => by
    have h1 := ideal_of_degree_lt_mul hε (variable_in_ideal_of_degree_lt_one (R := 𝓞 F) i)
    have h2 := (equiv_mod_degree_lt_iff (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - polynomial_evaluation_shift s (Q i) =
      -((C δ - d) * X i) - (polynomial_evaluation_shift s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have log_bound : approximable_algebraic_number_theory_minkowski s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine approximable_finset_sum _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases final_assembly_result : m ≤ m ^ 3 - k
    · refine mem_implies_approximable s ?_
      have h := (degree_at_least_pow_diff (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (ideal_of_degree_lt_antitone final_assembly_result h)
    · have transfer_prop_a : m ^ 2 ≤ k := cube_bound_implies_square_le hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (approximable_integer_poly_power hs h_diff_at_zero m ((C δ - d) ^ (m ^ 3 - k) * c * η)).approximable_mul_image
        (poly_var ^ (k - m ^ 2))
      rw [shifted_eval_preserves_polynomial_power, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel transfer_prop_a, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := log_bound
  exact ⟨P, (equiv_mod_degree_lt_iff (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski
