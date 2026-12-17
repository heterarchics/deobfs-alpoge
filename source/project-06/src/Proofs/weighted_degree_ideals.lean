import Proofs.minkowski_aux_polynomials

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def weighted_degree_ideal_algebraic_number_theory_minkowski (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ ν ∈ p.support, ν.degree < m → t ≤ f ν}
  add_mem' {p q} hp hq ν hν total_coeff_degree := by
    classical
    rcases Finset.mem_union.1 (support_add hν) with h | h
    exacts [hp ν h total_coeff_degree, hq ν h total_coeff_degree]
  zero_mem' ν hν := by simp at hν
  smul_mem' c p hp ν hν total_coeff_degree := by
    classical
    rw [smul_eq_mul] at hν
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul c p hν)
    rw [map_add] at total_coeff_degree ⊢
    exact le_add_left (hp b hb (by omega))

private theorem weighted_degree_ideal_mul_le (f : (Fin r →₀ ℕ) →+ ℕ) (m s t : ℕ) :
    weighted_degree_ideal_algebraic_number_theory_minkowski (R := R) f m s * weighted_degree_ideal_algebraic_number_theory_minkowski f m t ≤ weighted_degree_ideal_algebraic_number_theory_minkowski f m (s + t) := by
  classical
  refine Ideal.mul_le.2 fun p hp q hq ν hν total_coeff_degree => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hν)
  rw [map_add] at total_coeff_degree ⊢
  exact add_le_add (hp a ha (by omega)) (hq b hb (by omega))

private theorem weighted_degree_ideal_antitone (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    weighted_degree_ideal_algebraic_number_theory_minkowski (R := R) f m t ≤ weighted_degree_ideal_algebraic_number_theory_minkowski f m s :=
  fun _ hp ν hν total_coeff_degree => h.trans (hp ν hν total_coeff_degree)

private theorem weighted_degree_ideal_pow_le (f : (Fin r →₀ ℕ) →+ ℕ) (m s : ℕ) :
    ∀ n : ℕ, weighted_degree_ideal_algebraic_number_theory_minkowski (R := R) f m s ^ n ≤ weighted_degree_ideal_algebraic_number_theory_minkowski f m (n * s)
  | 0 => fun _ _ _ _ _ => by simp
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left (weighted_degree_ideal_pow_le f m s n)).trans (weighted_degree_ideal_mul_le f m _ _)

private theorem degree_ideal_le_weighted (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) :
    weighted_degree_ideal_algebraic_number_theory_minkowski (R := R) Finsupp.degree m m ≤ weighted_degree_ideal_algebraic_number_theory_minkowski f m t :=
  fun _ hp ν hν total_coeff_degree => absurd (hp ν hν total_coeff_degree) (by omega)

private theorem monomial_in_weighted_degree_ideal (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ) :
    monomial α (1 : R) ∈ weighted_degree_ideal_algebraic_number_theory_minkowski f m (f α) := fun ν hν _ => by
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)]

private theorem diff_in_degree_ideal {m : ℕ} {a b : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m a b) :
    a - b ∈ weighted_degree_ideal_algebraic_number_theory_minkowski Finsupp.degree m m :=
  fun ν hν total_coeff_degree => absurd (by rw [coeff_sub, h ν total_coeff_degree, sub_self]) (mem_support_iff.1 hν)

private theorem zero_constant_coeff_in_ideal {m : ℕ} {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    p ∈ weighted_degree_ideal_algebraic_number_theory_minkowski Finsupp.degree m 1 := fun ν hν _ => by
  by_contra h0
  have h_nonneg_4 : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
  subst h_nonneg_4
  exact mem_support_iff.1 hν h

private theorem low_ideal_comap_le {m : ℕ} {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) :
    low R r m ≤ Ideal.comap (aeval Φ) (weighted_degree_ideal_algebraic_number_theory_minkowski Finsupp.degree m m) := by
  have h1 : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) ≤
      Ideal.comap (aeval Φ) (weighted_degree_ideal_algebraic_number_theory_minkowski (R := R) Finsupp.degree m 1) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.2 ?_
    rw [aeval_X]
    exact zero_constant_coeff_in_ideal (hΦ i)
  refine (Ideal.pow_right_mono h1 m).trans ((Ideal.le_comap_pow _ m).trans (Ideal.comap_mono ?_))
  simpa using weighted_degree_ideal_pow_le (R := R) Finsupp.degree m 1 m

private def approx_monomial (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin r) R) : Prop :=
  a - monomial α 1 ∈ weighted_degree_ideal_algebraic_number_theory_minkowski f m (f α + 1)

private theorem approx_monomial.mem_2 {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : approx_monomial f m α a) : a ∈ weighted_degree_ideal_algebraic_number_theory_minkowski f m (f α) := by
  have := add_mem (weighted_degree_ideal_antitone f m (Nat.le_succ _) h) (monomial_in_weighted_degree_ideal f m α)
  rwa [sub_add_cancel] at this

private theorem approx_monomial.mul {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α β : Fin r →₀ ℕ}
    {a b : MvPolynomial (Fin r) R} (ha : approx_monomial f m α a) (hb : approx_monomial f m β b) :
    approx_monomial f m (α + β) (a * b) := by
  have e : a * b - monomial (α + β) (1 : R) =
      (a - monomial α 1) * b + monomial α 1 * (b - monomial β 1) := by
    rw [show monomial (α + β) (1 : R) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, one_mul]]
    ring
  unfold approx_monomial
  rw [e, map_add]
  exact add_mem
    (weighted_degree_ideal_antitone f m (by omega) (weighted_degree_ideal_mul_le f m _ _ (Ideal.mul_mem_mul ha hb.mem_2)))
    (weighted_degree_ideal_antitone f m (by omega)
      (weighted_degree_ideal_mul_le f m _ _ (Ideal.mul_mem_mul (monomial_in_weighted_degree_ideal f m α) hb)))

private theorem weight_relation_base_case (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) :
    approx_monomial (R := R) f m 0 1 := by
  unfold approx_monomial
  rw [← C_apply, C_1, sub_self]
  exact zero_mem _

private theorem weight_relation_mul {ι : Type} (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (s : Finset ι)
    (α : ι → Fin r →₀ ℕ) (a : ι → MvPolynomial (Fin r) R) (h : ∀ i ∈ s, approx_monomial f m (α i) (a i)) :
    approx_monomial f m (∑ i ∈ s, α i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weight_relation_base_case f m
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem approx_monomial.pow {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : approx_monomial f m α a) (n : ℕ) :
    approx_monomial f m (n • α) (a ^ n) := by
  simpa [Finset.sum_const, Finset.prod_const] using
    weight_relation_mul f m (Finset.range n) (fun _ => α) (fun _ => a) fun _ _ => h

private def weight_excluding_var (i₁ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun i => if i = i₁ then 0 else 1

private theorem weight_excluding_var_degree (i₁ : Fin r) (ν : Fin r →₀ ℕ) :
    weight_excluding_var i₁ ν + ν i₁ = ν.degree := by
  classical
  rw [weight_excluding_var, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    Finset.sum_congr rfl (g := fun i => ν i) fun i hi => by
      simp [Finset.ne_of_mem_erase hi]]
  simp [add_comm]

private def weighted_degree_hom (K : ℕ) (i₁ i₂ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  K • weight_excluding_var i₁ + Finsupp.applyAddHom i₂

private theorem weighted_degree_hom_eval (K : ℕ) (i₁ i₂ : Fin r) (ν : Fin r →₀ ℕ) :
    weighted_degree_hom K i₁ i₂ ν = K * weight_excluding_var i₁ ν + ν i₂ := by
  simp [weighted_degree_hom]

private theorem weighted_degree_hom_single (K : ℕ) (i₁ i₂ i : Fin r) :
    weighted_degree_hom K i₁ i₂ (Finsupp.single i 1) =
      K * (if i = i₁ then 0 else 1) + if i = i₂ then 1 else 0 := by
  classical
  rw [weighted_degree_hom_eval, weight_excluding_var, Finsupp.weight_single, one_smul, Finsupp.single_apply]

private theorem weighted_degree_ordering {m : ℕ} {i₁ i₂ : Fin r} {ν μ : Fin r →₀ ℕ} (hν : ν.degree < m)
    (h : ¬ lex_order_strict i₁ i₂ ν μ) : weighted_degree_hom (m + 2) i₁ i₂ ν ≤ weighted_degree_hom (m + 2) i₁ i₂ μ := by
  rw [weighted_degree_hom_eval, weighted_degree_hom_eval]
  have hν' := weight_excluding_var_degree i₁ ν
  have hμ' := weight_excluding_var_degree i₁ μ
  have h2 := Finsupp.le_degree i₂ ν
  unfold lex_order_strict at h
  rcases Nat.lt_or_ge (weight_excluding_var i₁ ν) (weight_excluding_var i₁ μ) with hlt | independent_on_Z
  · have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · have he : weight_excluding_var i₁ ν = weight_excluding_var i₁ μ := by omega
    rw [he]
    omega

private theorem weight_relation_substitution {m : ℕ} {i₁ i₂ : Fin r}
    {Φ G Γ : Fin r → MvPolynomial (Fin r) R}
    (h12 : i₁ ≠ i₂) (hinv : inverse_pair_mod_m m Φ G) (hrep : modular_correspondence m i₁ i₂ G Γ) (i : Fin r) :
    approx_monomial (weighted_degree_hom (m + 2) i₁ i₂) m (Finsupp.single i 1) (aeval Φ (Γ i)) := by
  set f := weighted_degree_hom (m + 2) i₁ i₂ with hf
  have hX : ∀ j, X j ∈ weighted_degree_ideal_algebraic_number_theory_minkowski (R := R) f m (f (Finsupp.single j 1)) := fun j =>
    monomial_in_weighted_degree_ideal f m _
  have hG : ∀ j, aeval Φ (G j) - X j ∈ weighted_degree_ideal_algebraic_number_theory_minkowski (R := R) Finsupp.degree m m := fun j => by
    have := (hinv.2 (X j)).1
    rw [aeval_X] at this
    exact diff_in_degree_ideal this
  have h_poly_weight_bounded : ∀ j t, f (Finsupp.single j 1) ≥ t → aeval Φ (G j) ∈ weighted_degree_ideal_algebraic_number_theory_minkowski (R := R) f m t :=
    fun j t ht => by
      have := add_mem (degree_ideal_le_weighted f m t (hG j)) (weighted_degree_ideal_antitone f m ht (hX j))
      rwa [sub_add_cancel] at this
  have hS : Ideal.span (G '' {i₁}ᶜ) ≤ Ideal.comap (aeval Φ) (weighted_degree_ideal_algebraic_number_theory_minkowski f m (m + 2)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine h_poly_weight_bounded j _ ?_
    have hj' : j ≠ i₁ := hj
    rw [hf, weighted_degree_hom_single]
    split_ifs <;> omega
  have hS2 : Ideal.span (G '' {i₁}ᶜ) ^ 2 ≤
      Ideal.comap (aeval Φ) (weighted_degree_ideal_algebraic_number_theory_minkowski f m (2 * (m + 2))) :=
    (Ideal.pow_right_mono hS 2).trans ((Ideal.le_comap_pow _ 2).trans
      (Ideal.comap_mono (weighted_degree_ideal_pow_le f m _ 2)))
  have hT : Ideal.span {G i₂} ≤ Ideal.comap (aeval Φ) (weighted_degree_ideal_algebraic_number_theory_minkowski f m (m + 3)) := by
    refine Ideal.span_le.2 ?_
    rintro _ rfl
    refine h_poly_weight_bounded i₂ _ ?_
    rw [hf, weighted_degree_hom_single]
    split_ifs <;> omega
  have hL : ∀ t, low R r m ≤ Ideal.comap (aeval Φ) (weighted_degree_ideal_algebraic_number_theory_minkowski f m t) := fun t =>
    (low_ideal_comap_le fun j => (hinv.1 j).1).trans (Ideal.comap_mono (degree_ideal_le_weighted f m t))
  have log_bound : Γ i - G i ∈
      Ideal.comap (aeval Φ) (weighted_degree_ideal_algebraic_number_theory_minkowski f m (f (Finsupp.single i 1) + 1)) := by
    by_cases h1 : i = i₁
    · subst h1
      have hw : f (Finsupp.single i 1) + 1 = 1 := by
        rw [hf, weighted_degree_hom_single]
        split_ifs <;> omega
      rw [hw]
      refine (sup_le (hS.trans (Ideal.comap_mono (weighted_degree_ideal_antitone f m (by omega)))) (hL _))
        hrep.1
    · by_cases h2 : i = i₂
      · subst h2
        have hw : f (Finsupp.single i 1) + 1 = m + 4 := by
          rw [hf, weighted_degree_hom_single]
          split_ifs <;> omega
        rw [hw]
        refine (sup_le (hS2.trans (Ideal.comap_mono (weighted_degree_ideal_antitone f m (by omega)))) (hL _))
          hrep.2.1
      · have hw : f (Finsupp.single i 1) + 1 = m + 3 := by
          rw [hf, weighted_degree_hom_single]
          split_ifs
          omega
        rw [hw]
        refine (sup_le (sup_le (hS2.trans (Ideal.comap_mono (weighted_degree_ideal_antitone f m (by omega))))
          (hT.trans (Ideal.comap_mono (weighted_degree_ideal_antitone f m (by omega))))) (hL _)) (hrep.2.2 i h1)
  have e : aeval Φ (Γ i) - monomial (Finsupp.single i 1) 1 =
      aeval Φ (Γ i - G i) + (aeval Φ (G i) - X i) := by
    rw [map_sub, X]
    ring
  unfold approx_monomial
  rw [e]
  exact add_mem log_bound (degree_ideal_le_weighted f m _ (hG i))

theorem main_theorem_algebraic_number_theory_minkowski_2 : triangularity_of_evaluation := by
  intro R _ r m i₁ i₂ Φ G Γ h12 hinv hrep μ ν hν h_intro_hypothesis_2
  classical
  set f := weighted_degree_hom (m + 2) i₁ i₂
  have hlead : approx_monomial f m μ (aeval Φ (∏ i, Γ i ^ μ i)) := by
    rw [map_prod]
    have := weight_relation_mul f m Finset.univ (fun i => μ i • Finsupp.single i 1)
      (fun i => aeval Φ (Γ i ^ μ i)) fun i _ => by
        rw [map_pow]
        exact (weight_relation_substitution h12 hinv hrep i).pow (μ i)
    simpa [Finsupp.smul_single_one] using this
  have hw : f ν ≤ f μ := weighted_degree_ordering hν h_intro_hypothesis_2
  have hc : (aeval Φ (∏ i, Γ i ^ μ i) - monomial μ 1).coeff ν = 0 := by
    by_contra h
    have := hlead ν (mem_support_iff.2 h) hν
    omega
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at hc
  rw [hc]
  by_cases h : ν = μ
  · simp [h]
  · simp [h, Ne.symm h]

end bounded_height_framework.algebraic_number_theory_minkowski
