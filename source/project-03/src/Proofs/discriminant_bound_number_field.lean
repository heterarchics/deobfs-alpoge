import Proofs.padic_embedding_separation

namespace number_field_discriminant_height_bounds.padic_norm_roots_of_unity

open NumberField IsDedekindDomain WithZero Module IntermediateField
open scoped nonZeroDivisors

local notation "algebraic_closure_Q_galois_stabilizer_arithmetic" => AlgebraicClosure ℚ
local notation "intermediate_field_Q_galois_stabilizer_arithmetic" => IntermediateField ℚ (AlgebraicClosure ℚ)

theorem ideal_representing_class_group_element {k : Type} [Field k] [NumberField k] (C : ClassGroup (𝓞 k)) {n b : ℕ} (hn : finrank ℚ k ≤ n)
    (hb : (discr k).natAbs ≤ b) :
    ∃ I : (Ideal (𝓞 k))⁰, ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 k)) ≤ 2 ^ n * b := by
  obtain ⟨I, h1, h2⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, h1, ?_⟩
  have h3 : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces k ≤ 2 ^ n := by
    have h4 : 4 / Real.pi ≤ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi]
    have h5 := InfinitePlace.card_add_two_mul_card_eq_rank k
    exact (pow_le_pow_left₀ (by positivity) h4 _).trans
      (pow_le_pow_right₀ one_le_two (by omega))
  have h4 : ((finrank ℚ k).factorial : ℝ) / (finrank ℚ k : ℝ) ^ (finrank ℚ k) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)
  have h5 : √|(discr k : ℝ)| ≤ b := by
    have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ |(discr k : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero k)
    have h7 : |(discr k : ℝ)| ≤ b := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hb
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have reduction_coordinate_height_dichotomy : (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ 2 ^ n * (1 * b) := by
    refine h2.trans ?_
    gcongr
  exact_mod_cast (by simpa using reduction_coordinate_height_dichotomy : (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ 2 ^ n * b)

theorem normal_closure_degree_bound_padic_norm_bounds_and_embeddings (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k algebraic_closure_Q_galois_stabilizer_arithmetic) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : intermediate_field_Q_galois_stabilizer_arithmetic) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic)), f.fieldRange : intermediate_field_Q_galois_stabilizer_arithmetic) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k algebraic_closure_Q_galois_stabilizer_arithmetic = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic)), f.fieldRange by
    simp [normalClosure_def]]

theorem discriminant_prime_power_bound {k : Type} [Field k] [NumberField k] {n p : ℕ} [hp : Fact p.Prime]
    (hn : finrank ℚ k ≤ n) (hpn : p ≤ n) :
    p ^ (discr k).natAbs.factorization p ≤ (n ^ n * n) ^ (2 * (n ^ n) ^ 2) := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  let _ : Algebra k algebraic_closure_Q_galois_stabilizer_arithmetic := (IsAlgClosed.lift : k →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic).toRingHom.toAlgebra
  have : IsScalarTower ℚ k algebraic_closure_Q_galois_stabilizer_arithmetic := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let L := normalClosure ℚ k algebraic_closure_Q_galois_stabilizer_arithmetic
  have : NumberField L := ⟨⟩
  have : Normal ℚ L := normalClosure.normal ℚ k algebraic_closure_Q_galois_stabilizer_arithmetic
  have : IsGalois ℚ L := ⟨⟩
  have h0 : 0 < n := finrank_pos.trans_le hn
  have h1 : finrank ℚ L ≤ n ^ n := (normal_closure_degree_bound_padic_norm_bounds_and_embeddings k).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right h0 hn))
  have h2 : 0 < finrank ℚ L * p := Nat.mul_pos finrank_pos hp.out.pos
  have h3 := discriminant_separation_bound (p := p) (K := L) (R := (finrank ℚ L * p : ℕ)) (by exact_mod_cast h2)
    galois_embedding_separation_padic_norm_bounds_and_embeddings
  obtain ⟨c, hc⟩ := discr_dvd_discr k L
  have h4 : ‖(discr L : PadicAlgCl p)‖ ≤ ‖((discr k).natAbs : PadicAlgCl p)‖ := by
    rw [hc, Int.cast_mul, norm_mul, norm_natAbs]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
  have h5 := padic_norm_times_p_power (p := p) (Int.natAbs_ne_zero.2 (discr_ne_zero k))
  have reduction_coordinate_height_dichotomy : ((p ^ (discr k).natAbs.factorization p : ℕ) : ℝ) ≤
      ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) := by
    calc _ ≤ ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) *
          ‖((discr k).natAbs : PadicAlgCl p)‖ * (p ^ (discr k).natAbs.factorization p : ℕ) :=
          le_mul_of_one_le_left (by positivity) (h3.trans (by gcongr))
      _ = _ := by rw [mul_assoc, h5, mul_one]
  refine (Nat.cast_le (α := ℝ)).1 (reduction_coordinate_height_dichotomy.trans ?_)
  norm_cast
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul h1 hpn) _).trans
    (Nat.pow_le_pow_right (by positivity) (by gcongr))

theorem discriminant_global_bound {k : Type} [Field k] [NumberField k] {n : ℕ} (hn : finrank ℚ k ≤ n)
    (h1 : ∀ p ∈ (discr k).natAbs.primeFactors, p ≤ n) :
    (discr k).natAbs ≤ ((n ^ n * n) ^ (2 * (n ^ n) ^ 2)) ^ (n + 1) := by
  have h0 : 0 < n := finrank_pos.trans_le hn
  rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 (discr_ne_zero k)), Finsupp.prod,
    Nat.support_factorization]
  refine (Finset.prod_le_pow_card _ _ _ fun p hp => ?_).trans
    (Nat.pow_le_pow_right (by positivity) ?_)
  · have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
    exact discriminant_prime_power_bound hn (h1 p hp)
  · rw [← Finset.card_range (n + 1)]
    exact Finset.card_le_card fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le (h1 p hp))

theorem unramified_prime_not_dividing_discriminant {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (hu : euler_product_convergence k p) :
    ¬ (p : ℤ) ∣ discr k := fun h => by
  have h2 := discriminant_separation_bound le_rfl (embedding_separation_unit hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_nat_lt_one_iff_dvd.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

end number_field_discriminant_height_bounds.padic_norm_roots_of_unity

namespace number_field_discriminant_height_bounds

open NumberField Module

theorem discriminant_bound_function_exists : ∃ Φ, computable_monotone_unbounded_modular_forms_cones_isogenies Φ ∧ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), finrank ℚ K ≤ n →
    (∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr K) → (discr K).natAbs ≤ Φ n := by
  obtain ⟨Φ, a, b⟩ := computable_function_dominated_by_monotone (Φ := fun n => ((n ^ n * n) ^ (2 * (n ^ n) ^ 2)) ^ (n + 1)) (by fun_prop)
  refine ⟨Φ, a, fun K _ _ n d h => (padic_norm_roots_of_unity.discriminant_global_bound d fun p m => ?_).trans (b n n le_rfl)⟩
  by_contra o
  exact h p (Nat.prime_of_mem_primeFactors m) (not_le.1 o)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m))

theorem unramified_iff_not_dividing_discriminant {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] :
    euler_product_convergence K p ↔ ¬ (p : ℤ) ∣ discr K := ⟨padic_norm_roots_of_unity.unramified_prime_not_dividing_discriminant, padic_norm_roots_of_unity.p_not_div_discr_implies⟩

theorem integral_element_norm_bound_number_field_discriminant_height_bounds {Ω : Type} [NormedField Ω] [IsUltrametricDist Ω] {z : Ω} {m : ℕ}
    (h : IsIntegral ℤ (m * z)) : ‖(m : Ω)‖ * ‖z‖ ≤ 1 := by
  rw [← norm_mul]
  exact padic_norm_roots_of_unity.norm_of_integral_le_one h

end number_field_discriminant_height_bounds
