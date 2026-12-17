import Proofs.lattice_galois_extension

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

private lemma witt_vector_over_Zp.unit_constant_coeff_nonzero (P : Nat.Primes) {x : witt_vector_over_Zp P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : witt_vector_over_Zp P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem witt_vector_over_Zp.ideal_membership_iff_coeff_zero (P : Nat.Primes) (x : witt_vector_over_Zp P) :
    x ∈ Ideal.span {((P : ℕ) : witt_vector_over_Zp P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (witt_vector_over_Zp.unit_constant_coeff_nonzero P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : witt_vector_over_Zp P), mul_assoc]
      exact dvd_mul_right _ _

theorem witt_vector_over_Zp.isUnit_iff_coeff_zero_ne_zero (P : Nat.Primes) (x : witt_vector_over_Zp P) : IsUnit x ↔
    x.coeff 0 ≠ 0 :=
  ⟨witt_vector_over_Zp.unit_constant_coeff_nonzero P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem witt_vector_over_Zp.p_power_torsion_free (P : Nat.Primes) (x : witt_vector_over_Zp P)
    (h : ∀ k : ℕ, ((P : ℕ) : witt_vector_over_Zp P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : witt_vector_over_Zp P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : witt_vector_over_Zp P) ∣ (b : witt_vector_over_Zp P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem prime_not_in_kernel_square (P : Nat.Primes) (τ : 𝓞 𝔽 →+* witt_vector_over_Zp P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.project_x ⟨P, τ⟩) ^ 2 := by
  intro hP
  have is_unit_preserved_under_ring_map : (RingHom.ker (Pair.project_x ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : witt_vector_over_Zp P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, witt_vector_over_Zp.ideal_membership_iff_coeff_zero]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : witt_vector_over_Zp P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono is_unit_preserved_under_ring_map 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : witt_vector_over_Zp P).coeff 0 = 0 :=
    (witt_vector_over_Zp.ideal_membership_iff_coeff_zero P _).mp (Ideal.mem_span_singleton_self _)
  have kernel_nonzero : ((P : ℕ) : witt_vector_over_Zp P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have house_one_le_one_house_function_and_theta_polynomials : ((P : ℕ) : witt_vector_over_Zp P) * w = 1 := by
    refine (mul_left_cancel₀ kernel_nonzero ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (witt_vector_over_Zp.isUnit_iff_coeff_zero_ne_zero P _).mp (IsUnit.of_mul_eq_one _ house_one_le_one_house_function_and_theta_polynomials) hz

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem pow_div_implies_pow_frobenius_div {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : R) ∣ x - y := (dvd_pow_self _ (by omega)).trans h
  have h2 := mul_dvd_mul h (dvd_geom_sum₂_self h1)
  rw [← geom_sum₂_mul, pow_succ, mul_comm _ (x - y)]
  exact h2

omit [NumberField 𝔽] in
private theorem prime_lies_in_kernel_of_ring_hom (P : Nat.Primes) (τ : 𝓞 𝔽 →+* witt_vector_over_Zp P) :
    ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker (Pair.project_x ⟨P, τ⟩) := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

private theorem exists_pth_power_mod_kernel (P : Nat.Primes) (τ : 𝓞 𝔽 →+* witt_vector_over_Zp P) (a : 𝓞 𝔽) :
    ∃ y, a - y ^ (P : ℕ) ∈ RingHom.ker (Pair.project_x ⟨P, τ⟩) := by
  set 𝔭 := RingHom.ker (Pair.project_x ⟨P, τ⟩)
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := prime_lies_in_kernel_of_ring_hom P τ
  have kernel_nonzero : 𝔭 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hP
    exact P.2.ne_zero (by exact_mod_cast hP)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := 𝔭.finiteQuotientOfFreeOfNeBot kernel_nonzero
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨z, hz⟩ := surjective_frobenius (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) (Ideal.Quotient.mk 𝔭 a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, ← hz, frobenius_def]

theorem ring_hom_eq_of_coeff_zero_eq (P : Nat.Primes) (τ τ' : 𝓞 𝔽 →+* witt_vector_over_Zp P)
    (h : ∀ a, (τ a).coeff 0 = (τ' a).coeff 0) :
    τ = τ' := by
  set 𝔭 := RingHom.ker (Pair.project_x ⟨P, τ⟩)
  have hcoeff : ∀ x y : witt_vector_over_Zp P, (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y =>
    map_sub (WittVector.constantCoeff) x y
  have hmem : ∀ m, m ∈ 𝔭 ↔ (τ m).coeff 0 = 0 := fun m => Iff.rfl
  have hdvd : ∀ m ∈ 𝔭, ((P : ℕ) : witt_vector_over_Zp P) ∣ τ' m := fun m hm => by
    rw [← Ideal.mem_span_singleton, witt_vector_over_Zp.ideal_membership_iff_coeff_zero, ← h m]
    exact (hmem m).1 hm
  obtain ⟨s, hs, aeval_homogeneous_scaling_span_integrality_transcendence⟩ : ∃ s ∉ 𝔭, ∀ m ∈ 𝔭, ∃ z, s * m = (P : ℕ) * z := by
    have hle : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).2 (prime_lies_in_kernel_of_ring_hom P τ)
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Ideal.dvd_iff_le.2 hle
    have j_not_le_p : ¬ J ≤ 𝔭 := fun h_not_le => prime_not_in_kernel_square P τ (by
      have h1 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := left_kernel_of_one_minus_eps ▸ Ideal.mem_span_singleton_self _
      rw [sq]
      exact Ideal.mul_mono_right h_not_le h1)
    obtain ⟨s, witness_not_subset, hs⟩ := Set.not_subset.1 j_not_le_p
    refine ⟨s, hs, fun m hm => ?_⟩
    have h1 : m * s ∈ Ideal.span {((P : ℕ) : 𝓞 𝔽)} := left_kernel_of_one_minus_eps ▸ Ideal.mul_mem_mul hm witness_not_subset
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨z, by rw [mul_comm s, ← hz, mul_comm]⟩
  have hunit : IsUnit (τ s) := (witt_vector_over_Zp.isUnit_iff_coeff_zero_ne_zero P _).2 fun h0 =>
      hs ((hmem s).2 h0)
  have key : ∀ k : ℕ, ∀ a, ((P : ℕ) : witt_vector_over_Zp P) ^ (k + 1) ∣ τ a - τ' a := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, witt_vector_over_Zp.ideal_membership_iff_coeff_zero, hcoeff, h,
        sub_self]
    | succ k ih =>
      have hm : ∀ m ∈ 𝔭, ((P : ℕ) : witt_vector_over_Zp P) ^ (k + 1 + 1) ∣ τ m - τ' m := by
        intro m hm
        obtain ⟨z, hz⟩ := aeval_homogeneous_scaling_span_integrality_transcendence m hm
        have h1 : ((P : ℕ) : witt_vector_over_Zp P) ^ (k + 1 + 1) ∣ τ s * τ m - τ' s * τ' m := by
          rw [← map_mul, ← map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub,
            pow_succ' _ (k + 1)]
          exact mul_dvd_mul_left _ (ih z)
        have h2 : ((P : ℕ) : witt_vector_over_Zp P) ^ (k + 1 + 1) ∣ (τ s - τ' s) * τ' m := by
          rw [pow_succ]
          exact mul_dvd_mul (ih s) (hdvd m hm)
        have h3 : τ s * (τ m - τ' m) = (τ s * τ m - τ' s * τ' m) - (τ s - τ' s) * τ' m := by ring
        have h4 := dvd_sub h1 h2
        rw [← h3] at h4
        exact hunit.dvd_mul_left.1 h4
      intro a
      obtain ⟨y, hy⟩ := exists_pth_power_mod_kernel P τ a
      have e : τ a - τ' a = (τ y ^ (P : ℕ) - τ' y ^ (P : ℕ)) +
          (τ (a - y ^ (P : ℕ)) - τ' (a - y ^ (P : ℕ))) := by
        simp only [map_sub, map_pow]
        ring
      rw [e]
      exact dvd_add (pow_div_implies_pow_frobenius_div _ _ (by omega) (ih y)) (hm _ hy)
  refine RingHom.ext fun a => sub_eq_zero.1 (witt_vector_over_Zp.p_power_torsion_free P _ fun k => ?_)
  exact (pow_dvd_pow _ k.le_succ).trans (key k a)

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

theorem unramified_embedding_separation_algebraic_number_theory_minkowski_3 : unramified_embedding_separation_algebraic_number_theory_minkowski_2 := fun _ _ _ P =>
  ⟨fun τ => prime_not_in_kernel_square P τ, fun τ τ' h => ring_hom_eq_of_coeff_zero_eq P τ τ' h⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem exists_complement_and_generator (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* algebraic_closure_zmod P)
    (hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2) :
    ∃ (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽), Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J ∧ ¬ J ≤
        RingHom.ker ψ ∧ θ ∈ J ∧
      ψ θ ≠ 0 ∧ ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q) := by
  classical
  set 𝔭 := RingHom.ker ψ with h_intro_var_6
  have p_mem_prime : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_natCast]
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact CharP.cast_eq_zero (algebraic_closure_zmod P) (P : ℕ)
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have kernel_nonzero : 𝔭 ≠ ⊥ := fun h => hP0 (by rw [h] at p_mem_prime; simpa using p_mem_prime)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : 𝔭 ∣ Ideal.span {((P : ℕ) : 𝓞 𝔽)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr p_mem_prime)
  have j_not_le_p : ¬ J ≤ 𝔭 := by
    intro h
    apply hP
    have : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 ^ 2 := by
      rw [left_kernel_of_one_minus_eps, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  obtain ⟨j, witness_exists, hj⟩ := SetLike.not_le_iff_exists.mp j_not_le_p
  have hj0 : ψ j ≠ 0 := fun h => hj (RingHom.mem_ker.mpr h)
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 kernel_nonzero
  have : Finite ψ.range := Finite.of_equiv _ (RingHom.quotientKerEquivRange ψ).toEquiv
  have hF : IsField ψ.range := Finite.isField_of_domain _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ψ.range)ˣ)
  have h_remaining_4 : (⟨ψ j, j, rfl⟩ : ψ.range) ≠ 0 := fun h => hj0 (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel h_remaining_4
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp ((g : ψ.range) * u).2
  have h_gj_eq_zero : ψ (t * j) = (g : ψ.range) := by
    rw [map_mul, ht]
    have := congrArg Subtype.val hu
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [Subring.coe_mul, mul_assoc, mul_comm (u : algebraic_closure_zmod P), this, mul_one]
  refine ⟨J, t * j, left_kernel_of_one_minus_eps, j_not_le_p, J.mul_mem_left t witness_exists, ?_, fun x => ?_⟩
  · rw [h_gj_eq_zero]; exact fun h => g.ne_zero (Subtype.ext h)
  · by_cases hx : ψ x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxF : (⟨ψ x, x, rfl⟩ : ψ.range) ≠ 0 := fun h => hx (congrArg Subtype.val h)
      obtain ⟨v, boolean_component_weight⟩ := hF.mul_inv_cancel hxF
      obtain ⟨k, hk⟩ :=
        (mem_powers_iff_mem_zpowers).mpr (hg (Units.mkOfMulEqOne _ _ boolean_component_weight))
      refine ⟨X ^ k, ?_⟩
      have := congrArg (fun w : (ψ.range)ˣ => ((w : ψ.range) : algebraic_closure_zmod P)) hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Subring.coe_pow] at this
      simp [map_pow, h_gj_eq_zero, this]

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial
open scoped TensorProduct

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma algebra_map_int_quotient_eq_cast {I : Ideal ℤ} {X : Type*} [Ring X] [Algebra (ℤ ⧸ I) X] (n : ℤ) :
    algebraMap (ℤ ⧸ I) X (Ideal.Quotient.mk I n) = n := by
  rw [← RingHom.comp_apply,
    RingHom.ext_int ((algebraMap (ℤ ⧸ I) X).comp (Ideal.Quotient.mk I)) (Int.castRingHom X)]
  rfl

private lemma charpoly_map_quotient (I : Ideal ℤ) (S : Type*) [CommRing S] [Module.Free ℤ S]
    [Module.Finite ℤ S] [Module.Free (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))]
    [Module.Finite (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))] (θ : S) :
    (LinearMap.mul ℤ S θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      (LinearMap.mul (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S)) (Ideal.Quotient.mk _ θ)).charpoly := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  rw [← algebraMap_int_eq, ← LinearMap.charpoly_baseChange, ← e.symm.toLinearEquiv.charpoly_conj]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : e (Ideal.Quotient.mk _ s) = (1 : ℤ ⧸ I) ⊗ₜ[ℤ] s := rfl
  have h2 : e.symm ((1 : ℤ ⧸ I) ⊗ₜ[ℤ] (θ * s)) = Ideal.Quotient.mk _ (θ * s) :=
      e.symm_apply_eq.mpr rfl
  rw [LinearEquiv.conj_apply_apply]
  erw [h1, LinearMap.baseChange_tmul, LinearMap.mul_apply', h2]
  rw [LinearMap.mul_apply', map_mul]

theorem charpoly_root_and_derivative_nonzero (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* algebraic_closure_zmod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (left_kernel_of_one_minus_eps : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (h_decomp_4 : ¬ J ≤ RingHom.ker ψ) (hθ : θ ∈ J)
    (h_gen : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) :
    ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (algebraic_closure_zmod P))).IsRoot (ψ θ) ∧
      ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (algebraic_closure_zmod P))).derivative.eval
          (ψ θ) ≠ 0 := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set I : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hI
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime P
  let : Field (ℤ ⧸ I) := Ideal.Quotient.field I
  have : Finite (ℤ ⧸ I) := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod P).symm.toEquiv
  set 𝔭 := RingHom.ker ψ with h_intro_var_6
  have hmem : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := by
    rw [← left_kernel_of_one_minus_eps]
    exact Ideal.mem_span_singleton_self _
  have h_coeff_in_p : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := (Ideal.mul_le_left (I := 𝔭) (J := J)) hmem
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := fun h => by
    have h' := congrArg (algebraMap (𝓞 𝔽) 𝔽) h
    rw [map_natCast, map_zero] at h'
    exact P.2.ne_zero (Nat.cast_eq_zero.mp h')
  have is_maximal : 𝔭.IsMaximal := by
    refine Ideal.IsPrime.isMaximal (RingHom.ker_isPrime ψ) fun h => hP0 ?_
    rwa [h, Ideal.mem_bot] at h_coeff_in_p
  have hsup : 𝔭 ⊔ J = ⊤ := by
    by_contra h
    exact h_decomp_4 ((is_maximal.eq_of_le h le_sup_left) ▸ le_sup_right)
  have hcop : IsCoprime 𝔭 J := Ideal.isCoprime_iff_sup_eq.mpr hsup
  have hIS : I.map (algebraMap ℤ (𝓞 𝔽)) = 𝔭 ⊓ J := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast, left_kernel_of_one_minus_eps, Ideal.mul_eq_inf_of_coprime hsup]
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_left))
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_right))
  let e : (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) ≃ₐ[ℤ ⧸ I] (𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J) :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hIS).trans
      (Ideal.quotientInfEquivQuotientProd 𝔭 J hcop)) fun x => by
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [algebra_map_int_quotient_eq_cast, algebra_map_int_quotient_eq_cast, map_intCast]
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) :=
    Module.Finite.equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (𝓞 𝔽) I).symm.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) ((𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J)) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) :=
    Module.Finite.of_surjective (LinearMap.fst (ℤ ⧸ I) _ (𝓞 𝔽 ⧸ J)) Prod.fst_surjective
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) :=
    Module.Finite.of_surjective (LinearMap.snd (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) _) Prod.snd_surjective
  let : Field (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  set t : 𝓞 𝔽 ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 θ with ht
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => h_gen <| by
    rwa [ht, Ideal.Quotient.eq_zero_iff_mem, h_intro_var_6, RingHom.mem_ker] at h
  have htJ : Ideal.Quotient.mk J θ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hθ
  have hint : IsIntegral (ℤ ⧸ I) t := IsIntegral.of_finite _ t
  have hadj : Algebra.adjoin (ℤ ⧸ I) {t} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := hgen y
    have hy : Ideal.Quotient.mk 𝔭 y = aeval t q := by
      rw [ht, ← Ideal.Quotient.mkₐ_eq_mk ℤ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq, RingHom.mem_ker, map_sub, hq, sub_self]
    rw [hy, ← Polynomial.aeval_map_algebraMap (ℤ ⧸ I)]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  have hF : (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).charpoly = minpoly (ℤ ⧸ I) t := by
    have h := charpoly_leftMulMatrix (PowerBasis.ofAdjoinEqTop hint hadj)
    rwa [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix, PowerBasis.ofAdjoinEqTop_gen,
      Algebra.coe_lmul_eq_mul] at h
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := by
    rw [charpoly_map_quotient, ← e.toLinearEquiv.charpoly_conj]
    have hconj : e.toLinearEquiv.conj (LinearMap.mul (ℤ ⧸ I) _ (Ideal.Quotient.mk _ θ)) =
        (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).prodMap 0 := by
      have he : e (Ideal.Quotient.mk _ θ) = (t, 0) := by
        refine Prod.ext ?_ ?_
        · exact Ideal.quotientInfEquivQuotientProd_fst 𝔭 J hcop _
        · exact (Ideal.quotientInfEquivQuotientProd_snd 𝔭 J hcop _).trans htJ
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply]
      simp only [AlgEquiv.toLinearEquiv_apply, LinearMap.mul_apply']
      rw [map_mul, he]
      erw [AlgEquiv.apply_symm_apply]
      exact Prod.ext rfl (zero_mul _)
    rw [hconj, LinearMap.charpoly_prodMap, hF, LinearMap.charpoly_zero]
  let φ : 𝓞 𝔽 ⧸ 𝔭 →+* algebraic_closure_zmod P := RingHom.kerLift ψ
  have hcast : Int.castRingHom (algebraic_closure_zmod P) =
      (φ.comp (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).comp (Int.castRingHom (ℤ ⧸ I)) := RingHom.ext_int _ _
  have h_tendsto : ψ θ = φ t := (RingHom.kerLift_mk ψ θ).symm
  have is_unit_preserved_under_ring_map : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (algebraic_closure_zmod P)) =
      ((minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J)).map
        (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).map φ := by
    rw [hcast, ← Polynomial.map_map, ← Polynomial.map_map, hχ]
  have hsep : (minpoly (ℤ ⧸ I) t).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  rw [is_unit_preserved_under_ring_map, h_tendsto]
  constructor
  · refine Polynomial.IsRoot.map ?_
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, minpoly.aeval,
      zero_mul]
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom,
      map_ne_zero_iff _ φ.injective, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.derivative_mul,
      map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_pow, Polynomial.aeval_X]
    exact mul_ne_zero (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)) (pow_ne_zero _ height_of_finite_family_nonneg)

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

theorem lift_root_with_prescribed_coeff (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : algebraic_closure_zmod P)
    (hy : (f.map (Int.castRingHom (algebraic_closure_zmod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (algebraic_closure_zmod P))).derivative.eval y ≠ 0) :
    ∃ b : witt_vector_over_Zp P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : witt_vector_over_Zp P), ((h.map (Int.castRingHom (witt_vector_over_Zp P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (algebraic_closure_zmod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (witt_vector_over_Zp P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (witt_vector_over_Zp P)))
      (Int.castRingHom (algebraic_closure_zmod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (witt_vector_over_Zp P)[X] := f.map (Int.castRingHom (witt_vector_over_Zp P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := algebraic_closure_zmod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : witt_vector_over_Zp P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : witt_vector_over_Zp P)})
      (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub

end bounded_height_framework.algebraic_number_theory_minkowski

end
