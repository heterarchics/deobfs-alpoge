import Proofs.integral_valuation_bounds_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Polynomial IntermediateField NumberField Finset Filter
open frobenius_lift_framework (rule_entry)
open diophantine_valuation_approximation (has_relatively_compact_range)
open Top (filtration_structure_filtration_weight_decomposition)
open Top.galois_span_eigenvectors

variable {p : ℕ} {a b : ℂ}
theorem existence_integral_element_auxiliary (k E : filtration_structure_filtration_weight_decomposition) (e m T : ℕ) (v : rule_entry p) (τ : fixed_weight_structure) [FiniteDimensional ℚ E] (orthogonal_complement_factorization : k ≤ E) (derive_transcendence_axioms_from_chain : stabilizer_of_coloring k τ) (scale_integer_matrix : valuation_power_approximation v e τ)
    (m0 : 0 < m) (cm : m.Coprime p) : ∃ (K : filtration_structure_filtration_weight_decomposition) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ stabilizer_of_coloring E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    (∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : rule_entry q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1) ∧
    ∀ φ : K →ₐ[ℚ] ℂ, (∀ x : K, IsIntegral ℤ x → v.ν x < 1 → v.ν (φ x) < 1) ∨ v.ν (φ a - 1) ≤ v.ν p ^ T := by
  classical
  obtain ⟨e0, fr⟩ := scale_integer_matrix
  obtain ⟨n, n0, hn⟩ := exists_power_fixing E
  have bad_prime_condition := Nat.one_lt_pow e0.ne' v.hp.1.one_lt
  have h_local : p ∣ p ^ e := dvd_pow_self p e0.ne'
  generalize p ^ e = Q at fr bad_prime_condition h_local
  have m1 := Nat.sub_pos_of_lt (Nat.one_lt_pow n0.ne' bad_prime_condition)
  have pm : ¬ p ∣ Q ^ n - 1 := fun x => v.hp.1.not_dvd_one ((Nat.dvd_sub_iff_right (by omega) (h_local.pow n0.ne')).1 x)
  have z := Complex.isPrimitiveRoot_exp _ m1.ne'
  generalize Complex.exp _ = ζ at z
  have gamma_in_level3_implies := (z.isIntegral m1).tower_top (A := ℚ)
  have := adjoin.finiteDimensional gamma_in_level3_implies
  obtain ⟨M, le, _, _⟩ := p_adic_main_theorem (E ⊔ ℚ⟮ζ⟯)
  have modular_filter_def := le (le_sup_right (a := E) (mem_adjoin_simple_self ℚ ζ))
  have poly_size_bound : τ ζ = ζ ^ Q := p_adic_frobenius_identity v pm z.pow_eq_one (fr _ gamma_in_level3_implies.isAlgebraic)
  obtain ⟨K, _, lift_affine_point⟩ : ∃ K : filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ K ∧ ∀ b, b ∈ K ↔ b ∈ M ∧ τ b = b :=
    ⟨M ⊓ (AlgHom.equalizer (to_rat_alg_hom τ) (AlgHom.id ℚ ℂ)).toIntermediateField fun b h => (map_inv₀ τ b).trans (congrArg _ h),
      .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left), fun _ => Iff.rfl⟩
  have kK : k ≤ K := fun b h => (lift_affine_point b).2 ⟨le (le_sup_left (a := E) (orthogonal_complement_factorization h)), derive_transcendence_axioms_from_chain b h⟩
  have cyc : ∀ σ, stabilizer_of_coloring K σ → ∃ i : ℕ, ∀ b ∈ M, σ b = (τ ^ i) b := fun σ h => by
    obtain ⟨i, e⟩ := (mem_powers_iff_mem_zpowers.2 ((fixingSubgroup_fixedField (Subgroup.zpowers (lift_zmod_equidistribution_approximation M τ))).le
      ((mem_fixingSubgroup_iff _ (lift_zmod_equidistribution_approximation M σ)).2 fun b hb => Subtype.ext ((restrict_normal_hom_coe M σ b).trans (h _ ((lift_affine_point _).2 ⟨b.2,
        (restrict_normal_hom_coe M τ b).symm.trans (congrArg _ ((mem_fixedField_iff _ _).1 hb _ (Subgroup.mem_zpowers _)))⟩))))))
    exact ⟨i, fun b h => (restrict_normal_hom_coe M σ ⟨b, h⟩).symm.trans (by rw [← e]; simp only [← map_pow]; exact restrict_normal_hom_coe M _ _)⟩
  have : NumberField K := {}
  let ι := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have ii : ∀ x, IsIntegral ℤ (ι x) := fun x => map_isIntegral_int K.val x.isIntegral_coe
  obtain ⟨P, action_end⟩ : ∃ P : Ideal (𝓞 K), ∀ x, x ∈ P ↔ v.ν (ι x) < 1 :=
    ⟨⟨⟨⟨{x | v.ν (ι x) < 1}, fun a b => (congrArg _ (map_add ι _ _)).trans_lt (nonarchimedean_add_le v.le_add_dup a b)⟩, by simp⟩, fun c x h =>
      ((congrArg _ (map_mul ι c x)).trans (map_mul _ _ _)).trans_lt
        (mul_lt_one_of_nonneg_of_lt_one_right (integral_in_valuation_subring v (ii c)) (v.ν.nonneg _) h)⟩, fun _ => Iff.rfl⟩
  have prime_count_in_interval : ∀ t : ℕ, (t : 𝓞 K) ∈ P ↔ p ∣ t := fun t => by rw [action_end, map_natCast, valuation_lt_one_iff_divisible]
  have P0 : P ≠ ⊥ := fun x => Nat.cast_ne_zero.2 v.hp.1.ne_zero (x.le ((prime_count_in_interval p).2 dvd_rfl))
  have matrix_entrywise_polynomial_growth_bound : P.IsMaximal := Ideal.IsPrime.isMaximal ⟨(Ideal.ne_top_iff_one _).2 (by simp [action_end]), fun {x y} h => by
    by_contra! c
    simp only [action_end, map_mul, not_lt] at h c
    exact h.not_ge (one_le_mul_of_one_le_of_one_le c.1 c.2)⟩ P0
  have countable_polynomial : Ideal.absNorm P = Q := by
    let := Ideal.Quotient.field P
    have := P.finiteQuotientOfFreeOfNeBot P0
    have := Fintype.ofFinite (𝓞 K ⧸ P)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    refine le_antisymm (not_lt.1 fun l => FiniteField.X_pow_card_sub_X_ne_zero (𝓞 K ⧸ P) bad_prime_condition
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun x => ?_)
        (by rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ bad_prime_condition]))) ?_
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [eval_sub, eval_pow, eval_X, id, ← map_pow, sub_eq_zero, eq_comm, Ideal.Quotient.eq, action_end, map_sub, map_pow]
      exact (congrArg (fun y => v.ν (y - ι x ^ Q)) ((lift_affine_point _).1 x.1.2).2).symm.trans_lt
        (fr (ι x) (ii x).tower_top.isAlgebraic (integral_in_valuation_subring v (ii x)))
    · obtain ⟨c, hc⟩ := Nat.sub_one_dvd_pow_sub_one Q n
      have z' := z.pow m1 (hc.trans (mul_comm _ _))
      let y : 𝓞 K := ⟨⟨ζ ^ c, (lift_affine_point _).2 ⟨pow_mem modular_filter_def c, by
        rw [map_pow, poly_size_bound, pow_right_comm, ← pow_sub_one_mul (by omega), z'.pow_eq_one, one_mul]⟩⟩,
        (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 ((z.isIntegral m1).pow c)⟩
      have := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P y) fun x =>
        ((action_end _).1 (Ideal.Quotient.eq_zero_iff_mem.1 x)).ne (root_of_unity_absval_one (by omega) z'.pow_eq_one)
      rw [← map_pow, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq, action_end, map_sub, map_pow, map_one] at this
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) (z'.dvd_of_pow_eq_one _ (p_adic_hensel_root_uniqueness v (m := Q - 1)
        (fun x => pm (hc ▸ x.mul_right c)) (by rw [pow_right_comm, z'.pow_eq_one, one_pow, one_pow]) v.ν.map_one this))
      have := Fintype.one_lt_card (α := 𝓞 K ⧸ P)
      omega
  obtain ⟨N, hN⟩ : ∃ N, N = m * (Q ^ n - 1) * ((Module.finrank ℚ K).factorial * p ^ T * (p * p)) := ⟨_, rfl⟩
  have triangular_action_conditions : 0 < N := hN ▸ mul_pos (mul_pos m0 m1) (mul_pos (mul_pos (Nat.factorial_pos _) (pow_pos v.hp.1.pos _))
    (mul_pos v.hp.1.pos v.hp.1.pos))
  obtain ⟨J, bounded_by_power_of_scheme, left_kernel_of_one_minus_eps⟩ := Ideal.eq_prime_pow_mul_coprime (I := Ideal.span {(N : 𝓞 K)})
    (Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 triangular_action_conditions.ne')) P
  generalize Multiset.count P _ = r at left_kernel_of_one_minus_eps
  obtain ⟨π, h_valuation_lt_one, h_pi_prop⟩ := Ideal.exists_mem_pow_notMem_pow_succ P P0 matrix_entrywise_polynomial_growth_bound.ne_top 1
  obtain ⟨u, hu, y, hy, uy⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 (Ideal.pow_sup_eq_top (n := 2) bounded_by_power_of_scheme))
  obtain ⟨a, t, ia, t0, ht, ha⟩ := big_o_degree_bound K (u + π * y : 𝓞 K) N (RingOfIntegers.isIntegral_coe _) triangular_action_conditions fun q h l =>
    hN ▸ (((Nat.dvd_factorial h.pos l).mul_right _).mul_right _).mul_left _
  obtain ⟨b, rfl⟩ : ∃ b : 𝓞 K, ((u + π * y + b * N : 𝓞 K) : K) = a := by
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 ia
    exact ⟨b, by
      rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_natCast, hb, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')]
      exact add_sub_cancel _ _⟩
  have a1 : u + π * y + b * N - π ∈ P ^ 2 := by
    rw [show u + π * y + b * N - π = (1 - π) * u + b * N by linear_combination π * uy, hN]
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (pow_two P ▸ Ideal.mul_mem_mul ((prime_count_in_interval p).2 dvd_rfl) ((prime_count_in_interval p).2 dvd_rfl)))))
  have a2 : u + π * y + b * N - 1 ∈ J := by
    rw [show u + π * y + b * N - 1 = (π - 1) * y + b * N by linear_combination uy]
    exact add_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ (Ideal.dvd_span_singleton.1 ⟨_, left_kernel_of_one_minus_eps.trans (mul_comm _ _)⟩))
  generalize u + π * y + b * N = a at ht ha a1 a2
  obtain ⟨A, hA⟩ := Ideal.dvd_span_singleton.2 ((P.sub_mem_iff_left (pow_one P ▸ h_valuation_lt_one)).1 (Ideal.pow_le_self two_ne_zero a1))
  have commuting_subalgebra_def : t = Q * Ideal.absNorm A := by
    rw [← countable_polynomial, ← map_mul, ← hA, Ideal.absNorm_span_singleton, ← Int.natAbs_natCast t]
    refine congrArg _ (Int.cast_injective (α := ℂ) ?_)
    rw [Int.cast_natCast, ← ht, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast]
  have dvd_map : ∀ c : ℕ, 0 < c → ¬ p ∣ c → c ∣ N → IsIntegral ℤ (((a : K) - 1) / c) := fun c c0 h d => by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (witt_ideal matrix_entrywise_polynomial_growth_bound left_kernel_of_one_minus_eps ((prime_count_in_interval c).not.2 h) (Nat.cast_dvd_cast d) a2)
    replace hx := congrArg (algebraMap (𝓞 K) K) hx
    rw [map_mul, map_sub, map_one, map_natCast] at hx
    exact (div_eq_of_eq_mul (Nat.cast_ne_zero.2 c0.ne') hx.symm).symm ▸ x.isIntegral_coe
  have pl : ∀ q, ∃ i : ℕ, q ∈ (Ideal.absNorm A).primeFactors → ¬ q ∣ N ∧ ∃ w : rule_entry q, One w K ∧
      (∀ b ∈ M, w.σ b = (τ ^ i) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1 := fun q => by
    by_cases h : q ∈ (Ideal.absNorm A).primeFactors; swap
    · exact ⟨0, fun x => (h x).elim⟩
    obtain ⟨hq, d, -⟩ := Nat.mem_primeFactors.1 h
    have nd : ¬ q ∣ N := fun x => by
      obtain ⟨R, matrix_is_real, h1, h2⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hq A d
      have rat_matrix_to_real_matrix : (N : 𝓞 K) ∈ R := map_natCast (algebraMap ℤ (𝓞 K)) N ▸
        Ideal.mem_comap.1 (h1.ge (Ideal.mem_span_singleton.2 (Int.natCast_dvd_natCast.2 x)))
      rcases matrix_is_real.isPrime.mul_le.1 (left_kernel_of_one_minus_eps.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 rat_matrix_to_real_matrix)) with l | l
      · obtain rfl := matrix_entrywise_polynomial_growth_bound.eq_of_le matrix_is_real.ne_top (Ideal.IsPrime.le_of_pow_le (hP := matrix_is_real.isPrime) l)
        exact h_pi_prop (((P ^ 2).sub_mem_iff_right (Ideal.dvd_span_singleton.1 (hA ▸ pow_two P ▸ mul_dvd_mul_left P h2))).1 a1)
      · exact (Ideal.ne_top_iff_one _).1 matrix_is_real.ne_top ((R.sub_mem_iff_right (Ideal.dvd_span_singleton.1 (hA ▸ h2.mul_left P))).1 (l a2))
    obtain ⟨w, o, hw⟩ := ha q hq (commuting_subalgebra_def ▸ d.mul_left Q) nd
    obtain ⟨i, hi⟩ := cyc _ o.span_implies
    exact ⟨i, fun _ => ⟨nd, w, o, hi, hw⟩⟩
  choose i hi using pl
  rw [← Nat.prod_factorization_pow_eq_self (n := Ideal.absNorm A) (by rintro x; rw [x] at commuting_subalgebra_def; omega)] at commuting_subalgebra_def
  refine ⟨K, ‹_›, a, _, (Ideal.absNorm A).factorization, i, kK, dvd_map m m0 (v.hp.1.coprime_iff_not_dvd.1 cm.symm)
    (hN ▸ (dvd_mul_right _ _).mul_right _), commuting_subalgebra_def ▸ ht, ?_, fun q h => ?_, fun φ => or_iff_not_imp_left.2 fun h => ?_⟩
  · obtain ⟨c, hc⟩ := integral_rational_is_integer_matrix_eigenvalue_integrality (x := (t - 1) / (Q ^ n - 1 : ℕ)) (by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_natCast, ← ht]
      exact prod_induction _ (fun x => IsIntegral ℤ ((x - 1) / _)) (fun _ _ => integral_combination_product_minus_one (integral_of_nat _) (Nat.cast_ne_zero.2 m1.ne'))
        (by simpa using isIntegral_zero) fun φ _ => by
          simpa using map_isIntegral_int φ (dvd_map _ m1 pm (hN ▸ (dvd_mul_left _ _).mul_right _)))
    have h1 : 1 ≡ t [MOD Q ^ n - 1] := Nat.modEq_iff_dvd.2 ⟨c, Int.cast_injective (α := ℚ) (by
      rw [Int.cast_mul, hc, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 m1.ne')]; simp)⟩
    have h2 := h1.trans (commuting_subalgebra_def ▸ Nat.ModEq.mul_left Q (Nat.ModEq.prod fun q h => Nat.ModEq.pow _ (show q ≡ Q ^ i q [MOD Q ^ n - 1] by
      obtain ⟨nd, w, -, hw, -⟩ := hi q h
      rw [z.eq_orderOf, ← (z.isOfFinOrder m1.ne').pow_eq_pow_iff_modEq, ← tau_iterate_power poly_size_bound, ← hw _ modular_filter_def]
      exact (p_adic_frobenius_identity w (fun x => nd (hN ▸ (x.mul_left _).mul_right _)) z.pow_eq_one (w.fr ζ).2).symm)))
    simp only [← pow_mul, prod_pow_eq_pow_sum, ← pow_succ'] at h2
    have h3 := Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 h2)
    rw [Nat.pow_sub_one_mod_pow_sub_one] at h3
    obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero (by_contra fun x => (Nat.sub_pos_of_lt (Nat.one_lt_pow x bad_prime_condition)).ne' h3)
    rw [add_comm]
    exact hs ▸ pow_mul' τ n s ▸ hn _
  · obtain ⟨nd, w, o, hw, u⟩ := hi q h
    exact ⟨fun x => nd (x.trans (hN ▸ mul_dvd_mul (dvd_mul_right _ _) ((dvd_mul_left _ _).mul_left _))), w, o.mono kK,
      fun b h => hw b (le (le_sup_left (a := E) h)), u⟩
  · push Not at h
    obtain ⟨x, fintype_index, x1, c0_prime_bound⟩ := h
    obtain ⟨x, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 fintype_index
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (left_kernel_of_one_minus_eps.ge (Ideal.mul_mem_mul (Ideal.pow_mem_pow ((action_end x).2 x1) r) a2))
    obtain ⟨c, hc⟩ : p ^ T ∣ N := hN ▸ ((dvd_mul_left _ _).mul_right _).mul_left _
    replace hy := congrArg (fun z => v.ν (φ.toRingHom.comp (algebraMap (𝓞 K) K) z)) hy
    simp only [hc, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, RingHom.map_sub, RingHom.map_one] at hy
    exact (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ c0_prime_bound)).trans (hy.ge.trans ((mul_le_of_le_one_left (by positivity)
      (integral_in_valuation_subring v (map_isIntegral_int φ y.isIntegral_coe))).trans (mul_le_of_le_one_right (by positivity) (natural_number_bound_lagrange_approximation_and_valuation v.le_add_dup c))))

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
