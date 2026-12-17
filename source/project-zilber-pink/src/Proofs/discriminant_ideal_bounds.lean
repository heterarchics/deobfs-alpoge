import Proofs.galois_valuation_ring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.dense_subfield_structure_def.bounded_integral_element_bounds
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module Polynomial
open scoped Classical NNReal ENNReal nonZeroDivisors
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] {l n k p : ℕ}

theorem factorization_coprime_decomposition_ideal_factorization_and_discriminant_bounds {α : Type} [CommMonoidWithZero α] [UniqueFactorizationMonoid α] {I N : α} (combined_index_type_admissible_pair_data_bundle : I ≠ 0) (p_adic_prime_nonzero : l ≠ 0)
    (h : ∀ P, Prime P → P ∣ I → P ∣ N) : ∃ B C, B ≠ 0 ∧ B ^ l = I * C ∧ C ∣ N ^ l := by
  obtain ⟨B, ⟨e_base_sequence, C, e⟩, m⟩ := wellFounded_dvdNotUnit.has_min {B : α | B ≠ 0 ∧ I ∣ B ^ l} ⟨I, combined_index_type_admissible_pair_data_bundle, dvd_pow_self I p_adic_prime_nonzero⟩
  have k : ∀ P, Prime P → ¬ P ^ l ∣ C := fun P q ⟨C', f⟩ => by
    obtain ⟨B', rfl⟩ := q.dvd_of_dvd_pow (e ▸ f ▸ ((dvd_pow_self P p_adic_prime_nonzero).mul_right C').mul_left I)
    refine m B' ⟨right_ne_zero_of_mul e_base_sequence, C', mul_left_cancel₀ (pow_ne_zero l q.ne_zero) ?_⟩ ⟨right_ne_zero_of_mul e_base_sequence, P, q.not_isUnit, mul_comm _ _⟩
    rw [← mul_pow, e, f, mul_left_comm]
  refine ⟨B, C, e_base_sequence, e, (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (right_ne_zero_of_mul (e ▸ pow_ne_zero l e_base_sequence))).2 fun P q => ?_⟩
  by_cases c : P ∣ C
  · exact (emultiplicity_lt_iff_not_dvd.2 (k P q)).le.trans (le_emultiplicity_of_pow_dvd (pow_dvd_pow_of_dvd (h P q (by_contra fun o =>
      k P q (q.pow_dvd_of_dvd_mul_left l o (e ▸ pow_dvd_pow_of_dvd (q.dvd_of_dvd_pow (e ▸ c.mul_left I)) l)))) l))
  · rw [emultiplicity_eq_zero.2 c]; exact zero_le

variable (K) in
def graded_alg_hom_iterated : ℕ := 2 ^ finrank ℚ K * (discr K).natAbs
theorem sq_le_pow_three : √|(discr K : ℝ)| ≤ (discr K).natAbs := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)))
theorem ring_hom_degree_and_discriminant_bound (ι : L →+* K) : finrank ℚ L ≤ finrank ℚ K ∧ graded_alg_hom_iterated L ≤ graded_alg_hom_iterated K := by
  let _ := ι.toAlgebra
  have := finrank_bot_le_finrank_of_isScalarTower ℚ L K
  exact ⟨this, Nat.mul_le_mul (Nat.pow_le_pow_right two_pos this) (Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr L K) (discr_ne_zero K))⟩
open mixedEmbedding in
theorem level3_element_fixes_z {I : Ideal (𝓞 K)} (combined_index_type_admissible_pair_data_bundle : I ≠ 0) (f : InfinitePlace K → ℝ≥0) (h : (graded_alg_hom_iterated K * I.absNorm : ℕ) < ∏ w, f w ^ w.mult) :
    ∃ a ∈ I, a ≠ 0 ∧ ∀ w : InfinitePlace K, w a < f w := by
  obtain ⟨_, ⟨a, m, rfl⟩, a0, k⟩ := exists_ne_zero_mem_ideal_lt K (FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero combined_index_type_admissible_pair_data_bundle⟩) (f := f) (by
    rw [convexBodyLT_volume, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis,
      mixedEmbedding.finrank, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, ENNReal.ofReal_natCast]
    refine lt_of_le_of_lt ?_ ((ENNReal.coe_lt_coe.2 h).trans_le (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (one_le_convexBodyLTFactor K))))
    rw [graded_alg_hom_iterated, ENNReal.coe_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm, mul_comm (Nat.cast (Ideal.absNorm I)), mul_assoc (2 ^ _)]
    refine mul_le_mul_right (mul_le_mul_left ((mul_le_of_le_one_left' (pow_le_one' (ENNReal.inv_le_one.2 one_le_two) _)).trans ?_) _) _
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
    exact sq_le_pow_three)
  exact ⟨a, m, fun z => a0 (z ▸ map_zero _), k⟩

theorem rational_num_bound {c d A C : ℕ} (d0 : d ≠ 0) (p_adic_prime_nonzero : l ≠ 0) (h : C ≤ (n ^ d) ^ l) (mem_A_zero_iff : A ≠ 0) : c ^ l * (A * C) < ((c * n + 1) ^ d) ^ l * A := by
  rw [mul_comm A, ← mul_assoc]
  refine mul_lt_mul_of_pos_right ((Nat.mul_le_mul_left _ h).trans_lt ?_) (Nat.pos_of_ne_zero mem_A_zero_iff)
  rw [← mul_pow]
  exact Nat.pow_lt_pow_left (((Nat.mul_le_mul_right _ (Nat.le_self_pow d0 _)).trans_eq (mul_pow _ _ _).symm).trans_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d0)) p_adic_prime_nonzero
theorem exists_root_at_places (a : 𝓞 K) (p_adic_prime_nonzero : l ≠ 0) : ∃ r : InfinitePlace K → ℝ≥0, (∀ w, (r w : ℝ) ^ l = w a) ∧
    (∏ w, r w ^ w.mult) ^ l = (Ideal.absNorm (Ideal.span {a}) : ℕ) := by
  choose r hr using fun w : InfinitePlace K => show ∃ r : ℝ≥0, (r : ℝ) ^ l = w a from
    ⟨⟨_, Real.rpow_nonneg (apply_nonneg w (a : K)) _⟩, Real.rpow_inv_natCast_pow (apply_nonneg w (a : K)) p_adic_prime_nonzero⟩
  refine ⟨r, hr, NNReal.eq ?_⟩
  rw [NNReal.coe_pow, NNReal.coe_prod, ← Finset.prod_pow, Finset.prod_congr rfl fun w _ => by rw [NNReal.coe_pow, pow_right_comm, hr],
    InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, NNReal.coe_natCast, Nat.cast_natAbs]
  norm_cast
theorem ad_invariant_bot {a : 𝓞 K} {B C : Ideal (𝓞 K)} (e_base_sequence : B ≠ 0) (p_adic_prime_nonzero : l ≠ 0) (n0 : n ≠ 0) (e : B ^ l = Ideal.span {a} * C)
    (c : C ∣ Ideal.span {(n : 𝓞 K)} ^ l) : ∃ β ∈ B, β ≠ 0 ∧ ∀ w : InfinitePlace K, w β ^ l ≤ ((graded_alg_hom_iterated K * n + 1) ^ l : ℕ) * w a := by
  obtain ⟨r, hr, t⟩ := exists_root_at_places a p_adic_prime_nonzero
  have c := Nat.le_of_dvd (by rw [map_pow, Ideal.absNorm_span_natCast]; exact pow_pos (pow_pos (Nat.pos_of_ne_zero n0) _) _)
    (map_dvd Ideal.absNorm c)
  rw [map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at c
  have c := rational_num_bound (c := graded_alg_hom_iterated K) finrank_pos.ne' p_adic_prime_nonzero c (mt Ideal.absNorm_eq_zero_iff.1 (left_ne_zero_of_mul (e.symm.trans_ne (pow_ne_zero l e_base_sequence))))
  rw [← map_mul, ← e, map_pow, ← mul_pow] at c
  generalize graded_alg_hom_iterated K * n + 1 = s at c ⊢
  refine (level3_element_fixes_z e_base_sequence (fun w => s * r w) (lt_of_pow_lt_pow_left₀ l zero_le ?_)).imp fun β k => ⟨k.1, k.2.1, fun w => ?_⟩
  · rw [Finset.prod_congr rfl fun w _ => mul_pow _ _ _, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mul_pow, t]
    generalize graded_alg_hom_iterated K * Ideal.absNorm B = x at c ⊢
    exact_mod_cast c
  · rw [← hr, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg w (β : K)) (k.2.2 w).le l
theorem trace_zero_sl2_subalgebra {a : 𝓞 K} (a0 : a ≠ 0) (p_adic_prime_nonzero : l ≠ 0) (n0 : n ≠ 0) (h : ∀ v : transcendental_witness K, a ∈ v.asIdeal → (n : 𝓞 K) ∈ v.asIdeal) :
    ∃ β γ : 𝓞 K, β ≠ 0 ∧ β ^ l = a * γ ∧ ∀ φ : K →+* ℂ, ‖φ γ‖ ≤ ((graded_alg_hom_iterated K * n + 1) ^ l : ℕ) := by
  obtain ⟨B, C, e_base_sequence, e, c⟩ : ∃ B C : Ideal (𝓞 K), B ≠ 0 ∧ B ^ l = Ideal.span {a} * C ∧ C ∣ Ideal.span {(n : 𝓞 K)} ^ l :=
    factorization_coprime_decomposition_ideal_factorization_and_discriminant_bounds (mt Ideal.span_singleton_eq_bot.1 a0) p_adic_prime_nonzero fun P q d => Ideal.dvd_span_singleton.2
      (h ⟨P, Ideal.isPrime_of_prime q, q.ne_zero⟩ (Ideal.dvd_span_singleton.1 d))
  obtain ⟨β, m, h_beta_3, k⟩ := ad_invariant_bot e_base_sequence p_adic_prime_nonzero n0 e c
  generalize (graded_alg_hom_iterated K * n + 1) ^ l = s at k ⊢
  obtain ⟨γ, g⟩ : a ∣ β ^ l := Ideal.mem_span_singleton.1 (Ideal.le_of_dvd ⟨C, e⟩ (Ideal.pow_mem_pow m l))
  refine ⟨β, γ, h_beta_3, g, fun φ => ?_⟩
  have := k (.mk φ)
  rw [InfinitePlace.apply, InfinitePlace.apply, ← norm_pow, ← map_pow φ, show (β : K) ^ l = a * γ from
    (map_pow ring_int_embedding β l).symm.trans ((congrArg ring_int_embedding g).trans (map_mul ring_int_embedding a γ)), map_mul φ, norm_mul, mul_comm ‖φ a‖] at this
  exact le_of_mul_le_mul_right this (norm_pos_iff.2 ((map_ne_zero φ).2 (RingOfIntegers.coe_ne_zero_iff.2 a0)))

theorem zmod_char_group_homomorphism (c : ClassGroup (𝓞 K)) : ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧ (((graded_alg_hom_iterated K).factorial : ℕ) : 𝓞 K) ∈ I.1 := by
  obtain ⟨I, e, b⟩ := exists_ideal_in_class_of_norm_le c
  refine ⟨I, e, Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1
    (nonZeroDivisors.ne_zero I.2))) (Nat.cast_le.1 (b.trans ?_)))) (Ideal.absNorm_mem _)⟩
  rw [graded_alg_hom_iterated, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul ((pow_le_pow_left₀ (by positivity) (div_le_of_le_mul₀ Real.pi_pos.le zero_le_two (by linarith [Real.two_le_pi])) _).trans
    (pow_le_pow_right₀ one_le_two (by have := InfinitePlace.card_add_two_mul_card_eq_rank K; omega)))
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) (div_le_one_of_le₀ ?_ (by positivity))).trans sq_le_pow_three) (by positivity) (by positivity)
  exact_mod_cast Nat.factorial_le_pow _
theorem le_pow_base_bound (n0 : n ≠ 0) : Finite (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}) ∧ Nat.card (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}) = n ^ finrank ℚ K :=
  ⟨Ideal.finiteQuotientOfFreeOfNeBot _ (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 n0)), by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]; rfl⟩
theorem is_evaluation_lift_propagation : ∃ h : ℕ, h ≠ 0 ∧ h ≤ 2 ^ (graded_alg_hom_iterated K).factorial ^ finrank ℚ K ∧ ∀ d : p_adic_valuation_bound_spectral_decomposition_core K, ∃ x, dvd_map x = h • d := by
  choose I e b using zmod_char_group_homomorphism (K := K)
  obtain ⟨_, c⟩ := le_pow_base_bound (K := K) (graded_alg_hom_iterated K).factorial_ne_zero
  refine ⟨Nat.card (ClassGroup (𝓞 K)), Nat.card_pos.ne', (Nat.card_le_card_of_injective
    (fun c (x : 𝓞 K ⧸ Ideal.span {(((graded_alg_hom_iterated K).factorial : ℕ) : 𝓞 K)}) => x ∈ (I c).1.map (Ideal.Quotient.mk _)) fun x y f => ?_).trans_eq
    (by rw [Nat.card_fun, c, Nat.card_eq_fintype_card, Fintype.card_prop]), fun d => gen (H := dvd_map.range.comap (nsmulAddMonoidHom _)) fun v _ => ?_⟩
  · have k := fun x a => Ideal.mem_quotient_iff_mem (x := a) ((Ideal.span_singleton_le_iff_mem _).2 (b x))
    rw [← e x, ← e y, show I x = I y from Subtype.ext (Ideal.ext fun a => (k x a).symm.trans ((iff_of_eq (congrFun f _)).trans (k y a)))]
  have m := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨a, e⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem m (Nat.card (ClassGroup (𝓞 K))))).1 (by
    rw [← pow_card_eq_one' (x := ClassGroup.mk0 ⟨_, m⟩), ← map_pow]; exact congrArg _ (Subtype.ext rfl))
  refine ⟨iterate_zero_eq_id a fun z => pow_ne_zero _ v.ne_bot (by rw [e, z]; exact Submodule.span_zero_singleton _), ?_⟩
  rw [divisor_map_of_principal, Ideal.span, ← e, divisor_of_prime_power, nsmulAddMonoidHom_apply, Finsupp.smul_single, nsmul_one]

variable (K n) in
def morphism_compatibility_structure : Set (transcendental_witness K) := {w | ((n.factorial : ℕ) : 𝓞 K) ∈ w.asIdeal}
theorem places_containing_factorial_finite : (morphism_compatibility_structure K n).Finite := (Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 n.factorial_ne_zero))).subset
  fun _ m => Ideal.dvd_span_singleton.2 m
omit [NumberField K] in
theorem tau_relation_implies {v : transcendental_witness K} (d : l ∣ n.factorial) (m : (l : 𝓞 K) ∈ v.asIdeal) : v ∈ morphism_compatibility_structure K n := Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d) m
omit [NumberField K] in
theorem factorial_places_monotone (h : l ≤ n) : morphism_compatibility_structure K l ⊆ morphism_compatibility_structure K n := fun _ => tau_relation_implies (Nat.factorial_dvd_factorial h)
theorem valuation_eq_one_iff_not_in_ideal_ideal_factorization_and_discriminant_bounds {v : transcendental_witness K} {a : 𝓞 K} : smul_linear_map v (ring_int_embedding a) = 1 ↔ a ∉ v.asIdeal :=
  ⟨fun e m => ((valuation_lt_one_iff_mem v a).2 m).ne e, fun m => (gl_inverse_right_action a).eq_of_not_lt (mt (valuation_lt_one_iff_mem v a).1 m)⟩
theorem valuation_of_coprime_is_one_ideal_factorization_and_discriminant_bounds {v : transcendental_witness K} (d : l ∣ n.factorial) (m : v ∉ morphism_compatibility_structure K n) : smul_linear_map v l = 1 := map_natCast (ring_int_embedding (F := K)) l ▸ valuation_eq_one_iff_not_in_ideal_ideal_factorization_and_discriminant_bounds.2 (mt (tau_relation_implies d) m)
theorem ext [IsGalois ℚ K] (ι : L →+* K) {e : ℕ} (h : ∀ (w : transcendental_witness K) (j : ℕ), lift_zmod_equidistribution_approximation ι w ∉ morphism_compatibility_structure L n →
    w.asIdeal.absNorm = (lift_zmod_equidistribution_approximation ι w).asIdeal.absNorm ^ j → decompose_with_kernel (morphism_compatibility_structure L n) k e (.single (lift_zmod_equidistribution_approximation ι w) j)) : ∃ i φ, monic_weighted_homogeneous_structure (morphism_compatibility_structure L n) (morphism_compatibility_structure K n) k i e φ := by
  let _ := ι.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ L K
  rw [show morphism_compatibility_structure K n = bounded_of_succ L ⁻¹' morphism_compatibility_structure L n from Set.ext fun w => (map_natCast (algebraMap (𝓞 L) (𝓞 K)) n.factorial ▸ Iff.rfl :
    _ ∈ w.asIdeal ↔ algebraMap (𝓞 L) (𝓞 K) n.factorial ∈ w.asIdeal)]
  exact relation_existence_galois places_containing_factorial_finite h
theorem ext1 [IsGalois ℚ K] (ι : L →+* K) : ∃ i φ, monic_weighted_homogeneous_structure (morphism_compatibility_structure L n) (morphism_compatibility_structure K n) k i 1 φ := ext ι fun _ _ q _ => ⟨0, zero_mem _, _,
  mask_eq_zero_iff.2 fun _ t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by rw [map_zero, zero_add, one_smul]⟩
theorem galois_extension_via_primitive_root [IsGalois ℚ K] [IsTotallyComplex L] (ι : L →+* K) (p : l.Prime) {ζ : L} (r : IsPrimitiveRoot ζ l) (ln : l ≤ n) (basis_product : graded_alg_hom_iterated L ≤ n)
    (t : ∀ γ : 𝓞 L, (∀ φ : L →+* ℂ, ‖φ γ‖ ≤ ((graded_alg_hom_iterated L * n.factorial + 1) ^ l : ℕ)) → ∃ ρ, ρ ^ l = ι γ) : ∃ i φ, monic_weighted_homogeneous_structure (morphism_compatibility_structure L n) (morphism_compatibility_structure K n) k i l φ := by
  have existence_bound_nat_param : ∀ v ∉ morphism_compatibility_structure L n, smul_linear_map v l = 1 := fun v => valuation_of_coprime_is_one_ideal_factorization_and_discriminant_bounds (Nat.dvd_factorial p.pos ln)
  choose π k_leq_R_bound using fun P : transcendental_witness L => show ∃ x, ∀ v ∉ morphism_compatibility_structure L n, prime_exponent_existence v x = Finsupp.single P 1 v by
    obtain ⟨I, e, m⟩ := zmod_char_group_homomorphism (ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)⁻¹
    obtain ⟨x, x0, e⟩ := ClassGroup.mk0_eq_mk0_inv_iff.1 e
    have combined_index_type_admissible_pair_data_bundle := nonZeroDivisors.ne_zero I.2
    refine ⟨iterate_zero_eq_id x x0, fun v o => ?_⟩
    rw [valuation_of_embedded_element, ← e, divisor_of_ideal_mul combined_index_type_admissible_pair_data_bundle P.ne_bot, (congrArg derivation_i (pow_one P.asIdeal).symm).trans (divisor_of_prime_power P 1), Finsupp.add_apply, Nat.cast_one, add_eq_right]
    exact (FractionalIdeal.count_coe L v combined_index_type_admissible_pair_data_bundle).trans (Nat.cast_eq_zero.2 (by_contra fun z => o (factorial_places_monotone basis_product (Ideal.le_of_dvd
      ((Associates.count_ne_zero_iff_dvd combined_index_type_admissible_pair_data_bundle v.irreducible).1 z) m))))
  obtain ⟨A, -, a2, a3⟩ := mem_open_map_mul p r places_containing_factorial_finite existence_bound_nat_param π k_leq_R_bound k
  refine ext ι fun w j q y => ?_
  by_cases c : ∀ a ∈ A, a ∈ V {lift_zmod_equidistribution_approximation ι w} 0 ⊔ valuation_subring_data_valuation_subring_equivalence l
  · obtain ⟨x, c1, d, c2, abs_le_one_cases⟩ := a3 _ q c
    exact ⟨j • x, nsmul_mem c1 j, j • d, nsmul_mem c2 j, by rw [map_nsmul, smul_comm, ← smul_add, ← abs_le_one_cases, Finsupp.smul_single, nsmul_one]⟩
  obtain ⟨a, c⟩ := not_forall.1 c
  obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
  obtain ⟨i, d⟩ := exp_lower_bound_H (places_containing_factorial_finite (n := n)) fun v => inv_ne_zero (valuation_of_nonzero_ne_zero (v := v) (unit_val_ne_zero a))
  have o : ∀ v ∉ morphism_compatibility_structure L n, smul_linear_map v (u a * (n.factorial ^ i) ^ l) = 1 := fun v m => by
    rw [map_mul, map_pow, map_pow, valuation_of_coprime_is_one_ideal_factorization_and_discriminant_bounds dvd_rfl m, exists_gamma_beta_factorization.1 (a2 c1 v m), one_pow, one_pow, one_mul]
  obtain ⟨b, e⟩ := mem_integers_of_valuation_le_one L (u a * (n.factorial ^ i) ^ l) fun v => (em (v ∈ morphism_compatibility_structure L n)).elim (fun m => by
    have := (vec_mul_matrix_col_expansion.2 (Ideal.pow_mem_pow m i)).trans (d v m)
    rw [map_pow, map_natCast] at this
    rw [map_mul, map_pow, ← mul_inv_cancel₀ (valuation_of_nonzero_ne_zero (v := v) (unit_val_ne_zero a))]
    exact mul_le_mul_right ((pow_le_of_le_one zero_le (by simpa using gl_inverse_right_action (v := v) (n.factorial ^ i)) p.ne_zero).trans this) _) fun m => (o v m).le
  have f_i_nonzero : (n.factorial ^ i : L) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  obtain ⟨β, γ, h_beta_3, g, hγ⟩ := trace_zero_sl2_subalgebra (a := b) (fun z => mul_ne_zero (unit_val_ne_zero a) (pow_ne_zero l f_i_nonzero) (e.symm.trans (z ▸ map_zero _))) p.ne_zero
    n.factorial_ne_zero fun v m => by_contra fun z => valuation_eq_one_iff_not_in_ideal_ideal_factorization_and_discriminant_bounds.1 (e ▸ o v z) m
  obtain ⟨ρ, hρ⟩ := t γ hγ
  have h_gamma_nonneg : ring_int_embedding γ ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (right_ne_zero_of_mul (g ▸ pow_ne_zero l h_beta_3))
  have abs_le_one_cases : (ι (ring_int_embedding β / n.factorial ^ i) / ρ) ^ l = ι (u a) := by
    rw [div_pow, hρ, ← map_pow, ← map_div₀, div_pow, ← map_pow, g, map_mul, e, mul_div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero l f_i_nonzero)]
    exact congrArg ι (mul_div_cancel_right₀ _ h_gamma_nonneg)
  obtain ⟨b, rfl⟩ := prime_divides_exponent p r _ w (existence_bound_nat_param _ q) (fun _ g => g ▸ a2 c1 _ q) c2 (α := mk _ fun g => unit_val_ne_zero (gl_int_to_matrix_R ι a)
    (abs_le_one_cases.symm.trans (by rw [g, zero_pow p.ne_zero]))) (unit_val_injective ((unit_val_nsmul _ _).trans abs_le_one_cases)) y
  exact ⟨0, zero_mem _, .single (lift_zmod_equidistribution_approximation ι w) b, mask_eq_zero_iff.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by simp⟩

theorem big_o_degree_bound [IsGalois ℚ K] (j : K →+* ℂ) (q : p.Prime) (v : matrix_degree_bounded.transcendental_witness p) (s : ∀ a, j a ∈ v.V → v.V.valuation (j a ^ p - j a) < 1) (w : transcendental_witness K)
    (h : (p : 𝓞 K) ∈ w.asIdeal) : w.asIdeal.absNorm = p := by
  have := Fact.mk q
  have := w.isPrime
  have := (CharP.charP_iff_prime_eq_zero q).2 ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
  let ι := ZMod.castHom dvd_rfl (𝓞 K ⧸ w.asIdeal) (n := p)
  refine (Nat.card_eq_of_bijective ι ⟨ι.injective, fun y => ?_⟩).symm.trans (Nat.card_zmod p)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have i := Algebra.IsIntegral.isIntegral (R := ℤ) y
  have m := minpoly.monic i
  refine (monic_poly_splits_mod_p m q v fun ρ a e => ?_).mem_range_of_isRoot (m.map _).ne_zero ?_
  · obtain ⟨b, rfl⟩ := (Normal.splits (F := ℚ) inferInstance (ring_int_embedding y)).mem_range_of_isRoot (i := j) (x := ρ)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral _)).map _).ne_zero (by
        rwa [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K i, Polynomial.map_map, Polynomial.map_map, IsRoot, eval_map,
          RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ ℂ)])
    exact s b a
  · rw [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (ι.comp _) ((Ideal.Quotient.mk _).comp (algebraMap ℤ _)), ← hom_eval₂,
      ← aeval_def, minpoly.aeval, map_zero]

variable (L) in
theorem asymptotic_relation_real_one_dim {m : ℕ} (z : 0 < m) : ∃ e, e ≠ 0 ∧ e ≤ m ^ finrank ℚ L * 2 ^ (graded_alg_hom_iterated L).factorial ^ finrank ℚ L ∧ ∀ n, m ≤ n → ∃ k,
    ∀ (K : Type) [Field K] [NumberField K] n' i φ p, monic_weighted_homogeneous_structure (morphism_compatibility_structure L n) (morphism_compatibility_structure K n') k i e φ → p.Prime → n' < p →
      (∀ w : transcendental_witness K, (p : 𝓞 K) ∈ w.asIdeal → w.asIdeal.absNorm = p) → ∀ v : transcendental_witness L, (p : 𝓞 L) ∈ v.asIdeal →
        ∃ a, Ideal.span {a} = v.asIdeal ∧ (m : 𝓞 L) ∣ a - 1 := by
  have m0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  obtain ⟨h, h0, h1, c⟩ := is_evaluation_lift_propagation (K := L)
  obtain ⟨_, mod_p_map⟩ := le_pow_base_bound (K := L) z.ne'
  refine ⟨Nat.card (𝓞 L ⧸ Ideal.span {(m : 𝓞 L)})ˣ * h, mul_ne_zero Nat.card_pos.ne' h0,
    Nat.mul_le_mul ((Nat.card_le_card_of_injective _ Units.val_injective).trans_eq mod_p_map) h1, fun n basis_product => ?_⟩
  obtain ⟨k, d⟩ := exp_lower_bound_H (places_containing_factorial_finite (n := n)) fun v => valuation_of_nonzero_ne_zero (v := v) m0
  refine ⟨k, fun K _ _ n' i φ p o q lt f2 v a => ?_⟩
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := o.c v
  obtain ⟨y, one_le_y_x, g, g1, b⟩ := o.b (.single w 1) (mask_eq_zero_iff.2 fun x j => Finsupp.single_eq_of_ne fun i => by
    obtain ⟨α, β, e⟩ := (q.coprime_iff_not_dvd.2 (mt q.dvd_factorial.1 lt.not_ge)).cast (R := 𝓞 K)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ (w_of_EE_identity p a)) (Ideal.mul_mem_left _ _ (i ▸ j)))))
  obtain ⟨x, j⟩ := c g
  rw [(w_of_WEx_identity ((f2 w (w_of_EE_identity p a)).symm ▸ q)).2, mul_smul, ← j, ← map_nsmul, ← map_add] at b
  have x1 : ∀ t ∈ morphism_compatibility_structure L n, smul_linear_map t (u x) = 1 := fun t i => exists_gamma_beta_factorization.1 ((DFunLike.congr_fun j t).trans
    ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (mask_eq_zero_iff.1 g1 t i))))
  have m1 : ∀ t : transcendental_witness L, smul_linear_map t m ≤ 1 := fun t => map_natCast (ring_int_embedding (F := L)) m ▸ gl_inverse_right_action _
  obtain ⟨s, hs⟩ := primrec_fst_of_tuple places_containing_factorial_finite (fun t i => (x1 t i).le) fun v => valuation_of_nonzero_ne_zero (v := v) m0
  obtain ⟨σ, e⟩ : IsUnit (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 L)}) s) := by_contra fun o => by
    obtain ⟨I, _, i⟩ := exists_max_ideal_of_mem_nonunits o
    have r : (m : 𝓞 L) ∈ I.comap (Ideal.Quotient.mk _) := Ideal.ker_le_comap _ (Ideal.mk_ker.ge (Ideal.mem_span_singleton_self _))
    let t : transcendental_witness L := ⟨_, Ideal.comap_isPrime _ I, fun o => z.ne' (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le r)))⟩
    have r := tau_relation_implies (v := t) (Nat.dvd_factorial z basis_product) r
    exact valuation_eq_one_iff_not_in_ideal_ideal_factorization_and_discriminant_bounds.1 (((smul_linear_map t).map_eq_of_sub_lt (((hs t r).trans_le (m1 t)).trans_eq (x1 t r).symm)).trans (x1 t r)) i
  have e := congrArg Units.val (pow_card_eq_one' (x := σ))
  generalize Nat.card (𝓞 L ⧸ Ideal.span {(m : 𝓞 L)})ˣ = E at e b
  rw [Units.val_pow_eq_pow_val, ‹σ.1 = _›, ← map_pow] at e
  obtain ⟨r, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (e.trans (map_one _).symm))
  have y2 : ∀ t ∈ morphism_compatibility_structure L n, smul_linear_map t (u (y + E • x) - 1) ≤ smul_linear_map t m := fun t i => by
    have e := congrArg ring_int_embedding e
    rw [map_sub, map_pow, map_one, map_mul, map_natCast] at e
    rw [unit_val_mul, unit_val_nsmul, show u y * u x ^ E - 1 = (u y - 1) * u x ^ E + (m * ring_int_embedding r - (ring_int_embedding s - u x) * ∑ i ∈ Finset.range E,
      ring_int_embedding s ^ i * u x ^ (E - 1 - i)) by rw [(Commute.all _ _).mul_geom_sum₂, ← e]; ring]
    refine Valuation.map_add_le _ ?_ (Valuation.map_sub_le _ ?_ ?_) <;> rw [map_mul]
    · rw [map_pow, x1 t i, one_pow, mul_one]; exact (one_le_y_x t i).le.trans (d t i)
    · exact mul_le_of_le_one_right' (gl_inverse_right_action r)
    · exact (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun _ _ => by
        rw [map_mul, map_pow, map_pow, x1 t i, one_pow, mul_one]; exact pow_le_one' (gl_inverse_right_action s) _)).trans (hs t i).le
  generalize y + E • x = y at b y2
  have b : ∀ t, smul_linear_map t (u y) = if v = t then exp (-1) else 1 := fun t => by
    rw [val_eq_real, ← divisor_map_apply, ← b, Finsupp.single_apply]; split_ifs <;> rfl
  obtain ⟨α, i⟩ := mem_integers_of_valuation_le_one L (u y) fun t => (b t).trans_le (by split_ifs; exacts [exists_weight_one 1, le_rfl])
  have indicator_vec : ∀ β γ : 𝓞 L, ring_int_embedding β ≠ 0 → (∀ t, smul_linear_map t (ring_int_embedding γ) ≤ smul_linear_map t (ring_int_embedding β)) → β ∣ γ := fun β γ n q =>
    (mem_integers_of_valuation_le_one L (ring_int_embedding γ / ring_int_embedding β) fun t => (map_div₀ _ _ _).trans_le
      ((div_le_one₀ (zero_lt_iff.2 (valuation_of_nonzero_ne_zero n))).2 (q t))).imp fun δ r => RingOfIntegers.coe_injective (by
        rw [map_mul, r, mul_div_cancel₀ _ n])
  refine ⟨α, le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (pow_one v.asIdeal ▸ vec_mul_matrix_col_expansion.1 (i ▸ ((b v).trans (if_pos rfl)).le)))
    fun γ g => Ideal.mem_span_singleton.2 (indicator_vec _ _ (i ▸ unit_val_ne_zero y) fun t => ?_), indicator_vec _ _ m0 fun t => ?_⟩
  · rw [i, b]
    split_ifs with q
    exacts [(vec_mul_matrix_col_expansion (k := 1)).2 (by rwa [pow_one, ← q]), gl_inverse_right_action γ]
  · by_cases q : t ∈ morphism_compatibility_structure L n
    · rw [map_sub, map_one, i]; exact y2 t q
    · exact (gl_inverse_right_action _).trans (valuation_of_coprime_is_one_ideal_factorization_and_discriminant_bounds (Nat.dvd_factorial z basis_product) q).ge

open Matrix almost_complex_lattice_automorphic.L IsLocalRing
theorem galois_element_construction_ideal_factorization_and_discriminant_bounds [IsGalois ℚ K] (j : K →+* ℂ) {m : ℕ} (q : p.Prime) {V : ValuationSubring ℂ} (h : V.valuation p < 1)
    (k : ∀ v : transcendental_witness K, (p : 𝓞 K) ∈ v.asIdeal → ∃ a, Ideal.span {a} = v.asIdeal ∧ (m : 𝓞 K) ∣ a - 1)
    (s : ∀ a, j a ∈ V → V.valuation (j a ^ p - j a) < 1) (shift_two : ∀ g : Gal(K/ℚ), g ≠ 1 → ∃ a : 𝓞 K, V.valuation (j (g a - a)) = 1) :
    ∃ π c t : 𝓞 K, p = π * c ∧ π - 1 = m * t ∧ V.valuation (j π) = V.valuation p ∧ ∀ g : Gal(K/ℚ), g ≠ 1 → V.valuation (j (g π)) = 1 := by
  let G := fun g : Gal(K/ℚ) => RingOfIntegers.mapRingHom (g : K →+* K)
  have := Fact.mk q
  have i : ∀ a : 𝓞 K, j a ∈ V := fun a => integral_in_valuation_subring V (map_isIntegral_int j a.isIntegral_coe)
  obtain ⟨w, hw⟩ : ∃ w : transcendental_witness K, ∀ a, a ∈ w.asIdeal ↔ V.valuation (j a) < 1 := by
    have e : ∀ a, a ∈ (maximalIdeal V).comap ((j.comp ring_int_embedding).codRestrict V i) ↔ V.valuation (j a) < 1 := fun a => V.valuation_lt_one_iff _
    exact ⟨⟨_, Ideal.comap_isPrime _ _, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le ((e p).2 (by simpa using h)))))⟩, e⟩
  have nat_poly_bound_growth_bound_predicates := (hw p).2 (by simpa using h)
  obtain ⟨π, r, t, e⟩ := k w nat_poly_bound_growth_bound_predicates
  obtain ⟨c, o⟩ := Ideal.mem_span_singleton.1 (r.ge nat_poly_bound_growth_bound_predicates)
  have a := big_o_degree_bound j q ⟨V, h⟩ s w nat_poly_bound_growth_bound_predicates
  have u : ∀ g : Gal(K/ℚ), g ≠ 1 → V.valuation (j (g π)) = 1 := fun g y => ((V.valuation_le_one_iff _).2 (i (G g π))).eq_of_not_lt
    fun x => by
      obtain ⟨b, y⟩ := shift_two g y
      have := w.isPrime
      obtain ⟨l, x'⟩ := mem_multiples_of_prime_card (G := 𝓞 K ⧸ w.asIdeal) a one_ne_zero (g' := Ideal.Quotient.mk _ b)
      obtain ⟨s, x'⟩ := Ideal.mem_span_singleton.1 (r.ge (Ideal.Quotient.eq.1 (x'.symm.trans ((nsmul_one l).trans (map_natCast _ l).symm))))
      refine ((hw (G g b - b)).1 ?_).ne y
      rw [eq_add_of_sub_eq x', map_add, map_mul, map_natCast, add_sub_add_right_eq_sub]
      exact sub_mem (Ideal.mul_mem_right _ _ ((hw _).2 x)) (Ideal.mul_mem_right _ _ (r.le (Ideal.mem_span_singleton_self π)))
  refine ⟨π, c, t, o, e, ?_, u⟩
  have := congrArg (V.valuation <| j ·) (Algebra.norm_eq_prod_automorphisms ℚ (π : K))
  rw [← r, Ideal.absNorm_span_singleton] at a
  simp only [map_prod, Finset.prod_eq_single 1 (fun g _ => u g) (absurd (Finset.mem_univ _)), ← Algebra.coe_norm_int] at this
  refine this.symm.trans ?_
  obtain a | a := Int.natAbs_eq_iff.1 a <;> simp [a]

theorem tor_eigenvector_unique [IsGalois ℚ K] {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {m : ℕ} (tower_one_lower_bound : matrix_degree_bounded.growth_param_conditions D c 𝔱) (z : 0 < m)
    (e : Module.Basis (Fin D.n) ℂ (vec_2 D.n ℂ)) (he : ∀ i, (∀ h ∈ cons_bit 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : sq_matrix D.n ℂ,
      (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ cons_bit 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i)
    (j : K →+* ℂ) (E : sq_matrix D.n K) (hE : ∀ i, j ∘ E.col i = e i) (y : ℤ)
    (hy : IsUnit E.det → ∀ a i b, IsIntegral ℤ (y • (E a i * E⁻¹ i b))) (q : p.Prime) {V : ValuationSubring ℂ} (l' : V.valuation p < 1)
    (hN : ∃ π γ t : 𝓞 K, p = π * γ ∧ π - 1 = (m * (y.natAbs * y.natAbs) : ℕ) * t ∧ V.valuation (j π) = V.valuation p ∧
      ∀ g : Gal(K/ℚ), g ≠ 1 → V.valuation (j (g π)) = 1) : ∀ h, valuation_frobenius_approximation.centralizing_element 𝔱 h → ∃ δ, matrix_degree_bounded.toroidal_decomposition_data ⟨V, l'⟩ 𝔱 m h δ := by
  have u : IsUnit E.det := Ne.isUnit fun q => ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (show LinearIndependent ℂ (E.map j).col from (funext hE : (E.map j).col = e) ▸ e.linearIndependent))).ne_zero
      ((j.map_det E).symm.trans ((congrArg j q).trans (map_zero j)))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin D.n → K) →* sq_matrix D.n K, ∀ d, Ψ d = E * diagonal d * E⁻¹ := ⟨⟨⟨fun d => E * diagonal d * E⁻¹,
    (congrArg (· * E⁻¹) (mul_one E)).trans (mul_nonsing_inv E u)⟩, fun a b => by
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u, mul_assoc E (diagonal a), diagonal_mul_diagonal]; rfl⟩, fun _ => rfl⟩
  have p1 : ∀ (φ : K →+* ℂ) d i, (Ψ d).map φ *ᵥ (φ ∘ E.col i) = φ (d i) • φ ∘ E.col i := fun φ d i => (map_submodule_by_linear φ _ _).trans (funext fun a => by
    change φ ((Ψ d * E) a i) = φ (d i) * φ (E a i)
    rw [hΨ, nonsing_inv_mul_cancel_right _ _ u, mul_diagonal, map_mul, mul_comm])
  have p2 : ∀ d i, (Ψ d).map j *ᵥ e i = j (d i) • e i := fun d i => hE i ▸ p1 j d i
  rintro h ⟨h1, h2⟩
  obtain ⟨π, γ, t, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := hN
  have fiber_norm_scaling : ∀ M ∈ pure_shimura_bounds_composite_structure D.L K 𝔱 p m, ∃ (l : Gal(K/ℚ) → Fin D.n → K) (δ : sq_matrix D.n ℚ), (∀ g : Gal(K/ℚ), M.map g = Ψ (l g)) ∧
      δ.map (Rat.castHom K) = Ψ (∏ g, l g) ∧ Ψ (∏ g, l g) ∈ pure_shimura_bounds_composite_structure D.L K 𝔱 p m := fun M a => by
    have b := fun g : Gal(K/ℚ) => pi_single_map_eq_comp (g : K →+* K) a
    choose l hl using fun (g : Gal(K/ℚ)) i => show ∃ l, (M.map g).map j *ᵥ e i = j l • e i by
      obtain ⟨l, r⟩ := (he i).2 _ (pi_single_map_eq_comp j (b g)).1 fun x r => (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) .id)).2
        (by rintro _ ⟨x, r, rfl⟩; exact (pi_single_map_eq_comp j (b g)).2.1 x r) r
      obtain ⟨k, x⟩ := Function.ne_iff.1 (e.ne_zero i)
      refine ⟨(M.map g *ᵥ E.col i) k / E k i, r.trans (congrArg (· • _) ?_)⟩
      rw [map_div₀, j.map_mulVec, hE, show j (E k i) = e i k from congrFun (hE i) k, eq_div_iff x]
      exact (congrFun r k).symm
    replace hl : ∀ g : Gal(K/ℚ), M.map g = Ψ (l g) := fun g => map_injective j.injective (mulvec_extensionality e fun i => (hl g i).trans (p2 _ i).symm)
    have k : ∀ σ : Gal(K/ℚ), Ψ (∏ g, l g) = (Finset.univ.toList.map fun g => M.map (σ * g : Gal(K/ℚ))).prod := fun σ => by
      rw [← Equiv.prod_comp (Equiv.mulLeft σ) l, ← Finset.prod_map_toList, map_list_prod, List.map_map]
      exact congrArg (List.prod <| List.map · _) (funext fun g => (hl _).symm)
    choose δ hδ using fun a b => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (Ψ (∏ g, l g) a b)).2 fun σ =>
      congrFun (congrFun (show (σ : K →+* K).mapMatrix (Ψ (∏ g, l g)) = Ψ (∏ g, l g) by
        rw [k 1, map_list_prod, List.map_map, ← k 1, k σ]; rfl) a) b
    exact ⟨l, δ, hl, Matrix.ext hδ, k 1 ▸ list_prod_mem (List.forall_mem_map.2 fun g _ => b _)⟩
  replace h1 : h ∈ cons_bit 𝔱 := Submodule.span_le.2 (by
    rintro _ ⟨x, r, rfl⟩
    exact (real_span_le_iff (W := ((cons_bit 𝔱).restrictScalars ℝ).comap (real_to_complex_linear_map_simultaneous_diagonalization_lie _))).2 (fun a r => Submodule.subset_span ⟨a, r, rfl⟩) r) h1
  choose k hk using fun i => show ∃ k : ℤ, ad D.L ℂ h *ᵥ e i = (k : ℂ) • e i from ((he i).1 h h1).elim fun l r =>
    (h2 _ l (e.ne_zero i) r).elim fun k x => ⟨k, x ▸ r⟩
  have pi_ne_zero_3 : (π : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (left_ne_zero_of_mul (one_le_I_one.symm.trans_ne (Nat.cast_ne_zero.2 q.ne_zero)))
  have cg : ∀ i : ℤ, ∃ s ∈ growth_bound_structure K p, (π : K) ^ i = 1 + m * y * s := by
    let T : Submonoid K := ⟨⟨{x | ∃ s ∈ growth_bound_structure K p, x = 1 + m * y * s}, fun ⟨s, a, b⟩ ⟨s', a', b'⟩ => ⟨s + s' + m * y * (s * s'),
      add_mem (add_mem a a') (mul_mem (mul_mem (natCast_mem _ m) (intCast_mem _ y)) (mul_mem a a')), by rw [b, b']; ring⟩⟩,
      0, zero_mem _, by simp⟩
    have a : y * (t : K) ∈ growth_bound_structure K p := mul_mem (intCast_mem _ y) ⟨0, by simpa using t.isIntegral_coe⟩
    have b : (π : K) = 1 + m * y * (y * t) := by
      have := congrArg ring_int_embedding one_le_two_pow_nat
      rw [map_sub, map_mul, map_natCast, map_one, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul] at this
      linear_combination this
    rintro (i | i)
    · exact (zpow_natCast (π : K) i).symm ▸ T.pow_mem ⟨_, a, b⟩ i
    · rw [zpow_negSucc, ← inv_pow]
      refine T.pow_mem ⟨_, neg_mem (mul_mem a (show (π : K)⁻¹ ∈ growth_bound_structure K p from ⟨1, ?_⟩)), ?_⟩ _
      · rw [pow_one, ← map_natCast ring_int_embedding, one_le_I_one, map_mul, mul_right_comm, mul_inv_cancel₀ pi_ne_zero_3, one_mul]
        exact γ.isIntegral_coe
      · linear_combination (-(π : K)⁻¹) * b + mul_inv_cancel₀ pi_ne_zero_3
  have sg : ∀ ε : ℤ, Ψ (fun i => (π : K) ^ (ε * k i)) ∈ pure_shimura_bounds_composite_structure D.L K 𝔱 p m := fun ε => by
    have a : ∀ (x : vec_2 D.n ℂ) (κ : ℤ), ad D.L ℂ h *ᵥ x = (κ : ℂ) • x → (Ψ fun i => (π : K) ^ (ε * k i)).map j *ᵥ x = j π ^ (ε * κ) • x :=
      fun x κ r => (span_covers_top e (p2 _)).2 fun i o => by rw [map_zpow₀, Int.cast_injective ((span_covers_top e hk).1 r i o)]
    choose s s1 s2 using fun i => cg (ε * k i)
    refine ⟨transfer_structure_congruence.eigenvalue_polynomial_evaluation.ad_intertwining_map j (mulvec_commutes_implies_diagonalizable e fun i i' => ?_), fun x r => j.injective.comp_left ((map_submodule_by_linear j _ _).symm.trans ?_),
      E * diagonal (fun i => y * s i) * E⁻¹, ?_, fun a b => (mul_apply (M := E * _) (N := E⁻¹)).symm ▸ sum_mem fun i _ => ?_⟩
    · rw [a _ (k i + k i') (by rw [twisted_discriminant, hk, hk, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]), a _ _ (hk i), a _ _ (hk i'),
        ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul, mul_add, zpow_add₀ ((map_ne_zero j).2 pi_ne_zero_3)]
    · change _ = j ∘ Rat.castHom K ∘ x
      rw [show j ∘ Rat.castHom K ∘ x = almost_complex_lattice_automorphic.unit_conjugate (int_to_rat_coe x) from _root_.funext fun i =>
        (map_ratCast j (x i)).trans (Complex.ofReal_ratCast _).symm, a _ 0 (by
        rw [Int.cast_zero, zero_smul, ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
        exact (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 (by
          rintro _ ⟨b, r', rfl⟩
          exact (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie _ _).trans ((congrArg almost_complex_lattice_automorphic.unit_conjugate ((ad_real_mulVec_coe x b).trans (congrArg int_to_rat_coe ((tower_one_lower_bound.2.1 x).1 r b r')))).trans
            (funext fun _ => by simp [almost_complex_lattice_automorphic.unit_conjugate, int_to_rat_coe]))) h1), mul_zero, zpow_zero, one_smul]
    · rw [hΨ, ← mul_nonsing_inv E u, ← smul_mul_assoc, ← add_mul, ← mul_smul_comm, ← mul_one_add, ← diagonal_smul, ← diagonal_one, diagonal_add]
      exact congrArg (E * diagonal · * E⁻¹) (funext fun i => by rw [s2, Pi.smul_apply, nsmul_eq_mul, mul_assoc])
    · rw [mul_diagonal, show E a i * (y * s i) * E⁻¹ i b = y • (E a i * E⁻¹ i b) * s i by rw [zsmul_eq_mul]; ring]
      exact mul_mem ⟨0, by simpa using hy u a i b⟩ (s1 i)
  obtain ⟨l₁, δ, a1, a2, a3⟩ := fiber_norm_scaling _ (sg 1)
  obtain ⟨l₂, β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := fiber_norm_scaling _ (sg (-1))
  have inv_apply_2 : δ * β = 1 := map_injective (Rat.castHom K).injective (by
    simp only [Matrix.map_mul, a2, k_leq_R_bound, Matrix.map_one _ (map_zero _) (map_one _), ← map_mul, ← Finset.prod_mul_distrib]
    refine prod_mem (S := MonoidHom.mker Ψ) fun g _ => (map_mul Ψ _ _).trans ?_
    rw [← a1, ← bound_iterated, ← Matrix.map_mul, ← map_mul, show (_ * _ : Fin D.n → K) = 1 from funext fun i => by
      simp [mul_inv_cancel₀ (zpow_ne_zero _ pi_ne_zero_3)], map_one, Matrix.map_one _ (map_zero g) (map_one g)])
  have i_component_plus := mul_eq_one_comm.1 inv_apply_2
  have hm : ∀ g g' : sq_matrix D.n ℚ, parabolic_automorphism_structure D.L g → (∀ a ∈ 𝔱, g *ᵥ a = a) → g * g' = 1 → D.Hom D g := fun g g' a b i => ⟨a, fun _ =>
    galois_descent_framework.adjoint_action_invariant_subspace.valuation_comap_le (invertible_map (Rat.castHom ℝ) a) ((rat_det_mul g g').symm.trans ((congrArg map_to_real_x i).trans coe_matrix_one)) tower_one_lower_bound.1.1 (Set.mem_of_eq_of_mem
      ((real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x g).mulVecLin .id)).2 (fun x r => (coe_matrix_vecMul_commute g x).trans (congrArg int_to_rat_coe (b x r))) tower_one_lower_bound.1.2.2) tower_one_lower_bound.1.1)⟩
  obtain ⟨c1, c2, abs_le_one_cases⟩ := rational_congruence_approximation_galois_valuation_ring_structure z (a2 ▸ a3)
  obtain ⟨d1, d2, d3⟩ := rational_congruence_approximation_galois_valuation_ring_structure z (k_leq_R_bound ▸ card_le_two_pow_T)
  obtain ⟨i, ⟨A, abs_le_one_cases, main_result_step_three⟩, -, -, D4_vec_mul_injective⟩ := (abs_le_one_cases.and d3).exists
  refine ⟨δ, ⟨i, pow_pos q.pos i, hm _ _ c1 c2 inv_apply_2, β, hm _ _ d1 d2 i_component_plus, i_component_plus, inv_apply_2, fun a b => ⟨main_result_step_three a b, D4_vec_mul_injective b a⟩⟩, c2, ⟨i, A, abs_le_one_cases⟩,
    fun x κ μ x0 r r' => ?_⟩
  obtain ⟨a, o⟩ := Finsupp.ne_iff.1 (mt e.repr.map_eq_zero_iff.1 x0)
  rw [show matrix_degree_bounded.le_pow_base_bound δ = (Ψ (∏ g, l₁ g)).map j from a2 ▸ Matrix.ext fun _ _ => (map_ratCast j _).symm] at r'
  rw [← (span_covers_top e (p2 _)).1 r' a o, ← Int.cast_injective ((span_covers_top e hk).1 r a o), Finset.prod_apply, map_prod, map_prod,
    Finset.prod_eq_single 1 (fun g _ g1 => ?_) (absurd (Finset.mem_univ _)), ← smul_left_injective ℂ (e.ne_zero a)
      ((p2 _ a).symm.trans ((congrArg (·.map j *ᵥ e a) (a1 1)).trans (p2 _ a))), one_mul, map_zpow₀, map_zpow₀, positive_definite_preserved_by]
  have := p1 (j.comp g.symm) (l₁ g) a
  rw [← a1, show ∀ M : sq_matrix D.n K, (M.map g).map (j.comp g.symm) = M.map j from fun M => Matrix.ext fun _ _ =>
    congrArg j (g.symm_apply_apply _)] at this
  obtain ⟨b, o⟩ := Finsupp.ne_iff.1 (mt e.repr.map_eq_zero_iff.1 fun x : j.comp g.symm ∘ E.col a = 0 => e.ne_zero a
    (hE a ▸ funext fun b => (map_eq_zero j).2 ((map_eq_zero _).1 (congrFun x b))))
  rw [← g.eq_symm_apply.1 (j.injective ((span_covers_top e (p2 _)).1 this b o)), map_zpow₀, map_zpow₀, map_zpow₀, k_times_Co_le g g1, _root_.one_zpow]

end almost_complex_lattice_automorphic.dense_subfield_structure_def.bounded_integral_element_bounds
