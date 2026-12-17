import Proofs.common_kernel_subgroup

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.dense_subfield_structure_def
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module Polynomial
open scoped Classical
variable {L K M : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Field M] [NumberField M] {S S₁ : Set (transcendental_witness L)}
  {T : Set (transcendental_witness K)} {Y : Set (transcendental_witness M)} {k i j e e' l : ℕ} {φ : p_adic_valuation_bound_spectral_decomposition_core K →+ p_adic_valuation_bound_spectral_decomposition_core L} {ψ : p_adic_valuation_bound_spectral_decomposition_core M →+ p_adic_valuation_bound_spectral_decomposition_core K}

variable (S k e T i φ) in
structure monic_weighted_homogeneous_structure : Prop where
  a : ∀ z ∈ V T i, ∃ z' ∈ V S k, φ (dvd_map z) = dvd_map z'
  b : ∀ d ∈ bounded_prime_predicate T, decompose_with_kernel S k e (φ d)
  c : ∀ v : transcendental_witness L, ∃ w : transcendental_witness K, (∀ n : ℕ, (n : 𝓞 L) ∈ v.asIdeal → (n : 𝓞 K) ∈ w.asIdeal) ∧
    (w.asIdeal.absNorm.Prime → v.asIdeal.absNorm.Prime ∧ φ (.single w 1) = .single v 1)
theorem monic_weighted_homogeneous_structure.comp (p : monic_weighted_homogeneous_structure S T k i e φ) (q : monic_weighted_homogeneous_structure T Y i j e' ψ) : monic_weighted_homogeneous_structure S Y k j (e' * e) (φ.comp ψ) :=
  ⟨fun z m => (q.a z m).elim fun y r => (p.a y r.1).imp fun _ s => ⟨s.1, (congrArg φ r.2).trans s.2⟩, fun d m => by
    obtain ⟨z, a, c, b, r⟩ := q.b d m
    obtain ⟨y, a', s⟩ := p.a z a
    obtain ⟨x, a'', c', b', t⟩ := p.b c b
    exact ⟨y + e' • x, add_mem a' (nsmul_mem a'' _), c', b', by
      rw [AddMonoidHom.comp_apply, r, map_add, map_nsmul, s, t, map_add, map_nsmul, smul_add, mul_smul, add_assoc]⟩,
  fun v => (p.c v).elim fun w r => (q.c w).imp fun _ s => ⟨fun n m => s.1 n (r.1 n m), fun m =>
    (r.2 (s.2 m).1).imp_right (congrArg φ (s.2 m).2).trans⟩⟩
theorem relation_subset_identity (h : S ⊆ S₁) : monic_weighted_homogeneous_structure S S₁ k k 1 (.id _) := ⟨fun z m => ⟨z, special_element_data h le_rfl m, rfl⟩, fun d m =>
  ⟨0, zero_mem _, d, mask_eq_zero_iff.2 fun v q => mask_eq_zero_iff.1 m v (h q), by simp⟩, fun v => ⟨v, fun _ => id, fun m => ⟨m, rfl⟩⟩⟩

theorem relation_existence_galois [Algebra L K] [IsGalois L K] (f : S.Finite) (h : ∀ (w : transcendental_witness K) (n : ℕ), bounded_of_succ L w ∉ S →
    w.asIdeal.absNorm = (bounded_of_succ L w).asIdeal.absNorm ^ n → decompose_with_kernel S k e (.single (bounded_of_succ L w) n)) : ∃ i φ, monic_weighted_homogeneous_structure (K := K) S (bounded_of_succ L ⁻¹' S) k i e φ := by
  obtain ⟨φ, e1⟩ : ∃ φ : p_adic_valuation_bound_spectral_decomposition_core K →+ p_adic_valuation_bound_spectral_decomposition_core L, ∀ w, φ (.single w 1) = derivation_i (w.asIdeal.relNorm (𝓞 L)) :=
    ⟨Finsupp.liftAddHom fun w => zmultiplesHom _ (derivation_i (w.asIdeal.relNorm (𝓞 L))), by simp⟩
  have e2 : ∀ w : transcendental_witness K, ∃ n : ℕ, w.asIdeal.absNorm = (bounded_of_succ L w).asIdeal.absNorm ^ n ∧ φ (.single w 1) = .single (bounded_of_succ L w) n := fun w => by
    have := w.isMaximal
    have := (bounded_of_succ L w).isMaximal
    have : w.asIdeal.LiesOver (bounded_of_succ L w).asIdeal := ⟨rfl⟩
    have q := Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (bounded_of_succ L w).asIdeal
    exact ⟨_, by rw [← map_pow, ← q, Ideal.absNorm_relNorm], by rw [e1, q, divisor_of_prime_power]⟩
  have g_inverse_lipschitz : ∀ I : Ideal (𝓞 K), I ≠ 0 → φ (derivation_i I) = derivation_i (I.relNorm (𝓞 L)) := fun I =>
    UniqueFactorizationMonoid.induction_on_prime I (absurd rfl) (fun x u _ => by
      have o : ∀ (F : Type) [Field F] [NumberField F], derivation_i (1 : Ideal (𝓞 F)) = 0 := fun F _ _ =>
        left_eq_add.1 ((congrArg derivation_i (mul_one 1)).symm.trans (divisor_of_ideal_mul one_ne_zero one_ne_zero))
      rw [isUnit_iff_eq_one.1 u, map_one, o, o, map_zero]) fun a p z q r _ => by
      rw [map_mul, divisor_of_ideal_mul q.ne_zero z, divisor_of_ideal_mul (mt Ideal.relNorm_eq_bot_iff.1 q.ne_zero) (mt Ideal.relNorm_eq_bot_iff.1 z), map_add, r z,
        ← e1 ⟨p, Ideal.isPrime_of_prime q, q.ne_zero⟩, ← Nat.cast_one, ← divisor_of_prime_power, pow_one]
  have eventually_property_c_at_top : ∀ a p, φ (dvd_map (iterate_zero_eq_id a p)) = dvd_map (trace_JAJA L (iterate_zero_eq_id a p)) := fun a p => by
    rw [divisor_map_of_principal, g_inverse_lipschitz _ (mt Ideal.span_singleton_eq_bot.1 p), Ideal.relNorm_singleton, ← divisor_map_of_principal (mt Algebra.intNorm_eq_zero.1 p)]
    exact congrArg dvd_map (unit_val_injective (Algebra.algebraMap_intNorm (K := L) (L := K) a))
  obtain ⟨ρ, o⟩ := approximation_existence_galois_valuation_ring_structure f (fun _ => k) 0
  obtain ⟨i, q⟩ := exp_lower_bound_H (preimage_finite_set_finite (algebraMap L K) f) fun w => valuation_of_nonzero_ne_zero (v := w) (unit_val_ne_zero (up K ρ))
  refine ⟨i, φ, fun z m => ⟨trace_JAJA L z, fun v t => ?_, ?_⟩, fun d m => gen (H := AddSubgroup.comap φ
    { carrier := {d | decompose_with_kernel S k e d}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun ⟨x, a, c, b, r⟩ ⟨y, a', c', b', r'⟩ => ⟨x + y, add_mem a a', c + c', add_mem b b', by
        rw [r, r', map_add, smul_add, add_add_add_comm]⟩
      neg_mem' := fun ⟨x, a, c, b, r⟩ => ⟨-x, neg_mem a, -c, neg_mem b, by rw [r, map_neg, smul_neg, neg_add]⟩ })
    fun w t => (e2 w).elim fun n r => (congrArg (decompose_with_kernel S k e) r.2).mpr (h w n (mt (mask_eq_zero_iff.1 m w) t) r.1), fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := valuation_ring_surjective (algebraMap L K) v
    have : up K (trace_JAJA L z) ∈ V (bounded_of_succ L ⁻¹' S) i := by rw [trace_of_norm_expansion]; exact sum_mem fun g _ => gal_preserves_valuation_set_V g m
    rw [← nonzero_points_card_eq.1 (o _ t).1, ← div_lt_one₀ (zero_lt_iff.2 (valuation_of_nonzero_ne_zero (unit_val_ne_zero ρ))), ← map_div₀, ← (valuation_lt_one_iff_galois_valuation_ring_structure _ w _).1, map_div₀, map_div₀,
      map_sub, map_one]
    exact (div_lt_one₀ (zero_lt_iff.2 (valuation_of_nonzero_ne_zero (unit_val_ne_zero (up K ρ))))).2 ((this w t).trans_le (q w t))
  · obtain ⟨a, p, b, q, rfl⟩ := uniform_ratio_holds z
    simp only [map_sub, eventually_property_c_at_top]
  · obtain ⟨w, rfl⟩ := valuation_ring_surjective (algebraMap L K) v
    obtain ⟨n, r, s⟩ := e2 w
    refine ⟨w, fun n m => Set.mem_of_eq_of_mem (map_natCast (algebraMap (𝓞 L) (𝓞 K)) n).symm m, fun m => ?_⟩
    obtain rfl := (r ▸ m).eq_one_of_pow
    exact ⟨(r.trans (pow_one _)) ▸ m, s⟩

theorem norm_minus_one_action (v : transcendental_witness L) {x : isomorphism_data_affine_map_intertwining L} (m : x ∈ U {v}) : (v.asIdeal.absNorm - 1) • x ∈ V {v} 0 := by
  obtain ⟨g, -, a, b⟩ := cayley_transform_cayley_transform_exponential v
  obtain ⟨n, c⟩ := a x m
  exact group_hom_ext_on_dense (by rw [smul_sub, mul_smul, sub_add_cancel]) 
    (add_mem (nsmul_mem c (v.asIdeal.absNorm - 1)) ((b ((v.asIdeal.absNorm - 1) * n)).2 (dvd_mul_right _ n)))
theorem prime_divides_exponent (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) (ι : L →+* K) (w : transcendental_witness K) (h : smul_linear_map (lift_zmod_equidistribution_approximation ι w) l = 1) {a : isomorphism_data_affine_map_intertwining L}
    (m : a ∈ U {lift_zmod_equidistribution_approximation ι w}) (n : a ∉ V {lift_zmod_equidistribution_approximation ι w} 0 ⊔ valuation_subring_data_valuation_subring_equivalence l) {α : isomorphism_data_affine_map_intertwining K} (e : l • α = gl_int_to_matrix_R ι a) {f : ℕ}
    (r : w.asIdeal.absNorm = (lift_zmod_equidistribution_approximation ι w).asIdeal.absNorm ^ f) : l ∣ f := by
  obtain ⟨t, q⟩ : l ∣ (lift_zmod_equidistribution_approximation ι w).asIdeal.absNorm - 1 := z.dvd_of_pow_eq_one _ (by_contra fun c =>
    (norm_minus_one_action _ (x := mk ζ (z.ne_zero p.ne_zero)) (fun v _ => exists_gamma_beta_factorization.2 (root_of_unity_absval_one _ p.ne_zero ((congrArg _ z.1).trans (map_one _)))) _ rfl).not_ge
      (h.ge.trans ((indicator_index _ p.ne_zero (by rw [pow_right_comm, z.1, one_pow]) c).trans_eq (by rw [unit_val_nsmul]; rfl))))
  have q0 := mt Ideal.absNorm_eq_zero_iff.1 (lift_zmod_equidistribution_approximation ι w).ne_bot
  have q_bracket_bound := mt Ideal.absNorm_eq_one_iff.1 (lift_zmod_equidistribution_approximation ι w).isPrime.ne_top
  obtain ⟨g, -, a1, a2⟩ := cayley_transform_cayley_transform_exponential (lift_zmod_equidistribution_approximation ι w)
  obtain ⟨s, c⟩ := a1 a m
  have y := norm_minus_one_action w (x := α) (fun v i => i ▸ (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans
    (e ▸ (valuation_zero_iff_galois_valuation_ring_structure ι w a).2 (m _ rfl)))).resolve_left p.ne_zero) w rfl
  rw [r, show (lift_zmod_equidistribution_approximation ι w).asIdeal.absNorm = l * t + 1 by omega, ← geom_sum_mul_add, Nat.add_sub_cancel, mul_comm l, ← mul_assoc,
    mul_smul, e, ← map_nsmul] at y
  generalize hs : ∑ i ∈ Finset.range f, (t * l + 1) ^ i = σ at y
  have y : (σ * t) • a ∈ V {lift_zmod_equidistribution_approximation ι w} 0 := fun v i => i ▸ (valuation_lt_one_iff_galois_valuation_ring_structure ι w _).1.1 (by rw [map_sub, map_one]; exact y)
  have d := (a2 (σ * t * s)).1 (group_hom_ext_on_dense (by rw [smul_sub, mul_smul _ s, sub_sub_cancel]) (sub_mem y (nsmul_mem c (σ * t))))
  rw [q, mul_right_comm, Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (by rintro rfl; omega)), p.dvd_mul] at d
  have d := d.resolve_right fun ⟨b, i⟩ => n (mem_sup_iff_sub_mul.2 ⟨b • g, by rwa [← mul_smul, ← i]⟩)
  simpa [← hs, ← ZMod.natCast_eq_zero_iff] using d
theorem M_of (s : Finset L[X]) (h : ∀ f ∈ s, 0 < f.degree) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
    (_ : IsGalois L K), ∀ f ∈ s, ∃ x, (f.map (algebraMap L K)).eval x = 0 :=
  ⟨(∏ f ∈ s, f).SplittingField, _, .of_module_finite L _, _, ⟨⟩, fun f m => ((SplittingField.splits _).of_dvd (map_ne_zero
    (Finset.prod_ne_zero_iff.2 fun f m => ne_zero_of_degree_gt (h f m))) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ m))).exists_eval_eq_zero
      (by rw [degree_map]; exact (h f m).ne')⟩

theorem map_complement (e : ℕ) : e ≠ 0 → ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (S : Set (transcendental_witness L)) (k : ℕ), S.Finite →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (T : Set (transcendental_witness K)) (i : ℕ) (φ : p_adic_valuation_bound_spectral_decomposition_core K →+ p_adic_valuation_bound_spectral_decomposition_core L), T.Finite ∧ monic_weighted_homogeneous_structure S T k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ L _ _ _ S k f => ⟨L, _, _, S, k, _, f, relation_subset_identity subset_rfl⟩
  | prime_mul l e p ih =>
    intro z L _ _ _ S k f
    obtain ⟨F, _, _, _, _, r⟩ := M_of {cyclotomic l L} (by simpa using degree_cyclotomic_pos l L p.pos)
    obtain ⟨ζ, r⟩ := r _ (Finset.mem_singleton_self _)
    rw [map_cyclotomic] at r
    have r := (isRoot_cyclotomic_iff_charZero p.pos).1 r
    have := isTotallyComplex_of_algebra L F
    obtain ⟨i, φ, m1⟩ := relation_existence_galois (K := F) (k := k) (e := 1) f fun w n q _ => ⟨0, zero_mem _, _,
      mask_eq_zero_iff.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by rw [map_zero, zero_add, one_smul]⟩
    obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := principal_ideal_pair F
    choose π k_leq_R_bound using fun P => k_leq_R_bound (.single P 1)
    obtain ⟨S₁, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ : ∃ S₁ : Set (transcendental_witness F), S₁.Finite ∧ bounded_of_succ L ⁻¹' S ⊆ S₁ ∧ B ⊆ S₁ ∧ ∀ v ∉ S₁, smul_linear_map v l = 1 :=
      ⟨_, ((preimage_finite_set_finite _ f).union bound_iterated).union (dvd_map (mk (l : F) (Nat.cast_ne_zero.2 p.ne_zero))).hasFiniteSupport, fun _ m => .inl (.inl m),
        fun _ m => .inl (.inr m), fun v m => (exists_gamma_beta_factorization (x := mk _ _)).1 (by_contra fun q => m (.inr q))⟩
    obtain ⟨A, a1, a2, a3⟩ := mem_open_map_mul p r s1 existence_bound_nat_param π (fun P v m => k_leq_R_bound P v fun q => m (cancellation_mod_three q)) i
    obtain ⟨K, _, _, _, _, t⟩ := M_of (a1.toFinset.image fun a => X ^ l - C (u a)) (Finset.forall_mem_image.2 fun a _ => by
      rw [degree_X_pow_sub_C p.pos]; exact Nat.cast_pos.2 p.pos)
    have := isTotallyComplex_of_algebra F K
    obtain ⟨j, ψ, double_poly_map⟩ := relation_existence_galois (K := K) (k := i) (e := l) s1 fun w n q y => by
      by_cases c : ∀ a ∈ A, a ∈ V {bounded_of_succ F w} 0 ⊔ valuation_subring_data_valuation_subring_equivalence l
      · obtain ⟨x, c1, d, c2, abs_le_one_cases⟩ := a3 _ q c
        exact ⟨n • x, nsmul_mem c1 n, n • d, nsmul_mem c2 n, by
          rw [map_nsmul, smul_comm, ← smul_add, ← abs_le_one_cases, Finsupp.smul_single, nsmul_one]⟩
      obtain ⟨a, c⟩ := not_forall.1 c
      obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
      obtain ⟨α, abs_le_one_cases⟩ := t _ (Finset.mem_image_of_mem _ (a1.mem_toFinset.2 c1))
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at abs_le_one_cases
      obtain ⟨b, rfl⟩ := prime_divides_exponent p r _ w (existence_bound_nat_param _ q) (fun _ g => g ▸ a2 c1 _ q) c2 (α := mk α fun g => unit_val_ne_zero (up K a)
        (abs_le_one_cases.symm.trans (by rw [g, zero_pow p.ne_zero]))) (unit_val_injective ((unit_val_nsmul _ _).trans abs_le_one_cases)) y
      exact ⟨0, zero_mem _, .single (bounded_of_succ F w) b, mask_eq_zero_iff.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by simp⟩
    obtain ⟨M, _, _, Y, n, χ, one_le_y_x, ad_J_is_idempotent_cubed⟩ := ih (right_ne_zero_of_mul z) K _ j (preimage_finite_set_finite _ s1)
    exact ⟨M, _, _, Y, n, _, one_le_y_x, by simpa only [mul_one, mul_comm e] using ((m1.comp (relation_subset_identity s2)).comp double_poly_map).comp ad_J_is_idempotent_cubed⟩

variable (K) in
theorem degree_2 : ∃ f : ℤ[X], f.Monic ∧ ∀ p : ℕ, p.Prime → (f.map (Int.castRingHom (ZMod p))).Splits → ∀ w : transcendental_witness K,
    (p : 𝓞 K) ∈ w.asIdeal → w.asIdeal.absNorm = p := by
  let b := RingOfIntegers.basis K
  have m := monic_prod_of_monic Finset.univ _ fun i _ => minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) (b i))
  refine ⟨_, m, fun p q s w h => ?_⟩
  have := Fact.mk q
  have := w.isPrime
  have := (CharP.charP_iff_prime_eq_zero q).2 ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
  let ι := ZMod.castHom dvd_rfl (𝓞 K ⧸ w.asIdeal) (n := p)
  refine (Nat.card_eq_of_bijective ι ⟨ι.injective, fun y => ?_⟩).symm.trans (Nat.card_zmod p)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← b.sum_repr y, map_sum]
  refine sum_mem (S := ι.range) fun i _ => ?_
  rw [map_zsmul]
  refine zsmul_mem (s.mem_range_of_isRoot (m.map _).ne_zero ?_) _
  rw [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (ι.comp _) ((Ideal.Quotient.mk _).comp (algebraMap ℤ _)), ← hom_eval₂,
    ← aeval_def, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _), map_zero]

variable (L) in
theorem monic_poly_congruence_condition [IsTotallyComplex L] {m : ℕ} (z : 0 < m) : ∃ (N : ℕ) (f : ℤ[X]), 0 < N ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    (f.map (Int.castRingHom (ZMod p))).Splits → ∀ v : transcendental_witness L, (p : 𝓞 L) ∈ v.asIdeal →
      ∃ a, Ideal.span {a} = v.asIdeal ∧ (m : 𝓞 L) ∣ a - 1 := by
  have m0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  have s := (dvd_map (mk _ m0)).hasFiniteSupport
  obtain ⟨k, d⟩ := exp_lower_bound_H s fun v => valuation_of_nonzero_ne_zero (v := v) m0
  obtain ⟨h, h0, c⟩ := prod_pow_units L
  obtain ⟨K, _, _, T, i, φ, t, o⟩ := map_complement _ (mul_ne_zero (product_inverse_in_S s k) h0) L _ k s
  obtain ⟨f, f1, f2⟩ := degree_2 K
  refine ⟨∏ w ∈ t.toFinset, w.asIdeal.absNorm, f, Finset.prod_pos fun w _ => Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot), f1, fun p q n r v a => ?_⟩
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := o.c v
  have e := f2 p q r w (w_of_EE_identity p a)
  obtain ⟨y, one_le_y_x, g, g1, b⟩ := o.b (.single w 1) (mask_eq_zero_iff.2 fun x j => Finsupp.single_eq_of_ne fun i =>
    n (e ▸ Finset.dvd_prod_of_mem _ (t.mem_toFinset.2 (i ▸ j))))
  obtain ⟨x, j⟩ := c g
  rw [(w_of_WEx_identity (e ▸ q)).2, mul_smul, ← j, ← map_nsmul, ← map_add] at b
  have y2 := add_mem one_le_y_x (AddSubgroup.nsmul_relIndex_mem _ (show x ∈ U _ from fun v i => (DFunLike.congr_fun j v).trans
    ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (mask_eq_zero_iff.1 g1 v i)))))
  generalize y + (_ : ℕ) • x = y at b y2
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
  · by_cases q : prime_exponent_existence t (mk _ m0) = 0
    · exact (gl_inverse_right_action _).trans (exists_gamma_beta_factorization.1 q).ge
    · rw [map_sub, map_one, i]; exact (y2 t q).le.trans (d t q)

end almost_complex_lattice_automorphic.dense_subfield_structure_def
