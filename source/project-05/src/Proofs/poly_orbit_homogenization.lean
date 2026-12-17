module

public import Proofs.orbit_prime_divisors

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial IsDedekindDomain NumberField rigid_pair diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

section Roots

variable {K : Type*} [Field K] [IsAlgClosed K]

private theorem unique_root_factorization {p : K[X]} {c : K} (h : ∀ r, p.IsRoot r → r = c) :
    p = C p.leadingCoeff * (X - C c) ^ p.natDegree := by
  have hroots : p.roots = Multiset.replicate p.natDegree c :=
    Multiset.eq_replicate.2
      ⟨IsAlgClosed.card_roots_eq_natDegree, fun r hr ↦ h r (isRoot_of_mem_roots hr)⟩
  conv_lhs =>
    rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
  rw [hroots, Multiset.map_replicate, Multiset.prod_replicate]

private theorem iterated_eval_has_root [CharZero K] {p : K[X]} (hd : 2 ≤ p.natDegree)
    (hp : ∀ c, p ≠ C c * X ^ p.natDegree) : ∃ z ≠ 0, p.eval (p.eval z) = 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hd
  have total_coeff_degree : 0 < p.degree := natDegree_pos_iff_degree_pos.1 (by omega)
  by_cases h : ∃ r, p.IsRoot r ∧ r ≠ p.eval 0
  · obtain ⟨r, hr, hr0⟩ := h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p - C r) (by rw [degree_sub_C total_coeff_degree]; exact total_coeff_degree.ne')
    have hpz : p.eval z = r := by simpa [sub_eq_zero] using hz
    refine ⟨z, ?_, by rw [hpz]; exact hr⟩
    rintro rfl
    exact hr0 hpz.symm
  push Not at h
  set c := p.eval 0 with hc
  have hpc := unique_root_factorization h
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, C_0, sub_zero] at hpc
    exact hp _ hpc
  obtain ⟨u, hu⟩ : X ∣ p - C c := X_dvd_iff.2 (by simp [hc, coeff_zero_eq_eval_zero])
  have hu0 : u.eval 0 ≠ 0 := by
    have h1 : (derivative (X * u)).eval 0 = u.eval 0 := by simp [derivative_mul]
    have h2 : (derivative (p - C c)).eval 0 =
        p.leadingCoeff * p.natDegree * (-c) ^ (p.natDegree - 1) := by
      rw [derivative_sub, derivative_C, sub_zero]
      conv_lhs => rw [hpc]
      simp [derivative_X_sub_C_pow, mul_assoc]
    rw [← h1, ← hu, h2]
    exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hp0) (Nat.cast_ne_zero.2 (by omega)))
      (pow_ne_zero _ (neg_ne_zero.2 hc0))
  have u_degree_ne_zero : u.degree ≠ 0 := by
    intro h0
    rw [eq_C_of_degree_eq_zero h0] at hu
    have h3 := congrArg natDegree hu
    rw [natDegree_sub_C] at h3
    have h4 : (X * C (u.coeff 0)).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root u u_degree_ne_zero
  have hpz : p.eval z = c := by
    have h5 := congrArg (eval z) hu
    simp only [eval_sub, eval_C, eval_mul, eval_X, hz.eq_zero, mul_zero] at h5
    exact sub_eq_zero.1 h5
  refine ⟨z, ?_, ?_⟩
  · rintro rfl
    exact hu0 hz
  · rw [hpz, hpc]
    simp [zero_pow (by omega : p.natDegree ≠ 0)]

end Roots

private theorem homogenize_aeval_at_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : R[X]) (hn : p.natDegree ≠ 0) (x : Fin 2 → A) (hx : x 1 = 0) :
    MvPolynomial.aeval x (p.homogenize p.natDegree) =
      algebraMap R A p.leadingCoeff * x 0 ^ p.natDegree := by
  have hsplit : p.homogenize p.natDegree =
      (p.eraseLead * 1).homogenize (p.natDegree - 1 + 1) +
        (C p.leadingCoeff * X ^ p.natDegree).homogenize p.natDegree := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), mul_one, ← homogenize_add,
      eraseLead_add_C_mul_X_pow]
  rw [hsplit, homogenize_mul _ _ (eraseLead_natDegree_le p) (by simp), homogenize_C_mul,
    homogenize_X_pow le_rfl]
  simp [hx]

private def tuple_mv_poly_homogeneous (g : ℚ[X]) (hg : g.natDegree ≠ 0) : rigid_pair ℚ g.natDegree where
  form := g.toTupleMvPolynomial
  homogeneous := g.isHomogeneous_toTupleMvPolynomial
  coeff_norm_nullstellensatz x hx := by
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    have h1 : x 1 = 0 := (pow_eq_zero_iff hg).1 (by simpa [toTupleMvPolynomial] using hx 1)
    have h0 : x 0 = 0 := by
      have h := hx 0
      rw [toTupleMvPolynomial_zero_eq, homogenize_aeval_at_zero g hg x h1] at h
      exact (pow_eq_zero_iff hg).1 ((mul_eq_zero.1 h).resolve_left
        ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hg0)))
    ext i
    fin_cases i <;> simpa

private theorem tuple_mv_poly_apply_rational (g : ℚ[X]) (hg : g.natDegree ≠ 0) (a : ℚ) :
    (tuple_mv_poly_homogeneous g hg).apply ![a, 1] = ![g.eval a, 1] := by
  ext i
  fin_cases i <;> simp [rigid_pair.apply, tuple_mv_poly_homogeneous, toTupleMvPolynomial, eval_homogenize]

private theorem tuple_mv_poly_apply_algebraic (g : ℚ[X]) (hg : g.natDegree ≠ 0)
    (z : AlgebraicClosure ℚ) :
    (tuple_mv_poly_homogeneous g hg).aeval_at_point ![z, 1] = ![aeval z g, 1] := by
  ext i
  fin_cases i <;>
    simp [rigid_pair.aeval_at_point, tuple_mv_poly_homogeneous, toTupleMvPolynomial, aeval_homogenize_of_eq_one]

private theorem tuple_mv_poly_iterate (f : ℤ[X]) (hf : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0)
    (α : ℤ) (n : ℕ) :
    (tuple_mv_poly_homogeneous _ hf).iterate_apply ![(α : ℚ), 1] n = ![(((fun t ↦ f.eval t)^[n] α : ℤ) : ℚ), 1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rigid_pair.iterate_apply, Function.iterate_succ_apply', ← rigid_pair.iterate_apply, ih,
      tuple_mv_poly_apply_rational, Function.iterate_succ_apply', eval_intCast_map, eq_intCast, Int.cast_id]

private theorem orbit_finite_if_periodic {α : Type*} {T : α → α} {x : α} {i j : ℕ} (hij : i < j)
    (h : T^[i] x = T^[j] x) : (Set.range fun n ↦ T^[n] x).Finite := by
  refine ((Set.finite_Iio j).image fun n ↦ T^[n] x).subset ?_
  rintro _ ⟨n, rfl⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < j
    · exact ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
    change T^[k + j] x ∈ _
    rw [Function.iterate_add_apply, ← h, ← Function.iterate_add_apply]
    exact ih (k + i) (by omega)

private theorem height_one_spectrum_prime_characterization (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, p.Prime ∧ ∀ z : ℤ, (p : ℤ) ∣ z ↔ v.valuation ℚ (z : ℚ) < 1 := by
  refine ⟨Rat.HeightOneSpectrum.natGenerator v, Rat.HeightOneSpectrum.prime_natGenerator v,
    fun z ↦ ?_⟩
  rw [← Ideal.mem_span_singleton, Rat.HeightOneSpectrum.span_natGenerator, ← Ideal.comap_symm,
    Ideal.mem_comap, ← v.valuation_lt_one_iff_mem (K := ℚ)]
  simp

private theorem height_bound_for_integers (hR : height_rational_characterization_algebraic_height_bounds_2_2) {g : ℕ} (hg : 1 ≤ g) {n : ℤ}
    (hn : |n| ≤ g) : ht (n : ℚ) ≤ g := by
  have hb : prop_rational_bounded_by_g g (n : ℚ) := by
    refine ⟨?_, by simpa using hg⟩
    rw [Rat.num_intCast, ← Int.ofNat_le, Int.natCast_natAbs]
    exact hn
  simpa using (hR ℚ n g).1 hb

private theorem tuple_poly_height_bound (hR : height_rational_characterization_algebraic_height_bounds_2_2) {g : ℕ} {f : ℤ[X]}
    (hf : int_poly_bounded_by g f) (rational_in_zmultiples_implies_zero : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0) :
    bounded_form_condition g (tuple_mv_poly_homogeneous _ rational_in_zmultiples_implies_zero) := by
  have total_coeff_degree : (f.map (Int.castRingHom ℚ)).natDegree ≤ g :=
    (natDegree_map_le).trans hf.1
  have hg : 1 ≤ g := by omega
  refine ⟨total_coeff_degree, fun e ↦ ⟨((isHomogeneous_toTupleMvPolynomial _ e).totalDegree_le).trans total_coeff_degree,
    fun m ↦ ?_⟩⟩
  have h1 : ht (1 : ℚ) ≤ g := by simp
  have h0 : ht (0 : ℚ) ≤ g := by simp
  fin_cases e
  · change ht (((f.map _).homogenize (f.map (Int.castRingHom ℚ)).natDegree).coeff m) ≤ g
    rw [coeff_homogenize]
    split_ifs
    · simpa using height_bound_for_integers hR hg (hf.2 (m 0))
    · exact h0
  · change ht ((MvPolynomial.X 1 ^ (f.map (Int.castRingHom ℚ)).natDegree).coeff m) ≤ g
    rw [MvPolynomial.coeff_X_pow]
    split_ifs
    · exact h1
    · exact h0

theorem main_orbit_prime_divisor_result : implies_algebraic_height_bounds_2 := by
  intro B hR h g f α hf hd hmono hinf n hn
  have total_coeff_degree : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hg : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0 := by omega
  have hfin : ¬ (tuple_mv_poly_homogeneous _ hg).has_degenerate_pair ![(α : ℚ), 1] := by
    rintro ⟨i, j, hij, det_bound_divisibility⟩
    exact hinf (orbit_finite_if_periodic hij
      (by simpa [cross_product_2d_valuation_height_bounds_5, tuple_mv_poly_iterate, sub_eq_zero] using det_bound_divisibility))
  have h_integrable_5 : (tuple_mv_poly_homogeneous _ hg).has_eigenvector_condition 0 := by
    set P := (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))
    have hP : P.natDegree = f.natDegree := by simp [P, total_coeff_degree]
    obtain ⟨z, norm_nonneg_z, hz⟩ := iterated_eval_has_root (p := P) (by omega) (by
      intro c hc
      apply hmono f.leadingCoeff
      rw [hP] at hc
      ext k
      have hk := congrArg (coeff · k) hc
      by_cases factorial_divisibility_preservation : k = f.natDegree
      · subst factorial_divisibility_preservation
        simp
      · simp only [P, coeff_map, coeff_C_mul_X_pow, factorial_divisibility_preservation, ↓reduceIte] at hk ⊢
        simpa using hk)
    refine ⟨![z, 1], fun h0 ↦ by simpa using congrFun h0 1, ?_, by simpa using norm_nonneg_z⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, tuple_mv_poly_apply_algebraic]
    simpa [P, eval_map_algebraMap] using hz
  have hgd : 2 ≤ g := hd.trans hf.1
  obtain ⟨v, boolean_component_weight, hv'⟩ := h g (by simp only [Module.finrank_self]; omega) _ (tuple_mv_poly_homogeneous _ hg)
    ![(α : ℚ), 1] 0 (by omega) (tuple_poly_height_bound hR hf hg) (by simp)
    (fun h0 ↦ by simpa using congrFun h0 1) hfin h_integrable_5 n hn
  obtain ⟨p, hp, h_selector_def⟩ := height_one_spectrum_prime_characterization v
  refine ⟨p, hp, (h_selector_def _).2 ?_, fun m hm hm0 ↦ ?_⟩
  · simpa [rigid_pair.ideal_supported_on_set, tuple_mv_poly_iterate] using boolean_component_weight
  · rw [h_selector_def]
    simpa [rigid_pair.ideal_supported_on_set, tuple_mv_poly_iterate] using
      hv' m hm (by simpa [tuple_mv_poly_iterate] using hm0)

end valuation_height_bounds_4.algebraic_height_bounds
