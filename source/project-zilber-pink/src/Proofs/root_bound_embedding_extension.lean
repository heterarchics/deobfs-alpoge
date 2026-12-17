import Mathlib
import Proofs.spectral_valuation_conditions
import Proofs.analytic_matrix_valued_functions
import Proofs.lie_algebra_ad_stability
import Proofs.lie_algebra_complexification
set_option autoImplicit false
set_option linter.all false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open Polynomial

theorem root_bound_monic_polynomial_derivations_valuations_frobenius {f : ℂ[X]} (hf : f.Monic) {r : ℂ} (hr : f.eval r = 0) :
    ‖r‖ ≤ max 1 (∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hc
  set N := f.natDegree with card_def_2
  have hN : N ≠ 0 := by
    intro h0
    have : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf h0
    rw [this] at hr; simp at hr
  rw [eval_eq_sum_range, Finset.sum_range_succ] at hr
  have hl : f.coeff N = 1 := hf
  rw [hl, one_mul] at hr
  have key : r ^ N = -∑ i ∈ Finset.range N, f.coeff i * r ^ i := by linear_combination hr
  have hle : ‖r‖ ^ N ≤ (∑ i ∈ Finset.range N, ‖f.coeff i‖) * ‖r‖ ^ (N - 1) := by
    calc ‖r‖ ^ N = ‖r ^ N‖ := (norm_pow _ _).symm
    _ = ‖∑ i ∈ Finset.range N, f.coeff i * r ^ i‖ := by rw [key, norm_neg]
    _ ≤ ∑ i ∈ Finset.range N, ‖f.coeff i * r ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N, ‖f.coeff i‖ * ‖r‖ ^ (N - 1) := by
        apply Finset.sum_le_sum; intro i hi
        rw [norm_mul, norm_pow]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega)
    _ = _ := by rw [Finset.sum_mul]
  have hpos : 0 < ‖r‖ ^ (N - 1) := pow_pos (by linarith) _
  have hs : ‖r‖ ^ N = ‖r‖ * ‖r‖ ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
  nlinarith [mul_lt_mul_of_pos_right h2 hpos]

theorem product_lower_bound_separated_points (t : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (s : Multiset ℂ) (h : ∀ a ∈ s, δ ≤ ‖t - a‖) :
    δ ^ Multiset.card s ≤ ‖(s.map fun a => t - a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
      (by positivity) (norm_nonneg _)

theorem approximate_root_monic_polynomial {f : ℂ[X]} (hf : f.Monic) (t : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ‖f.eval t‖ < δ ^ f.natDegree) : ∃ r, f.eval r = 0 ∧ ‖t - r‖ < δ := by
  by_contra hc
  push Not at hc
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf IsAlgClosed.card_roots_eq_natDegree
  have he : f.eval t = (f.roots.map fun a => t - a).prod := by
    conv_lhs => rw [← hp]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _; simp
  have h2 := product_lower_bound_separated_points t hδ.le f.roots fun a ha => hc a ((mem_roots hf.ne_zero).1 ha)
  rw [← he, IsAlgClosed.card_roots_eq_natDegree] at h2
  linarith

theorem dense_nonvanishing_multivariate {s : ℕ} (G : MvPolynomial (Fin s) ℂ) (hG : G ≠ 0) (a : Fin s → ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ b, dist b a < ε ∧ MvPolynomial.eval b G ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hG
  let f : Fin s → ℕ → ℂ := fun i k => a i + ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)
  have proper_subgroup_existence : ∀ i, Function.Injective (f i) := by
    intro i k j hkj
    have h1 : (ε / ((k : ℝ) + 2) : ℝ) = ε / ((j : ℝ) + 2) := by
      have := add_left_cancel hkj
      exact_mod_cast this
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    rw [div_eq_div_iff hk.ne' hj.ne'] at h1
    have : (k : ℝ) = j := by nlinarith
    exact_mod_cast this
  refine MvPolynomial.funext_set (fun i => Set.range (f i)) (fun i => Set.infinite_range_of_injective (proper_subgroup_existence i)) ?_
  intro x hx
  rw [map_zero]
  apply hc
  rw [dist_pi_lt_iff hε]
  intro i
  obtain ⟨k, hk⟩ := hx i (Set.mem_univ _)
  rw [← hk]
  simp only [f, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
  have transfer_prop_a : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [abs_of_pos (div_pos hε transfer_prop_a), div_lt_iff₀ transfer_prop_a]
  nlinarith


theorem injective_algebra_map_torsion_free {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Module.IsTorsionFree R S := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 h
  infer_instance

theorem quotient_lift_injective_derivations_valuations_frobenius {R : Type} [CommRing R] (I : Ideal R) (f : R →+* ℂ) (hI : ∀ a, f a = 0 ↔ a ∈ I) :
    Function.Injective (Ideal.Quotient.lift I f fun a ha => (hI a).2 ha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.lift_mk] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI a).1 hx)

theorem extend_embedding_integral_extension {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A]
    [Algebra P A] [Module.IsTorsionFree P A] [Algebra.IsIntegral P A] (ξ : A) (ψ : P →+* ℂ) (t : ℂ)
    (ht : (minpoly P ξ).eval₂ ψ t = 0) : ∃ φ : A →+* ℂ, φ.comp (algebraMap P A) = ψ ∧ φ ξ = t := by
  let e : P[X] →ₐ[P] A := Polynomial.aeval ξ
  letI iA : Algebra P[X] A := e.toRingHom.toAlgebra
  haveI : IsScalarTower P P[X] A := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap P A p = e (algebraMap P P[X] p); rw [e.commutes]
  haveI : Algebra.IsIntegral P[X] A := ⟨fun a => (Algebra.IsIntegral.isIntegral (R := P) a).tower_top⟩
  let χ : P[X] →+* ℂ := Polynomial.eval₂RingHom ψ t
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have hξ : IsIntegral P ξ := Algebra.IsIntegral.isIntegral ξ
  have hle : Ideal.under P[X] (⊥ : Ideal A) ≤ RingHom.ker χ := by
    intro p hp
    have hp' : Polynomial.aeval ξ p = 0 := by
      have : algebraMap P[X] A p ∈ (⊥ : Ideal A) := hp
      exact (Ideal.mem_bot).1 this
    obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hξ hp'
    rw [RingHom.mem_ker, map_mul]
    change (minpoly P ξ).eval₂ ψ t * _ = 0
    rw [ht, zero_mul]
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ) (⊥ : Ideal A) hle
  let R' := P[X] ⧸ Ideal.under P[X] Q
  have hmem : ∀ a, χ a = 0 ↔ a ∈ Ideal.under P[X] Q := fun a => by rw [hQ]; exact RingHom.mem_ker.symm
  let j : R' →+* ℂ := Ideal.Quotient.lift _ χ fun a ha => (hmem a).2 ha
  have ring_hom_to_complex_injective : Function.Injective j := quotient_lift_injective_derivations_valuations_frobenius _ χ hmem
  letI : Algebra R' ℂ := j.toAlgebra
  haveI : (Ideal.under P[X] Q).IsPrime := Ideal.comap_isPrime _ _
  haveI : IsDomain R' := Ideal.Quotient.isDomain _
  haveI : IsDomain (A ⧸ Q) := Ideal.Quotient.isDomain _
  haveI : Module.IsTorsionFree R' ℂ := injective_algebra_map_torsion_free ring_hom_to_complex_injective
  haveI : Module.IsTorsionFree R' (A ⧸ Q) := injective_algebra_map_torsion_free Ideal.algebraMap_quotient_injective
  haveI : Algebra.IsAlgebraic R' (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let L : A ⧸ Q →ₐ[R'] ℂ := IsAlgClosed.lift
  have key : ∀ p : P[X], L (Ideal.Quotient.mk Q (algebraMap P[X] A p)) = χ p := fun p => by
    have : Ideal.Quotient.mk Q (algebraMap P[X] A p) = algebraMap R' (A ⧸ Q) (Ideal.Quotient.mk _ p) := rfl
    rw [this, L.commutes]
    rfl
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), ?_, ?_⟩
  · ext p
    have h1 : algebraMap P A p = algebraMap P[X] A (Polynomial.C p) := by
      change _ = e (Polynomial.C p); rw [Polynomial.aeval_C]
    simp only [RingHom.comp_apply]
    rw [h1]
    change L (Ideal.Quotient.mk Q (algebraMap P[X] A (Polynomial.C p))) = ψ p
    rw [key]; simp [χ]
  · have h1 : ξ = algebraMap P[X] A Polynomial.X := by
      change _ = e Polynomial.X; rw [Polynomial.aeval_X]
    change L (Ideal.Quotient.mk Q ξ) = t
    rw [h1, key]; simp [χ]


theorem finite_set_injective_linear_map_exists {κ : Type} [Fintype κ] (F : Set (κ → ℂ)) (hF : F.Finite) :
    ∃ c : κ → ℕ, ∀ v ∈ F, ∀ v' ∈ F, ∑ i, (c i : ℂ) * v i = ∑ i, (c i : ℂ) * v' i → v = v' := by
  classical
  let e := Fintype.equivFin κ
  let to_mvpolynomial : (κ → ℂ) → ℂ[X] := fun d => ∑ i, C (d i) * X ^ (e i : ℕ)
  have every_mv_polynomial_is_bounded : ∀ d : κ → ℂ, d ≠ 0 → to_mvpolynomial d ≠ 0 := by
    intro d hd h0
    apply hd; funext i
    have := congrArg (fun q => q.coeff (e i : ℕ)) h0
    simp only [to_mvpolynomial, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj; rw [if_neg]; intro h; exact hj (e.injective (Fin.ext h.symm))
    · simp
  let S : Finset ((κ → ℂ) × (κ → ℂ)) := (hF.prod hF).toFinset.filter (fun p => p.1 ≠ p.2)
  let option_condition : Set ℕ := ⋃ p ∈ S, {t : ℕ | (to_mvpolynomial (p.1 - p.2)).eval (t : ℂ) = 0}
  have ht_result : option_condition.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_
    have hp' : p.1 - p.2 ≠ 0 := sub_ne_zero.2 (Finset.mem_filter.1 hp).2
    refine (Set.Finite.preimage (Nat.cast_injective.injOn) (to_mvpolynomial (p.1 - p.2)).roots.toFinset.finite_toSet).subset ?_
    intro t ht
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots (every_mv_polynomial_is_bounded _ hp')).2 ht
  obtain ⟨M, hM⟩ := ht_result.bddAbove
  have ht : M + 1 ∉ option_condition := fun h => by have := hM h; omega
  refine ⟨fun i => (M + 1) ^ (e i : ℕ), fun v boolean_component_weight v' hv' h => ?_⟩
  by_contra kernel_nonzero
  apply ht
  simp only [option_condition, Set.mem_iUnion]
  refine ⟨(v, v'), ?_, ?_⟩
  · simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_prod]
    exact ⟨⟨boolean_component_weight, hv'⟩, kernel_nonzero⟩
  · simp only [Set.mem_setOf_eq, to_mvpolynomial, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Pi.sub_apply]
    have h' := h
    push_cast at h'
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h'
    rw [← h']
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

theorem nonzero_element_has_base_divisor {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A]
    [Algebra P A] [Module.IsTorsionFree P A] [Algebra.IsIntegral P A] (g : A) (hg : g ≠ 0) :
    ∃ g₀ : P, g₀ ≠ 0 ∧ ∃ h : A, algebraMap P A g₀ = g * h := by
  have hi : IsIntegral P g := Algebra.IsIntegral.isIntegral g
  have hm : (minpoly P g).Monic := minpoly.monic hi
  refine ⟨(minpoly P g).coeff 0, ?_, -(aeval g (minpoly P g).divX), ?_⟩
  · intro h0
    obtain ⟨q, hq⟩ := X_dvd_iff.2 h0
    have zero_character_bounded_denominator : aeval g q = 0 := by
      have := minpoly.aeval P g
      rw [hq, map_mul, aeval_X] at this
      exact (mul_eq_zero.1 this).resolve_left hg
    have hd := minpoly.isIntegrallyClosed_dvd hi zero_character_bounded_denominator
    have q_ne_zero_3 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hm.ne_zero hq
    have h1 := natDegree_le_of_dvd hd q_ne_zero_3
    have h2 : (minpoly P g).natDegree = q.natDegree + 1 := by
      rw [hq, natDegree_mul X_ne_zero q_ne_zero_3, natDegree_X]; ring
    omega
  · have h1 := congrArg (aeval g) (divX_mul_X_add (minpoly P g))
    rw [minpoly.aeval] at h1
    simp only [map_add, map_mul, aeval_X, aeval_C] at h1
    linear_combination h1

theorem ring_hom_preserves_aeval_vanishing {P A : Type} [CommRing P] [CommRing A] [Algebra P A] (φ : A →+* ℂ) (x : A) (p : P[X])
    (h : aeval x p = 0) : (p.map (φ.comp (algebraMap P A))).eval (φ x) = 0 := by
  rw [eval_map, ← Polynomial.hom_eval₂, ← aeval_def, h, map_zero]


theorem approximate_algebra_hom_preserving_nonzero {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [IsDomain A] [Algebra K A]
    {κ : Type} [Fintype κ] (z : κ → A) (hz : Algebra.adjoin K (Set.range z) = ⊤)
    (φ₀ : A →ₐ[K] ℂ) (g : A) (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : A →ₐ[K] ℂ, φ g ≠ 0 ∧ ∀ i, ‖φ (z i) - φ₀ (z i)‖ < ε := by
  classical
  have hsurj : Function.Surjective (MvPolynomial.aeval z : MvPolynomial κ K →ₐ[K] A) := by
    intro x
    have : x ∈ Algebra.adjoin K (Set.range z) := hz ▸ Algebra.mem_top
    rw [← MvPolynomial.aeval_range] at this
    exact this
  haveI : Algebra.FiniteType K A := ⟨⟨Finset.univ.image z, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hz]⟩⟩
  obtain ⟨s, exponent_q_P, ginj, h_alg_hom_2⟩ := exists_finite_inj_algHom_of_fg K A
  letI : Algebra (MvPolynomial (Fin s) K) A := exponent_q_P.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin s) K) A := IsScalarTower.of_algebraMap_eq fun k => (exponent_q_P.commutes k).symm
  haveI : Module.Finite (MvPolynomial (Fin s) K) A := h_alg_hom_2
  haveI : Module.IsTorsionFree (MvPolynomial (Fin s) K) A := injective_algebra_map_torsion_free ginj
  let ψ : (Fin s → ℂ) → MvPolynomial (Fin s) K →+* ℂ := fun b => MvPolynomial.eval₂Hom (algebraMap K ℂ) b
  have h_fixes : ∀ b (k : K), ψ b (MvPolynomial.C k) = algebraMap K ℂ k := fun b k => MvPolynomial.eval₂Hom_C _ _ _
  have h_embed_prop : ∀ b (j : Fin s), ψ b (MvPolynomial.X j) = b j := fun b j => MvPolynomial.eval₂Hom_X' _ _ _
  have hcont : ∀ p : MvPolynomial (Fin s) K, Continuous fun b => ψ b p := fun p => by
    have : (fun b => ψ b p) = fun b => MvPolynomial.eval b (MvPolynomial.map (algebraMap K ℂ) p) := by
      funext b; rw [MvPolynomial.eval_map]; rfl
    rw [this]; exact MvPolynomial.continuous_eval _
  have hKA : ∀ k : K, algebraMap K A k = algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.C k) := fun k =>
    IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) A k
  have hcomm : ∀ (b : Fin s → ℂ) (φ : A →+* ℂ), φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b →
      ∀ k, φ (algebraMap K A k) = algebraMap K ℂ k := by
    intro b φ hφ k
    rw [hKA, ← RingHom.comp_apply, hφ, h_fixes]
  let toK : ∀ (b : Fin s → ℂ) (φ : A →+* ℂ), φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b → A →ₐ[K] ℂ :=
    fun b φ hφ => AlgHom.mk φ (hcomm b φ hφ)
  let a : Fin s → ℂ := fun j => φ₀ (algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.X j))
  have analytic_at_zero : φ₀.toRingHom.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ a := by
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply, h_fixes, ← hKA]
      exact φ₀.commutes k
    · intro j
      rw [RingHom.comp_apply, h_embed_prop]
      rfl
  obtain ⟨g₀, hg₀, hgh, h_estimate⟩ := nonzero_element_has_base_divisor (P := MvPolynomial (Fin s) K) g hg
  let F : Set (κ → ℂ) := {v | ∃ φ : A →+* ℂ, φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ a ∧ v = fun i => φ (z i)}
  have h_fund_domain_finite : F.Finite := by
    refine (Set.Finite.pi (t := fun i => {r : ℂ | ((minpoly (MvPolynomial (Fin s) K) (z i)).map (ψ a)).eval r = 0})
      fun i => ?_).subset ?_
    · exact Polynomial.finite_setOf_isRoot
        ((minpoly.monic (Algebra.IsIntegral.isIntegral (z i))).map (ψ a)).ne_zero
    · rintro v ⟨φ, hφ, rfl⟩ i -
      have := ring_hom_preserves_aeval_vanishing φ (z i) _ (minpoly.aeval (MvPolynomial (Fin s) K) (z i))
      rw [hφ] at this
      exact this
  obtain ⟨c, hc⟩ := finite_set_injective_linear_map_exists F h_fund_domain_finite
  let ξ : A := ∑ i, (c i : A) * z i
  have phi_expansion_sum : ∀ φ : A →+* ℂ, φ ξ = ∑ i, (c i : ℂ) * φ (z i) := fun φ => by
    simp only [ξ, map_sum, map_mul, map_natCast]
  have h_inv_in_g : IsIntegral (MvPolynomial (Fin s) K) ξ := Algebra.IsIntegral.isIntegral ξ
  let μ := minpoly (MvPolynomial (Fin s) K) ξ
  have hμ : μ.Monic := minpoly.monic h_inv_in_g
  set N := μ.natDegree with hN
  let t₀ := φ₀ ξ
  let E : (Fin s → ℂ) → ℂ := fun b => (μ.map (ψ b)).eval t₀
  have hE : Continuous E := by
    have : E = fun b => ∑ i ∈ Finset.range (μ.natDegree + 1), ψ b (μ.coeff i) * t₀ ^ i := by
      funext b; simp only [E, eval_map, eval₂_eq_sum_range]
    rw [this]
    exact continuous_finset_sum _ fun i _ => (hcont _).mul continuous_const
  have alpha_is_integral : E a = 0 := by
    have := ring_hom_preserves_aeval_vanishing φ₀.toRingHom ξ μ (minpoly.aeval _ ξ)
    rw [analytic_at_zero] at this
    exact this
  have reduce_polynomial_identity_to_S : ∀ n : ℕ, ∃ b : Fin s → ℂ, ∃ t : ℂ, ∃ φ : A →+* ℂ, dist b a < 1 / ((n : ℝ) + 1) ∧ ψ b g₀ ≠ 0 ∧
      ‖t₀ - t‖ < 1 / ((n : ℝ) + 1) ∧ φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b ∧ φ ξ = t := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨η, hη, h_dichotomy_right⟩ := Metric.continuous_iff.1 hE a _ (pow_pos hδ N)
    have hG : MvPolynomial.map (algebraMap K ℂ) g₀ ≠ 0 := fun h0 =>
      hg₀ (MvPolynomial.map_injective _ (algebraMap K ℂ).injective (by rw [h0, map_zero]))
    obtain ⟨b, hb, hbg⟩ := dense_nonvanishing_multivariate _ hG a (lt_min hη hδ)
    have h_b_le_e : ‖(μ.map (ψ b)).eval t₀‖ < (1 / ((n : ℝ) + 1)) ^ (μ.map (ψ b)).natDegree := by
      have := h_dichotomy_right b (lt_of_lt_of_le hb (min_le_left _ _))
      rw [dist_eq_norm, alpha_is_integral, sub_zero] at this
      rwa [hμ.natDegree_map]
    obtain ⟨r, hr, monic_root_height_bound⟩ := approximate_root_monic_polynomial (hμ.map (ψ b)) t₀ hδ h_b_le_e
    obtain ⟨φ, hφ, h_phi_eq_alpha⟩ := extend_embedding_integral_extension ξ (ψ b) r (by rw [← eval_map]; exact hr)
    refine ⟨b, r, φ, lt_of_lt_of_le hb (min_le_right _ _), ?_, monic_root_height_bound, hφ, h_phi_eq_alpha⟩
    rw [MvPolynomial.eval_map] at hbg
    exact hbg
  choose b t φ hb hbg ht hφ h_phi_eq_alpha using reduce_polynomial_identity_to_S
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i, ∃ C : ℝ, ∀ n, ‖φ n (z i)‖ ≤ C := by
    intro i
    let q := minpoly (MvPolynomial (Fin s) K) (z i)
    have hq : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (z i))
    let B : (Fin s → ℂ) → ℝ := fun b' => ∑ j ∈ Finset.range q.natDegree, ‖ψ b' (q.coeff j)‖
    have hB : Continuous B := continuous_finset_sum _ fun j _ => (hcont _).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn hB.continuousOn
    refine ⟨max 1 C, fun n => ?_⟩
    have hr := ring_hom_preserves_aeval_vanishing (φ n) (z i) q (minpoly.aeval _ (z i))
    rw [hφ n] at hr
    have h1 := root_bound_monic_polynomial_derivations_valuations_frobenius (hq.map (ψ (b n))) hr
    rw [hq.natDegree_map] at h1
    simp only [coeff_map] at h1
    refine h1.trans (max_le_max le_rfl ?_)
    have hm : b n ∈ Metric.closedBall a 1 := by
      rw [Metric.mem_closedBall]
      refine (hb n).le.trans ?_
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have := hC _ hm
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  choose C hC using homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  let R : ℝ := ∑ i, |C i|
  have hR : ∀ n, (fun i => φ n (z i)) ∈ Metric.closedBall (0 : κ → ℂ) R := by
    intro n
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    intro i
    exact (hC i n).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨v', -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : κ → ℂ) R).tendsto_subseq hR
  have h_j_bound_2 : Filter.Tendsto (fun n : ℕ => 1 / ((σ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have : (n : ℝ) ≤ σ n := by exact_mod_cast hσ.id_le n
    gcongr
  have hbl : Filter.Tendsto (fun n => b (σ n)) Filter.atTop (nhds a) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => (hb (σ n)).le) h_j_bound_2)
  have main_result_with_hypotheses_padic_matrix_lie_algebra : Filter.Tendsto (fun n => t (σ n)) Filter.atTop (nhds t₀) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h_j_bound_2)
    rw [dist_comm, dist_eq_norm]; exact (ht (σ n)).le
  have hypothesis_name : ∀ i, Filter.Tendsto (fun n => φ (σ n) (z i)) Filter.atTop (nhds (v' i)) := fun i =>
    ((continuous_apply i).tendsto v').comp hlim
  have h_aeval_zero_3 : ∀ (w : MvPolynomial κ K), Filter.Tendsto (fun n => φ (σ n) (MvPolynomial.aeval z w)) Filter.atTop
      (nhds (MvPolynomial.aeval v' w)) := by
    intro w
    have e1 : ∀ n, φ (σ n) (MvPolynomial.aeval z w) = MvPolynomial.eval (fun i => φ (σ n) (z i))
        (MvPolynomial.map (algebraMap K ℂ) w) := fun n => by
      have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) z (toK (b (σ n)) (φ (σ n)) (hφ (σ n)))) w
      simp only [AlgHom.comp_apply] at this
      rw [MvPolynomial.eval_map]
      exact this.trans rfl
    have e2 : MvPolynomial.aeval v' w = MvPolynomial.eval v' (MvPolynomial.map (algebraMap K ℂ) w) := by
      rw [MvPolynomial.eval_map]; rfl
    simp only [e1, e2]
    exact ((MvPolynomial.continuous_eval _).tendsto v').comp hlim
  have existence_of_differentiable_determinant_function : ∀ w ∈ RingHom.ker (MvPolynomial.aeval z : MvPolynomial κ K →ₐ[K] A),
      (MvPolynomial.aeval v' : MvPolynomial κ K →ₐ[K] ℂ) w = 0 := by
    intro w hw
    rw [RingHom.mem_ker] at hw
    have := h_aeval_zero_3 w
    simp only [hw, map_zero] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let φs : A →ₐ[K] ℂ := (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v') existence_of_differentiable_determinant_function).comp e.symm.toAlgHom
  have phi_comp_i_eq_s : ∀ w, φs (MvPolynomial.aeval z w) = MvPolynomial.aeval v' w := fun w => by
    have : e.symm (MvPolynomial.aeval z w) = Ideal.Quotient.mk _ w := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v') existence_of_differentiable_determinant_function) (e.symm (MvPolynomial.aeval z w)) = _
    rw [this]
    rfl
  have phi_eq_v_prime : ∀ i, φs (z i) = v' i := fun i => by
    have := phi_comp_i_eq_s (MvPolynomial.X i); rwa [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this
  have h_component_weight : v' ∈ F := by
    refine ⟨φs.toRingHom, ?_, funext fun i => (phi_eq_v_prime i).symm⟩
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply, h_fixes, ← hKA]
      exact φs.commutes k
    · intro j
      rw [RingHom.comp_apply, h_embed_prop]
      obtain ⟨w, hw⟩ := hsurj (algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.X j))
      change φs _ = _
      rw [← hw, phi_comp_i_eq_s]
      have h1 := h_aeval_zero_3 w
      have h2 : (fun n => φ (σ n) (MvPolynomial.aeval z w)) = fun n => b (σ n) j := by
        funext n; rw [hw, ← RingHom.comp_apply, hφ, h_embed_prop]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 (((continuous_apply j).tendsto a).comp hbl)
  have comap_pullback_fst : (fun i => φ₀ (z i)) ∈ F := ⟨φ₀.toRingHom, analytic_at_zero, rfl⟩
  have hsum : ∑ i, (c i : ℂ) * v' i = ∑ i, (c i : ℂ) * φ₀ (z i) := by
    have h1 : Filter.Tendsto (fun n => φ (σ n) ξ) Filter.atTop (nhds (∑ i, (c i : ℂ) * v' i)) := by
      simp only [phi_expansion_sum]
      exact tendsto_finsetSum _ fun i _ => (hypothesis_name i).const_mul _
    have h2 : (fun n => φ (σ n) ξ) = fun n => t (σ n) := funext fun n => h_phi_eq_alpha _
    rw [h2] at h1
    rw [tendsto_nhds_unique h1 main_result_with_hypotheses_padic_matrix_lie_algebra]
    exact phi_expansion_sum φ₀.toRingHom
  have v_eq_phi_comp_z : v' = fun i => φ₀ (z i) := hc v' h_component_weight _ comap_pullback_fst hsum
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨toK (b (σ n₀)) (φ (σ n₀)) (hφ _), ?_, fun i => ?_⟩
  · intro h0
    apply hbg (σ n₀)
    rw [← hφ (σ n₀), RingHom.comp_apply, h_estimate, map_mul]
    change φ (σ n₀) g * _ = 0
    have : φ (σ n₀) g = 0 := h0
    rw [this, zero_mul]
  · have := hn₀ n₀ le_rfl
    rw [v_eq_phi_comp_z] at this
    have h2 := (dist_le_pi_dist (fun i => φ (σ n₀) (z i)) (fun i => φ₀ (z i)) i).trans_lt this
    rw [dist_eq_norm] at h2
    exact h2


theorem variable_power_modulo_ideal {κ k : Type} [Fintype κ] [Field k] [Algebra k ℂ] (I : Ideal (MvPolynomial κ k))
    (χ : Finset (κ →₀ ℕ))
    (h : ∀ w : κ → ℂ, (∀ p ∈ I, MvPolynomial.aeval w p = 0) →
      (∀ c ∈ χ, MvPolynomial.aeval w (MvPolynomial.monomial c (1 : k)) = 0) → w = 0)
    (i : κ) : ∃ (N : ℕ) (b : (κ →₀ ℕ) → MvPolynomial κ k),
      MvPolynomial.X i ^ N - ∑ c ∈ χ, b c * MvPolynomial.monomial c 1 ∈ I := by
  classical
  let f : χ → MvPolynomial κ k := fun c => MvPolynomial.monomial c.1 1
  let J := I ⊔ Ideal.span (Set.range f)
  have hX : MvPolynomial.X i ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus ℂ J) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro w hw
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    have hw0 : w = 0 := h w (fun p hp => by rw [MvPolynomial.aeval_def]; exact hw p (Ideal.mem_sup_left hp))
      (fun c hc => by
        rw [MvPolynomial.aeval_def]
        exact hw _ (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨c, hc⟩, rfl⟩)))
    rw [hw0]; simp
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hX
  obtain ⟨N, hN⟩ := hX
  obtain ⟨y, hy, u, hu, h_y_le_u_sq⟩ := Submodule.mem_sup.1 hN
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
  refine ⟨N, fun c => if hc : c ∈ χ then a ⟨c, hc⟩ else 0, ?_⟩
  have : ∑ c ∈ χ, (if hc : c ∈ χ then a ⟨c, hc⟩ else 0) * MvPolynomial.monomial c 1 = u := by
    rw [← ha, ← Finset.sum_coe_sort χ]
    apply Finset.sum_congr rfl
    intro c _
    rw [dif_pos c.2, smul_eq_mul]
  rw [this, ← h_y_le_u_sq, add_sub_cancel_right]
  exact hy

theorem valuation_of_coprime_integer_derivations_valuations_frobenius (V : ValuationSubring ℂ) {p : ℕ} (hp : p.Prime) (hV : V.valuation p < 1) (y : ℤ)
    (hy : ¬ (p : ℤ) ∣ y) : V.valuation (y : ℂ) = 1 := by
  have hle : ∀ n : ℤ, V.valuation (n : ℂ) ≤ 1 := fun n => (V.valuation_le_one_iff _).2 (intCast_mem V n)
  refine le_antisymm (hle y) ?_
  by_contra hlt
  push Not at hlt
  have hcop : IsCoprime (p : ℤ) y := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hy
  obtain ⟨u, w, huw⟩ := hcop
  have hp' : V.valuation ((p : ℤ) : ℂ) < 1 := by exact_mod_cast hV
  have : V.valuation ((u * p + w * y : ℤ) : ℂ) < 1 := by
    push_cast
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle u)) (by exact_mod_cast hp')
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle w)) hlt
  rw [huw] at this
  simp at this

theorem algebraic_integer_in_valuation_rings (q : ℂ) (hq : IsAlgebraic ℚ q) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation p < 1 → q ∈ V := by
  have hz : IsAlgebraic ℤ q := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp h_prime_contains V hV => ?_⟩
  have hyV : V.valuation (y : ℂ) = 1 := valuation_of_coprime_integer_derivations_valuations_frobenius V hp hV y fun h => h_prime_contains (Int.natCast_dvd.1 h)
  have hint : IsIntegral V (y • q) := hyi.tower_top
  have hmem : y • q ∈ V := by
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hr]; exact r.2
  rw [← V.valuation_le_one_iff] at hmem ⊢
  rw [zsmul_eq_mul, map_mul, hyV, one_mul] at hmem
  exact hmem


open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open matrix_degree_bounded (multiplier_structure Eqv toroidal_decomposition_data good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2)

theorem adjugate_commutes_with_rat_cast (D : data_bundle_almost_complex_lattice_automorphic) (v : vec_2 D.n ℤ) :
    ad D.L ℚ (cast_vec_int_to_rat v) = (Int.castRingHom ℚ).mapMatrix (ad D.L ℤ v) := by
  ext i j
  simp only [almost_complex_lattice_automorphic.ad, cast_vec_int_to_rat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Int.cast_id, eq_intCast]
  push_cast
  rfl

theorem trivial_tower_implies_zero_m {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} (h : good_submodule_condition D.y₀ 𝔱 ⊤) (c : D.cone_data_approximation_admissibility) : c.m = 0 := by
  by_contra hm
  let j : Fin c.m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hnil : IsNilpotent (ad D.L ℚ (cast_vec_int_to_rat (c.N j))) := by
    refine ⟨3, ?_⟩
    rw [adjugate_commutes_with_rat_cast, ← map_pow, pow_succ, pow_two, (c.mapped_G_satisfies_condition j j j).2, map_zero]
  have h0 := h.2.2.2 (cast_vec_int_to_rat (c.N j)) Submodule.mem_top hnil
  have : c.N j = 0 := funext fun i => by
    have := congrFun h0 i
    simpa [cast_vec_int_to_rat] using this
  exact c.ind.ne_zero j this

theorem zero_m_implies_set_subset_K {D : data_bundle_almost_complex_lattice_automorphic} (c : D.cone_data_approximation_admissibility) (h : c.m = 0) : c.set ⊆ c.K := by
  rintro y ⟨t, -, x, hx, h_symplectic_invariance⟩
  haveI : IsEmpty (Fin c.m) := by rw [h]; infer_instance
  have hz : c.cone_vector (fun j => Complex.I * t j) = 0 := by simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector]
  rw [hz] at h_symplectic_invariance
  obtain ⟨h_dist, intertwining_structured_decomposition_partition_3⟩ := h_symplectic_invariance
  have he : D.e2 0 = 1 := by simp [data_bundle_almost_complex_lattice_automorphic.e2, almost_complex_lattice_automorphic.ad]
  rw [he, Matrix.one_mulVec] at intertwining_structured_decomposition_partition_3
  suffices moller_character_formula : y - x = 0 by rw [sub_eq_zero] at moller_character_formula; rw [moller_character_formula]; exact hx
  have hd : unit_conjugate y - unit_conjugate x = unit_conjugate (y - x) := by funext i; simp [unit_conjugate]
  rw [hd] at intertwining_structured_decomposition_partition_3
  have hA : ∀ v : vec_2 D.n ℝ, D.embed_right_real y *ᵥ unit_conjugate v = unit_conjugate (ad D.L ℝ y *ᵥ v) := fun v => almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure.ad_complex_action_on_embedded y v
  have h_linear_comb_eq : D.filter_add_step y *ᵥ unit_conjugate (y - x) = -((2:ℂ)⁻¹ • (Complex.I • unit_conjugate (ad D.L ℝ y *ᵥ (y - x)) +
      unit_conjugate (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (y - x))))) := by
    simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, pow_two,
      ← Matrix.mulVec_mulVec, hA]
  rw [h_linear_comb_eq] at intertwining_structured_decomposition_partition_3
  have h1 : ad D.L ℝ y *ᵥ (y - x) = 0 := funext fun i => by
    have := congrArg (fun v => (v i).im) intertwining_structured_decomposition_partition_3
    simp [unit_conjugate] at this
    simpa using this
  rw [h1] at intertwining_structured_decomposition_partition_3
  funext i
  have := congrArg (fun v => (v i).re) intertwining_structured_decomposition_partition_3
  simp [unit_conjugate] at this
  first
  | simpa using this.symm
  | simpa using this
  | (simp only [Pi.zero_apply, Pi.sub_apply]; linarith)

theorem continuous_on_from_family_membership (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (non_splitting_chain : ∀ i, (fun y => θ y i) ∈ D.tempered_analytic_functions) :
    ContinuousOn θ D.X := by
  have co_intertwining : ContinuousOn (D.co D.y₀) D.X := fun y hy =>
    (almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions.analytic_at_coe_map almost_complex_lattice_automorphic.L.lie_algebra_property_instance almost_complex_lattice_automorphic.L.lie_instance almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace hy).continuousAt.continuousWithinAt
  refine continuousOn_pi.2 fun i => ?_
  obtain ⟨⟨φ, hφ, phi_decomposition⟩, -⟩ := non_splitting_chain i
  exact (hφ.continuousOn.comp co_intertwining (Set.mapsTo_image _ _)).congr fun y hy => phi_decomposition y hy


theorem support_nonzero_under_aeval_preservation {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {C : D.galois_descent_data_approximation_admissibility} {M : ℕ} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex}
    (h_identity_fixes_period : One D 𝔱) (hM : 0 < M) (h3 : 3 ∣ M) (hIs : Is o 1 C M m) (w : m.κ → ℂ) (hw0 : w ≠ 0)
    (hwr : ∀ P : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval w P = 0) :
    ∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0 := by
  classical
  let I := RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] T.R)
  haveI : I.IsPrime := RingHom.ker_isPrime _
  haveI : IsDomain (MvPolynomial m.κ algebraic_closure_Q_in_C ⧸ I) := Ideal.Quotient.isDomain I
  let z' : m.κ → MvPolynomial m.κ algebraic_closure_Q_in_C ⧸ I := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  have main_conjunction_third_group_holds : ∀ P, MvPolynomial.aeval z' P = Ideal.Quotient.mk I P := fun P => by
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := algebraic_closure_Q_in_C) (MvPolynomial.X (σ := m.κ) (R := algebraic_closure_Q_in_C))
      (Ideal.Quotient.mkₐ algebraic_closure_Q_in_C I)) P
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply] at this
    exact this.symm
  have hz' : Algebra.adjoin algebraic_closure_Q_in_C (Set.range z') = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
    intro a _
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, main_conjunction_third_group_holds P⟩
  have existence_of_differentiable_determinant_function : ∀ P ∈ I, (MvPolynomial.aeval w : MvPolynomial m.κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] ℂ) P = 0 := fun P hP => hwr P hP
  let φ₀ : (MvPolynomial m.κ algebraic_closure_Q_in_C ⧸ I) →ₐ[algebraic_closure_Q_in_C] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval w) existence_of_differentiable_determinant_function
  have hφ₀ : ∀ i, φ₀ (z' i) = w i := fun i => by
    show (MvPolynomial.aeval w) (MvPolynomial.X i) = w i
    exact MvPolynomial.aeval_X _ _
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (x : T.X) (P : MvPolynomial m.κ algebraic_closure_Q_in_C), T.ev x (MvPolynomial.aeval m.z P) =
      MvPolynomial.aeval (fun i => T.ev x (m.z i)) P := fun x P =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (R := algebraic_closure_Q_in_C) m.z (T.ev x)) P
  have h_nat_degree_bound_3 : ∀ (u : m.κ → ℂ) (c : m.κ →₀ ℕ), MvPolynomial.aeval u (MvPolynomial.monomial c (1 : algebraic_closure_Q_in_C)) =
      c.prod fun i k => u i ^ k := fun u c => by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
  obtain ⟨x₀, -⟩ : ∃ x : T.X, o.pr x = D.y₀ := by
    have : D.y₀ ∈ Set.range o.pr := o.im.1 ▸ almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace
    exact this
  obtain ⟨c₀, c_exists_2, hc₀⟩ := ((m.special_mu_set _).1 ⟨x₀, rfl⟩).1
  let g : MvPolynomial m.κ algebraic_closure_Q_in_C ⧸ I := Ideal.Quotient.mk I (MvPolynomial.monomial c₀ 1)
  have hg : g ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.monomial c₀ (1 : algebraic_closure_Q_in_C) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 h0
    rw [RingHom.mem_ker] at h1
    have h2 := congrArg (T.ev x₀) h1
    rw [map_zero] at h2
    change T.ev x₀ (MvPolynomial.aeval m.z _) = 0 at h2
    rw [homogeneous_form_eval_diophantine_approximation_main_2, h_nat_degree_bound_3] at h2
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hc₀ i hi)) h2
  have reduce_polynomial_identity_to_S : ∀ n : ℕ, ∃ x : T.X, ∀ i, ‖T.ev x (m.z i) - w i‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨φ, hφg, hφ⟩ := approximate_algebra_hom_preserving_nonzero z' hz' φ₀ g hg (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    have aeval_commutes_phi : ∀ P, φ (Ideal.Quotient.mk I P) = MvPolynomial.aeval (fun i => φ (z' i)) P := fun P => by
      rw [← main_conjunction_third_group_holds, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hrel : ∀ P : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval m.z P = 0 →
        MvPolynomial.aeval (fun i => φ (z' i)) P = 0 := fun P hP => by
      rw [← aeval_commutes_phi, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]
    have hc : ∀ i ∈ c₀.support, φ (z' i) ≠ 0 := by
      have : φ g ≠ 0 := hφg
      change φ (Ideal.Quotient.mk I _) ≠ 0 at this
      rw [aeval_commutes_phi, h_nat_degree_bound_3] at this
      exact fun i hi h => (Finsupp.prod_ne_zero_iff.1 this i hi) (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x, hx⟩ := (m.special_mu_set _).2 ⟨⟨c₀, c_exists_2, hc⟩, hrel⟩
    refine ⟨x, fun i => ?_⟩
    have := hφ i
    rw [hφ₀] at this
    rwa [show T.ev x (m.z i) = φ (z' i) from (congrFun hx i).symm]
  choose x hx using reduce_polynomial_identity_to_S
  obtain ⟨a, e, h_monomial, -, -⟩ := hIs.deriv_coefficient_vanishing
  have h_exists_base := (C.base M hM h3).1
  obtain ⟨𝒞, h_cover_3, h_cover_prop_2, -⟩ := h_exists_base.low
  let units_subgroup := ⋃ c ∈ 𝒞, c.K
  have k_subset_k' : IsCompact units_subgroup := h_cover_3.isCompact_biUnion fun c _ => c.annihilator_is_zero.1
  have hKX : units_subgroup ⊆ D.X := Set.iUnion₂_subset fun c _ => c.annihilator_is_zero.2
  have pred_trace : ∀ y : vec_2 D.n ℝ, matrix_degree_bounded.transpose_2 (1 : Matrix (Fin D.n) (Fin D.n) ℚ) y = y := fun y => by simp [matrix_degree_bounded.transpose_2]
  let product_map : (Fin (C.r M) → ℂ) → m.κ → ℂ := fun t i => ∏ j, t (e i j)
  have hVc : Continuous product_map := continuous_pi fun i => continuous_finset_prod _ fun j _ => continuous_apply _
  have hrep : ∀ x : T.X, ∃ k ∈ units_subgroup, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * product_map (C.θ M k) i := by
    intro x
    obtain ⟨s, hs⟩ := h_monomial x
    have hpx : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
    obtain ⟨γ, hγ, c, hc, hcs⟩ := h_cover_prop_2 _ hpx
    have hk : multiplicative_action_instance γ (o.pr x) ∈ c.K := zero_m_implies_set_subset_K c (trivial_tower_implies_zero_m h_identity_fixes_period.2 c) hcs
    have k_le_x_pow_nine : multiplicative_action_instance γ (o.pr x) ∈ D.X := c.annihilator_is_zero.2 hk
    obtain ⟨l, h_last_bound_4, hl⟩ := (h_exists_base.sep _ hpx _ k_le_x_pow_nine).2 ⟨γ, hγ, rfl⟩
    refine ⟨_, Set.mem_biUnion hc hk, s * (l⁻¹) ^ (a + 1), fun i => ?_⟩
    rw [hs i, pred_trace, hl]
    simp only [product_map, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [inv_pow]
    field_simp
  choose k hk s hs using hrep
  obtain ⟨global_lift_condition, homomorphism_lift_via_surjection, σ, hσ, hlim⟩ := k_subset_k'.tendsto_subseq fun n => hk (x n)
  have h_continuous_theta := continuous_on_from_family_membership D (C.θ M) h_exists_base.jet_implies
  have theta_tendsto : Filter.Tendsto (fun n => C.θ M (k (x (σ n)))) Filter.atTop (nhds (C.θ M global_lift_condition)) :=
    (h_continuous_theta global_lift_condition (hKX homomorphism_lift_via_surjection)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun n => hKX (hk _)⟩)
  have h_weight_bound_10 : Filter.Tendsto (fun n => product_map (C.θ M (k (x (σ n))))) Filter.atTop (nhds (product_map (C.θ M global_lift_condition))) :=
    (hVc.tendsto _).comp theta_tendsto
  obtain ⟨xs, hxs⟩ : ∃ xs, o.pr xs = global_lift_condition := by
    have : global_lift_condition ∈ Set.range o.pr := o.im.1 ▸ hKX homomorphism_lift_via_surjection
    exact this
  obtain ⟨at_5, hss⟩ := h_monomial xs
  rw [pred_trace, hxs] at hss
  obtain ⟨cs, h_cs, hcs⟩ := ((m.special_mu_set _).1 ⟨xs, rfl⟩).1
  obtain ⟨i₁, hi₁⟩ : cs.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have := (m.degree_eq_e.2 cs h_cs)
    rw [h0] at this
    simp at this
    exact m.degree_eq_e.1.ne this
  have h_tau_nonzero : at_5 ≠ 0 := fun h0 => hcs i₁ hi₁ (by rw [hss i₁, h0, zero_mul])
  have hV1 : product_map (C.θ M global_lift_condition) i₁ ≠ 0 := fun h0 => hcs i₁ hi₁ (by rw [hss i₁]; simp only [product_map] at h0 ⊢; rw [h0, mul_zero])
  have h_j_bound_2 : Filter.Tendsto (fun n : ℕ => 1 / ((σ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have : (n : ℝ) ≤ σ n := by exact_mod_cast hσ.id_le n
    gcongr
  have h_tendsto_ev : ∀ i, Filter.Tendsto (fun n => T.ev (x (σ n)) (m.z i)) Filter.atTop (nhds (w i)) := fun i =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => (hx (σ n) i).le) h_j_bound_2)
  have v_continuous_on : ∀ i, Filter.Tendsto (fun n => product_map (C.θ M (k (x (σ n)))) i) Filter.atTop (nhds (product_map (C.θ M global_lift_condition) i)) :=
    fun i => ((continuous_apply i).tendsto _).comp h_weight_bound_10
  have y_exists : Filter.Tendsto (fun n => s (x (σ n))) Filter.atTop
      (nhds (w i₁ / product_map (C.θ M global_lift_condition) i₁)) := by
    refine ((h_tendsto_ev i₁).div (v_continuous_on i₁) hV1).congr' ?_
    filter_upwards [(v_continuous_on i₁).eventually_ne hV1] with n hn
    simp only [Pi.div_apply]
    rw [hs (x (σ n)) i₁]
    field_simp
  have hw : ∀ i, w i = w i₁ / product_map (C.θ M global_lift_condition) i₁ * product_map (C.θ M global_lift_condition) i := fun i => by
    have h1 : Filter.Tendsto (fun n => T.ev (x (σ n)) (m.z i)) Filter.atTop
        (nhds (w i₁ / product_map (C.θ M global_lift_condition) i₁ * product_map (C.θ M global_lift_condition) i)) := by
      have : (fun n => T.ev (x (σ n)) (m.z i)) = fun n => s (x (σ n)) * product_map (C.θ M (k (x (σ n)))) i :=
        funext fun n => hs _ i
      rw [this]
      exact y_exists.mul (v_continuous_on i)
    exact tendsto_nhds_unique (h_tendsto_ev i) h1
  set ŝ := w i₁ / product_map (C.θ M global_lift_condition) i₁
  have h_s_ne_zero : ŝ ≠ 0 := by
    intro h0
    apply hw0
    funext i
    rw [hw i, h0, zero_mul, Pi.zero_apply]
  refine ⟨cs, h_cs, fun i hi => ?_⟩
  rw [hw i]
  refine mul_ne_zero h_s_ne_zero fun h0 => hcs i hi ?_
  rw [hss i]
  simp only [product_map] at h0 ⊢
  rw [h0, mul_zero]

theorem jordan_decomposition_limit_assertion : m_def_2 := by
  intro D 𝔱 ρ C M T o m h_identity_fixes_period hM h3 hIs
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ algebraic_closure_Q_in_C), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] T.R) := by
    intro i
    refine variable_power_modulo_ideal _ m.χ (fun w hw h_nat_degree_bound_3 => ?_) i
    by_contra hw0
    obtain ⟨c, hc, h_aeval_eq_submodule⟩ := support_nonzero_under_aeval_preservation h_identity_fixes_period hM h3 hIs w hw0 fun P hP => hw P hP
    have := h_nat_degree_bound_3 c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (h_aeval_eq_submodule i hi)) this
  choose N b hb using hns
  have halg : ∀ q : algebraic_closure_Q_in_C, IsAlgebraic ℚ (q : ℂ) := fun q => by
    first
    | exact mem_algebraicClosure_iff'.1 q.2
    | exact mem_algebraicClosure_iff.1 q.2
    | exact (mem_algebraicClosure_iff'.1 q.2).isAlgebraic
    | exact (mem_algebraicClosure_iff.1 q.2).isAlgebraic
  choose h_witness_101 h_log_le_transfer hq using fun q : algebraic_closure_Q_in_C => algebraic_integer_in_valuation_rings (q : ℂ) (halg q)
  let S : Finset algebraic_closure_Q_in_C := Finset.univ.biUnion fun i => m.χ.biUnion fun c => (b i c).support.image fun μ => (b i c).coeff μ
  refine ⟨∏ q ∈ S, h_witness_101 q, Finset.prod_pos fun q _ => h_log_le_transfer q, fun p hp h_prime_contains V hV => ?_⟩
  have hS : ∀ q ∈ S, (q : ℂ) ∈ V := fun q q_in_set =>
    hq q p hp (fun h => h_prime_contains (dvd_trans h (Finset.dvd_prod_of_mem _ q_in_set))) V hV
  have mem_adjoin : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A V ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A V ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A V ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    refine ⟨hS _ ?_, by simp⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ hμ⟩⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), mem_adjoin i c hc⟩ : m.A V ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
