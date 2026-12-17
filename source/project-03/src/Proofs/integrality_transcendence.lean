import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

namespace integrality_and_transcendence

open Polynomial

theorem tail_polynomial_value_is_integral {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] (g : R[X]) (x : Ω)
    (hx : x ≠ 0) (hg : aeval x g = 0) (j : ℕ) :
    IsIntegral R (∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j < ·),
      algebraMap R Ω (g.coeff i) * x ^ (i - j)) := by
  set n := g.natDegree with hn
  set Y := ∑ i ∈ (Finset.range (n + 1)).filter (j < ·), algebraMap R Ω (g.coeff i) * x ^ (i - j)
    with hY
  let N : Submodule R Ω := Submodule.span R (Set.range fun m : Fin (n + 1) => x ^ (m : ℕ))
  have hmem : ∀ (a : R) (e : ℕ), e ≤ n → algebraMap R Ω a * x ^ e ∈ N := by
    intro a e he
    rw [← Algebra.smul_def]
    exact N.smul_mem a (Submodule.subset_span ⟨⟨e, Nat.lt_succ_of_le he⟩, rfl⟩)
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) Y ?_
  · intro h
    have h1 : (1 : Ω) ∈ N := by simpa using hmem 1 0 (Nat.zero_le _)
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro v boolean_component_weight
    induction boolean_component_weight using Submodule.span_induction with
    | mem v boolean_component_weight =>
      obtain ⟨m, rfl⟩ := boolean_component_weight
      simp only [smul_eq_mul]
      have hmn : (m : ℕ) ≤ n := Nat.lt_succ_iff.mp m.isLt
      by_cases hm : j ≤ (m : ℕ)
      · set kth_power_subalgebra_galois_action := ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ j < i),
          algebraMap R Ω (g.coeff i) * x ^ (i + m - j) with hS2
        have key : x ^ j * (Y * x ^ (m : ℕ)) + x ^ j * kth_power_subalgebra_galois_action = x ^ (m : ℕ) * aeval x g := by
          rw [aeval_eq_sum_range, ← hn, Finset.mul_sum, hY, Finset.sum_mul, Finset.mul_sum,
            Finset.mul_sum,
            ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => j < i)]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hji : j < i := (Finset.mem_filter.mp hi).2
            rw [Algebra.smul_def,
              show x ^ i = x ^ j * x ^ (i - j) by rw [← pow_add, Nat.add_sub_cancel' hji.le]]
            ring
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Algebra.smul_def,
              show x ^ (i + m - j) = x ^ i * x ^ (m : ℕ) / x ^ j by
                rw [← pow_add, eq_div_iff (pow_ne_zero _ hx), ← pow_add]; congr 1; omega]
            field_simp
        rw [hg, mul_zero, ← mul_add, mul_eq_zero] at key
        have eval_option_bound : Y * x ^ (m : ℕ) = -kth_power_subalgebra_galois_action :=
          eq_neg_of_add_eq_zero_left (key.resolve_left (pow_ne_zero _ hx))
        rw [eval_option_bound]
        refine N.neg_mem (N.sum_mem fun i hi => hmem _ _ ?_)
        have := (Finset.mem_filter.mp hi).2
        omega
      · rw [hY, Finset.sum_mul]
        refine N.sum_mem fun i hi => ?_
        have hi' := Finset.mem_filter.mp hi
        have opaque_X_property_from_group_data : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'.1)
        rw [mul_assoc, ← pow_add]
        exact hmem _ _ (by omega)
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact N.add_mem ha hb
    | smul r a _ ha => rw [smul_comm]; exact N.smul_mem r ha


variable {k : Type} [Field k]

theorem tail_polynomial_factorization {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] (g : R[X]) (x : Ω) (m : ℕ)
    (hm : m + 1 ≤ g.natDegree) :
    ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m < ·),
        algebraMap R Ω (g.coeff i) * x ^ (i - m) =
      x * (algebraMap R Ω (g.coeff (m + 1)) +
        ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m + 1 < ·),
          algebraMap R Ω (g.coeff i) * x ^ (i - (m + 1))) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (g.natDegree + 1)).filter (m < ·))
    (fun i => m + 1 < i), Finset.filter_filter, mul_add, Finset.mul_sum, add_comm]
  congr 1
  · have h : ((Finset.range (g.natDegree + 1)).filter (m < ·)).filter (fun i => ¬ m + 1 < i) =
        {m + 1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [h, Finset.sum_singleton, Nat.add_sub_cancel_left, pow_one, mul_comm]
  · refine Finset.sum_congr (by
      ext i; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by omega, h.2⟩⟩) fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [show i - m = (i - (m + 1)) + 1 by omega, pow_succ]
    ring

theorem integral_over_maximal_ideal (u : integral_span k) (P : Ideal (padic_integral_closure u)) [P.IsMaximal]
    (x : padic_integral_closure u) : IsIntegral k (Ideal.Quotient.mk P x) := by
  let p := P.under (Algebra.adjoin k {u})
  have : p.IsMaximal := inferInstance
  let _ : Field (Algebra.adjoin k {u} ⧸ p) := Ideal.Quotient.field p
  have : Algebra.FiniteType k (Algebra.adjoin k {u}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton u)
  have : Algebra.FiniteType k (Algebra.adjoin k {u} ⧸ p) := inferInstance
  have : Module.Finite k (Algebra.adjoin k {u} ⧸ p) :=
    finite_of_finite_type_of_isJacobsonRing k _
  have : Algebra.IsIntegral k (Algebra.adjoin k {u} ⧸ p) := Algebra.IsIntegral.of_finite k _
  have : Algebra.IsIntegral k (padic_integral_closure u ⧸ P) :=
    Algebra.IsIntegral.trans (Algebra.adjoin k {u} ⧸ p)
  exact Algebra.IsIntegral.isIntegral _

theorem approximation_by_algebraic_element_integrality_and_transcendence (u : integral_span k) (P : Ideal (padic_integral_closure u)) [hP : P.IsMaximal]
    (x : padic_integral_closure u) : ∃ c : padic_integral_closure u, IsAlgebraic k c.1 ∧ x - c ∈ P := by
  have hint := integral_over_maximal_ideal u P x
  set f := minpoly k (Ideal.Quotient.mk P x) with hf
  have hfm : f.Monic := minpoly.monic hint
  have hfP : aeval x f ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, ← aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    exact minpoly.aeval k _
  set g := f.map (algebraMap k (integral_span k)) with hg
  have hgm : g.Monic := hfm.map _
  have bounded_integral_power_and_root : ∀ c ∈ g.roots, IsAlgebraic k c ∧ c ∈ padic_integral_closure u := by
    intro c hc
    have hc0 : aeval c f = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hgm.ne_zero).mp hc
    have halg : IsAlgebraic k c := ⟨f, hfm.ne_zero, hc0⟩
    exact ⟨halg, (isAlgebraic_iff_isIntegral.mp halg).tower_top⟩
  have heval : (aeval x f : integral_span k) = (g.roots.map (fun c => x.1 - c)).prod := by
    have h1 : (aeval x f : integral_span k) = aeval x.1 f :=
      (aeval_algHom_apply (IsScalarTower.toAlgHom k (padic_integral_closure u) (integral_span k)) x f).symm
    rw [h1, aeval_def, ← eval_map, ← hg, (IsAlgClosed.splits g).eval_eq_prod_roots,
      hgm.leadingCoeff, one_mul]
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  let L : Multiset (padic_integral_closure u) :=
    g.roots.attach.map (fun c => x - ⟨c.1, (bounded_integral_power_and_root c.1 c.2).2⟩)
  have H_product_rule : L.prod = aeval x f := by
    apply Subtype.ext
    rw [heval]
    have := map_multiset_prod (padic_integral_closure u).val L
    simp only [Subalgebra.coe_val] at this
    rw [this, Multiset.map_map]
    show (g.roots.attach.map (fun c => x.1 - c.1)).prod = _
    rw [Multiset.attach_map_val' _ (fun c => x.1 - c)]
  obtain ⟨y, hyL, h_y_exists_3⟩ := (hP.isPrime.multiset_prod_mem_iff_exists_mem L).mp (H_product_rule ▸ hfP)
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hyL
  exact kernel_nonzero _ (bounded_integral_power_and_root c.1 c.2).1 h_y_exists_3

theorem transcendental_of_generator_or_inverse (u : integral_span k) (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹) :
    Transcendental k u := by
  have ht : Transcendental k (block_to_move k) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) (integral_span k)).injective).mpr
      RatFunc.transcendental_X
  rcases hu with rfl | rfl
  · exact ht
  · exact fun h => ht (IsAlgebraic.inv_iff.mp h)

theorem rational_function_in_adjoin (u : integral_span k) (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹) (z : RatFunc k) :
    algebraMap (RatFunc k) (integral_span k) z ∈ IntermediateField.adjoin k {u} := by
  have ht : block_to_move k ∈ IntermediateField.adjoin k {u} := by
    rcases hu with rfl | rfl
    · exact IntermediateField.mem_adjoin_simple_self k _
    · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k (block_to_move k)⁻¹)
  have coefficients_realizable_as_mvpolynomials : ∀ q : k[X], algebraMap (RatFunc k) (integral_span k) (algebraMap k[X] (RatFunc k) q) ∈
      IntermediateField.adjoin k {u} := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
      refine mul_mem ?_ (pow_mem ht n)
      rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ a
  rw [← RatFunc.num_div_denom z, map_div₀]
  exact div_mem (coefficients_realizable_as_mvpolynomials _) (coefficients_realizable_as_mvpolynomials _)

open IntermediateField.algebraAdjoinAdjoin in
theorem adjoin_is_algebraic_over_K (u : integral_span k) (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹) (x : integral_span k) :
    IsAlgebraic (Algebra.adjoin k {u}) x := by
  let φ : RatFunc k →+* IntermediateField.adjoin k {u} :=
    (algebraMap (RatFunc k) (integral_span k)).codRestrict _ (rational_function_in_adjoin u hu)
  let _ : Algebra (RatFunc k) (IntermediateField.adjoin k {u}) := φ.toAlgebra
  have : IsScalarTower (RatFunc k) (IntermediateField.adjoin k {u}) (integral_span k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : IsAlgebraic (IntermediateField.adjoin k {u}) x :=
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).extendScalars φ.injective
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {u}) (IntermediateField.adjoin k {u})
    (integral_span k)).mpr hE

theorem ghost_is_polynomial_aeval (u : integral_span k) (hu : u = block_to_move k ∨ u = (block_to_move k)⁻¹) (P : Ideal (padic_integral_closure u))
    (hP : P.IsMaximal) (x : integral_span k) :
    ∃ g : (padic_integral_closure u)[X], aeval x g = 0 ∧ ∃ j, g.coeff j ∉ P := by
  classical
  let pi_pow_mem_A : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  let combined_map_first_component : k[X] →+* Algebra.adjoin k {u} := (aeval pi_pow_mem_A).toRingHom
  have psi_zero_eq : ∀ q, (combined_map_first_component q : integral_span k) = aeval u q := fun q => Polynomial.aeval_subalgebra_coe q _ _
  have hsurj : Function.Surjective combined_map_first_component := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, hq⟩ := ha
    exact ⟨q, Subtype.ext ((psi_zero_eq q).trans hq)⟩
  let ψ : k[X] →+* padic_integral_closure u := (algebraMap (Algebra.adjoin k {u}) (padic_integral_closure u)).comp combined_map_first_component
  have hψ : ∀ q, (ψ q : integral_span k) = aeval u q := psi_zero_eq
  obtain ⟨g_at_base, adjoin_algebraic, h_adjoin_algebraic⟩ := adjoin_is_algebraic_over_K u hu x
  obtain ⟨G, hG⟩ := Polynomial.map_surjective combined_map_first_component hsurj g_at_base
  have gz_nonzero : G ≠ 0 := by rintro rfl; exact adjoin_algebraic (by simp [← hG])
  have scaled_denominator_result : aeval x (G.map ψ) = 0 := by
    rw [← Polynomial.map_map, hG, aeval_def, eval₂_map]; exact h_adjoin_algebraic
  have hc : G.content ≠ 0 := fun h => gz_nonzero (Polynomial.content_eq_zero_iff.mp h)
  have h_witness_prop_2 : aeval x (G.primPart.map ψ) = 0 := by
    have h := scaled_denominator_result
    rw [Polynomial.eq_C_content_mul_primPart G, Polynomial.map_mul, Polynomial.map_C, aeval_mul,
      aeval_C] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    show (ψ G.content : integral_span k) ≠ 0
    rw [hψ]
    exact fun h0 => transcendental_of_generator_or_inverse u hu ⟨_, hc, h0⟩
  refine ⟨G.primPart.map ψ, h_witness_prop_2, ?_⟩
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  let p' := P.comap ψ
  have h_eval_zero_17 : ∀ j, G.primPart.coeff j ∈ p' := fun j => by
    have := cubic_diophantine_bound_for_helper_fn j; rwa [Polynomial.coeff_map] at this
  have h_p_ne_top : p' ≠ ⊤ := fun h => hP.ne_top (by
    rw [Ideal.eq_top_iff_one]
    have : (1 : k[X]) ∈ p' := h ▸ Submodule.mem_top
    simpa [p'] using this)
  have hdvd : Polynomial.C (Submodule.IsPrincipal.generator p') ∣ G.primPart :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun j =>
      (Submodule.IsPrincipal.mem_iff_generator_dvd p').mp (h_eval_zero_17 j)
  have hunit := Polynomial.isPrimitive_primPart G _ hdvd
  exact h_p_ne_top (Ideal.eq_top_of_isUnit_mem _ (Submodule.IsPrincipal.generator_mem p') hunit)

theorem existence_of_valuation_subring_integrality_and_transcendence (u : integral_span k) (P : Ideal (padic_integral_closure u)) (hP : P.IsMaximal)
    (coefficients_realizable_as_mvpolynomials : ∀ x : integral_span k, ∃ g : (padic_integral_closure u)[X], aeval x g = 0 ∧ ∃ j, g.coeff j ∉ P) :
    ∃ O : ValuationSubring (integral_span k), (∀ x, x ∈ O ↔ ∃ a b : padic_integral_closure u, b ∉ P ∧ x * b = a) ∧
      ∀ x : padic_integral_closure u, x.1 ∈ O.nonunits ↔ x ∈ P := by
  obtain ⟨O, comap_witness, h_prime_ideal⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (padic_integral_closure u).toSubring) (P : Ideal (padic_integral_closure u)) hP.ne_top
  set v := O.valuation with boolean_component_weight
  have hS : ∀ a : padic_integral_closure u, v a.1 ≤ 1 := fun a => (O.valuation_le_one_iff _).mpr (comap_witness a.2)
  have h_matrix_identity : ∀ a ∈ P, v a.1 < 1 := fun a ha => O.mem_nonunits_iff.mp (h_prime_ideal ⟨a, ha, rfl⟩)
  have hunit : ∀ a : padic_integral_closure u, a ∉ P → v a.1 = 1 := by
    intro a ha
    obtain ⟨b, c, hc, hbc⟩ := hP.exists_inv ha
    have h1 : v b.1 * v a.1 = 1 := by
      rw [← map_mul, show b.1 * a.1 = 1 - c.1 by
        rw [eq_sub_iff_add_eq]; exact congrArg Subtype.val hbc]
      exact Valuation.map_one_sub_of_lt _ (h_matrix_identity c hc)
    refine le_antisymm (hS a) (not_lt.mp fun hlt => ?_)
    have : v b.1 * v a.1 < 1 :=
      lt_of_le_of_lt (mul_le_mul_left (hS b) _) (by rwa [one_mul])
    exact this.ne h1
  have image_in_v : ∀ z : integral_span k, IsIntegral (padic_integral_closure u) z → z ∈ padic_integral_closure u := fun z hz =>
    isIntegral_trans z hz
  refine ⟨O, fun x => ⟨fun hx => ?_, ?_⟩, fun x => ⟨fun hx => ?_, fun hx => h_prime_ideal ⟨x, hx, rfl⟩⟩⟩
  rotate_left
  · rintro ⟨a, b, hb, hxb⟩
    have h := hS a
    rw [← hxb, map_mul, hunit b hb, mul_one] at h
    exact (O.valuation_le_one_iff x).mp h
  · by_contra hxP
    have := O.mem_nonunits_iff.mp hx
    rw [hunit x hxP] at this
    exact lt_irrefl _ this
  by_cases hx0 : x = 0
  · exact ⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp [hx0]⟩
  have hvx : v x ≤ 1 := (O.valuation_le_one_iff x).mpr hx
  obtain ⟨g_at_base, hg0, ring_int_embedding, hj0⟩ := coefficients_realizable_as_mvpolynomials x
  set g := X * g_at_base with hg
  have hgx : aeval x g = 0 := by simp [hg, hg0]
  have h_gj_eq_zero : g.coeff (ring_int_embedding + 1) ∉ P := by rwa [hg, coeff_X_mul]
  have h_coeff_zero_mem : g.coeff 0 ∈ P := by simp [hg]
  classical
  set n := g.natDegree with hn
  set J := (Finset.range (n + 1)).filter (fun i => g.coeff i ∉ P) with left_kernel_of_one_minus_eps
  have j_nonzero : J.Nonempty := ⟨ring_int_embedding + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_natDegree_of_ne_zero fun h => h_gj_eq_zero (h ▸ P.zero_mem))), h_gj_eq_zero⟩⟩
  have witness_exists := Finset.mem_filter.mp (J.max'_mem j_nonzero)
  have h_covering : ∀ i ∈ Finset.range (n + 1), J.max' j_nonzero < i → g.coeff i ∈ P := by
    intro i hi hji
    by_contra h
    exact (not_lt.mpr (J.le_max' i (Finset.mem_filter.mpr ⟨hi, h⟩))) hji
  have h_norm_quotient : J.max' j_nonzero ≠ 0 := fun h => witness_exists.2 (h ▸ h_coeff_zero_mem)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h_norm_quotient
  rw [hm] at witness_exists h_covering
  have hmn : m + 1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp witness_exists.1)
  let y : padic_integral_closure u := ⟨_, image_in_v _ (tail_polynomial_value_is_integral g x hx0 hgx (m + 1))⟩
  let t : padic_integral_closure u := ⟨_, image_in_v _ (tail_polynomial_value_is_integral g x hx0 hgx m)⟩
  have h_y_exists_3 : y ∈ P := by
    by_contra h_y_exists_3
    have h1 := hunit y h_y_exists_3
    have : v y.1 < 1 := by
      change v (∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m + 1 < ·),
        algebraMap (padic_integral_closure u) (integral_span k) (g.coeff i) * x ^ (i - (m + 1))) < 1
      refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
      have hi' := Finset.mem_filter.mp hi
      rw [map_mul, map_pow]
      calc v (algebraMap (padic_integral_closure u) (integral_span k) (g.coeff i)) * v x ^ (i - (m + 1))
          ≤ v (algebraMap (padic_integral_closure u) (integral_span k) (g.coeff i)) * 1 :=
            mul_le_mul_right (pow_le_one' hvx _) _
        _ < 1 := by
            rw [mul_one]
            exact h_matrix_identity _ (h_covering i hi'.1 (Nat.succ_eq_add_one m ▸ hi'.2))
    exact this.ne h1
  have h_poly_eval : g.coeff (m + 1) + y ∉ P := fun h => witness_exists.2 (by simpa using P.sub_mem h h_y_exists_3)
  refine ⟨t, g.coeff (m + 1) + y, h_poly_eval, ?_⟩
  show x * ((g.coeff (m + 1) : integral_span k) + y.1) = t.1
  exact (tail_polynomial_factorization g x m hmn).symm

end integrality_and_transcendence

theorem integrality_and_transcendence : valuation_ring_maximal_ideal_property := by
  intro k _ u P hu hP
  exact ⟨integrality_and_transcendence.approximation_by_algebraic_element_integrality_and_transcendence u P,
    integrality_and_transcendence.existence_of_valuation_subring_integrality_and_transcendence u P hP (integrality_and_transcendence.ghost_is_polynomial_aeval u hu P hP)⟩

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
