module
public import Proofs.adjoin_integral_degree
public import Proofs.poly_degree_bound
public import Proofs.integrality_valuation_trace

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]
variable {x y : L} {G : k[X][Y]}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem abs_value_of_polynomial_eval {P : place_type_measure_minkowski_constructions k L} (hx : 1 < P.1 x) {q : k[X]} (hq : q ≠ 0) :
    P.1 (aeval x q) = P.1 x ^ q.natDegree := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hc : ∀ i, P.1 (algebraMap k L (q.coeff i)) ≤ 1 := fun i => by
    rcases eq_or_ne (q.coeff i) 0 with h | h
    · simp [h]
    · rw [P.2.2 _ h]
  have htop :
      P.1 (aeval x (monomial q.natDegree (q.coeff q.natDegree))) = P.1 x ^ q.natDegree := by
    rw [aeval_monomial, map_mul, map_pow, ← leadingCoeff, P.2.2 _ (leadingCoeff_ne_zero.2 hq),
      one_mul]
  rw [P.v_as_polynomial_in_V hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  conv_lhs => rw [q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [aeval_monomial, map_mul, map_pow]
  calc _ ≤ 1 * P.1 x ^ i := by gcongr; exact hc i
    _ < _ := by
      rw [one_mul, P.v_as_polynomial_in_V hx0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp,
        nsmul_eq_mul, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hx

theorem existence_of_bivariate_polynomial (hx : dual_separation_condition k x) (htop : adjoin k {x, y} = ⊤)
    (hy : y ∈ bounded_element_submodule (monomial_weight k x)⁻) : ∃ G : k[X][Y], transcendental_pair_structure x y G ∧ poly_degree_le G.natDegree G := by
  have hxt := hx.1
  have hx0 : x ≠ 0 := by rintro rfl; exact hxt isAlgebraic_zero
  have := transcendental_finite_dimensional_valuation_derivation_degree hxt
  have hneg : ∀ P : place_type_measure_minkowski_constructions k L, (monomial_weight k x)⁻ P = max (-P.valuation_log_val x) 0 := fun P => by
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, valuation_of_element]
  have add_order_eq_n : ∀ P : place_type_measure_minkowski_constructions k L, min (P.valuation_log_val x) 0 ≤ P.valuation_log_val y := fun P => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [place_type_measure_minkowski_constructions.valuation_log_val]
    · have := (mem_bounded_iff_valuation_lower_bound hy0).1 hy P
      rw [hneg] at this
      omega
  have hinv : ∀ P : place_type_measure_minkowski_constructions k L, P.valuation_log_val x⁻¹ = -P.valuation_log_val x := fun P => by
    simpa using P.valuation_pow_additive_valuation_derivation_degree x (-1)
  have hyi : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  choose q hq using minpoly_coeff_in_ring hx y fun P h => by have := add_order_eq_n P; omega
  obtain ⟨G, hGf, h_gap_strict, measurable_g⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨q i, (hq i).symm⟩) (minpoly.monic hyi)
  have h_nf_bounds : k⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective k (by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]; exact htop)
  have hP : transcendental_pair_structure x y G :=
    ⟨hxt, measurable_g, by rw [← aeval_aeval_map_compat, hGf]; exact minpoly.aeval k⟮x⟯ y, htop,
      by rw [h_gap_strict, ← IntermediateField.adjoin.finrank hyi, h_nf_bounds, finrank_top']⟩
  refine ⟨G, hP, ?_⟩
  have hK : k⟮x⁻¹⟯ = k⟮x⟯ :=
    le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))
  have height_one_spectrum_of_maximal : dual_separation_condition k x⁻¹ := ⟨fun h => hxt (IsAlgebraic.inv_iff.1 h), by rw [hK]; exact hx.2⟩
  choose r hr using minpoly_coeff_in_ring height_one_spectrum_of_maximal (y / x) fun P h => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [place_type_measure_minkowski_constructions.valuation_log_val]
    · rw [div_eq_mul_inv, P.valuation_mul_brunn_minkowski_lattice hy0 (inv_ne_zero hx0)]
      have := add_order_eq_n P; have := hinv P; omega
  have h_convolution_2 : ∀ i, algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ (y / x)).coeff i) = aeval x⁻¹ (r i) :=
      fun i => by
    have e := congrArg
      (fun E : IntermediateField k L => ((minpoly E (y / x)).map (algebraMap E L)).coeff i) hK
    simp only [coeff_map] at e
    rw [← e, hr, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hzi : IsIntegral k⟮x⟯ (y / x) := Algebra.IsIntegral.isIntegral _
  have hg : algebraMap k⟮x⟯ L (AdjoinSimple.gen k x) = x := AdjoinSimple.algebraMap_gen k x
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (minpoly k⟮x⟯ (y / x)).scaleRoots (AdjoinSimple.gen k x) = minpoly k⟮x⟯ y := by
    refine minpoly.unique k⟮x⟯ y ((monic_scaleRoots_iff _).2 (minpoly.monic hzi)) ?_
      fun p hp hp0 => ?_
    · have := scaleRoots_aeval_eq_zero (r := AdjoinSimple.gen k x) (minpoly.aeval k⟮x⟯ (y / x))
      rwa [hg, mul_div_cancel₀ y hx0] at this
    · rw [degree_scaleRoots]
      refine (minpoly.min k⟮x⟯ (y / x)
        ((monic_scaleRoots_iff (AdjoinSimple.gen k x)⁻¹).2 hp) ?_).trans (degree_scaleRoots p).le
      have := scaleRoots_aeval_eq_zero (r := (AdjoinSimple.gen k x)⁻¹) hp0
      rwa [map_inv₀, hg, inv_mul_eq_div] at this
  have hcoeff : ∀ j, aeval x (G.coeff j) = aeval x⁻¹ (r j) * x ^ (G.natDegree - j) := fun j => by
    have e := congrArg (fun p => algebraMap k⟮x⟯ L (p.coeff j)) eval2_homogeneous_scaling_compatible_embedding_lifting
    simp only [coeff_scaleRoots, map_mul, map_pow, h_convolution_2, hg] at e
    have hn : G.natDegree = (minpoly k⟮x⟯ (y / x)).natDegree := by
      rw [h_gap_strict, ← eval2_homogeneous_scaling_compatible_embedding_lifting, natDegree_scaleRoots]
    rw [hn, e, ← hGf, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      hg]
  obtain ⟨P, hP1⟩ : ∃ P : place_type_measure_minkowski_constructions k L, 1 < P.1 x := by
    by_contra! h
    have h0 : (monomial_weight k x)⁻ = 0 := Finsupp.ext fun P => by
      have := (P.valuation_le_one_implies_int_val_nonneg x).2 (h P)
      rw [hneg]; simp; omega
    have := transcendental_negative_degree hxt
    rw [h0] at this
    simp at this
    exact (Module.finrank_pos (R := k⟮x⟯) (M := L)).ne' (by exact_mod_cast this.symm)
  intro i j hij
  have hj0 : G.coeff j ≠ 0 := fun h => hij (by simp [h])
  have hjn : j ≤ G.natDegree := le_natDegree_of_ne_zero hj0
  have hi := le_natDegree_of_ne_zero hij
  have height_eq_one_when_in_ring : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hP1.le
  have boolean_component_weight := abs_value_of_polynomial_eval hP1 hj0
  rw [hcoeff, map_mul, map_pow] at boolean_component_weight
  have hle : P.1 x ^ (G.coeff j).natDegree ≤ P.1 x ^ (G.natDegree - j) := by
    rw [← boolean_component_weight]
    calc _ ≤ 1 * P.1 x ^ (G.natDegree - j) := by
          gcongr
          simpa using valuation_le_one_on_aevalAeval P height_eq_one_when_in_ring height_eq_one_when_in_ring (C (r j))
      _ = _ := one_mul _
  rw [P.v_as_polynomial_in_V hx0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
    nsmul_eq_mul, nsmul_eq_mul] at hle
  rw [P.v_as_polynomial_in_V hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hP1
  have := le_of_mul_le_mul_right hle hP1
  omega

theorem aeval_preserves_valuation_ball (hx : x ≠ 0) (hy : y ∈ bounded_element_submodule (monomial_weight k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : poly_degree_le m q) : aevalAeval x y q ∈ bounded_element_submodule ((m : ℤ) • (monomial_weight k x)⁻) := by
  have hD : 0 ≤ (monomial_weight k x)⁻ := negPart_nonneg _
  have h1 : x ∈ bounded_element_submodule (monomial_weight k x)⁻ := (mem_divisor_module_iff hx).2 (by
    rw [← sub_eq_iff_eq_add.1 (posPart_sub_negPart (monomial_weight k x))]; exact posPart_nonneg _)
  rw [hq.aevalAeval_eq_homogeneous, poly_homogeneous_eval]
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [one_pow, mul_one, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (valuation_set_monotone_valuation_derivation_degree ?_ (valuation_set_mul_closed_valuation_derivation_degree (power_in_scaled_divisor_module h1 i) (power_in_scaled_divisor_module hy j)))
  rw [← add_nsmul, natCast_zsmul]
  exact nsmul_le_nsmul_left hD (by omega)

theorem monic_root_in_valuation_ball (hx : x ≠ 0) (hG : G.Monic) (hd : poly_degree_le G.natDegree G)
    (h0 : aevalAeval x y G = 0) : y ∈ bounded_element_submodule (monomial_weight k x)⁻ := by
  refine mem_bounded_iff_valuation_bound.2 fun P => ?_
  by_contra hlt
  rw [not_le] at hlt
  set n := G.natDegree
  have hy0 : y ≠ 0 := by rintro rfl; simp at hlt
  rw [P.v_as_polynomial_in_V hy0] at hlt
  have key : ∀ j < n, P.1 (aeval x (G.coeff j) * y ^ j) < P.1 (y ^ n) := by
    intro j hj
    have hc := mem_bounded_iff_valuation_bound.1 (aeval_preserves_valuation_ball (y := 0) hx (zero_mem _)
      (C_degree_bound (hd.coeff_natDegree_bound_linear_recurrence_and_polynomial_bounds j))) P
    rw [aevalAeval_C, Finsupp.smul_apply, smul_eq_mul] at hc
    rw [WithZero.exp_lt_exp] at hlt
    rw [map_mul, map_pow, map_pow, P.v_as_polynomial_in_V hy0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
    calc _ ≤ WithZero.exp (((n - j : ℕ) : ℤ) * (monomial_weight k x)⁻ P) * WithZero.exp (j • -P.valuation_log_val y) := by
          gcongr
      _ < _ := ?_
    rw [← WithZero.exp_add, WithZero.exp_lt_exp, nsmul_eq_mul, nsmul_eq_mul]
    have : (0 : ℤ) < ((n - j : ℕ) : ℤ) := by omega
    push_cast [hj.le] at this ⊢
    nlinarith
  have hsum : aevalAeval x y G = (∑ j ∈ Finset.range n, aeval x (G.coeff j) * y ^ j) + y ^ n := by
    conv_lhs => rw [G.as_sum_range' (n + 1) (Nat.lt_succ_self n)]
    simp only [map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rw [Finset.sum_range_succ, hG.coeff_natDegree, map_one, one_mul]
  have kernel_nonzero : P.1 (y ^ n) ≠ 0 := by simp [hy0]
  rw [hsum] at h0
  have := Valuation.map_add_eq_of_lt_left P.1
    (Valuation.map_sum_lt P.1 kernel_nonzero fun j hj => key j (Finset.mem_range.1 hj))
  rw [add_comm, h0, map_zero] at this
  exact kernel_nonzero this.symm

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

