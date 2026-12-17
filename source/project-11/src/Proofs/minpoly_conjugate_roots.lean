import Proofs.integral_closure_height

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open Polynomial
variable {s : ℕ}

private theorem nat_le_pow_of_ge_two {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N :=
  calc (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ u ^ N := by gcongr

private theorem integral_conjugate_extension_number_field_height_closure {y a : algebraic_closure_rational_function s} (hy : IsIntegral (mv_polynomial_int s) y)
    (ha : aeval a (minpoly (mv_polynomial_int s) y) = 0) :
    ∃ φ : algebraic_closure_rational_function s ≃ₐ[fraction_ring_mv_poly_int s] algebraic_closure_rational_function s, φ y = a := by
  refine minpoly.exists_algEquiv_of_root' hy.tower_top.isAlgebraic ?_
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' (fraction_ring_mv_poly_int s) hy, aeval_map_algebraMap]

private theorem minpoly_roots_are_conjugates_number_field_height_closure (y : integral_closure_of_multivariate_polys s) :
    ∃ Z : Multiset (integral_closure_of_multivariate_polys s), (minpoly (mv_polynomial_int s) y).map poly_to_integral_closure_map = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (mv_polynomial_int s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : algebraic_closure_rational_function s ≃ₐ[fraction_ring_mv_poly_int s] algebraic_closure_rational_function s, φ (y : algebraic_closure_rational_function s) = (z : algebraic_closure_rational_function s) := by
  have h_c_exists : IsIntegral (mv_polynomial_int s) (y : algebraic_closure_rational_function s) := y.2
  have h_smooth_bound : minpoly (mv_polynomial_int s) (y : algebraic_closure_rational_function s) = minpoly (mv_polynomial_int s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (mv_polynomial_int s) (y : algebraic_closure_rational_function s)).Monic := minpoly.monic h_c_exists
  set p := (minpoly (mv_polynomial_int s) (y : algebraic_closure_rational_function s)).map (algebraMap (mv_polynomial_int s) (algebraic_closure_rational_function s)) with poly_map_exists
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have bounded_integral_power_and_root : ∀ a ∈ p.roots, aeval a (minpoly (mv_polynomial_int s) (y : algebraic_closure_rational_function s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, poly_map_exists, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (mv_polynomial_int s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact bounded_integral_power_and_root a ha⟩
  refine ⟨p.roots.attach.map fun a => ⟨a.1, hint a.1 a.2⟩, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (integral_closure_of_multivariate_polys s) (algebraic_closure_rational_function s)) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← h_smooth_bound, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqm.map _) hcard, ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  · rw [Multiset.card_map, Multiset.card_attach, hcard, poly_map_exists, hqm.natDegree_map, h_smooth_bound]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 hz
    exact integral_conjugate_extension_number_field_height_closure h_c_exists (bounded_integral_power_and_root a ha)

end multivariate_polynomial_homogeneous.number_field_height_closure

open Polynomial IntermediateField multivariate_polynomial_homogeneous.number_field_height_closure in
theorem multivariate_polynomial_homogeneous.number_field_height_closure.trivial_instance : multivariate_polynomial_homogeneous.number_field_height_closure.integral_height_implies_number_field_bounds := by
  intro main_structural_properties tensor_extension_with_matrix_compatibility C_times_X_plus_n2 b N s K _ y hy hX hN hH
  obtain ⟨Z, h_div_2, hZc, h_height_bound_7⟩ := minpoly_roots_are_conjugates_number_field_height_closure y
  set q := minpoly (mv_polynomial_int s) y with hq
  have h_c_exists : IsIntegral (mv_polynomial_int s) (y : algebraic_closure_rational_function s) := y.2
  have hqm : q.Monic := minpoly.monic (integralClosure.isIntegral y)
  have hF : minpoly (fraction_ring_mv_poly_int s) (y : algebraic_closure_rational_function s) = q.map (algebraMap (mv_polynomial_int s) (fraction_ring_mv_poly_int s)) := by
    rw [hq, ← minpoly.algebraMap_eq Subtype.val_injective y]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (fraction_ring_mv_poly_int s) h_c_exists
  have hK : minpoly (fraction_ring_mv_poly_int s) (⟨y, hy⟩ : K) = q.map (algebraMap (mv_polynomial_int s) (fraction_ring_mv_poly_int s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (algebraic_closure_rational_function s)).injective ⟨y, hy⟩).symm
  have y_hyp : IsIntegral (fraction_ring_mv_poly_int s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have total_coeff_degree : q.natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := fraction_ring_mv_poly_int s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have h_intro_var_12 : ∀ z ∈ Z, bounded_growth_embeddings C_times_X_plus_n2 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := h_height_bound_7 z hz
    have hint : IsIntegral (mv_polynomial_int s) (φ (y : algebraic_closure_rational_function s)) := hφ ▸ z.2
    have e : (⟨φ (y : algebraic_closure_rational_function s), hint⟩ : integral_closure_of_multivariate_polys s) = z := Subtype.ext hφ
    exact e ▸ (main_structural_properties s C_times_X_plus_n2 b b y y hX).2.2.2.2.2.2 φ hint hH
  have is_unit_preserved_under_ring_map : ∀ χ : integral_closure_of_multivariate_polys s →+* ℂ, (q.map poly_to_integral_closure_map).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [h_div_2, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp)
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ C_times_X_plus_n2 * r := fun r hr => by
    have : (2 : ℝ) ≤ C_times_X_plus_n2 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : integral_closure_of_multivariate_polys s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (poly_to_integral_closure_map (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((C_times_X_plus_n2 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact h_intro_var_12 z hz χ r hr hχ
  have hcoeff : ∀ k, bounded_growth_embeddings C_times_X_plus_n2 (N * b + N) (poly_to_integral_closure_map (q.coeff k)) := by
    intro k χ r hr hχ
    set P := ((Z.map χ).map fun w => X - C w).prod
    have h_divides : P.natDegree = q.natDegree := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hZc]
    have hu1 : 1 ≤ ((C_times_X_plus_n2 : ℝ) * r) ^ b := one_le_pow₀ (by linarith [hu r hr])
    have h := coeff_le_of_roots_le (f := RingHom.id ℂ) k (monic_multiset_prod_of_monic _ _
      fun w _ => monic_X_sub_C w) (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
      (by rw [Polynomial.map_id, roots_multiset_prod_X_sub_C]; exact hbound χ r hr hχ)
    rw [Polynomial.map_id, h_divides] at h
    rw [← coeff_map, ← coeff_map, is_unit_preserved_under_ring_map]
    calc ‖P.coeff k‖ ≤ (((C_times_X_plus_n2 : ℝ) * r) ^ b) ^ (q.natDegree - k) * q.natDegree.choose k := h
      _ ≤ (((C_times_X_plus_n2 : ℝ) * r) ^ b) ^ N * ((C_times_X_plus_n2 : ℝ) * r) ^ N := by
        refine mul_le_mul (pow_le_pow_right₀ hu1 ((Nat.sub_le _ _).trans total_coeff_degree)) ?_ (by positivity)
          (by positivity)
        calc (q.natDegree.choose k : ℝ) ≤ 2 ^ N := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos total_coeff_degree)
          _ ≤ ((C_times_X_plus_n2 : ℝ) * r) ^ N := by gcongr; exact hu r hr
      _ = ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b + N) := by rw [← pow_mul, ← pow_add, mul_comm b]
  refine ⟨⟨total_coeff_degree.trans ?_, fun k => ?_⟩, total_coeff_degree, ?_, ?_⟩
  · exact (Nat.le_add_left N (N * b)).trans (Nat.le_mul_of_pos_left _ s.succ_pos)
  · have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    exact e ▸ (tensor_extension_with_matrix_compatibility C_times_X_plus_n2 (N * b + N) s _ hX (hcoeff k)).2.2
  ·
    refine ⟨(Module.finrank (fraction_ring_mv_poly_int s)⟮(⟨y, hy⟩ : K)⟯ K : mv_polynomial_int s) * -q.nextCoeff, ?_, ?_⟩
    · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hK,
        nextCoeff_map (IsFractionRing.injective (mv_polynomial_int s) (fraction_ring_mv_poly_int s)), map_mul, map_neg, map_natCast]
    intro χ r hr hχ
    have h_half_dim : Module.finrank (fraction_ring_mv_poly_int s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree ≤ N := by
      have : Module.Free (fraction_ring_mv_poly_int s) (fraction_ring_mv_poly_int s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (fraction_ring_mv_poly_int s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have := Module.finrank_mul_finrank (fraction_ring_mv_poly_int s) (fraction_ring_mv_poly_int s)⟮(⟨y, hy⟩ : K)⟯ K
      rw [IntermediateField.adjoin.finrank y_hyp, hK, hqm.natDegree_map] at this
      rw [mul_comm, this]
      exact hN
    have hnext : χ (poly_to_integral_closure_map q.nextCoeff) = -(Z.map χ).sum := by
      rw [← nextCoeff_map_eq_of_isUnit_leadingCoeff poly_to_integral_closure_map (hqm.leadingCoeff ▸ isUnit_one),
        ← nextCoeff_map_eq_of_isUnit_leadingCoeff χ ((hqm.map poly_to_integral_closure_map).leadingCoeff ▸ isUnit_one),
        is_unit_preserved_under_ring_map, multiset_prod_X_sub_C_nextCoeff]
    have hs : ‖(Z.map χ).sum‖ ≤ q.natDegree * ((C_times_X_plus_n2 : ℝ) * r) ^ b := by
      refine (norm_multiset_sum_le _).trans ?_
      have := Multiset.sum_le_card_nsmul ((Z.map χ).map norm) _ fun t ht => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ht
        exact hbound χ r hr hχ w hw
      simpa [hZc] using this
    simp only [map_mul, map_neg, map_natCast, hnext, neg_neg, norm_mul, Complex.norm_natCast]
    calc (Module.finrank (fraction_ring_mv_poly_int s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
        ≤ (Module.finrank (fraction_ring_mv_poly_int s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree : ℕ) * ((C_times_X_plus_n2 : ℝ) * r) ^ b := by
          push_cast; rw [mul_assoc]; gcongr
      _ ≤ ((C_times_X_plus_n2 : ℝ) * r) ^ N * ((C_times_X_plus_n2 : ℝ) * r) ^ b := by
        gcongr
        exact (Nat.cast_le.2 h_half_dim).trans (nat_le_pow_of_ge_two (hu r hr) N)
      _ = ((C_times_X_plus_n2 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  ·
    by_cases hy0 : y = 0
    · have h0 : ∀ c, bounded_growth_embeddings C_times_X_plus_n2 c (0 : integral_closure_of_multivariate_polys s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      exact ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, by rw [map_zero]; exact h0 _,
        h0 _⟩
    have moller_character_formula : 0 < q.natDegree := minpoly.natDegree_pos (integralClosure.isIntegral y)
    refine ⟨q.coeff 0, -aeval y (divX q), ?_, ?_, fun _ h => ?_,
      (main_structural_properties s C_times_X_plus_n2 (N * b + N) (2 * (N * b + N)) (poly_to_integral_closure_map (q.coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
    · have e : ((aeval y (divX q) : integral_closure_of_multivariate_polys s) : algebraic_closure_rational_function s) =
          K.val (aeval (⟨y, hy⟩ : K) ((divX q).map (algebraMap (mv_polynomial_int s) (fraction_ring_mv_poly_int s)))) := by
        rw [← aeval_algHom_apply, aeval_map_algebraMap]
        exact (aeval_algHom_apply (integral_closure_of_multivariate_polys s).val y _).symm
      exact neg_mem (e ▸ (aeval (⟨y, hy⟩ : K) _).2)
    · have h := congrArg (aeval y) (divX_mul_X_add q)
      rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at h
      linear_combination h
    · have primitive_recursive_primitive_recursive_approximation_3 : IsIntegral (fraction_ring_mv_poly_int s) (y : algebraic_closure_rational_function s) := h_c_exists.tower_top
      have h1 := minpoly.coeff_zero_ne_zero primitive_recursive_primitive_recursive_approximation_3 fun h' => hy0 (Subtype.ext h')
      rw [hF, coeff_map, h, map_zero] at h1
      exact h1 rfl
    intro χ r hr hχ
    have hsum : aeval y (divX q) =
        ∑ i ∈ Finset.range q.natDegree, poly_to_integral_closure_map (q.coeff (i + 1)) * y ^ i := by
      rw [aeval_eq_sum_range' (n := q.natDegree)
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_divX, Algebra.smul_def]
    rw [hsum, map_neg, map_sum, norm_neg]
    calc ‖∑ i ∈ Finset.range q.natDegree, χ (poly_to_integral_closure_map (q.coeff (i + 1)) * y ^ i)‖
        ≤ ∑ i ∈ Finset.range q.natDegree,
            ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b + N) * ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [map_mul, map_pow, norm_mul, norm_pow]
          refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (by positivity) (by positivity)
          calc ‖χ y‖ ^ i ≤ (((C_times_X_plus_n2 : ℝ) * r) ^ b) ^ i := by gcongr; exact hH χ r hr hχ
            _ ≤ (((C_times_X_plus_n2 : ℝ) * r) ^ b) ^ N := by
              gcongr
              · exact one_le_pow₀ (by linarith [hu r hr])
              · have := Finset.mem_range.1 hi; omega
            _ = ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, mul_comm b]
      _ ≤ ((C_times_X_plus_n2 : ℝ) * r) ^ N * (((C_times_X_plus_n2 : ℝ) * r) ^ (N * b + N) * ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact (Nat.cast_le.2 total_coeff_degree).trans (nat_le_pow_of_ge_two (hu r hr) N)
      _ = ((C_times_X_plus_n2 : ℝ) * r) ^ (2 * (N * b + N)) := by rw [← pow_add, ← pow_add]; ring_nf
