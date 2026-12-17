module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds Height
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

namespace finsupp_weight_filtration

section Height
variable {F : Type} [Field F] [NumberField F]

theorem finrank_positive_height_bound_algebraic_independence : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

theorem total_weight_equals_finrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

theorem height_zero_height_bound_algebraic_independence : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

theorem height_one_height_bound_algebraic_independence : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

theorem height_add_le_log2_add_height_bound_algebraic_independence (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_positive_height_bound_algebraic_independence (F := F)
  have h := logHeight₁_add_le x y
  rw [total_weight_equals_finrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

theorem height_mul_le_add_height_bound_algebraic_independence (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem height_inv_eq_height_bound_algebraic_independence (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

theorem height_neg_eq_height_bound_algebraic_independence (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := height_mul_le_add_height_bound_algebraic_independence x y⁻¹
  rwa [height_inv_eq_height_bound_algebraic_independence] at h

theorem height_nat_le_mul_log2 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, height_zero_height_bound_algebraic_independence, le_refl]
  | succ n ih =>
    push_cast
    have h := height_add_le_log2_add_height_bound_algebraic_independence (n : F) 1
    rw [height_one_height_bound_algebraic_independence] at h
    linarith

theorem height_int_le_natAbs_mul_log2 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact height_nat_le_mul_log2 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, height_neg_eq_height_bound_algebraic_independence]
    exact height_nat_le_mul_log2 _

end Height

theorem mv_poly_eval_height_bound_height_multivariate_poly_evaluation_bounds {V : Type} (P : MvPolynomial V ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : V → F) (L : ℝ), 0 ≤ L → (∀ v, ht (x v) ≤ L) →
      ht (eval₂ (Int.castRingHom F) x P) ≤ A * (L + 1) := by
  have nonvanishing_log_representation : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ x L hL _ => ?_⟩
    rw [eval₂_C, eq_intCast]
    have h := height_int_le_natAbs_mul_log2 (F := F) a
    have h1 : (a.natAbs : ℝ) * Real.log 2 ≤ a.natAbs * Real.log 2 * (L + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  | add p q hp hq =>
    obtain ⟨approx_ring_hom_properties, h_approx_10, hp⟩ := hp
    obtain ⟨trivial_at_other_places, hq_trivial_bound, hq⟩ := hq
    refine ⟨approx_ring_hom_properties + trivial_at_other_places + Real.log 2, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_add]
    have h := height_add_le_log2_add_height_bound_algebraic_independence (eval₂ (Int.castRingHom F) x p) (eval₂ (Int.castRingHom F) x q)
    have h1 := hp F x L hL hx
    have h2 := hq F x L hL hx
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right nonvanishing_log_representation (by linarith)
    linear_combination h + h1 + h2 + h3
  | mul_X p v hp =>
    obtain ⟨approx_ring_hom_properties, h_approx_10, hp⟩ := hp
    refine ⟨approx_ring_hom_properties + 1, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_mul, eval₂_X]
    have h := height_mul_le_add_height_bound_algebraic_independence (eval₂ (Int.castRingHom F) x p) (x v)
    have h1 := hp F x L hL hx
    have h2 := hx v
    linear_combination h + h1 + h2

theorem mv_poly_split_eval_height_bound {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht (ring_hom_from_pq c x P) ≤ A * (L + 1) := by
  obtain ⟨A, h_poly_coeff_nonneg, hA⟩ := mv_poly_eval_height_bound_height_multivariate_poly_evaluation_bounds P
  refine ⟨A, h_poly_coeff_nonneg, fun F _ _ c x L hL hc hx => hA F (Sum.elim c x) L hL ?_⟩
  rintro (g | l)
  exacts [hc g, hx l]

theorem poly_mv_poly_split_eval_height_bound {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L → ht (poly_eval_via_split_hom c x ϑ P) ≤ A * (L + 1) := by
  have nonvanishing_log_representation : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, h_poly_coeff_nonneg, hA⟩ := mv_poly_split_eval_height_bound a
    refine ⟨A, h_poly_coeff_nonneg, fun F _ _ c x ϑ L hL hc hx _ => ?_⟩
    unfold poly_eval_via_split_hom
    rw [Polynomial.eval₂_C]
    exact hA F c x L hL hc hx
  | add p q hp hq =>
    obtain ⟨approx_ring_hom_properties, h_approx_10, hp⟩ := hp
    obtain ⟨trivial_at_other_places, hq_trivial_bound, hq⟩ := hq
    refine ⟨approx_ring_hom_properties + trivial_at_other_places + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx h_threshold_pos => ?_⟩
    have e : poly_eval_via_split_hom c x ϑ (p + q) = poly_eval_via_split_hom c x ϑ p + poly_eval_via_split_hom c x ϑ q := by
      unfold poly_eval_via_split_hom; rw [Polynomial.eval₂_add]
    rw [e]
    have h := height_add_le_log2_add_height_bound_algebraic_independence (poly_eval_via_split_hom c x ϑ p) (poly_eval_via_split_hom c x ϑ q)
    have h1 := hp F c x ϑ L hL hc hx h_threshold_pos
    have h2 := hq F c x ϑ L hL hc hx h_threshold_pos
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right nonvanishing_log_representation (by linarith)
    linear_combination h + h1 + h2 + h3
  | monomial m a hp =>
    obtain ⟨A, h_poly_coeff_nonneg, hA⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx h_threshold_pos => ?_⟩
    have e : poly_eval_via_split_hom c x ϑ (Polynomial.C a * Polynomial.X ^ (m + 1)) =
        poly_eval_via_split_hom c x ϑ (Polynomial.C a * Polynomial.X ^ m) * ϑ := by
      unfold poly_eval_via_split_hom
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_succ, mul_assoc]
    rw [e]
    have h := height_mul_le_add_height_bound_algebraic_independence (poly_eval_via_split_hom c x ϑ (Polynomial.C a * Polynomial.X ^ m)) ϑ
    have h1 := hA F c x ϑ L hL hc hx h_threshold_pos
    linear_combination h + h1 + h_threshold_pos

theorem support_degree_le_total_degree_height_multivariate_poly_evaluation_bounds_2 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S} {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]

theorem eval_homogeneous_scaling_height_multivariate_poly_evaluation_bounds {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have total_coeff_degree : a.degree ≤ D := (support_degree_le_total_degree_height_multivariate_poly_evaluation_bounds_2 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel total_coeff_degree]]
  ring

theorem split_eval_commutes_algebra_map {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (ring_hom_from_pq c x P) = ring_hom_from_pq (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold ring_hom_from_pq
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1

theorem ideal_scaling_preservation {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) (N : ℕ) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R) (hu : s N * u = 1) :
    ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := eval_homogeneous_scaling_height_multivariate_poly_evaluation_bounds (Int.castRingHom F) P D le_rfl (N : F) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * (N : 𝓞 F) ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have h_log_height_nonneg_2 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_natCast, map_intCast, eq_intCast, hy]
  have hR := eval_homogeneous_scaling_height_multivariate_poly_evaluation_bounds (Int.castRingHom R) P D le_rfl (s N) fun g => u * s (y g)
  have poly_sum_expr : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s N ^ (D - a.degree) * ∏ i, (s N * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [poly_sum_expr, h_log_height_nonneg_2, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s N ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem diophantine_approximation_transfer_height_multivariate_poly_evaluation_bounds {σ F : Type} [Fintype σ] [Field F] [NumberField F] (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ r P) : height_bound_exists_diophantine_approximation_framework_2 κ r t := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_homogeneous_in_ideal, h_continuous_on, h_witness_17⟩ := h
  have total_coeff_degree : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun kernel_nonzero => (mem_support_iff.mp ha) (h_homogeneous_in_ideal.coeff_eq_zero kernel_nonzero)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [total_coeff_degree a ha, hab] at h1
      rw [total_coeff_degree b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with h_apply_4
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b = algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [h_apply_4, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha kernel_nonzero => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => kernel_nonzero (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp h_alg_indep_apply
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((f_is_additive F).2 (H.coeff a0) 0).2.2.2.1).trans (h_continuous_on a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [h_apply_4, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha kernel_nonzero => ?_, coeff_monomial, ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => kernel_nonzero (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← total_coeff_degree a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, finsupp_weight_filtration.height_zero_height_bound_algebraic_independence]; exact hr
    · rw [h]; exact (((f_is_additive F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (h_continuous_on a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, h_apply_4, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod, Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← total_coeff_degree a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [h_witness_17, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 := fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')

theorem bilinear_form_expansion_height_multivariate_poly_evaluation_bounds {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : independent_pair_structure ι φ → F) (D : F) (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    weighted_sum_expression_number_field_p_adic_transfer A x D B j s = (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (independent_pair_structure.mk_n_pair f s) ^ A / (B f / D) := by
  classical
  unfold weighted_sum_expression_number_field_p_adic_transfer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

theorem log_bound_eq_log_nat (N : ℕ) (h : 0 < N) : negation_vector (N : ℤ) = Real.log N := by
  show Real.log (max 1 |((N : ℤ) : ℝ)|) = _
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast h)]

end finsupp_weight_filtration

end bounded_height_framework.V.number_field_p_adic_transfer
