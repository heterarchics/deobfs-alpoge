import Proofs.absolute_logarithm_bounds
import Proofs.valuation_ring_hom_properties

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open MvPolynomial NumberField Module _root_.diophantine_approximation_height_bounds

theorem height_zero_height_bound_transcendence {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem ht_add_le_height_bound_existence {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd]
  calc _ ≤ _ := h
    _ = _ := by field_simp

theorem ht_mul_le_height_bound_existence {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x * y) ≤ ht x + ht y := by
  simp only [ht, ← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

theorem height_div_le_add_height_function_properties {F : Type} [Field F] [NumberField F] (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (ht_mul_le_height_bound_existence x y⁻¹).trans_eq ?_
  simp [ht, Height.logHeight₁_inv]

theorem mv_poly_eval_height_bound_height_function_properties {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L →
      (∀ g, ht (c g) ≤ L) → (∀ l, ht (x l) ≤ L) → ht (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) ≤ A * (L + 1) := by
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ c x L hL _ _ => ?_⟩
    rw [show mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (C a) = a by simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]]
    exact (ht_int_le a).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  | add p q hp hq =>
    obtain ⟨approx_ring_hom_properties, lt_max_right, hp⟩ := hp
    obtain ⟨trivial_at_other_places, h_a_le_bound, hq⟩ := hq
    refine ⟨approx_ring_hom_properties + trivial_at_other_places + Real.log 2, by positivity, fun F _ _ c x L hL hc hx => ?_⟩
    have := ht_add_le_height_bound_existence (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x p) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x q)
    have := hp F c x L hL hc hx
    have := hq F c x L hL hc hx
    rw [map_add]
    nlinarith [mul_nonneg nonvanishing_log_representation hL]
  | mul_X p v hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x L hL hc hx => ?_⟩
    have boolean_component_weight : ht (Sum.elim c x v) ≤ L := by cases v <;> simp [hc, hx]
    have := ht_mul_le_height_bound_existence (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x p) (Sum.elim c x v)
    have := hp F c x L hL hc hx
    rw [map_mul, show mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (X v) = Sum.elim c x v by simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]]
    linarith

theorem poly_of_mv_poly_eval_height_bound {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ),
      0 ≤ L → (∀ g, ht (c g) ≤ L) → (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L →
        ht (polynomial_eval_via_hom c x ϑ P) ≤ A * (L + 1) := by
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, hA, ha⟩ := mv_poly_eval_height_bound_height_function_properties a
    exact ⟨A, hA, fun F _ _ c x ϑ L hL hc hx _ => by
      simpa [polynomial_eval_via_hom] using ha F c x L hL hc hx⟩
  | add p q hp hq =>
    obtain ⟨approx_ring_hom_properties, lt_max_right, hp⟩ := hp
    obtain ⟨trivial_at_other_places, h_a_le_bound, hq⟩ := hq
    refine ⟨approx_ring_hom_properties + trivial_at_other_places + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx h_threshold_pos => ?_⟩
    have := ht_add_le_height_bound_existence (polynomial_eval_via_hom c x ϑ p) (polynomial_eval_via_hom c x ϑ q)
    have := hp F c x ϑ L hL hc hx h_threshold_pos
    have := hq F c x ϑ L hL hc hx h_threshold_pos
    simp only [polynomial_eval_via_hom, Polynomial.eval₂_add] at *
    nlinarith [mul_nonneg nonvanishing_log_representation hL]
  | monomial n a hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx h_threshold_pos => ?_⟩
    have := hp F c x ϑ L hL hc hx h_threshold_pos
    have := ht_mul_le_height_bound_existence (polynomial_eval_via_hom c x ϑ (Polynomial.C a * Polynomial.X ^ n)) ϑ
    simp only [polynomial_eval_via_hom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, pow_succ, ← mul_assoc] at *
    linarith

theorem mv_poly_eval_commutes_with_algebra_map {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  rw [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂,
    RingHom.ext_int ((algebraMap (𝓞 F) F).comp (Int.castRingHom (𝓞 F))) (Int.castRingHom F)]
  congr 1
  ext (g | l) <;> rfl

private theorem eval2_denominator_clearing {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R]
    (f : S →+* R) (g : MvPolynomial γ S) {D : ℕ} (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g =
      ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have total_coeff_degree : a.degree ≤ D := (le_totalDegree ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [← Nat.sub_add_cancel total_coeff_degree, pow_add, Nat.add_sub_cancel]
  ring

theorem ideal_condition_preserved_under_scaling {γ F R : Type} [Fintype γ] [Field F] [NumberField F]
    [CommRing R] {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) (N : ℕ)
    (y : γ → 𝓞 F) (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s N * u = 1) : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I fun g => u * s (y g) := by
  intro P hP
  obtain ⟨D, hD⟩ : ∃ D, P.totalDegree = D := ⟨_, rfl⟩
  let Q : 𝓞 F := ∑ a ∈ P.support, (P.coeff a : 𝓞 F) * (N : 𝓞 F) ^ (D - a.degree) * ∏ g, y g ^ a g
  have hQ : Q = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    have h0 := hc P hP
    rw [aeval_def, algebraMap_int_eq] at h0
    have h := eval2_denominator_clearing (Int.castRingHom F) P hD.le (N : F) c
    rw [h0, mul_zero] at h
    rw [map_zero, h]
    simp only [Q, map_sum, map_mul, map_pow, map_prod, map_intCast, map_natCast, eq_intCast, hy]
  have h_s_q_le_eta : s Q = 0 := by rw [hQ, map_zero]
  simp only [Q, map_sum, map_mul, map_pow, map_prod, map_intCast] at h_s_q_le_eta
  have hR := eval2_denominator_clearing (Int.castRingHom R) P hD.le (s N) fun g => u * s (y g)
  simp only [eq_intCast, ← mul_assoc, hu, one_mul] at hR
  rw [h_s_q_le_eta] at hR
  rw [aeval_def, algebraMap_int_eq]
  exact ((isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D).mul_right_eq_zero.mp hR

theorem option_ideal_divisibility_transfer {σ F : Type} [Fintype σ] [Field F] [NumberField F] {κ : ℕ}
    {r : ℝ} (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F)
    (hP0 : P none = N) (hPs : ∀ l, P (some l) = y l)
    (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : homogeneous_vanishing_with_coefficient_bound κ r P) : small_height_root_exists κ r t := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_homogeneous_in_ideal, h_continuous_on, h_witness_12⟩ := h
  have total_coeff_degree : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun kernel_nonzero => mem_support_iff.mp ha (h_homogeneous_in_ideal.coeff_eq_zero kernel_nonzero)
  have hsplit (a : Option σ →₀ ℕ) : a.degree = a none + ∑ l, a.some l := by
    simp [Finsupp.degree_eq_sum, Fintype.sum_option]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext (_ | l)
    · have h1 := hsplit a
      have h2 := hsplit b
      rw [total_coeff_degree a ha, hab] at h1
      rw [total_coeff_degree b hb] at h2
      omega
    · rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F :=
    ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with h_apply_2
  have hcoeff (a) (ha : a ∈ H.support) : H'.coeff a.some = algebraMap (𝓞 F) F (H.coeff a) := by
    rw [h_apply_2, coeff_sum, Finset.sum_eq_single_of_mem a ha fun b hb kernel_nonzero => ?_, coeff_monomial,
      ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun h => kernel_nonzero (hinj b hb a ha h)]
  have h_log_height_coeff (b) (hb : ∀ a ∈ H.support, a.some ≠ b) : H'.coeff b = 0 := by
    rw [h_apply_2, coeff_sum]
    exact Finset.sum_eq_zero fun a ha => by rw [coeff_monomial, ite_eq_right (hb a ha)]
  obtain ⟨a0, ha0⟩ := support_nonempty.mpr h_alg_indep_apply
  refine ⟨H', fun h0 => ?_, ?_, fun b => ?_, ?_⟩
  · have hc := hcoeff a0 ha0
    rw [h0] at hc
    exact mem_support_iff.mp ha0 (IsFractionRing.injective (𝓞 F) F (by simpa using hc.symm))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha =>
      (totalDegree_monomial_le _ _).trans ?_)
    have := hsplit a
    rw [total_coeff_degree a ha] at this
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.some_apply, id_eq] at this ⊢
    omega
  · by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [hcoeff a ha]
      exact (height_le_max_abs_log _).trans (h_continuous_on a)
    · rw [h_log_height_coeff b fun a ha h => hb ⟨a, ha, h⟩, height_zero_height_bound_transcendence]
      exact (log_house_nonneg _).trans (h_continuous_on a0)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, h_apply_2, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod,
        Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by simpa [hsplit a] using total_coeff_degree a ha
      rw [← hk, pow_add]
      ring
    rw [h_witness_12, map_zero, eq_comm, mul_eq_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ F)).mpr hN
    exact key.resolve_left (pow_ne_zero _ hN')

theorem quadratic_form_expansion_height_function_properties {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : secondary_index_type ι φ → F) (D : F)
    (B : φ → F) (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    weighted_sum_expression_height_function_properties A x D B j s =
      (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (secondary_index_type.secondary_index_pair f s) ^ A / (B f / D) := by
  classical
  unfold weighted_sum_expression_height_function_properties
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
