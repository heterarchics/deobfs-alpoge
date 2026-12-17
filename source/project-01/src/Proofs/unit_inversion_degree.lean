import Proofs.witt_vector_filtration_6
import Proofs.dvd_pow_total_degree

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions)

private theorem product_total_degree_bound_witt_vector_valuation_filtration_3 {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))

private theorem unit_in_localization_divides_power {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem eval2_ring_hom_commutes {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      ring_hom_from_pq (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, ring_hom_from_pq, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl

theorem unit_inversion_with_degree_bounds {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hden : bounded_height_number_field_conditions g den)
    (hP : bounded_height_number_field_conditions g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (ring_hom_from_pq c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R) (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (ring_hom_from_pq c' x den) → IsUnit (ring_hom_from_pq c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤ (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        ring_hom_from_pq (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        ring_hom_from_pq (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set mv_poly_def_2 : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with h_diff_on_ball_3
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) mv_poly_def_2 den with d_finrank
  have h_mv_poly_ring_hom : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = ring_hom_from_pq (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    eval2_ring_hom_commutes den mv_poly_def_2 k
  have h_sum_in_span : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = ring_hom_from_pq (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, h_mv_poly_ring_hom]
    congr 1
    simp
  by_cases moller_character_formula : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← h_sum_in_span, moller_character_formula, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have total_degree_le_g_2 : d.totalDegree ≤ g := by
    rw [d_finrank, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (product_total_degree_bound_witt_vector_valuation_filtration_3 mv_poly_def_2 (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [mv_poly_def_2, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have factorial_divisibility_preservation : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := factorial_divisibility_preservation.exists_right_inv
  have h_is_unit_11 : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← h_mv_poly_ring_hom]; exact factorial_divisibility_preservation)
  obtain ⟨n0, quadratic_form_real_part_nonnegativity⟩ := unit_in_localization_divides_power moller_character_formula h_is_unit_11
  have h1 := dvd_pow_total_degree moller_character_formula quadratic_form_real_part_nonnegativity
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, ratio_le_sum_cross⟩ := h1
  have total_degree_le_g : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ ratio_le_sum_cross.symm) moller_character_formula).trans total_degree_le_g_2
  set alg_closed_lift : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with h_sum_bound_3
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, alg_closed_lift i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with b_def_2
  have obtain_witness_2_2 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        ring_hom_from_pq (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (alg_closed_lift i) * ε := by
      rintro (a | l)
      · simp only [h_sum_bound_3, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [ring_hom_from_pq, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, b_def_2, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have theorem_aux : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel theorem_aux, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have H_product_rule : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (alg_closed_lift i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [H_product_rule]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have h_degree_bound_47 : ∀ i, (alg_closed_lift i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have total_degree_bound_13 : b.totalDegree ≤ g * (g + 1) := by
    rw [b_def_2]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have theorem_aux : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (product_total_degree_bound_witt_vector_valuation_filtration_3 alg_closed_lift h_degree_bound_47 s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ total_degree_le_g_2))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le theorem_aux
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have surj_witness : IsUnit (ring_hom_from_pq (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have modular_difference_expression_derivative : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← ratio_le_sum_cross]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [modular_difference_expression_derivative, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← h_mv_poly_ring_hom]
      exact factorial_divisibility_preservation
  have hbu : IsUnit (k b) := by
    rw [obtain_witness_2_2 R k ε hε]
    exact (factorial_divisibility_preservation.pow _).mul surj_witness
  obtain ⟨N, hN⟩ := unit_in_localization_divides_power moller_character_formula hbu
  obtain ⟨w₀, hw₀⟩ := dvd_pow_total_degree moller_character_formula hN
  have total_degree_bound_12 : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ moller_character_formula)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ total_degree_le_g_2))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, total_degree_le_g, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add total_degree_bound_12 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ total_degree_le_g_2))).trans ?_)
    have h1 := Nat.mul_le_mul_right g total_degree_bound_13
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [h_sum_in_span]
      exact hde
    have eval_mul_eq : x (.inl none) * aeval x v = aeval x d := by
      rw [ratio_le_sum_cross, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, eval_mul_eq, hd'], ?_⟩
    have hb' := obtain_witness_2_2 S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]

end bounded_height_framework_2.witt_vector_valuation_filtration
