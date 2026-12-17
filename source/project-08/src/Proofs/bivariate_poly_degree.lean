module
public import Proofs.bounded_coefficient_polynomial

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

private theorem bivariate_poly_as_monomial_sum (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b = ∑ k, MvPolynomial.monomial
      (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) (b k) := by
  unfold bivariate_polynomial_from_coefficients_valuation_height_bounds_5
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private theorem bivariate_poly_coeff_formula (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) :
    (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b).coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) = b k := by
  rw [bivariate_poly_as_monomial_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
  · simp [MvPolynomial.coeff_monomial]
  · intro k' _ hk'
    rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun h => ?_
    exfalso
    apply hk'
    have h0 : (k'.1 : ℕ) = k.1 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 : (k'.2 : ℕ) = k.2 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem bivariate_poly_support_degree_bound (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b).support) (i : Fin 2) : m i ≤ D := by
  classical
  rw [bivariate_poly_as_monomial_sum] at hm
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hk' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hk)
  subst hk'
  have h1 := k.1.is_lt
  have h2 := k.2.is_lt
  fin_cases i <;> simp <;> omega

private theorem bivariate_poly_degree_of_le_D (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (i : Fin 2) : (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b).degreeOf i ≤ D :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm => bivariate_poly_support_degree_bound D b hm i

private theorem bivariate_poly_total_degree_le_2D (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b).totalDegree ≤ 2 * D := by
  unfold bivariate_polynomial_from_coefficients_valuation_height_bounds_5
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  have h3 := k.1.is_lt
  have h4 := k.2.is_lt
  omega

private theorem bivariate_poly_nonzero_iff_coeff_nonzero {D : ℕ} {b : Fin (D + 1) × Fin (D + 1) → ℚ} (hb : b ≠ 0) :
    bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
  intro h
  apply hk
  rw [← bivariate_poly_coeff_formula D b k, h]
  simp

private theorem bivariate_poly_degree_bound_surjective {D : ℕ} {H : MvPolynomial (Fin 2) ℚ}
    (hH : ∀ i, H.degreeOf i ≤ D) : ∃ b, H = bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b := by
  refine ⟨fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)), ?_⟩
  ext m
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i
    fin_cases i <;> simp
  by_cases h : m 0 ≤ D ∧ m 1 ≤ D
  · have := bivariate_poly_coeff_formula D
      (fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)))
      (⟨m 0, by omega⟩, ⟨m 1, by omega⟩)
    rw [hm]
    exact this.symm
  · have h1 : m ∉ H.support := fun hs => h ⟨(MvPolynomial.monomial_le_degreeOf 0 hs).trans (hH 0),
      (MvPolynomial.monomial_le_degreeOf 1 hs).trans (hH 1)⟩
    have h2 : m ∉ (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D fun k =>
        H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ))).support := fun hs =>
      h ⟨bivariate_poly_support_degree_bound D _ hs 0, bivariate_poly_support_degree_bound D _ hs 1⟩
    rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

private theorem degree_of_zero_additive_for_product {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) : (f * g).degreeOf 0 = f.degreeOf 0 + g.degreeOf 0 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv, ← MvPolynomial.natDegree_finSuccEquiv,
    ← MvPolynomial.natDegree_finSuccEquiv, map_mul, Polynomial.natDegree_mul]
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hf
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hg

private theorem degree_of_additive_for_product {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (i : Fin 2) :
    (f * g).degreeOf i = f.degreeOf i + g.degreeOf i := by
  fin_cases i
  · exact degree_of_zero_additive_for_product hf hg
  · have hr : ∀ q : MvPolynomial (Fin 2) K,
        q.degreeOf 1 = (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q).degreeOf 0 := by
      intro q
      have := MvPolynomial.degreeOf_rename_of_injective (p := q)
        (Equiv.swap (0 : Fin 2) 1).injective 1
      rw [Equiv.swap_apply_right] at this
      exact this.symm
    have hinj := MvPolynomial.rename_injective (R := K) _ (Equiv.swap (0 : Fin 2) 1).injective
    simp only [Fin.mk_one, Fin.isValue]
    rw [hr, hr f, hr g, map_mul]
    exact degree_of_zero_additive_for_product ((map_ne_zero_iff _ hinj).mpr hf) ((map_ne_zero_iff _ hinj).mpr hg)

private theorem divisibility_implies_degree_le {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hfg : f ∣ g) (hg : g ≠ 0) (i : Fin 2) : f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨t, rfl⟩ := hfg
  rw [degree_of_additive_for_product (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

private theorem ring_hom_map_degree_of_nondecreasing {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial.map f q).degreeOf i ≤ q.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem ring_hom_map_total_degree_nondecreasing {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) : (MvPolynomial.map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem irreducible_bivariate_poly_positive_degree {K : Type} [Field K] {q : MvPolynomial (Fin 2) K}
    (hq : Irreducible q) : 0 < q.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  apply hq.not_isUnit
  rw [h0]
  have hc : q.coeff 0 ≠ 0 := by
    intro hc
    rw [hc, map_zero] at h0
    exact hq.ne_zero h0
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private theorem factor_coprime_to_b {K : Type} [Field K] (B : MvPolynomial (Fin 2) K) :
    ∀ F : MvPolynomial (Fin 2) K, F ≠ 0 →
      ∃ G H : MvPolynomial (Fin 2) K, ∃ n : ℕ, F = G * H ∧ G ∣ B ^ n ∧ IsRelPrime H B := by
  intro F
  induction hN : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ N ih =>
  intro hF
  by_cases hrel : IsRelPrime F B
  · exact ⟨1, F, 0, (one_mul F).symm, by simp, hrel⟩
  · obtain ⟨d, h_g_bound_2, d_le_b, hdu⟩ : ∃ d, d ∣ F ∧ d ∣ B ∧ ¬ IsUnit d := by
      by_contra kernel_nonzero
      apply hrel
      intro d h_g_bound_2 d_le_b
      by_contra hdu
      exact kernel_nonzero ⟨d, h_g_bound_2, d_le_b, hdu⟩
    have moller_character_formula : d ≠ 0 := by
      rintro rfl
      exact hF (zero_dvd_iff.mp h_g_bound_2)
    obtain ⟨q, hq, h_fourth_component⟩ := WfDvdMonoid.exists_irreducible_factor hdu moller_character_formula
    obtain ⟨F', rfl⟩ := h_fourth_component.trans h_g_bound_2
    have hF' : F' ≠ 0 := right_ne_zero_of_mul hF
    have total_coeff_degree := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hF'
    have hpos := irreducible_bivariate_poly_positive_degree hq
    obtain ⟨G, H, n, hGH, h_extra_8, sum_nonneg_2⟩ := ih F'.totalDegree (by omega) F' rfl hF'
    refine ⟨q * G, H, n + 1, by rw [hGH, mul_assoc], ?_, sum_nonneg_2⟩
    rw [pow_succ']
    exact mul_dvd_mul (h_fourth_component.trans d_le_b) h_extra_8

private theorem power_series_divisibility_bound {K : Type} [Field K] {g h : K⟦X⟧} {M N c : ℕ}
    (hgh : (X : K⟦X⟧) ^ M ∣ g * h) (hg : g ≠ 0) (hc : order g ≤ c) (hNM : N + c ≤ M) :
    (X : K⟦X⟧) ^ N ∣ h := by
  by_cases hh : h = 0
  · rw [hh]
    exact dvd_zero _
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  apply coeff_of_lt_order
  have h1 : (M : ℕ∞) ≤ order (g * h) := nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hgh)
  rw [order_mul] at h1
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hg)
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hh)
  rw [← ha, ← he] at h1
  rw [← ha] at hc
  rw [← he]
  have h2 : M ≤ a + e := by exact_mod_cast h1
  have h3 : a ≤ c := by exact_mod_cast hc
  exact_mod_cast (by omega : m < e)

private theorem order_bound_for_divisors {K : Type} [Field K] {v : Fin 2 → K⟦X⟧}
    (boolean_component_weight : ∀ (A : MvPolynomial (Fin 2) K) (δ : ℕ), Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
      (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval v A → MvPolynomial.aeval v A = 0)
    {B' : MvPolynomial (Fin 2) K} (hB' : B' ≠ 0) {δ₀ : ℕ} (hδ₀ : ∀ i, B'.degreeOf i ≤ δ₀) (n : ℕ) :
    ∀ R : MvPolynomial (Fin 2) K, R ∣ B' ^ n → MvPolynomial.aeval v R ≠ 0 →
      order (MvPolynomial.aeval v R) ≤ (60 * δ₀ * R.totalDegree : ℕ) := by
  intro R
  induction hN : R.totalDegree using Nat.strong_induction_on generalizing R with
  | _ N ih =>
  intro h_subalgebra_le hR
  have r_nonneg : R ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  by_cases hu : IsUnit R
  · have hcu := PowerSeries.isUnit_iff_constantCoeff.mp (hu.map (MvPolynomial.aeval v))
    have h0 : order (MvPolynomial.aeval v R) = 0 := by
      by_contra kernel_nonzero
      exact hcu.ne_zero (order_ne_zero_iff_constCoeff_eq_zero.mp kernel_nonzero)
    rw [h0]
    exact bot_le
  · obtain ⟨q, hq, s, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu r_nonneg
    have hs0 : s ≠ 0 := right_ne_zero_of_mul r_nonneg
    rw [map_mul] at hR ⊢
    have h_aeval_ne_zero_2 : MvPolynomial.aeval v q ≠ 0 := left_ne_zero_of_mul hR
    have aeval_ne_zero : MvPolynomial.aeval v s ≠ 0 := right_ne_zero_of_mul hR
    have total_coeff_degree := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hs0
    have hpos := irreducible_bivariate_poly_positive_degree hq
    have h_choose_property : q ∣ B' :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_of_dvd_pow
        (dvd_of_mul_right_dvd h_subalgebra_le)
    have hq_bound : ∀ i, q.degreeOf i ≤ δ₀ := fun i => (divisibility_implies_degree_le h_choose_property hB' i).trans (hδ₀ i)
    have hδ : ∀ i, q.degreeOf i ≤ max (q.degreeOf 0) (q.degreeOf 1) := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h_deg_bound_3 : max (q.degreeOf 0) (q.degreeOf 1) ≤ δ₀ := max_le (hq_bound 0) (hq_bound 1)
    have h_delta_le_t : max (q.degreeOf 0) (q.degreeOf 1) ≤ q.totalDegree :=
      max_le (MvPolynomial.degreeOf_le_totalDegree q 0) (MvPolynomial.degreeOf_le_totalDegree q 1)
    have h_order_ge_one : order (MvPolynomial.aeval v q) ≤
        (60 * max (q.degreeOf 0) (q.degreeOf 1) ^ 2 : ℕ) := by
      by_contra hlt
      rw [not_le] at hlt
      apply h_aeval_ne_zero_2
      apply boolean_component_weight q _ hq hδ
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      apply coeff_of_lt_order
      exact lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp hm) hlt
    have h_last_witness := ih s.totalDegree (by omega) s rfl (dvd_of_mul_left_dvd h_subalgebra_le) aeval_ne_zero
    rw [order_mul]
    refine (add_le_add h_order_ge_one h_last_witness).trans ?_
    rw [← Nat.cast_add, Nat.cast_le, ← hN, total_coeff_degree]
    have hsq : max (q.degreeOf 0) (q.degreeOf 1) ^ 2 ≤ δ₀ * q.totalDegree := by
      rw [sq]
      exact Nat.mul_le_mul h_deg_bound_3 h_delta_le_t
    nlinarith

private theorem j_invariant_nonzero_valuation_height_bounds_5 {K : Type} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    {j₀ : ℤ} {u : K} (h : cm_point_condition p j₀ u) : u ≠ 0 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rintro rfl
  obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := h
  · have h1 : ((a : K) + b * θ) ^ 4 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b * θ) * h2 + (b : K) ^ 2 * hθ
  · have h1 : ((a : K) + b * θ) ^ 6 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 - a * b + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b - b * θ) * h2 + (b : K) ^ 2 * hθ

private theorem aeval_commutes_with_map_valuation_height_bounds_5 {E L : Type} [Field E] [CharZero E] [Field L] [CharZero L]
    (ι : E →+* L) (v : Fin 2 → E⟦X⟧) (Q : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.map ι (MvPolynomial.aeval v Q) =
      MvPolynomial.aeval (fun i => PowerSeries.map ι (v i)) Q := by
  have h : (PowerSeries.map ι).comp (algebraMap ℚ E⟦X⟧) = algebraMap ℚ L⟦X⟧ := Subsingleton.elim _ _
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact RingHom.congr_fun h q
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private theorem map_pair_componentwise {E L : Type} [Field E] [Field L] (ι : E →+* L) (j₀ : ℤ) (φ : E⟦X⟧) :
    (fun i => PowerSeries.map ι (![C (j₀ : E) + X, C (j₀ : E) + φ] i)) =
      ![C (j₀ : L) + X, C (j₀ : L) + PowerSeries.map ι φ] := by
  funext i
  fin_cases i <;> simp

private theorem aeval_nonzero_via_complex_embedding (h_deg : integer_polynomial_approximation_valuation_height_bounds_5) (h_not_algebraic : nonvanishing_over_complex)
    {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p) {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728)
    {E : Type} [Field E] [CharZero E] (w : E) (hw : w ≠ 0) (ring_hom_injective_via_comp : E →+* ℂ)
    (unitary_inverse_product : cm_point_condition p j₀ (ring_hom_injective_via_comp w))
    {K : Type} [Field K] [CharZero K] (alg_hom_lift : E →+* K) {φ : K⟦X⟧} (h_intro_b : modular_equation_condition (j₀ : K) (alg_hom_lift w) φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  obtain ⟨P, -, hP⟩ := h_deg j₀ hj
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E⟦X⟧, ∀ n, coeff n ψ =
      Polynomial.aeval w (P n) / ((6 * (3 * n + 1).factorial : ℕ) : E) ^ (100 * n) :=
    ⟨PowerSeries.mk _, fun n => coeff_mk _ _⟩
  have hcoe : ∀ (L : Type) [Field L] [CharZero L] (ι : E →+* L) (n : ℕ),
      coeff n (PowerSeries.map ι ψ) =
        Polynomial.aeval (ι w) (P n) / ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) := by
    intro L _ _ ι n
    rw [coeff_map, hψ, map_div₀, map_pow, map_natCast]
    congr 1
    exact (Polynomial.aeval_algHom_apply ι.toIntAlgHom w (P n)).symm
  have kernel_nonzero : ∀ (L : Type) [Field L] [CharZero L] (n : ℕ),
      ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) ≠ 0 :=
    fun L _ _ n => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))
  have is_unit_preserved_under_ring_map : PowerSeries.map alg_hom_lift ψ = φ := by
    have hc := (hP K (alg_hom_lift w) φ ((map_ne_zero alg_hom_lift).mpr hw)).mp h_intro_b
    ext n
    rw [hcoe K alg_hom_lift n, div_eq_iff (kernel_nonzero K n), ← hc n, mul_comm]
  have h_interp_condition : modular_equation_condition ((j₀ : ℤ) : ℂ) (ring_hom_injective_via_comp w) (PowerSeries.map ring_hom_injective_via_comp ψ) := by
    refine (hP ℂ (ring_hom_injective_via_comp w) _ ((map_ne_zero ring_hom_injective_via_comp).mpr hw)).mpr fun n => ?_
    rw [hcoe ℂ ring_hom_injective_via_comp n, mul_div_cancel₀ _ (kernel_nonzero ℂ n)]
  intro h0
  have hE : MvPolynomial.aeval ![C (j₀ : E) + X, C (j₀ : E) + ψ] Q = 0 := by
    apply PowerSeries.map_injective alg_hom_lift alg_hom_lift.injective
    rw [map_zero, aeval_commutes_with_map_valuation_height_bounds_5, map_pair_componentwise, is_unit_preserved_under_ring_map, h0]
  have hC := congrArg (PowerSeries.map ring_hom_injective_via_comp) hE
  rw [aeval_commutes_with_map_valuation_height_bounds_5, map_pair_componentwise, map_zero] at hC
  have one_minus_eps_commutes_with_ad : MvPolynomial.map (algebraMap ℚ ℂ) Q ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne hQ
  apply h_not_algebraic p j₀ (ring_hom_injective_via_comp w) (PowerSeries.map ring_hom_injective_via_comp ψ) (MvPolynomial.map (algebraMap ℚ ℂ) Q) hp p_ge_five unitary_inverse_product
    h_interp_condition one_minus_eps_commutes_with_ad ((ring_hom_map_degree_of_nondecreasing _ Q 1).trans hQp)
  rw [MvPolynomial.aeval_map_algebraMap]
  exact hC

private theorem aeval_nonzero_direct (h_deg : integer_polynomial_approximation_valuation_height_bounds_5) (h_not_algebraic : nonvanishing_over_complex)
    {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p) {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {u : K}
    {φ : K⟦X⟧} (hm : cm_point_condition p j₀ u) (h_intro_b : modular_equation_condition (j₀ : K) u φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  have hu := j_invariant_nonzero_valuation_height_bounds_5 hp hm
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hua⟩ | ⟨rfl, hθ, hab, hua⟩⟩ := hm
  · have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg x]
    have : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    let alg_hom_lift : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let ring_hom_injective_via_comp : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) Complex.I (by simp)
    let w : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 4 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 2
    have h_nk_plus_k_bound : alg_hom_lift w = u := by
      simp only [w, alg_hom_lift, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← h_nk_plus_k_bound, h, map_zero]
    refine aeval_nonzero_via_complex_embedding h_deg h_not_algebraic hp p_ge_five (Or.inr rfl) w hw ring_hom_injective_via_comp ?_ alg_hom_lift
      (h_nk_plus_k_bound ▸ h_intro_b) hQ hQp
    refine ⟨a, b, Complex.I, Or.inl ⟨rfl, by simp, hab, ?_⟩⟩
    simp only [w, ring_hom_injective_via_comp, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp
  · have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg (2 * x + 1)]
    have : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
      have h3 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
      refine ⟨Complex.exp (2 * Real.pi * Complex.I / 3), ?_⟩
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h3
      linear_combination h3
    let alg_hom_lift : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let ring_hom_injective_via_comp : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) ω (by simpa using hω)
    let w : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 6 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 3
    have h_nk_plus_k_bound : alg_hom_lift w = u := by
      simp only [w, alg_hom_lift, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← h_nk_plus_k_bound, h, map_zero]
    refine aeval_nonzero_via_complex_embedding h_deg h_not_algebraic hp p_ge_five (Or.inl rfl) w hw ring_hom_injective_via_comp ?_ alg_hom_lift
      (h_nk_plus_k_bound ▸ h_intro_b) hQ hQp
    refine ⟨a, b, ω, Or.inr ⟨rfl, hω, hab, ?_⟩⟩
    simp only [w, ring_hom_injective_via_comp, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp

private def tower_double_exponential_valuation_height_bounds_5_3 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem tower_exponential_lower_bound (k : ℕ) (hk : 5 ≤ k) : 2 * 10 ^ 8 ≤ tower_double_exponential_valuation_height_bounds_5_3 k := by
  unfold tower_double_exponential_valuation_height_bounds_5_3
  have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 2 * 10 ^ 8 ≤ 2 ^ 2 ^ 5 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private theorem prime_lower_bound_from_security {p : ℕ} (hp : security_parameter_bound ≤ p) : 2 * 10 ^ 8 ≤ p := by
  have h : security_parameter_bound = tower_double_exponential_valuation_height_bounds_5_3 160 := rfl
  rw [h] at hp
  have := tower_exponential_lower_bound 160 (by norm_num)
  omega

theorem main_coprime_factor_existence : coprime_factor_existence := by
  intro h_deg h_not_algebraic h_nonzero_conductor h_lift_preserves_pair h_matrix_def_2 p B hp hpc hB h_choice_3
  have h_p_ge_eight := prime_lower_bound_from_security hpc
  obtain ⟨A, -, hA⟩ := h_matrix_def_2 h_deg h_lift_preserves_pair p (2 * 10 ^ 8) (8 * 10 ^ 15) hp hpc (by norm_num)
    (by norm_num)
  obtain ⟨b, corollary_Q, bound_le_t⟩ : ∃ b : Fin (2 * 10 ^ 8 + 1) × Fin (2 * 10 ^ 8 + 1) → ℚ,
      b ≠ 0 ∧ Matrix.mulVec (A.map (Int.cast : ℤ → ℚ)) b = 0 := by
    have existence_of_differentiable_determinant_function := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (A.map (Int.cast : ℤ → ℚ)).mulVecLin) (by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
        simp only [Fintype.card_prod, Fintype.card_fin]
        norm_num)
    obtain ⟨b, hb, corollary_Q⟩ := (Submodule.ne_bot_iff _).mp existence_of_differentiable_determinant_function
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb
    exact ⟨b, corollary_Q, hb⟩
  have hF0 := bivariate_poly_nonzero_iff_coeff_nonzero corollary_Q
  have h_a_b_mp := (hA b).mp bound_le_t
  obtain ⟨G, H, n, h_g_prop_2, h_extra_8, sum_nonneg_2⟩ :=
    factor_coprime_to_b B (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 (2 * 10 ^ 8) b) hF0
  have h_min_spec : G ≠ 0 := left_ne_zero_of_mul (h_g_prop_2 ▸ hF0)
  have h_option_equiv_eq : G ∣ bivariate_polynomial_from_coefficients_valuation_height_bounds_5 (2 * 10 ^ 8) b := ⟨H, h_g_prop_2⟩
  have h_log_norm_identity : H ∣ bivariate_polynomial_from_coefficients_valuation_height_bounds_5 (2 * 10 ^ 8) b := ⟨G, by rw [h_g_prop_2, mul_comm]⟩
  obtain ⟨b', hb'⟩ := bivariate_poly_degree_bound_surjective fun i =>
    (divisibility_implies_degree_le h_log_norm_identity hF0 i).trans (bivariate_poly_degree_of_le_D _ b i)
  refine ⟨b', ?_, hb' ▸ sum_nonneg_2⟩
  rw [← hb']
  intro K _ _ j₀ u φ hm h_intro_b
  have transcendence_rank_bundle := h_a_b_mp K j₀ u φ hm h_intro_b
  rw [h_g_prop_2, map_mul] at transcendence_rank_bundle
  have point_map_eval : G.degreeOf 1 ≤ p :=
    ((divisibility_implies_degree_le h_option_equiv_eq hF0 1).trans (bivariate_poly_degree_of_le_D _ b 1)).trans h_p_ge_eight
  have hGK := aeval_nonzero_direct h_deg h_not_algebraic hp (by omega) hm h_intro_b h_min_spec point_map_eval
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, ⟨h, -⟩ | ⟨h, -⟩⟩ := hm
    · exact Or.inr h
    · exact Or.inl h
  have hu := j_invariant_nonzero_valuation_height_bounds_5 hp hm
  have hB' : MvPolynomial.map (algebraMap ℚ K) B ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ K).injective).ne hB
  have h_aeval_eq_3 : MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ]
      (MvPolynomial.map (algebraMap ℚ K) G) ≠ 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hGK
  have add_order_eq_n := order_bound_for_divisors (fun A δ hA hδ => h_nonzero_conductor K j₀ u φ A δ hj hu h_intro_b hA hδ) hB'
    (δ₀ := 10 ^ 5) (fun i => ((ring_hom_map_degree_of_nondecreasing _ B i).trans (h_choice_3 i).le)) n
    (MvPolynomial.map (algebraMap ℚ K) G)
    (by rw [← map_pow]; exact map_dvd _ h_extra_8) h_aeval_eq_3
  rw [MvPolynomial.aeval_map_algebraMap] at add_order_eq_n
  have h_sum_bound_8 : (MvPolynomial.map (algebraMap ℚ K) G).totalDegree ≤ 2 * (2 * 10 ^ 8) :=
    ((ring_hom_map_total_degree_nondecreasing _ G).trans (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h_option_equiv_eq hF0)).trans
      (bivariate_poly_total_degree_le_2D _ b)
  refine power_series_divisibility_bound transcendence_rank_bundle hGK (add_order_eq_n.trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ h_sum_bound_8))) ?_
  norm_num

end valuation_height_bounds_4
