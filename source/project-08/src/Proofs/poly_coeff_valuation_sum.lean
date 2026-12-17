module
public import Proofs.bounded_coefficient_polynomial

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial Finset

section Weight

variable {R : Type*} [Semiring R] (ν : R → ℝ)

private noncomputable def poly_coeff_val_sum (p : R[X]) : ℝ :=
  ∑ i ∈ p.support, ν (p.coeff i)

variable {ν}

private theorem poly_coeff_val_sum_extend (hν : ν 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) : poly_coeff_val_sum ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.mp hi, hν]

private theorem poly_coeff_val_sum_le_partial (hν : ν 0 = 0) (hpos : ∀ a, 0 ≤ ν a) (p : R[X])
    (s : Finset ℕ) : ∑ i ∈ s, ν (p.coeff i) ≤ poly_coeff_val_sum ν p := by
  rw [poly_coeff_val_sum_extend hν (subset_union_right (s₁ := s))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hpos _

private theorem poly_coeff_val_nonneg (hpos : ∀ a, 0 ≤ ν a) (p : R[X]) : 0 ≤ poly_coeff_val_sum ν p :=
  sum_nonneg fun _ _ => hpos _

private theorem poly_coeff_val_zero : poly_coeff_val_sum ν (0 : R[X]) = 0 := by
  simp [poly_coeff_val_sum]

private theorem poly_coeff_val_monomial (hν : ν 0 = 0) (n : ℕ) (c : R) :
    poly_coeff_val_sum ν (monomial n c) = ν c := by
  rw [poly_coeff_val_sum_extend hν (support_monomial_subset n c), sum_singleton, coeff_monomial_same]

private theorem poly_coeff_val_add_le (hν : ν 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : R[X]) : poly_coeff_val_sum ν (p + q) ≤ poly_coeff_val_sum ν p + poly_coeff_val_sum ν q := by
  rw [poly_coeff_val_sum_extend hν support_add,
    poly_coeff_val_sum_extend hν (subset_union_left (s₂ := q.support)),
    poly_coeff_val_sum_extend hν (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact bound_add_diophantine_approximation_bounds_7 _ _

private theorem poly_coeff_val_finset_sum_le (hν : ν 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    poly_coeff_val_sum ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, poly_coeff_val_sum ν (f i) :=
  Finset.le_sum_of_subadditive (poly_coeff_val_sum ν) poly_coeff_val_zero.le (poly_coeff_val_add_le hν bound_add_diophantine_approximation_bounds_7) s f

private theorem poly_coeff_val_mul_le (hν : ν 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : R[X]) :
    poly_coeff_val_sum ν (p * q) ≤ poly_coeff_val_sum ν p * poly_coeff_val_sum ν q := by
  have hpq : poly_coeff_val_sum ν p * poly_coeff_val_sum ν q =
      ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) := by
    simp only [poly_coeff_val_sum]; exact sum_mul_sum _ _ _ _
  rw [mul_eq_sum_sum, hpq]
  refine (poly_coeff_val_finset_sum_le hν bound_add_diophantine_approximation_bounds_7 _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Polynomial.sum_def]
  refine (poly_coeff_val_finset_sum_le hν bound_add_diophantine_approximation_bounds_7 _ _).trans (sum_le_sum fun j _ => ?_)
  rw [poly_coeff_val_monomial hν]
  exact hmul _ _

end Weight

section section_start_3

private noncomputable def int_abs_real (z : ℤ) : ℝ := |(z : ℝ)|

private noncomputable def inverse_max_one_sq (p : ℤ[X]) : ℝ := poly_coeff_val_sum int_abs_real p

private theorem poly_coeff_val_sum_at_zero_eq_zero : int_abs_real 0 = 0 := by simp [int_abs_real]

private theorem int_norm_add_le (a b : ℤ) : int_abs_real (a + b) ≤ int_abs_real a + int_abs_real b := by
  simp only [int_abs_real, Int.cast_add]; exact abs_add_le _ _

private theorem int_norm_mul_le (a b : ℤ) : int_abs_real (a * b) ≤ int_abs_real a * int_abs_real b := by
  simp [int_abs_real, abs_mul]

private theorem int_norm_nonneg (a : ℤ) : 0 ≤ int_abs_real a := abs_nonneg _

private theorem poly_norm_zero : inverse_max_one_sq 0 = 0 := poly_coeff_val_zero

private theorem poly_norm_nonneg (p : ℤ[X]) : 0 ≤ inverse_max_one_sq p :=
  poly_coeff_val_nonneg int_norm_nonneg p

private theorem poly_norm_add_le (p q : ℤ[X]) : inverse_max_one_sq (p + q) ≤ inverse_max_one_sq p + inverse_max_one_sq q :=
  poly_coeff_val_add_le poly_coeff_val_sum_at_zero_eq_zero int_norm_add_le p q

private theorem poly_norm_mul_le (p q : ℤ[X]) : inverse_max_one_sq (p * q) ≤ inverse_max_one_sq p * inverse_max_one_sq q :=
  poly_coeff_val_mul_le poly_coeff_val_sum_at_zero_eq_zero int_norm_add_le int_norm_mul_le p q

private theorem poly_norm_monomial (n : ℕ) (c : ℤ) : inverse_max_one_sq (monomial n c) = |(c : ℝ)| :=
  poly_coeff_val_monomial poly_coeff_val_sum_at_zero_eq_zero n c

private theorem poly_norm_one : inverse_max_one_sq 1 = 1 := by
  rw [← monomial_zero_one, poly_norm_monomial]; simp

private theorem poly_norm_unit_smul (u : ℤˣ) (p : ℤ[X]) : inverse_max_one_sq (u • p) = inverse_max_one_sq p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [inverse_max_one_sq, poly_coeff_val_sum, int_abs_real]

private theorem poly_norm_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    inverse_max_one_sq (∏ i ∈ s, f i) ≤ ∏ i ∈ s, inverse_max_one_sq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poly_norm_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (poly_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (poly_norm_nonneg _))

private theorem poly_norm_det_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ[X]) :
    inverse_max_one_sq M.det ≤ ∏ j, ∑ i, inverse_max_one_sq (M i j) := by
  rw [Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc inverse_max_one_sq (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k), inverse_max_one_sq (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        Finset.le_sum_of_subadditive _ poly_norm_zero.le poly_norm_add_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, inverse_max_one_sq (M (σ i) i) :=
        sum_le_sum fun σ _ => by rw [poly_norm_unit_smul]; exact poly_norm_finset_prod_le _ _
    _ = ∑ g ∈ univ.image (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)),
          ∏ i, inverse_max_one_sq (M (g i) i) := by
        rw [sum_image fun σ _ τ _ h => Equiv.coe_fn_injective h]
    _ ≤ ∑ g : Fin k → Fin k, ∏ i, inverse_max_one_sq (M (g i) i) :=
        sum_le_univ_sum_of_nonneg fun g => prod_nonneg fun i _ => poly_norm_nonneg _

private theorem series_bound_exp_decay (g : ℤ[X][X]) (c e k : ℕ) :
    ∑ i : Fin k, inverse_max_one_sq (if (i : ℕ) ∈ Set.Icc c (c + e) then g.coeff (i - c) else 0) ≤
      poly_coeff_val_sum inverse_max_one_sq g := by
  classical
  simp only [apply_ite inverse_max_one_sq, poly_norm_zero]
  rw [← sum_filter, ← sum_image (f := fun t => inverse_max_one_sq (g.coeff t))
    (g := fun i : Fin k => (i : ℕ) - c)]
  · exact poly_coeff_val_sum_le_partial poly_norm_zero poly_norm_nonneg g _
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    exact Fin.ext (by simp only at hxy; omega)

private theorem poly_norm_sylvester_bound (f g : ℤ[X][X]) (m n : ℕ) (j : Fin (m + n)) :
    ∑ i, inverse_max_one_sq (sylvester f g m n i j) ≤ poly_coeff_val_sum inverse_max_one_sq f + poly_coeff_val_sum inverse_max_one_sq g := by
  have hf := poly_coeff_val_nonneg poly_norm_nonneg f
  have hg := poly_coeff_val_nonneg poly_norm_nonneg g
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    linarith [series_bound_exp_decay g j n (m + n)]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    linarith [series_bound_exp_decay f j m (m + n)]

private theorem resultant_height_bound_valuation_height_bounds_5_3 (f g : ℤ[X][X]) (m n : ℕ) :
    inverse_max_one_sq (resultant f g m n) ≤
      (poly_coeff_val_sum inverse_max_one_sq f + poly_coeff_val_sum inverse_max_one_sq g) ^ (m + n) := by
  refine (poly_norm_det_bound _).trans ?_
  calc ∏ j, ∑ i, inverse_max_one_sq (sylvester f g m n i j)
      ≤ ∏ _j : Fin (m + n), (poly_coeff_val_sum inverse_max_one_sq f + poly_coeff_val_sum inverse_max_one_sq g) :=
        Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => poly_norm_nonneg _)
          fun j _ => poly_norm_sylvester_bound f g m n j
    _ = _ := by simp

end section_start_3

section Resultant

private theorem coprime_poly_bezout_uniqueness {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) (p q : R[X])
    (hp : p.degree < f.natDegree) (hq : q.degree < g.natDegree) (heq : f * q + g * p = 0) :
    p = 0 ∧ q = 0 := by
  have zero_character_bounded_denominator : q = 0 := by
    by_contra kernel_nonzero
    obtain ⟨r, hr⟩ := hdvd q ⟨-p, by linear_combination heq⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp [hr] at kernel_nonzero
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at kernel_nonzero
    have h1 := (natDegree_lt_iff_degree_lt kernel_nonzero).mpr hq
    rw [hr, natDegree_mul hg0 hr0] at h1
    omega
  refine ⟨?_, zero_character_bounded_denominator⟩
  rw [zero_character_bounded_denominator, mul_zero, zero_add] at heq
  rcases mul_eq_zero.mp heq with hg0 | hp0
  · by_contra kernel_nonzero
    have h1 := (natDegree_lt_iff_degree_lt kernel_nonzero).mpr hp
    rw [hg hg0] at h1
    omega
  · exact hp0

private theorem resultant_nonzero_coprime_valuation_height_bounds_5 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) :
    resultant f g f.natDegree g.natDegree ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, boolean_component_weight, h_eval_property⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let F := sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree)
  let b₁ := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis R (f.natDegree + g.natDegree)
  let x := b₁.equivFun.symm v
  have hxv : ⇑(b₁.repr x) = v := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have h_nonzero_4 : F x = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr b₁ b₂ F x
    rw [toMatrix_sylvesterMap', hxv, h_eval_property] at h
    apply b₂.repr.injective
    ext i
    simpa using (congrFun h i).symm
  have hx0 : x ≠ 0 := by
    intro h
    apply boolean_component_weight
    rw [← hxv, h, map_zero]
    rfl
  have heq : f * (x.2 : R[X]) + g * (x.1 : R[X]) = 0 := by
    simpa [F] using congrArg Subtype.val h_nonzero_4
  obtain ⟨hp0, zero_character_bounded_denominator⟩ := coprime_poly_bezout_uniqueness f g hdvd hg _ _ (mem_degreeLT.mp x.1.2)
    (mem_degreeLT.mp x.2.2) heq
  exact hx0 (Prod.ext (Subtype.ext hp0) (Subtype.ext zero_character_bounded_denominator))

end Resultant

section Bivariate

private noncomputable def mv_to_iterated_alg_equiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def iterated_to_mv_ring_hom : ℚ[X][X] →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private theorem mv_to_iterated_roundtrip (A : MvPolynomial (Fin 2) ℚ) : iterated_to_mv_ring_hom (mv_to_iterated_alg_equiv ℚ A) = A := by
  have h : iterated_to_mv_ring_hom.comp (mv_to_iterated_alg_equiv ℚ).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp [iterated_to_mv_ring_hom, mv_to_iterated_alg_equiv])
      (fun i => by fin_cases i <;> simp [iterated_to_mv_ring_hom, mv_to_iterated_alg_equiv])
  exact congr($h A)

private theorem iterated_to_mv_roundtrip (p : ℚ[X][X]) : mv_to_iterated_alg_equiv ℚ (iterated_to_mv_ring_hom p) = p := by
  have h1 : ((mv_to_iterated_alg_equiv ℚ).toRingHom.comp iterated_to_mv_ring_hom).comp Polynomial.C = Polynomial.C :=
    Polynomial.ringHom_ext (fun r => by simp [iterated_to_mv_ring_hom, mv_to_iterated_alg_equiv]) (by simp [iterated_to_mv_ring_hom, mv_to_iterated_alg_equiv])
  have h2 : (mv_to_iterated_alg_equiv ℚ).toRingHom.comp iterated_to_mv_ring_hom = RingHom.id _ :=
    Polynomial.ringHom_ext' (by rw [h1]; rfl) (by simp [iterated_to_mv_ring_hom, mv_to_iterated_alg_equiv])
  exact congr($h2 p)

private theorem mv_to_iterated_monomial (R : Type*) [CommRing R] (s : Fin 2 →₀ ℕ) (a : R) :
    mv_to_iterated_alg_equiv R (MvPolynomial.monomial s a) = monomial (s 1) (monomial (s 0) a) := by
  rw [mv_to_iterated_alg_equiv, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
  ring

private theorem mv_to_iterated_expand (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) :
    mv_to_iterated_alg_equiv R A = ∑ s ∈ A.support, monomial (s 1) (monomial (s 0) (A.coeff s)) := by
  conv_lhs => rw [A.as_sum, map_sum]
  simp only [mv_to_iterated_monomial]

private theorem mv_to_iterated_degree_bound (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) (D : ℕ)
    (hA : ∀ s ∈ A.support, s 1 ≤ D) : (mv_to_iterated_alg_equiv R A).natDegree ≤ D := by
  rw [mv_to_iterated_expand]
  exact natDegree_sum_le_of_forall_le _ _ fun s hs => (natDegree_monomial_le _).trans (hA s hs)

private theorem mv_to_iterated_height_bound (A : MvPolynomial (Fin 2) ℤ) :
    poly_coeff_val_sum inverse_max_one_sq (mv_to_iterated_alg_equiv ℤ A) ≤ ∑ s ∈ A.support, |((A.coeff s : ℤ) : ℝ)| := by
  rw [mv_to_iterated_expand]
  refine (poly_coeff_val_finset_sum_le poly_norm_zero poly_norm_add_le _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun s _ => ?_
  rw [poly_coeff_val_monomial poly_norm_zero, poly_norm_monomial]

private theorem mv_to_iterated_map_compat (A : MvPolynomial (Fin 2) ℤ) :
    mv_to_iterated_alg_equiv ℚ (MvPolynomial.map (Int.castRingHom ℚ) A) =
      (mv_to_iterated_alg_equiv ℤ A).map (mapRingHom (Int.castRingHom ℚ)) := by
  have h : (mv_to_iterated_alg_equiv ℚ).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (mapRingHom (mapRingHom (Int.castRingHom ℚ))).comp (mv_to_iterated_alg_equiv ℤ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [mv_to_iterated_alg_equiv])
      (fun i => by fin_cases i <;> simp [mv_to_iterated_alg_equiv])
  exact congr($h A)

private theorem eval2_aeval_commute_valuation_height_bounds_5_3 {K : Type*} [Field K] [CharZero K] (x y : K)
    (A : MvPolynomial (Fin 2) ℚ) :
    (mv_to_iterated_alg_equiv ℚ A).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y =
      MvPolynomial.aeval ![x, y] A := by
  have h : (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y).comp
      (mv_to_iterated_alg_equiv ℚ).toRingHom = (MvPolynomial.aeval ![x, y]).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [mv_to_iterated_alg_equiv])
      (fun i => by fin_cases i <;> simp [mv_to_iterated_alg_equiv])
  exact congr($h A)

private theorem relprime_images_coprime {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    {d : ℚ[X][X]} (hA : d ∣ mv_to_iterated_alg_equiv ℚ A) (hB : d ∣ mv_to_iterated_alg_equiv ℚ B) : IsUnit d := by
  have hu : IsUnit (iterated_to_mv_ring_hom d) :=
    h (by simpa [mv_to_iterated_roundtrip] using map_dvd iterated_to_mv_ring_hom hA)
      (by simpa [mv_to_iterated_roundtrip] using map_dvd iterated_to_mv_ring_hom hB)
  simpa [iterated_to_mv_roundtrip] using hu.map (mv_to_iterated_alg_equiv ℚ)

private theorem relprime_images_dvd_cancel {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    (q : ℚ[X][X]) (hq : mv_to_iterated_alg_equiv ℚ B ∣ mv_to_iterated_alg_equiv ℚ A * q) : mv_to_iterated_alg_equiv ℚ B ∣ q := by
  have h1 : B ∣ A * iterated_to_mv_ring_hom q := by
    simpa [mv_to_iterated_roundtrip] using map_dvd iterated_to_mv_ring_hom hq
  simpa [iterated_to_mv_roundtrip] using map_dvd (mv_to_iterated_alg_equiv ℚ) (h.symm.dvd_of_dvd_mul_left h1)

end Bivariate

section Main

private theorem integer_coefficient_approximation {A : MvPolynomial (Fin 2) ℚ} {H : ℝ}
    (h : bounded_coefficients_valuation_height_bounds_5 H A) :
    ∃ A' : MvPolynomial (Fin 2) ℤ, MvPolynomial.map (Int.castRingHom ℚ) A' = A ∧
      A'.support ⊆ A.support ∧ ∀ s, |((A'.coeff s : ℤ) : ℝ)| ≤ H := by
  classical
  choose z hz h_mem_8 using h
  let A' : MvPolynomial (Fin 2) ℤ := ∑ s ∈ A.support, MvPolynomial.monomial s (z s)
  have hc : ∀ s, A'.coeff s = z s := by
    intro s
    simp only [A', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have h0 : A.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hz s] at h0
      exact_mod_cast h0.symm
  refine ⟨A', ?_, ?_, fun s => by rw [hc]; exact h_mem_8 s⟩
  · ext s
    rw [MvPolynomial.coeff_map, hc, hz]
    simp
  · intro s hs
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [hc] at hs
    rw [hz]
    exact_mod_cast hs

private theorem gheight_support_bound {A : MvPolynomial (Fin 2) ℚ} {D : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ D) : A.support.card ≤ (D + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (fun s : Fin 2 →₀ ℕ => (s 0, s 1))
    (t := range (D + 1) ×ˢ range (D + 1))
    (by
      intro s hs
      simp only [Finset.mem_coe, mem_product, mem_range] at hs ⊢
      exact ⟨Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 0 hs).trans (hA 0)),
        Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 1 hs).trans (hA 1))⟩)
    (by
      intro s _ t _ hst
      simp only [Prod.mk.injEq] at hst
      ext i
      fin_cases i
      · exact hst.1
      · exact hst.2)
  simpa [sq] using h

theorem resultant_coefficient_bound_holds_valuation_height_bounds_5 : resultant_coefficient_bound_valuation_height_bounds_5_3 := by
  intro A B D H hH hAB hAD hBD h_subgroup_le b_lt_h
  obtain ⟨A', hA', hAs, h_chart_def⟩ := integer_coefficient_approximation h_subgroup_le
  obtain ⟨B', hB', hBs, hBc⟩ := integer_coefficient_approximation b_lt_h
  have hφ : Function.Injective (mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  have ha : mv_to_iterated_alg_equiv ℚ A = (mv_to_iterated_alg_equiv ℤ A').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hA', mv_to_iterated_map_compat]
  have hb : mv_to_iterated_alg_equiv ℚ B = (mv_to_iterated_alg_equiv ℤ B').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hB', mv_to_iterated_map_compat]
  have ham : (mv_to_iterated_alg_equiv ℚ A).natDegree = (mv_to_iterated_alg_equiv ℤ A').natDegree := by
    rw [ha, natDegree_map_eq_of_injective hφ]
  have main_result_assembled_ultrametric_germ_davenport : (mv_to_iterated_alg_equiv ℚ B).natDegree = (mv_to_iterated_alg_equiv ℤ B').natDegree := by
    rw [hb, natDegree_map_eq_of_injective hφ]
  have hres : resultant (mv_to_iterated_alg_equiv ℚ A) (mv_to_iterated_alg_equiv ℚ B) (mv_to_iterated_alg_equiv ℤ A').natDegree
      (mv_to_iterated_alg_equiv ℤ B').natDegree = mapRingHom (Int.castRingHom ℚ)
        (resultant (mv_to_iterated_alg_equiv ℤ A') (mv_to_iterated_alg_equiv ℤ B') (mv_to_iterated_alg_equiv ℤ A').natDegree
          (mv_to_iterated_alg_equiv ℤ B').natDegree) := by
    rw [ha, hb, resultant_map_map]
  have h_total_degree_le_s : (mv_to_iterated_alg_equiv ℤ A').natDegree ≤ D := mv_to_iterated_degree_bound ℤ A' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hAs hs)).trans (hAD 1)
  have hb_mem : (mv_to_iterated_alg_equiv ℤ B').natDegree ≤ D := mv_to_iterated_degree_bound ℤ B' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hBs hs)).trans (hBD 1)
  have h_alg_indep_apply : 0 ≤ H := by linarith
  have h_w_ne_zero : poly_coeff_val_sum inverse_max_one_sq (mv_to_iterated_alg_equiv ℤ A') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (mv_to_iterated_height_bound A').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => h_chart_def s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (A'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hAs).trans (gheight_support_bound hAD)
    exact mul_le_mul_of_nonneg_right hcard h_alg_indep_apply
  have hwB : poly_coeff_val_sum inverse_max_one_sq (mv_to_iterated_alg_equiv ℤ B') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (mv_to_iterated_height_bound B').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hBc s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (B'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hBs).trans (gheight_support_bound hBD)
    exact mul_le_mul_of_nonneg_right hcard h_alg_indep_apply
  refine ⟨resultant (mv_to_iterated_alg_equiv ℤ A') (mv_to_iterated_alg_equiv ℤ B') (mv_to_iterated_alg_equiv ℤ A').natDegree (mv_to_iterated_alg_equiv ℤ B').natDegree,
    ?_, ?_, ?_⟩
  · intro h0
    refine resultant_nonzero_coprime_valuation_height_bounds_5 (mv_to_iterated_alg_equiv ℚ A) (mv_to_iterated_alg_equiv ℚ B) (relprime_images_dvd_cancel hAB) ?_ ?_
    · intro hB0
      have hu : IsUnit A := by
        rw [← mv_to_iterated_roundtrip B, hB0, map_zero] at hAB
        exact isRelPrime_zero_right.mp hAB
      exact natDegree_eq_zero_of_isUnit (hu.map (mv_to_iterated_alg_equiv ℚ))
    · rw [ham, main_result_assembled_ultrametric_germ_davenport, hres, h0, map_zero]
  · change inverse_max_one_sq _ ≤ _
    refine (resultant_height_bound_valuation_height_bounds_5_3 _ _ _ _).trans ?_
    have hD1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [D.cast_nonneg (α := ℝ)])
    have h1 : 1 ≤ 2 * ((D : ℝ) + 1) ^ 2 * H := by nlinarith
    calc (poly_coeff_val_sum inverse_max_one_sq (mv_to_iterated_alg_equiv ℤ A') + poly_coeff_val_sum inverse_max_one_sq (mv_to_iterated_alg_equiv ℤ B')) ^
          ((mv_to_iterated_alg_equiv ℤ A').natDegree + (mv_to_iterated_alg_equiv ℤ B').natDegree)
        ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ ((mv_to_iterated_alg_equiv ℤ A').natDegree + (mv_to_iterated_alg_equiv ℤ B').natDegree) :=
          pow_le_pow_left₀ (add_nonneg (poly_coeff_val_nonneg poly_norm_nonneg _)
            (poly_coeff_val_nonneg poly_norm_nonneg _)) (by linarith) _
      _ ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ (4 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  · intro K _ _ x y h_poly_coeff_nonneg hB0
    rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, ← coe_mapRingHom, ← hres]
    by_cases hmn : (mv_to_iterated_alg_equiv ℤ A').natDegree = 0 ∧ (mv_to_iterated_alg_equiv ℤ B').natDegree = 0
    · exfalso
      have total_degree_bound_3 := eq_C_of_natDegree_eq_zero (ham.trans hmn.1)
      have h_final_2 := eq_C_of_natDegree_eq_zero (main_result_assembled_ultrametric_germ_davenport.trans hmn.2)
      have hcop : IsRelPrime ((mv_to_iterated_alg_equiv ℚ A).coeff 0) ((mv_to_iterated_alg_equiv ℚ B).coeff 0) := by
        intro d h_val_nonneg d_le_b
        refine Polynomial.isUnit_C.mp (relprime_images_coprime hAB ?_ ?_)
        · rw [total_degree_bound_3]; exact map_dvd Polynomial.C h_val_nonneg
        · rw [h_final_2]; exact map_dvd Polynomial.C d_le_b
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      have hα : ((mv_to_iterated_alg_equiv ℚ A).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← h_poly_coeff_nonneg, ← eval2_aeval_commute_valuation_height_bounds_5_3, total_degree_bound_3, eval₂_C, coeff_C_zero]
        rfl
      have hβ : ((mv_to_iterated_alg_equiv ℚ B).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hB0, ← eval2_aeval_commute_valuation_height_bounds_5_3, h_final_2, eval₂_C, coeff_C_zero]
        rfl
      have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ K) x) huv
      rw [eval₂_add, eval₂_mul, eval₂_mul, hα, hβ, eval₂_one] at h1
      simp at h1
    · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (mv_to_iterated_alg_equiv ℚ A) (mv_to_iterated_alg_equiv ℚ B)
        ham.le main_result_assembled_ultrametric_germ_davenport.le (by omega)
      have h1 := congrArg (Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y) hpq
      rw [eval₂_add, eval₂_mul, eval₂_mul, eval2_aeval_commute_valuation_height_bounds_5_3, eval2_aeval_commute_valuation_height_bounds_5_3, h_poly_coeff_nonneg, hB0, eval₂_C] at h1
      simpa [Polynomial.aeval_def] using h1.symm

end Main

end valuation_height_bounds_4
