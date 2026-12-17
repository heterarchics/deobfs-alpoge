import Mathlib

noncomputable section

namespace multivariate_polynomial_homogeneous

open NumberField

section
variable {F : Type} [Field F] [NumberField F]

private theorem neg_bounded_growth_and_height_estimates (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem house_nonneg_root_height_bounds_3_3 (x : 𝓞 F) : 0 ≤ house (x : F) :=
  house_nonneg _

theorem house_add_le_house_height_properties (x y : 𝓞 F) :
    house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  push_cast
  exact house_add_le _ _

theorem house_mul_le_house_height_properties (x y : 𝓞 F) :
    house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  push_cast
  exact house_mul_le _ _

theorem house_neg_eq_root_height_bounds_3_3 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  push_cast
  exact neg_bounded_growth_and_height_estimates _

theorem house_zero_eq_zero_multivariate_polynomial_homogeneous : house (0 : F) = 0 := by
  simp [house]

theorem house_one_eq_one_multivariate_polynomial_homogeneous : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

end

section

theorem house_sub_le_add_multivariate_polynomial_homogeneous {F : Type} [Field F] [NumberField F] (u v : F) :
    house (u - v) ≤ house u + house v := by
  simpa only [sub_eq_add_neg, neg_bounded_growth_and_height_estimates] using house_add_le u (-v)

theorem house_finset_sum_le_card_mul {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι)
    (f : ι → 𝓞 F) {B : ℝ} (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  push_cast
  refine (house_sum_le_sum_house _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ B h

end

section
variable {F : Type} [Field F] [NumberField F]

theorem house_nat_cast_eq (n : ℕ) : house (n : F) = n := by
  simpa using house_intCast (K := F) n

theorem log_house_le_one {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem log_max_one_le_exp_bound_multivariate_polynomial_homogeneous {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

theorem log_max_one_house_le_exp {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hB) h)

theorem log_max_one_house_mul_le_add (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_max_one_house_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity)) ?_)
  calc house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
        refine (house_sum_le_sum_house s f).trans ?_
        simpa using Finset.sum_le_card_nsmul s _ _ fun i hi ↦ log_max_one_le_exp_bound_multivariate_polynomial_homogeneous (h i hi)
    _ ≤ Real.exp s.card * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (s.card : ℝ)]
    _ = Real.exp (b + s.card) := by rw [← Real.exp_add, add_comm]

theorem log_max_one_house_add_le {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  simpa [Fin.sum_univ_two] using
    log_max_one_house_finset_sum_le Finset.univ ![x, y] hb (by simp [Fin.forall_fin_two, hx, hy])

theorem log_max_one_house_nat_le (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  rw [house_nat_cast_eq, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp n.cast_nonneg) (by linarith [Real.add_one_le_exp (n : ℝ)])

theorem log_max_one_house_of_zero_is_zero : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by
  simp [house_zero_eq_zero_multivariate_polynomial_homogeneous]

theorem log_house_bound_n_plus_one (n : ℕ) :
    Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  simpa using log_max_one_house_nat_le (F := F) (n + 1)

def house_sum_multivariate_polynomial_homogeneous_2 (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem house_sum_nonneg_multivariate_polynomial_homogeneous_2 (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ house_sum_multivariate_polynomial_homogeneous_2 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem house_sum_extend_support_multivariate_polynomial_homogeneous_2 (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    house_sum_multivariate_polynomial_homogeneous_2 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  simp [house_zero_eq_zero_multivariate_polynomial_homogeneous]

theorem house_coeff_le_house_sum_multivariate_polynomial_homogeneous_2 (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ house_sum_multivariate_polynomial_homogeneous_2 p := by
  rw [house_sum_extend_support_multivariate_polynomial_homogeneous_2 p (Finset.subset_insert m p.support)]
  exact Finset.single_le_sum (f := fun m ↦ house ((p.coeff m : 𝓞 F) : F))
    (fun _ _ ↦ house_nonneg _) (Finset.mem_insert_self m _)

theorem house_sum_zero_multivariate_polynomial_homogeneous_2 : house_sum_multivariate_polynomial_homogeneous_2 (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [house_sum_multivariate_polynomial_homogeneous_2]

theorem house_sum_monomial_multivariate_polynomial_homogeneous_2 (m : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    house_sum_multivariate_polynomial_homogeneous_2 (MvPolynomial.monomial m c) = house (c : F) := by
  rw [house_sum_extend_support_multivariate_polynomial_homogeneous_2 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem house_sum_one_le_one_multivariate_polynomial_homogeneous : house_sum_multivariate_polynomial_homogeneous_2 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, house_sum_monomial_multivariate_polynomial_homogeneous_2]
  simp [house_one_eq_one_multivariate_polynomial_homogeneous]

theorem house_sum_add_le_multivariate_polynomial_homogeneous_2 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_multivariate_polynomial_homogeneous_2 (p + q) ≤ house_sum_multivariate_polynomial_homogeneous_2 p + house_sum_multivariate_polynomial_homogeneous_2 q := by
  classical
  rw [house_sum_extend_support_multivariate_polynomial_homogeneous_2 (p + q) MvPolynomial.support_add,
    house_sum_extend_support_multivariate_polynomial_homogeneous_2 p Finset.subset_union_left,
    house_sum_extend_support_multivariate_polynomial_homogeneous_2 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ by simpa using house_add_le_house_height_properties (p.coeff m) (q.coeff m)

theorem house_sum_neg (p : MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_multivariate_polynomial_homogeneous_2 (-p) = house_sum_multivariate_polynomial_homogeneous_2 p := by
  simp only [house_sum_multivariate_polynomial_homogeneous_2, MvPolynomial.support_neg, MvPolynomial.coeff_neg, house_neg_eq_root_height_bounds_3_3]

theorem house_sum_finsum_le_multivariate_polynomial_homogeneous_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_multivariate_polynomial_homogeneous_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house_sum_multivariate_polynomial_homogeneous_2 (f i) :=
  Finset.le_sum_of_subadditive _ house_sum_zero_multivariate_polynomial_homogeneous_2.le house_sum_add_le_multivariate_polynomial_homogeneous_2 s f

theorem house_sum_mul_le_multivariate_polynomial_homogeneous_2 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_multivariate_polynomial_homogeneous_2 (p * q) ≤ house_sum_multivariate_polynomial_homogeneous_2 p * house_sum_multivariate_polynomial_homogeneous_2 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (house_sum_finsum_le_multivariate_polynomial_homogeneous_2 _ _).trans ?_
  rw [house_sum_multivariate_polynomial_homogeneous_2, house_sum_multivariate_polynomial_homogeneous_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (house_sum_finsum_le_multivariate_polynomial_homogeneous_2 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [house_sum_monomial_multivariate_polynomial_homogeneous_2]
  exact house_mul_le_house_height_properties _ _

theorem house_sum_finprod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_multivariate_polynomial_homogeneous_2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house_sum_multivariate_polynomial_homogeneous_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using house_sum_one_le_one_multivariate_polynomial_homogeneous
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_sum_mul_le_multivariate_polynomial_homogeneous_2 _ _).trans
      (mul_le_mul_of_nonneg_left ih (house_sum_nonneg_multivariate_polynomial_homogeneous_2 _))

theorem house_sum_smul_le (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_multivariate_polynomial_homogeneous_2 (u • p) ≤ house_sum_multivariate_polynomial_homogeneous_2 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, house_sum_neg]

omit [NumberField F] in
theorem support_card_bound_degree (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  calc p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) fun m _ m' _ h ↦ ?_
        · have h1 := (MvPolynomial.le_totalDegree hm).trans hp
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at h1
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · ext i
          fin_cases i
          exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

theorem house_sum_bound_degree_log (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ}
    (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    house_sum_multivariate_polynomial_homogeneous_2 p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  calc house_sum_multivariate_polynomial_homogeneous_2 p ≤ p.support.card • Real.exp L :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ log_max_one_le_exp_bound_multivariate_polynomial_homogeneous (hL m)
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast support_card_bound_degree p hp

def house_sum_bivariate_poly (p : MvPolynomial (Fin 2) F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem iterated_house_nonneg (p : MvPolynomial (Fin 2) F) : 0 ≤ house_sum_bivariate_poly p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem house_sum_extend_support_multivariate_polynomial_homogeneous_3 (p : MvPolynomial (Fin 2) F) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    house_sum_bivariate_poly p = ∑ e ∈ s, house (p.coeff e) := by
  refine Finset.sum_subset hs fun e _ he ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 he, house_zero_eq_zero_multivariate_polynomial_homogeneous]

theorem coeff_house_le_iterated_house (p : MvPolynomial (Fin 2) F) (e : Fin 2 →₀ ℕ) :
    house (p.coeff e) ≤ house_sum_bivariate_poly p := by
  rw [house_sum_extend_support_multivariate_polynomial_homogeneous_3 p (Finset.subset_insert e p.support)]
  exact Finset.single_le_sum (f := fun e ↦ house (p.coeff e)) (fun _ _ ↦ house_nonneg _)
    (Finset.mem_insert_self e _)

theorem house_sum_monomial_multivariate_polynomial_homogeneous_3 (e : Fin 2 →₀ ℕ) (c : F) :
    house_sum_bivariate_poly (MvPolynomial.monomial e c) = house c := by
  rw [house_sum_extend_support_multivariate_polynomial_homogeneous_3 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem iterated_house_add_le (p q : MvPolynomial (Fin 2) F) :
    house_sum_bivariate_poly (p + q) ≤ house_sum_bivariate_poly p + house_sum_bivariate_poly q := by
  classical
  rw [house_sum_extend_support_multivariate_polynomial_homogeneous_3 (p + q) MvPolynomial.support_add,
    house_sum_extend_support_multivariate_polynomial_homogeneous_3 p Finset.subset_union_left,
    house_sum_extend_support_multivariate_polynomial_homogeneous_3 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by simpa using house_add_le (p.coeff e) (q.coeff e)

theorem house_zero_eq_zero_height_bound_transcendence_2 : house_sum_bivariate_poly (0 : MvPolynomial (Fin 2) F) = 0 := by
  simp [house_sum_bivariate_poly]

theorem house_sum_finsum_le_multivariate_polynomial_homogeneous_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    house_sum_bivariate_poly (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house_sum_bivariate_poly (f i) :=
  Finset.le_sum_of_subadditive _ house_zero_eq_zero_height_bound_transcendence_2.le iterated_house_add_le s f

theorem house_mul_le_mul_height_bound_transcendence (p q : MvPolynomial (Fin 2) F) :
    house_sum_bivariate_poly (p * q) ≤ house_sum_bivariate_poly p * house_sum_bivariate_poly q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (house_sum_finsum_le_multivariate_polynomial_homogeneous_3 _ _).trans ?_
  rw [house_sum_bivariate_poly, house_sum_bivariate_poly, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (house_sum_finsum_le_multivariate_polynomial_homogeneous_3 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [house_sum_monomial_multivariate_polynomial_homogeneous_3]
  exact house_mul_le _ _

theorem gauss_norm_one_poly_le_one : house_sum_bivariate_poly (1 : MvPolynomial (Fin 2) F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, house_sum_monomial_multivariate_polynomial_homogeneous_3, house_one_eq_one_multivariate_polynomial_homogeneous]

theorem house_sum_pow_le (p : MvPolynomial (Fin 2) F) (k : ℕ) :
    house_sum_bivariate_poly (p ^ k) ≤ house_sum_bivariate_poly p ^ k := by
  induction k with
  | zero => simpa using gauss_norm_one_poly_le_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (house_mul_le_mul_height_bound_transcendence _ _).trans (mul_le_mul_of_nonneg_right ih (iterated_house_nonneg _))

theorem house_sum_C_mul_X (c : F) (i : Fin 2) :
    house_sum_bivariate_poly (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, house_sum_monomial_multivariate_polynomial_homogeneous_3]

theorem house_sum_X (i : Fin 2) : house_sum_bivariate_poly (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 1 := by
  rw [MvPolynomial.X, house_sum_monomial_multivariate_polynomial_homogeneous_3, house_one_eq_one_multivariate_polynomial_homogeneous]

theorem house_sum_X0_minus_jX1 (j : ℕ) :
    house_sum_bivariate_poly (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (iterated_house_add_le _ _).trans ?_
  rw [house_sum_X, house_sum_C_mul_X, neg_bounded_growth_and_height_estimates, house_nat_cast_eq]

theorem house_det_bound_house_height_properties {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have det_bound_divisibility : ((M.det : 𝓞 F) : F) = (M.map (algebraMap (𝓞 F) F)).det := RingHom.map_det _ M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, det_bound_divisibility, ← place_apply]
  have := Matrix.det_le (abv := place φ) fun i j ↦ (norm_embedding_le_house _ φ).trans (h i j)
  rwa [nsmul_eq_mul] at this

theorem x_dvd_algebra_norm (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton, ← Int.cast_natCast,
    Int.natCast_natAbs] at h
  rcases abs_choice (Algebra.norm ℤ x) with e | e <;> rw [e] at h
  · exact h
  · simpa using h.neg_right

end

end multivariate_polynomial_homogeneous
