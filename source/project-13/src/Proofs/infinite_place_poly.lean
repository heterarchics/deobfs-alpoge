import Proofs.dehomog_bezout_height

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module

namespace infinite_place_poly_bounds

variable {F : Type} [Field F]

private theorem infinite_place_triangle_ineq (w : InfinitePlace F) (a b : F) : w (a + b) ≤ w a + w b := by
  simpa only [InfinitePlace.coe_apply] using w.1.add_le a b

private theorem infinite_place_sub_triangle_infinite_place_poly_bounds (w : InfinitePlace F) (a b : F) : w (a - b) ≤ w a + w b := by
  have h := w.1.add_le a (-b)
  rw [AbsoluteValue.map_neg] at h
  simpa only [InfinitePlace.coe_apply, sub_eq_add_neg] using h

private theorem infinite_place_nat_mul (w : InfinitePlace F) (k : ℕ) (a : F) : w (k * a) = k * w a := by
  rw [map_mul, InfinitePlace.map_natCast]

private theorem infinite_place_subadditive_nat_mul (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤
    w x + j * w y :=
  (infinite_place_triangle_ineq w x _).trans_eq (by rw [infinite_place_nat_mul])

def mv_polynomial_two_to_univariate {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)

theorem univariate_eval_matches_bivariate_eval {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (mv_polynomial_two_to_univariate G).eval c = eval_two_var_poly G c 1 := by
  simp [mv_polynomial_two_to_univariate, eval_two_var_poly, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]

theorem finsupp_degree_fin2_eq_sum_infinite_place_poly_bounds (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem homogeneous_coeff_degree_sum {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    {m : Fin 2 →₀ ℕ} (hm : G.coeff m ≠ 0) : m 0 + m 1 = q := by
  rw [← finsupp_degree_fin2_eq_sum_infinite_place_poly_bounds]
  by_contra h
  exact hm (hG.coeff_eq_zero h)

theorem homogeneous_univariate_natDegree_bound {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : (mv_polynomial_two_to_univariate G).natDegree ≤ q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have h := homogeneous_coeff_degree_sum hG (MvPolynomial.mem_support_iff.mp hm)
  omega

theorem coeff_univariate_eq_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mv_polynomial_two_to_univariate G).coeff k = ∑ m ∈ G.support, if k = m 0 then G.coeff m else 0 := by
  simp [mv_polynomial_two_to_univariate]

theorem univariate_nonzero_of_homogeneous {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0) : mv_polynomial_two_to_univariate G ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  intro hP
  have hc := congrArg (fun P => Polynomial.coeff P (m₀ 0)) hP
  simp only [coeff_univariate_eq_sum, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    exact hm₀ hc
  · intro m hm kernel_nonzero
    rw [ite_eq_right_iff]
    intro heq
    have h1 := homogeneous_coeff_degree_sum hG (MvPolynomial.mem_support_iff.mp hm)
    have h2 := homogeneous_coeff_degree_sum hG hm₀
    refine absurd ?_ kernel_nonzero
    ext i
    fin_cases i
    · exact heq.symm
    · simp only [Fin.mk_one]
      omega
  · intro hm
    exact absurd (MvPolynomial.mem_support_iff.mpr hm₀) hm

open Classical in
theorem homogeneous_root_count_bound [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
    (s : Finset ℕ) : (s.filter fun j : ℕ => eval_two_var_poly G (-(j : 𝓞 F)) 1 = 0).card ≤ q := by
  classical
  have hP := univariate_nonzero_of_homogeneous hG h0
  calc _ ≤ (mv_polynomial_two_to_univariate G).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : 𝓞 F)) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp [Polynomial.mem_roots hP, univariate_eval_matches_bivariate_eval, hj.2]
        · intro a _ b _ hab
          simpa using hab
    _ ≤ (mv_polynomial_two_to_univariate G).roots.card := Multiset.toFinset_card_le _
    _ ≤ (mv_polynomial_two_to_univariate G).natDegree := Polynomial.card_roots' _
    _ ≤ q := homogeneous_univariate_natDegree_bound hG

theorem infinite_places_bounded_by_degree [NumberField F] : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos

theorem no_two_close_values_at_place (w : InfinitePlace F) (x y : F) {n j j' : ℕ} (hj' : j' < n + 1) (hlt : j < j')
    (h : 2 * (n + 1) * w (x + j * y) < max (w x) (w y))
    (h' : 2 * (n + 1) * w (x + j' * y) < max (w x) (w y)) : False := by
  have hy : w y ≤ w (x + j' * y) + w (x + j * y) := by
    have e : (((j' - j : ℕ) : F)) * y = (x + j' * y) - (x + j * y) := by
      push_cast [Nat.cast_sub hlt.le]
      ring
    have h1 := infinite_place_sub_triangle_infinite_place_poly_bounds w (x + j' * y) (x + j * y)
    rw [← e, infinite_place_nat_mul] at h1
    have h2 : (1 : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    nlinarith [apply_nonneg w y]
  have hx : w x ≤ w (x + j * y) + j * w y := by
    have h1 := infinite_place_sub_triangle_infinite_place_poly_bounds w (x + j * y) (j * y)
    rwa [add_sub_cancel_right, infinite_place_nat_mul] at h1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hA := apply_nonneg w (x + j * y)
  have hB := apply_nonneg w (x + j' * y)
  have hM : max (w x) (w y) ≤ (n + 1) * (w (x + j * y) + w (x + j' * y)) := by
    refine max_le ?_ ?_
    · nlinarith [apply_nonneg w y]
    · nlinarith
  nlinarith

theorem at_most_one_small_valuation_in_arithmetic_progression (w : InfinitePlace F) (x y : F) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra kernel_nonzero
  rcases lt_or_gt_of_ne kernel_nonzero with hab | hab
  · exact no_two_close_values_at_place w x y hb.1 hab ha.2 hb.2
  · exact no_two_close_values_at_place w x y ha.1 hab hb.2 ha.2

theorem log_bound_subtraction {H M A c : ℝ} (omega1_relation : 0 ≤ M) (hA : M = 0 → A = 0) (combined_geometry_hyp : M ≤ c * A) (hc : 1 ≤ c)
    (hH : H ≤ Real.log M) : H - Real.log c ≤ Real.log A := by
  rcases eq_or_lt_of_le omega1_relation with h0 | hpos
  · rw [hA h0.symm, Real.log_zero]
    rw [← h0, Real.log_zero] at hH
    linarith [Real.log_nonneg hc]
  · have h_num_ne_zero : 0 < A := by
      by_contra hle
      nlinarith
    have := Real.log_le_log hpos combined_geometry_hyp
    rw [Real.log_mul (by positivity) h_num_ne_zero.ne'] at this
    linarith

end infinite_place_poly_bounds

open infinite_place_poly_bounds in
theorem restatement_of_small_valuation_bound : infinite_place_poly_bounds := by
  intro F _ _ q G h_min_spec hG x y H hH
  classical
  let n := finrank ℚ F + q
  let small : InfinitePlace F → Finset ℕ := fun w =>
    (Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
  let zeros : Finset ℕ := (Finset.range (n + 1)).filter fun j : ℕ => eval_two_var_poly G (-(j : 𝓞 F)) 1 = 0
  have hcard : (zeros ∪ Finset.univ.biUnion small).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have h1 : (Finset.univ.biUnion small).card ≤ finrank ℚ F :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun w _ => at_most_one_small_valuation_in_arithmetic_progression w _ _ n).trans
        (by simpa using infinite_places_bounded_by_degree (F := F)))
    have h2 : zeros.card ≤ q := homogeneous_root_count_bound hG h_min_spec _
    have := Finset.card_union_le zeros (Finset.univ.biUnion small)
    omega
  obtain ⟨j, hj, h_mem_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at h_mem_not_mem
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  refine ⟨j, by omega, fun hz => h_mem_not_mem.1 (Finset.mem_filter.mpr ⟨hj, hz⟩), fun w => ?_⟩
  have hw : ¬ 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F)) :=
    fun hlt => h_mem_not_mem.2 w (Finset.mem_filter.mpr ⟨hj, hlt⟩)
  have hcast : ((n : ℕ) : ℝ) + 1 = (finrank ℚ F : ℝ) + q + 1 := by push_cast [n]; ring
  refine log_bound_subtraction (le_max_of_le_left (apply_nonneg w _)) (fun h0 => ?_) ?_ ?_ (hH w)
  · have hx : w (x : F) = 0 := le_antisymm (h0 ▸ le_max_left _ _) (apply_nonneg w _)
    have hy : w (y : F) = 0 := le_antisymm (h0 ▸ le_max_right _ _) (apply_nonneg w _)
    have := infinite_place_subadditive_nat_mul w j x y
    rw [hx, hy, mul_zero, add_zero] at this
    exact le_antisymm this (apply_nonneg w _)
  · rw [← hcast]
    exact not_lt.mp hw
  · rw [← hcast]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

end bounded_height_framework.height_bound_framework

end

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

variable {F : Type} [Field F] [NumberField F]

private theorem house_zero_eq_zero_height_bound_framework_4 : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def house_sum_of_coeffs (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem house_sum_nonneg_height_bound_framework_4 (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ house_sum_of_coeffs P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem house_sum_extend_support_height_bound_framework_4 (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : house_sum_of_coeffs P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact house_zero_eq_zero_height_bound_framework_4

private theorem house_coeff_le_house_sum_height_bound_framework_4 (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ house_sum_of_coeffs P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, house_zero_eq_zero_height_bound_framework_4]
    exact house_sum_nonneg_height_bound_framework_4 P

private theorem subadditivity_of_weight_function (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_of_coeffs (P + Q) ≤ house_sum_of_coeffs P + house_sum_of_coeffs Q := by
  classical
  rw [house_sum_extend_support_height_bound_framework_4 (P + Q) (support_add (p := P) (q := Q)),
    house_sum_extend_support_height_bound_framework_4 P Finset.subset_union_left,
        house_sum_extend_support_height_bound_framework_4 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem house_sum_finset_le {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_of_coeffs (∑ i ∈ s, P i) ≤ ∑ i ∈ s, house_sum_of_coeffs (P i) :=
  Finset.le_sum_of_subadditive house_sum_of_coeffs (by simp [house_sum_of_coeffs]) subadditivity_of_weight_function s P

private theorem house_sum_monomial_le (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    house_sum_of_coeffs (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [house_sum_extend_support_height_bound_framework_4 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem house_sum_mul_le_height_bound_framework_4 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    house_sum_of_coeffs (P * Q) ≤ house_sum_of_coeffs P * house_sum_of_coeffs Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : house_sum_of_coeffs P * house_sum_of_coeffs Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold house_sum_of_coeffs
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (house_sum_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (house_sum_finset_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (house_sum_monomial_le _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem house_sum_one_le_one_height_bound_framework_4 : house_sum_of_coeffs (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (house_sum_monomial_le 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem norm_le_pow_of_pow (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    house_sum_of_coeffs (P ^ n) ≤ house_sum_of_coeffs P ^ n := by
  induction n with
  | zero => simpa using house_sum_one_le_one_height_bound_framework_4
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (house_sum_mul_le_height_bound_framework_4 _ _).trans
      (mul_le_mul_of_nonneg_right ih (house_sum_nonneg_height_bound_framework_4 P))

private theorem house_of_integer_cast_height_bound_framework_4 (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem norm_X_one_le_one : house_sum_of_coeffs (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (house_sum_monomial_le _ 1).trans ?_
  have := house_of_integer_cast_height_bound_framework_4 (F := F) 1
  push_cast at this
  simp [this]

private theorem weight_bound_linear_polynomial (j : ℕ) :
    house_sum_of_coeffs (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1)
          ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (subadditivity_of_weight_function _ _).trans ?_
  refine (add_le_add (house_sum_monomial_le _ _) (house_sum_monomial_le _ _)).trans ?_
  rw [house_of_integer_cast_height_bound_framework_4, house_of_integer_cast_height_bound_framework_4]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem substitution_decomposition_height_bound_framework_4 (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    shear_map j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [shear_map, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem homogeneous_degree_sum_height_bound_framework_4 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem support_card_le_pow_height {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_)
            (fun d hd e he hde => ?_)
        · have := homogeneous_degree_sum_height_bound_framework_4 hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := homogeneous_degree_sum_height_bound_framework_4 hG hd
          have h2 := homogeneous_degree_sum_height_bound_framework_4 hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem house_bound_by_exp (c : 𝓞 F) {B : ℝ} (h : log_house c ≤ B) : house ((c : 𝓞 F) : F) ≤
    Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (log_house c) := by
    unfold log_house
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (log_house c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem weight_bound_homogeneous_substitution {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, log_house (G.coeff i) ≤ B) :
    house_sum_of_coeffs (shear_map (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [substitution_decomposition_height_bound_framework_4]
  refine (house_sum_finset_le _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have log_height_bound : ∀ d ∈ G.support, house_sum_of_coeffs
      (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := homogeneous_degree_sum_height_bound_framework_4 hG hd; omega
    calc _ ≤ house_sum_of_coeffs (C (G.coeff d)) * house_sum_of_coeffs ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          house_sum_mul_le_height_bound_framework_4 _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (house_sum_nonneg_height_bound_framework_4 _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (house_sum_monomial_le 0 _).trans (house_bound_by_exp _ (hc d))
          · refine (house_sum_mul_le_height_bound_framework_4 _ _).trans
                (mul_le_mul ?_ ?_ (house_sum_nonneg_height_bound_framework_4 _) (by positivity))
            · exact (norm_le_pow_of_pow _ _).trans
                  (pow_le_pow_left₀ (house_sum_nonneg_height_bound_framework_4 _) (weight_bound_linear_polynomial j) _)
            · exact (norm_le_pow_of_pow _ _).trans (pow_le_one₀ (house_sum_nonneg_height_bound_framework_4 _) norm_X_one_le_one)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, house_sum_of_coeffs (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum log_height_bound
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast support_card_le_pow_height hG) (by positivity)

theorem last_row_coefficient : dehomogenized_coefficient_bound := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have analytic_approx : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB)
        (one_le_pow₀ hj))
  have h_coeff_bound : house ((((shear_map (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤
      (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (house_coeff_le_house_sum_height_bound_framework_4 _ _).trans (weight_bound_homogeneous_substitution j hG hc)
  have nonvanishing_log_representation : log_house ((shear_map (j : 𝓞 F) G).coeff i) ≤
      Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold log_house
    exact Real.log_le_log (by positivity) (max_le analytic_approx h_coeff_bound)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end bounded_height_framework.height_bound_framework

end
