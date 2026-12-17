import Proofs.bivariate_wronskian_bounds

noncomputable section
namespace bounded_height_framework.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem house_nonneg_root_height_bounds_3_2 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem house_zero_root_height_bounds_3_2 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem house_one_le : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

private theorem house_add_le_root_height_bounds_3_2 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem house_mul_le_root_height_bounds_3_2 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem house_neg_eq_root_height_bounds_3_2 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

private theorem house_sum_le_sum_house_root_height_bounds_3 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [house_zero_root_height_bounds_3_2]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (house_add_le_root_height_bounds_3_2 _ _).trans (by linarith)

private theorem house_nsmul_le (n : ℕ) (x : 𝓞 F) : house (((n • x : 𝓞 F)) : F) ≤ n * house (x : F) := by
  induction n with
  | zero => rw [zero_nsmul, house_zero_root_height_bounds_3_2]; simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (house_add_le_root_height_bounds_3_2 _ _).trans ?_
    rw [Nat.cast_succ]
    linarith

def bounded_coeff_house (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((coeff_pair_root_height_bounds_3 P e : 𝓞 F) : F) ≤ B

theorem bounded_coeff_house.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : bounded_coeff_house P B) (hB : B ≤ B') : bounded_coeff_house P B' :=
  fun e => (h e).trans hB

theorem bounded_coeff_house.nonneg_s {P : (𝓞 F)[X][X]} {B : ℝ} (h : bounded_coeff_house P B) : 0 ≤ B :=
  (house_nonneg_root_height_bounds_3_2 _).trans (h (0, 0))

theorem bounded_coeff_house.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : bounded_coeff_house P B) (hQ : bounded_coeff_house Q C) :
    bounded_coeff_house (P + Q) (B + C) := fun e => by
  unfold coeff_pair_root_height_bounds_3
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (house_add_le_root_height_bounds_3_2 _ _).trans (add_le_add (hP e) (hQ e))

theorem bounded_coeff_house.tag_negate {P : (𝓞 F)[X][X]} {B : ℝ} (hP : bounded_coeff_house P B) : bounded_coeff_house (-P) B := fun e => by
  unfold coeff_pair_root_height_bounds_3
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, house_neg_eq_root_height_bounds_3_2]
  exact hP e

theorem bounded_coeff_house.sub_2 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : bounded_coeff_house P B) (hQ : bounded_coeff_house Q C) :
    bounded_coeff_house (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.tag_negate

private theorem antidiagonal_count_le (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤ (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem antidiagonal_count_nonneg (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem bounded_coeff_house.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (height_product_bound_height_invariance_and_dependence : degree_bound_root_height_bounds_3 A T P) (hP : bounded_coeff_house P B)
    (hQ : bounded_coeff_house Q C) : bounded_coeff_house (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg_s
  have hC := hQ.nonneg_s
  have log_height_bound_2 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (house_mul_le_root_height_bounds_3_2 _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_nonneg_root_height_bounds_3_2 _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (height_product_bound_height_invariance_and_dependence.2 x.1) (not_le.1 hy)), zero_mul,
          house_zero_root_height_bounds_3_2, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt height_product_bound_height_invariance_and_dependence.1 (not_le.1 hx)), Polynomial.coeff_zero,
        zero_mul, house_zero_root_height_bounds_3_2, if_neg hx]
      simp
  unfold coeff_pair_root_height_bounds_3
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (house_sum_le_sum_house_root_height_bounds_3 _ _).trans (Finset.sum_le_sum fun x _ => house_sum_le_sum_house_root_height_bounds_3 _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => log_height_bound_2 x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) * (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (antidiagonal_count_le i A) (antidiagonal_count_le j T)
          (antidiagonal_count_nonneg j T) (by positivity)) le_rfl (mul_nonneg hB hC) (by positivity)

theorem derivative_coeff_commute {R : Type} [CommRing R] (u : R[X][X]) (i : ℕ) : (partial_derivative_x u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [partial_derivative_x, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push_neg at h
    rw [h, derivative_zero]

theorem bounded_coeff_house.bounded_complexity_derivative {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (height_product_bound_height_invariance_and_dependence : degree_bound_root_height_bounds_3 A T P) (hP : bounded_coeff_house P B) :
    bounded_coeff_house (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg_s
  unfold coeff_pair_root_height_bounds_3
  simp only
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ A
  · rw [show P.coeff (i + 1) * ((i : (𝓞 F)[X]) + 1) = (i + 1) • P.coeff (i + 1) by
      rw [nsmul_eq_mul]; push_cast; ring, Polynomial.coeff_smul]
    exact (house_nsmul_le _ _).trans
      (mul_le_mul (by exact_mod_cast hi) (hP (i + 1, j)) (house_nonneg_root_height_bounds_3_2 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt height_product_bound_height_invariance_and_dependence.1 (by omega)), zero_mul,
      Polynomial.coeff_zero, house_zero_root_height_bounds_3_2]
    exact mul_nonneg (Nat.cast_nonneg _) hB

theorem bounded_coeff_house.partial_derivative_x {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (height_product_bound_height_invariance_and_dependence : degree_bound_root_height_bounds_3 A T P) (hP : bounded_coeff_house P B) :
    bounded_coeff_house (partial_derivative_x P) (T * B) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg_s
  unfold coeff_pair_root_height_bounds_3
  simp only
  rw [derivative_coeff_commute, Polynomial.coeff_derivative]
  by_cases hj : j + 1 ≤ T
  · rw [show (P.coeff i).coeff (j + 1) * ((j : 𝓞 F) + 1) = (j + 1) • (P.coeff i).coeff (j + 1) by
      rw [nsmul_eq_mul]; push_cast; ring]
    exact (house_nsmul_le _ _).trans
      (mul_le_mul (by exact_mod_cast hj) (hP (i, j + 1)) (house_nonneg_root_height_bounds_3_2 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (height_product_bound_height_invariance_and_dependence.2 i) (by omega)), zero_mul,
      house_zero_root_height_bounds_3_2]
    exact mul_nonneg (Nat.cast_nonneg _) hB

section Box
variable {R : Type} [CommRing R]

theorem degree_bound_root_height_bounds_3.mono {A T A' T' : ℕ} {u : R[X][X]} (h : degree_bound_root_height_bounds_3 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    degree_bound_root_height_bounds_3 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem degree_bound_root_height_bounds_3.bounded_complexity_derivative {A T : ℕ} {u : R[X][X]} (h : degree_bound_root_height_bounds_3 A T u) : degree_bound_root_height_bounds_3 A T (Polynomial.derivative u) := by
  refine ⟨(Polynomial.natDegree_derivative_le u).trans (by have := h.1; omega), fun i => ?_⟩
  rw [Polynomial.coeff_derivative, show u.coeff (i + 1) * ((i : R[X]) + 1) = (i + 1) • u.coeff (i + 1) by
    rw [nsmul_eq_mul]; push_cast; ring]
  exact (Polynomial.natDegree_smul_le _ _).trans (h.2 _)

theorem degree_bound_root_height_bounds_3.partial_derivative_x {A T : ℕ} {u : R[X][X]} (h : degree_bound_root_height_bounds_3 A T u) : degree_bound_root_height_bounds_3 A T (partial_derivative_x u) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, fun i => ?_⟩
  · rw [derivative_coeff_commute, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 (by exact_mod_cast hi)),
      Polynomial.derivative_zero]
  · rw [derivative_coeff_commute]
    exact (Polynomial.natDegree_derivative_le _).trans (by have := h.2 i; omega)

theorem pair_construction_satisfies_height_bound (e : ℕ × ℕ) : degree_bound_root_height_bounds_3 e.1 e.2 (monomial_pair_root_height_bounds_3 e : R[X][X]) := by
  refine ⟨Polynomial.natDegree_monomial_le _, fun i => ?_⟩
  simp only [monomial_pair_root_height_bounds_3, Polynomial.coeff_monomial]
  split_ifs
  · exact Polynomial.natDegree_monomial_le _
  · simp

theorem components_bounded {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) : (index_pair_decode A T k).1 ≤ A ∧ (index_pair_decode A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).1.isLt, Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).2.isLt⟩

theorem coefficient_extraction_root_height_bounds_3 (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    coeff_pair_root_height_bounds_3 (eval_substitute G) (i, j) = ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [coeff_pair_root_height_bounds_3, eval_substitute, Polynomial.coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, Polynomial.coeff_C_mul_X_pow, Polynomial.algebraMap_eq]

theorem monic_homogeneous_degree_structure.arithmetic_identity {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_degree_structure a N G) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  by_cases hi : i ≤ N
  · refine ⟨hi, ?_⟩
    have h1 := hG.hom i hi (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem monic_homogeneous_degree_structure.implies_height_bound_root_height_bounds_3 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_degree_structure a N G) :
    degree_bound_root_height_bounds_3 N (a * N) (eval_substitute G) := by
  refine ⟨(Polynomial.natDegree_map_le).trans hG.deg.le, fun i => ?_⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have := coefficient_extraction_root_height_bounds_3 G i j
  simp only [coeff_pair_root_height_bounds_3] at this
  rw [this]
  refine Finset.sum_eq_zero fun m hm => if_neg fun hjm => ?_
  obtain ⟨-, h⟩ := hG.arithmetic_identity hm
  have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have : (a * N : ℕ) < j := by exact_mod_cast hj
  omega

end Box

theorem at_one_root_height_bounds_3 (e : ℕ × ℕ) : bounded_coeff_house (monomial_pair_root_height_bounds_3 e : (𝓞 F)[X][X]) 1 := by
  rintro ⟨i, j⟩
  simp only [coeff_pair_root_height_bounds_3, monomial_pair_root_height_bounds_3, Polynomial.coeff_monomial]
  by_cases h1 : e.1 = i
  · rw [if_pos h1, Polynomial.coeff_monomial]
    split_ifs
    · exact house_one_le
    · rw [house_zero_root_height_bounds_3_2]
      norm_num
  · rw [if_neg h1, Polynomial.coeff_zero, house_zero_root_height_bounds_3_2]
    norm_num

theorem monic_homogeneous_degree_structure.house_bound_implies {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hG : monic_homogeneous_degree_structure a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    bounded_coeff_house (eval_substitute G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [coefficient_extraction_root_height_bounds_3]
  refine (house_sum_le_sum_house_root_height_bounds_3 _ _).trans ?_
  have hle : ∀ m, house ((((G.coeff i).coeff m : 𝓞 F)) : F) ≤ Real.exp Λ := fun m =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).1 (hΛ i m))
  have hcard : ((G.coeff i).support.filter (fun m => j = m 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h1 := (hG.arithmetic_identity hm.1).2
    have h2 := (hG.arithmetic_identity hm'.1).2
    have h3 := hm.2
    have h4 := hm'.2
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  calc ∑ m ∈ (G.coeff i).support, house (((if j = m 1 then (G.coeff i).coeff m else 0 : 𝓞 F)) : F)
      = ∑ m ∈ (G.coeff i).support.filter (fun m => j = m 1), house ((((G.coeff i).coeff m : 𝓞 F)) : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · rfl
        · exact house_zero_root_height_bounds_3_2
    _ ≤ ∑ _m ∈ (G.coeff i).support.filter (fun m => j = m 1), Real.exp Λ := Finset.sum_le_sum fun m _ => hle m
    _ = ((G.coeff i).support.filter (fun m => j = m 1)).card * Real.exp Λ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.exp Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    _ = Real.exp Λ := one_mul _

private theorem quartic_bound_inequality {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * B ^ 2 ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by
        gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) :=
        mul_le_mul (by norm_num) (mul_le_mul (pow_le_pow_right₀ hx (by norm_num))
          (pow_le_pow_right₀ hy (by norm_num)) (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ = K := by rw [hK]; ring

private theorem linear_bound_inequality_root_height_bounds_3 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) : (n + 1) * (m + 1) * ((n + 1) * B) ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * ((n + 1) * B) = (n + 1) ^ 2 * (m + 1) * B := by ring
    _ ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 := by
        have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
        have h2 : m + 1 ≤ (m + 1) ^ 4 := by
          calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
            _ ≤ (m + 1) ^ 4 := pow_le_pow_right₀ hy (by norm_num)
        have h3 : B ≤ B ^ 2 := by nlinarith
        have h4 : (n + 1) ^ 2 * (m + 1) * B ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith) (by positivity)
        nlinarith [h4, show (0 : ℝ) ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 by positivity]
    _ = K * B ^ 2 := by rw [hK]

private theorem log_max_bound_root_height_bounds_3 {h K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hh : h ≤ K * Real.exp Λ ^ 2) :
    Real.log (max 1 h) ≤ 2 * Λ + Real.log K := by
  have hE : 1 ≤ Real.exp Λ ^ 2 := one_le_pow₀ (Real.one_le_exp hΛ)
  have h1 : 1 ≤ K * Real.exp Λ ^ 2 := one_le_mul_of_one_le_of_one_le hK hE
  calc Real.log (max 1 h) ≤ Real.log (K * Real.exp Λ ^ 2) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le h1 hh)
    _ = 2 * Λ + Real.log K := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
        push_cast
        ring

theorem height_log_bound_holds_unconditionally : height_log_bound_property := by
  intro a N F _ _ index_type_b_index_type_construction Λ hΛ hG h_deg
  have hB : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hK1 : (1 : ℝ) ≤ (house_bound_coefficient_root_height_bounds_3 a N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by unfold house_bound_coefficient_root_height_bounds_3; positivity)
  have hK : (house_bound_coefficient_root_height_bounds_3 a N : ℝ) = 64 * ((N : ℝ) + 1) ^ 6 * (((a * N : ℕ) : ℝ) + 1) ^ 4 := by
    unfold house_bound_coefficient_root_height_bounds_3
    push_cast
    ring
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((a * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn : (N : ℝ) ≤ N + 1 := by linarith
  have height_product_bound_height_invariance_and_dependence : degree_bound_root_height_bounds_3 N (a * N) (eval_substitute index_type_b_index_type_construction) := hG.implies_height_bound_root_height_bounds_3
  have h_min_spec : bounded_coeff_house (eval_substitute index_type_b_index_type_construction) (Real.exp Λ) := hG.house_bound_implies h_deg
  have predicate_closed := height_product_bound_height_invariance_and_dependence.bounded_complexity_derivative
  have hg := h_min_spec.bounded_complexity_derivative height_product_bound_height_invariance_and_dependence
  have h_partial_deriv_bound := height_product_bound_height_invariance_and_dependence.partial_derivative_x
  have ht := h_min_spec.partial_derivative_x height_product_bound_height_invariance_and_dependence
  have degree_bound_5 : ∀ A k, A ≤ N → degree_bound_root_height_bounds_3 N (a * N) (monomial_pair_root_height_bounds_3 (index_pair_decode A (a * N) k) : (𝓞 F)[X][X]) := fun A k hA =>
    (pair_construction_satisfies_height_bound _).mono ((components_bounded k).1.trans hA) (components_bounded k).2
  have h_linear_map_3 : (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * ((N + 1) * Real.exp Λ) ≤
      (house_bound_coefficient_root_height_bounds_3 a N : ℝ) * Real.exp Λ ^ 2 := linear_bound_inequality_root_height_bounds_3 hn hm hB hK
  have reduce_polynomial_identity_to_S : ∀ c : ℝ, 0 ≤ c → c ≤ N + 1 →
      (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * (c * Real.exp Λ) ≤ (house_bound_coefficient_root_height_bounds_3 a N : ℝ) * Real.exp Λ ^ 2 :=
    fun c hc0 hc => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by linarith))
      (by positivity)) h_linear_map_3
  have hR : ∀ k, bounded_coeff_house (wronskian_outer (eval_substitute index_type_b_index_type_construction) (monomial_pair_root_height_bounds_3 (index_pair_decode (N - 1) (a * N) k)))
      ((house_bound_coefficient_root_height_bounds_3 a N : ℝ) * Real.exp Λ ^ 2) := by
    intro k
    have hu := at_one_root_height_bounds_3 (F := F) (index_pair_decode (N - 1) (a * N) k)
    have hk := degree_bound_5 (N - 1) k (Nat.sub_le _ _)
    have h1 : bounded_coeff_house (wronskian_inner (eval_substitute index_type_b_index_type_construction) (monomial_pair_root_height_bounds_3 (index_pair_decode (N - 1) (a * N) k))) _ :=
      (bounded_coeff_house.mul predicate_closed hg (hu.partial_derivative_x hk)).sub_2 (bounded_coeff_house.mul h_partial_deriv_bound ht (hu.bounded_complexity_derivative hk))
    have h2 : bounded_coeff_house (wronskian_inner (eval_substitute index_type_b_index_type_construction) (derivative (eval_substitute index_type_b_index_type_construction))) _ :=
      (bounded_coeff_house.mul predicate_closed hg (hg.partial_derivative_x predicate_closed)).sub_2 (bounded_coeff_house.mul h_partial_deriv_bound ht (hg.bounded_complexity_derivative predicate_closed))
    exact ((bounded_coeff_house.mul predicate_closed hg h1).sub_2 (bounded_coeff_house.mul hk hu h2)).mono
      ((le_of_eq (by ring)).trans (quartic_bound_inequality hn hm hK))
  refine ⟨fun o c => log_max_bound_root_height_bounds_3 hK1 hΛ ?_, fun o c => log_max_bound_root_height_bounds_3 hK1 hΛ ?_⟩
  · induction c using Fin.addCases with
    | left curry_pair =>
      simp only [big_matrix_root_height_bounds_3, Fin.addCases_left]
      exact hR curry_pair _
    | right option_indexed_sequence =>
      simp only [big_matrix_root_height_bounds_3, Fin.addCases_right]
      exact (bounded_coeff_house.mul height_product_bound_height_invariance_and_dependence h_min_spec (at_one_root_height_bounds_3 _)).tag_negate.mono
        ((le_of_eq (by ring)).trans (reduce_polynomial_identity_to_S 1 zero_le_one (by linarith))) _
  · induction c using Fin.addCases with
    | left tau_to_symplectic =>
      simp only [small_matrix, Fin.addCases_left]
      exact (bounded_coeff_house.mul (degree_bound_5 (N - 1) tau_to_symplectic (Nat.sub_le _ _)) (at_one_root_height_bounds_3 _) h_min_spec).mono
        ((le_of_eq (by ring)).trans (reduce_polynomial_identity_to_S 1 zero_le_one (by linarith))) _
    | right cayley_transform_cayley_transform_exponential =>
      simp only [small_matrix, Fin.addCases_right]
      exact (bounded_coeff_house.mul (degree_bound_5 (N - 1) cayley_transform_cayley_transform_exponential (Nat.sub_le _ _)) (at_one_root_height_bounds_3 _) hg).mono
        ((le_of_eq (by ring)).trans (reduce_polynomial_identity_to_S N hn hnn)) _

end bounded_height_framework.D
