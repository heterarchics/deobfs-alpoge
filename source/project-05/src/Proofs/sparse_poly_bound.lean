module
public import Proofs.algebraic_height_bounds_4
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

variable {F : Type} [Field F] [NumberField F]

private def sparse_poly_bound (k B D : ℕ) (p : MvPolynomial (Fin 2) F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (d : ι → Fin 2 →₀ ℕ) (c : ι → F), Fintype.card ι ≤ k ∧
    (∀ i, ht (c i) ≤ B) ∧ (∀ i, d i 0 + d i 1 ≤ D) ∧ p = ∑ i, monomial (d i) (c i)

private theorem sparse_poly_bound.mono {k B D k' B' D' : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : sparse_poly_bound k B D p) (hk : k ≤ k') (hB : B ≤ B') (hD : D ≤ D') :
    sparse_poly_bound k' B' D' p := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  exact ⟨ι, _, d, c, hι.trans hk, fun i => (hc i).trans (by exact_mod_cast hB),
    fun i => (hd i).trans hD, rfl⟩

private theorem sparse_poly_const_algebraic_height_bounds_2 {c : F} {B : ℕ} (hc : ht c ≤ B) : sparse_poly_bound 1 B 0 (C c) :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => c, by simp, fun _ => hc, fun _ => by simp,
    by simp⟩

private theorem sparse_poly_zero (B D : ℕ) : sparse_poly_bound 0 B D (0 : MvPolynomial (Fin 2) F) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, fun i => i.elim, fun i => i.elim,
    by simp⟩

private theorem sparse_poly_bound.add {k k' B D : ℕ} {p q : MvPolynomial (Fin 2) F}
    (hp : sparse_poly_bound k B D p) (hq : sparse_poly_bound k' B D q) :
    sparse_poly_bound (k + k') B D (p + q) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  obtain ⟨κ, _, e, a, hκ, ha, he, rfl⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim d e, Sum.elim c a, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    omega
  · rintro (i | j)
    exacts [hc i, ha j]
  · rintro (i | j)
    exacts [hd i, he j]
  · rw [Fintype.sum_sum_type]
    rfl

private theorem sparse_poly_bound.mul {k B D k' B' D' : ℕ} {p q : MvPolynomial (Fin 2) F}
    (hp : sparse_poly_bound k B D p) (hq : sparse_poly_bound k' B' D' q) :
    sparse_poly_bound (k * k') (B + B') (D + D') (p * q) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  obtain ⟨κ, _, e, a, hκ, ha, he, rfl⟩ := hq
  refine ⟨ι × κ, inferInstance, fun x => d x.1 + e x.2, fun x => c x.1 * a x.2, ?_,
    fun x => ?_, fun x => ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hι hκ
  · push_cast
    exact (height_mul_le_add_height_bound_algebraic_independence _ _).trans (add_le_add (hc x.1) (ha x.2))
  · simp only [Finsupp.add_apply]
    have := hd x.1
    have := he x.2
    omega
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [monomial_mul_monomial]

private theorem sparse_poly_one : sparse_poly_bound 1 0 0 (1 : MvPolynomial (Fin 2) F) := by
  simpa using sparse_poly_const_algebraic_height_bounds_2 (c := (1 : F)) (B := 0) (by simp)

private theorem sparse_poly_bound.pow {k B D : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : sparse_poly_bound k B D p) (n : ℕ) : sparse_poly_bound (k ^ n) (n * B) (n * D) (p ^ n) := by
  induction n with
  | zero => simpa using sparse_poly_one
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hp

private theorem sparse_poly_finset_sum {ι : Type} {k B D : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial (Fin 2) F} (hf : ∀ i ∈ s, sparse_poly_bound k B D (f i)) :
    sparse_poly_bound (s.card * k) B D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sparse_poly_zero B D
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rwa [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]

private theorem height_sum_bound_computable_height_bounds_2_3 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [height_add_le_log2_add_height_bound_algebraic_independence (f a) (∑ i ∈ s, f i)]

private theorem sparse_poly_bound.tower_growth_inequalities {k B D : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : sparse_poly_bound k B D p) :
    p.totalDegree ≤ D ∧ ∀ m, ht (p.coeff m) ≤ k * ((B : ℝ) + 1) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  refine ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans ?_,
    fun m => ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact hd i
  · have nonvanishing_log_representation : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    rw [coeff_sum]
    simp only [coeff_monomial]
    refine (height_sum_bound_computable_height_bounds_2_3 _ _).trans ?_
    calc ∑ i, (ht (if d i = m then c i else 0) + Real.log 2) ≤ ∑ _i : ι, ((B : ℝ) + 1) := by
          refine Finset.sum_le_sum fun i _ => add_le_add ?_ nonvanishing_log_representation
          split_ifs
          exacts [hc i, by simp]
      _ ≤ k * ((B : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          gcongr

omit [NumberField F] in
private theorem support_degree_le_total_degree_algebraic_height_bounds_2 {P : MvPolynomial (Fin 2) F} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have h := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

omit [NumberField F] in
private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {P : MvPolynomial (Fin 2) F} {g : ℕ} (hP : P.totalDegree ≤ g) :
    P.support.card ≤ (g + 1) ^ 2 := by
  calc P.support.card ≤ (Finset.range (g + 1) ×ˢ Finset.range (g + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) ?_ ?_
        · intro m hm
          have := support_degree_le_total_degree_algebraic_height_bounds_2 (Finset.mem_coe.1 hm)
          simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
          omega
        · intro m _ m' _ h
          simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          exacts [h.1, h.2]
    _ = (g + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

private theorem height_bounded_poly_is_sparse {g : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : mv_poly_height_bounded_by g P) : sparse_poly_bound ((g + 1) ^ 2) g g P :=
  ⟨P.support, inferInstance, fun m => m.1, fun m => P.coeff m.1,
    by simpa using mv_poly_support_card_bound_height_and_support_cardinality_bounds hP.1, fun _ => hP.2 _,
    fun m => (support_degree_le_total_degree_algebraic_height_bounds_2 m.2).trans hP.1,
    by rw [Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)]; exact P.as_sum⟩

omit [NumberField F] in
private theorem bind1_expansion_two_vars (P : MvPolynomial (Fin 2) F) (Q : Fin 2 → MvPolynomial (Fin 2) F) :
    bind₁ Q P = ∑ m ∈ P.support, C (P.coeff m) * (Q 0 ^ m 0 * Q 1 ^ m 1) := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [bind₁_monomial, Finset.prod_subset (Finset.subset_univ _), Fin.prod_univ_two]
  intro i _ hi
  rw [Finsupp.notMem_support_iff.1 hi, pow_zero]

theorem main_result_111 : lift_implies_height_bounded_substitution := by
  intro G G' hG g F _ _ P Q hP hQ
  have log_height_bound : ∀ m ∈ P.support, sparse_poly_bound (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g)
      (g + (g * g + g * g)) (g * g + g * g) (C (P.coeff m) * (Q 0 ^ m 0 * Q 1 ^ m 1)) := by
    intro m hm
    have total_coeff_degree := (support_degree_le_total_degree_algebraic_height_bounds_2 hm).trans hP.1
    have house_pow_le_pow_house (i : Fin 2) (hi : m i ≤ g) :
        sparse_poly_bound (((g + 1) ^ 2) ^ g) (g * g) (g * g) (Q i ^ m i) :=
      ((height_bounded_poly_is_sparse (hQ i)).pow (m i)).mono
        (Nat.pow_le_pow_right (by positivity) hi) (Nat.mul_le_mul_right _ hi)
        (Nat.mul_le_mul_right _ hi)
    exact ((sparse_poly_const_algebraic_height_bounds_2 (hP.2 m)).mul ((house_pow_le_pow_house 0 (by omega)).mul (house_pow_le_pow_house 1 (by omega)))).mono
      (one_mul _).le le_rfl (zero_add _).le
  have hsum := ((sparse_poly_finset_sum _ log_height_bound).mono
    (Nat.mul_le_mul_right _ (mv_poly_support_card_bound_height_and_support_cardinality_bounds hP.1)) le_rfl le_rfl).tower_growth_inequalities
  rw [← bind1_expansion_two_vars] at hsum
  have h := hG.1
  have c1 : 1 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_double_iterate g)
  have c2 : 2 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_double_iterate g)
  have hg : g ≤ G^[2] g := h.le_iterate_self 2 g
  have hK : (g + 1) ^ 2 ≤ G^[4] g := h.two_pow_q_le_C (h.c_plus_8_le_C hg c1) (h.up c2 (by norm_num))
  have d_k_le_g : ((g + 1) ^ 2) ^ g ≤ G^[5] g := h.two_pow_q_le_C hK (h.up hg (by norm_num))
  have hA : (g + 1) ^ 2 * (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g) ≤ G^[7] g :=
    h.entropy_subadditive (h.up hK (by norm_num)) (h.entropy_subadditive d_k_le_g d_k_le_g)
  have hgg : g * g + g * g ≤ G^[4] g := h.c_plus_8_le_C (h.entropy_subadditive hg hg) (h.entropy_subadditive hg hg)
  have hB : g + (g * g + g * g) + 1 ≤ G^[6] g :=
    h.c_plus_8_le_C (h.c_plus_8_le_C (h.up hg (by norm_num)) hgg) (h.up c1 (by norm_num))
  have hX := hG.le (h.entropy_subadditive hA (h.up hB (by norm_num))) (by norm_num : 8 ≤ 99)
  have h_num_ne_zero : 0 < (g + 1) ^ 2 * (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g) := by positivity
  refine ⟨hsum.1.trans (le_trans ?_ hX), fun m => (hsum.2 m).trans ?_⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ h_num_ne_zero)
  · exact_mod_cast hX

end valuation_height_bounds_4.algebraic_height_bounds
