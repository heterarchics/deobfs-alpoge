import Mathlib

namespace E291425
open MvPolynomial
noncomputable section

abbrev hermitian_complex_structure (k : Type) [CommSemiring k] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) k

def complex_structure_matrix {k σ : Type} [CommSemiring k] (A : MvPolynomial σ k) : Prop := A ≠ 0 ∧ A.IsHomogeneous A.totalDegree

structure homogeneous_injective_system (k : Type) [Field k] (N : ℕ) where
  F : Fin (N + 1) → hermitian_complex_structure k N
  d : ℕ
  d_pos : 0 < d
  hom : ∀ i, (F i).IsHomogeneous d
  factorial_from_nonvanishing : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section subalgebra_extension_existence
variable {k σ : Type} [Field k] {A B : MvPolynomial σ k}
theorem aeval_smul_homogeneous_derivation_conductor_valuation_2 {L : Type} [CommRing L] [Algebra k L] {m : ℕ} (h : A.IsHomogeneous m) (c : L) (y : σ → L) :
    aeval (c • y) A = c ^ m * aeval y A := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  simp [mul_pow]

def grading_algebra_map : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial σ k) :=
  aeval ((Polynomial.X : Polynomial (MvPolynomial σ k)) • fun s => Polynomial.C (X s))

theorem grading_map_homogeneous_formula {m : ℕ} (h : A.IsHomogeneous m) : grading_algebra_map A = Polynomial.C A * Polynomial.X ^ m := by
  rw [grading_algebra_map, aeval_smul_homogeneous_derivation_conductor_valuation_2 h, mul_comm]
  congr 1
  clear h
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem grading_map_coeff_equals_homogeneous_component (A : MvPolynomial σ k) (n : ℕ) : (grading_algebra_map A).coeff n = homogeneousComponent n A := by
  conv_lhs => rw [← sum_homogeneousComponent A, map_sum]
  simp only [grading_map_homogeneous_formula (homogeneousComponent_isHomogeneous _ _), Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (homogeneousComponent_eq_zero _ _ (by omega)).symm

theorem complex_structure_matrix.is_nonzero_homogeneous_intro {m : ℕ} (h : A.IsHomogeneous m) (h0 : A ≠ 0) : complex_structure_matrix A ∧ A.totalDegree = m := ⟨⟨h0, by rwa [h.totalDegree h0]⟩, h.totalDegree h0⟩

theorem complex_structure_matrix.mul (hA : complex_structure_matrix A) (hB : complex_structure_matrix B) : complex_structure_matrix (A * B) := (complex_structure_matrix.is_nonzero_homogeneous_intro (hA.2.mul hB.2) (mul_ne_zero hA.1 hB.1)).1

theorem complex_structure_matrix.val_aeval_dvd (hB : complex_structure_matrix B) (h : A ∣ B) : complex_structure_matrix A := by
  obtain ⟨D, rfl⟩ := h
  have h1 := grading_map_homogeneous_formula hB.2
  rw [map_mul, Polynomial.C_mul_X_pow_eq_monomial] at h1
  have h2 : grading_algebra_map A * grading_algebra_map D ≠ 0 := by rw [h1]; simpa using hB.1
  have h3 := Polynomial.natDegree_mul (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)
  have h4 := Polynomial.natTrailingDegree_mul (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)
  rw [h1, Polynomial.natDegree_monomial_eq _ hB.1] at h3
  rw [h1, Polynomial.natTrailingDegree_monomial hB.1] at h4
  have h5 := Polynomial.natTrailingDegree_le_natDegree (grading_algebra_map A)
  have reduction_coordinate_height_dichotomy := Polynomial.natTrailingDegree_le_natDegree (grading_algebra_map D)
  have h7 : (∑ i ∈ Finset.range (A.totalDegree + 1), homogeneousComponent i A).IsHomogeneous
      (grading_algebra_map A).natDegree := IsHomogeneous.sum _ _ _ fun i _ => by
    rcases lt_trichotomy i (grading_algebra_map A).natDegree with hi | rfl | hi
    · rw [← grading_map_coeff_equals_homogeneous_component, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)]
      exact isHomogeneous_zero _ _ _
    · exact homogeneousComponent_isHomogeneous _ _
    · rw [← grading_map_coeff_equals_homogeneous_component, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      exact isHomogeneous_zero _ _ _
  rw [sum_homogeneousComponent] at h7
  exact (complex_structure_matrix.is_nonzero_homogeneous_intro h7 (left_ne_zero_of_mul hB.1)).1

theorem complex_structure_matrix.homogeneous_divisor_divides_components (hA : complex_structure_matrix A) (h : A ∣ B) (n : ℕ) : A ∣ homogeneousComponent n B := by
  obtain ⟨D, rfl⟩ := h
  rw [← grading_map_coeff_equals_homogeneous_component, map_mul, grading_map_homogeneous_formula hA.2, mul_assoc, Polynomial.coeff_C_mul]
  exact dvd_mul_right _ _

theorem aeval_smul_homogeneous_valuation_ring_hom_properties_8 {L : Type} [CommRing L] [Algebra k L] {m : ℕ} (h : A.IsHomogeneous m) (c : L) (y : σ → L) :
    aeval (c • y) A = c ^ m * aeval y A := aeval_smul_homogeneous_derivation_conductor_valuation_2 h c y

theorem squarefree_factorization_exists [Finite σ] (h : A ≠ 0) : ∃ ρ, Squarefree ρ ∧ ρ ∣ A ∧ ∃ n, A ∣ ρ ^ n := by
  obtain ⟨ρ, n, h1, h2, h3⟩ := exists_squarefree_dvd_pow_of_ne_zero h
  exact ⟨ρ, h1, h2, n, h3⟩

theorem prime_divides_all_derivatives_implies_square [CharZero k] {Q : MvPolynomial σ k} (hQ : Prime Q) (h : Q ∣ A)
    (h' : ∀ c, Q ∣ pderiv c A) : Q ^ 2 ∣ A := by
  classical
  obtain ⟨D, rfl⟩ := h
  rw [pow_two]
  refine mul_dvd_mul_left _ (by_contra fun hD => ?_)
  have h1 : ∀ c, pderiv c Q = 0 := fun c => by_contra fun h0 => by
    have h2 := h' c
    rw [pderiv_mul, dvd_add_left (dvd_mul_right _ _)] at h2
    have h3 := totalDegree_le_of_dvd_of_isDomain ((hQ.dvd_or_dvd h2).resolve_right hD) h0
    obtain ⟨m, hm, h4⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0)
      fun s : σ →₀ ℕ => s.sum fun _ e => e
    have h_a4_ne_zero : (pderiv c Q).totalDegree = m.sum fun _ e => e := h4
    have h5 := mem_support_iff.1 hm
    rw [coeff_pderiv] at h5
    have reduction_coordinate_height_dichotomy := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul h5))
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at reduction_coordinate_height_dichotomy
    omega
  have h2 : Q = C (Q.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨c, hc⟩ := Finsupp.ne_iff.1 hm
      have h3 := coeff_pderiv (i := c) Q (m - Finsupp.single c 1)
      rw [h1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Ne.symm hc)))] at h3
      exact (mul_eq_zero.1 (h3.symm.trans (by simp))).resolve_right (Nat.cast_add_one_ne_zero _)
  refine hQ.not_unit ?_
  rw [h2]
  exact (Ne.isUnit fun h0 => hQ.ne_zero (by rw [h2, h0, C_0])).map C

theorem prime_not_divides_own_partial_derivative [CharZero k] [Finite σ] {Q ρ : MvPolynomial σ k} (hQ : Prime Q) (hρ : Squarefree ρ) (h : Q ∣ ρ) :
    ∃ c, ¬ Q ∣ pderiv c ρ := by
  by_contra hc
  exact hQ.not_unit (hρ Q (pow_two Q ▸ prime_divides_all_derivatives_implies_square hQ h fun c => by_contra fun h1 => hc ⟨c, h1⟩))

theorem prime_divides_all_derivatives_implies_square_v2 [CharZero k] {Q : MvPolynomial σ k} (hQ : Prime Q) (h : Q ∣ A)
    (h' : ∀ c, Q ∣ pderiv c A) : Q ^ 2 ∣ A := prime_divides_all_derivatives_implies_square hQ h h'


theorem finrank_homogeneous_fin3 (m : ℕ) :
    2 * Module.finrank k (homogeneousSubmodule (Fin 3) k m) = (m + 1) * (m + 2) := by
  have h : homogeneousSubmodule (Fin 3) k m = restrictSupport k
      ((Finset.univ.finsuppAntidiag m : Finset (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, restrictSupport]
    congr 1
    ext d
    simp [Finsupp.degree_eq_sum]
  have h2 : 2 * (m + 2).choose m = (m + 1) * (m + 2) := by
    clear h
    induction m with
    | zero => rfl
    | succ m ih =>
      have h3 : (m + 2).choose (m + 1) = m + 2 := Nat.choose_succ_self_right (m + 1)
      rw [show m + 1 + 2 = m + 2 + 1 from rfl, Nat.choose_succ_succ', mul_add, ih, h3]; ring
  rw [h, Module.finrank_eq_nat_card_basis (basisRestrictSupport k _), Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose, ← h2]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show 3 + m - 1 = m + 2 by omega]

def quotient_map_homogeneous (Γ : hermitian_complex_structure k 2) (m : ℕ) : homogeneousSubmodule (Fin 3) k m →ₗ[k] hermitian_complex_structure k 2 ⧸ Ideal.span {Γ} :=
  (Ideal.Quotient.mkₐ k (Ideal.span {Γ})).toLinearMap ∘ₗ (homogeneousSubmodule (Fin 3) k m).subtype

theorem quotient_map_kernel_iff_div {Γ : hermitian_complex_structure k 2} {m : ℕ} (x : homogeneousSubmodule (Fin 3) k m) :
    quotient_map_homogeneous Γ m x = 0 ↔ Γ ∣ x := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem homogeneous_submodule_finite (m : ℕ) : Module.Finite k (homogeneousSubmodule (Fin 3) k m) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ m)

theorem rank_quotient_map_degree_formula {Γ : hermitian_complex_structure k 2} (hΓ : complex_structure_matrix Γ) (n : ℕ) :
    2 * Module.finrank k (LinearMap.range (quotient_map_homogeneous Γ (n + Γ.totalDegree))) + (n + 1) * (n + 2)
      = (n + Γ.totalDegree + 1) * (n + Γ.totalDegree + 2) := by
  have := homogeneous_submodule_finite (k := k) (n + Γ.totalDegree)
  let μ : homogeneousSubmodule (Fin 3) k n →ₗ[k] homogeneousSubmodule (Fin 3) k (n + Γ.totalDegree) :=
    (LinearMap.mulRight k Γ).restrict fun x hx => IsHomogeneous.mul hx hΓ.2
  have h1 : Function.Injective μ := fun x y h =>
    Subtype.ext (mul_right_cancel₀ hΓ.1 (congrArg Subtype.val h))
  have h2 : LinearMap.ker (quotient_map_homogeneous Γ (n + Γ.totalDegree)) = LinearMap.range μ := by
    ext x
    rw [LinearMap.mem_ker, quotient_map_kernel_iff_div]
    refine ⟨fun ⟨D, hD⟩ => ⟨⟨homogeneousComponent n D, homogeneousComponent_isHomogeneous _ _⟩,
      Subtype.ext ?_⟩, by rintro ⟨y, rfl⟩; exact dvd_mul_left _ _⟩
    have h3 := grading_map_coeff_equals_homogeneous_component (x : hermitian_complex_structure k 2) (n + Γ.totalDegree)
    rw [homogeneousComponent_of_mem x.2, if_pos rfl] at h3
    rw [← h3, hD, map_mul, grading_map_homogeneous_formula hΓ.2, mul_right_comm, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_C_mul, grading_map_coeff_equals_homogeneous_component]
    exact mul_comm _ _
  rw [← finrank_homogeneous_fin3 (k := k), ← finrank_homogeneous_fin3 (k := k), ← LinearMap.finrank_range_add_finrank_ker
    (quotient_map_homogeneous Γ (n + Γ.totalDegree)), h2, LinearMap.finrank_range_of_inj h1, mul_add]

theorem linear_dependence_homogeneous_v1 {Γ : hermitian_complex_structure k 2} (hΓ : complex_structure_matrix Γ) {ι : Type} [Fintype ι] (m : ℕ) (A : ι → hermitian_complex_structure k 2)
    (hA : ∀ i, (A i).IsHomogeneous m) (h : Γ.totalDegree * (m + 2) < Fintype.card ι) :
    ∃ c : ι → k, c ≠ 0 ∧ Γ ∣ ∑ i, c i • A i := by
  have := homogeneous_submodule_finite (k := k) m
  have h1 : Module.finrank k (LinearMap.range (quotient_map_homogeneous Γ m)) ≤ Γ.totalDegree * (m + 2) := by
    rcases le_or_gt Γ.totalDegree m with hm | hm
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h2 := rank_quotient_map_degree_formula hΓ n
      nlinarith [Nat.zero_le (Γ.totalDegree * Γ.totalDegree)]
    · have h2 := LinearMap.finrank_range_le (quotient_map_homogeneous Γ m)
      have h3 := finrank_homogeneous_fin3 (k := k) m
      have h4 : (m + 1) * (m + 2) ≤ Γ.totalDegree * (m + 2) := Nat.mul_le_mul_right _ hm
      omega
  have h2 : ¬ LinearIndependent k fun i => (quotient_map_homogeneous Γ m).rangeRestrict ⟨A i, hA i⟩ := fun h3 => by
    have := h3.fintype_card_le_finrank
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h2
  refine ⟨c, fun h0 => hi (congrFun h0 i), ?_⟩
  simp only [← map_smul, ← map_sum] at hc
  simpa using (quotient_map_kernel_iff_div _).1 (congrArg Subtype.val hc)

theorem independent_homogeneous_system_v1 {β : hermitian_complex_structure k 2} (hβ : complex_structure_matrix β) (n : ℕ) : ∃ A : Fin (β.totalDegree * n) → hermitian_complex_structure k 2,
    (∀ i, (A i).IsHomogeneous (n + β.totalDegree)) ∧
      ∀ c : Fin (β.totalDegree * n) → k, β ∣ ∑ i, c i • A i → c = 0 := by
  obtain ⟨v, ratio_le_sum_cross⟩ := exists_linearIndependent_of_le_finrank (R := k) (n := β.totalDegree * n)
    (M := LinearMap.range (quotient_map_homogeneous β (n + β.totalDegree))) (by
      have h2 := rank_quotient_map_degree_formula hβ n
      nlinarith [Nat.zero_le (β.totalDegree * β.totalDegree)])
  choose x hx using fun i => LinearMap.mem_range.1 (v i).2
  refine ⟨fun i => x i, fun i => (x i).2, fun c hc =>
    funext (Fintype.linearIndependent_iff.1 ratio_le_sum_cross c (Subtype.ext ?_))⟩
  have h := (quotient_map_kernel_iff_div (Γ := β) (∑ i, c i • x i)).2 (by simpa using hc)
  simp only [map_sum, map_smul, hx] at h
  rw [Submodule.coe_sum]
  exact h

theorem elim {A B : hermitian_complex_structure k 2} (hA : complex_structure_matrix A) (hB : complex_structure_matrix B) (h : IsRelPrime A B) (i j : Fin 3) (hij : i ≠ j) :
    ∃ (ρ : Polynomial k) (U V : hermitian_complex_structure k 2), ρ ≠ 0 ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : Fin 3 → L), y i = 1 →
      Polynomial.aeval (y j) ρ = aeval y U * aeval y A + aeval y V * aeval y B := by
  obtain ⟨n, hn⟩ : ∃ n, n = A.totalDegree * (B.totalDegree + A.totalDegree + 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = B.totalDegree + (n + A.totalDegree) := ⟨_, rfl⟩
  obtain ⟨M, hM, hM'⟩ := independent_homogeneous_system_v1 hA n
  obtain ⟨c, hc, U, hU⟩ := linear_dependence_homogeneous_v1 hA m
    (Sum.elim (fun r => B * M r) fun t : Fin (m + 1) => X i ^ (m - t) * X j ^ (t : ℕ))
    (by
      rintro (r | t)
      · exact hm ▸ hB.2.mul (hM r)
      · have := (isHomogeneous_X_pow (R := k) i (m - t)).mul (isHomogeneous_X_pow j t)
        rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 t.2)] at this)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hm]; nlinarith)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_smul_comm _ B,
    ← Finset.mul_sum] at hU
  refine ⟨∑ t : Fin (m + 1), Polynomial.monomial t (c (Sum.inr t)), U, -∑ r, c (Sum.inl r) • M r,
    fun h0 => hc ?_, fun L _ _ y hy => ?_⟩
  · have h1 : ∀ t, c (Sum.inr t) = 0 := fun t => by
      simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · t) h0
    simp only [h1, zero_smul, Finset.sum_const_zero, add_zero] at hU
    have h2 := hM' _ (h.dvd_of_dvd_mul_left ⟨U, hU⟩)
    funext x
    rcases x with r | t
    · exact congrFun h2 r
    · exact h1 t
  · generalize ∑ r, c (Sum.inl r) • M r = V at hU
    have h1 := congrArg (aeval y) hU
    simp only [map_add, map_mul, map_sum, map_smul, map_pow, aeval_X, hy, one_pow, one_mul] at h1
    simp only [map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def, map_neg]
    linear_combination h1


theorem linear_dependence_homogeneous_v2 {Γ : hermitian_complex_structure k 2} (hΓ : complex_structure_matrix Γ) {ι : Type} [Fintype ι] (m : ℕ) (A : ι → hermitian_complex_structure k 2)
    (hA : ∀ i, (A i).IsHomogeneous m) (h : Γ.totalDegree * (m + 2) < Fintype.card ι) :
    ∃ c : ι → k, c ≠ 0 ∧ Γ ∣ ∑ i, c i • A i := linear_dependence_homogeneous_v1 hΓ m A hA h


theorem independent_homogeneous_system_v2 {β : hermitian_complex_structure k 2} (hβ : complex_structure_matrix β) (n : ℕ) : ∃ A : Fin (β.totalDegree * n) → hermitian_complex_structure k 2,
    (∀ i, (A i).IsHomogeneous (n + β.totalDegree)) ∧ ∀ c : Fin (β.totalDegree * n) → k, β ∣ ∑ i, c i • A i → c = 0 := independent_homogeneous_system_v1 hβ n


theorem nullstellensatz_homogeneous [IsAlgClosed k] [Finite σ] {ι : Type} [Fintype ι] (G : ι → MvPolynomial σ k) (e : ℕ)
    (hG : ∀ i, (G i).IsHomogeneous e) (h : ∀ y : σ → k, (∀ i, eval y (G i) = 0) → y = 0) :
    ∃ (M : ℕ) (q : σ → ι → MvPolynomial σ k), (∀ s i, (q s i).IsHomogeneous M) ∧
      ∀ s, ∑ i, q s i * G i = X s ^ (M + e) := by
  have := Fintype.ofFinite σ
  have h1 : ∀ s, ∃ n, X s ^ n ∈ Ideal.span (Set.range G) := fun s => by
    have h2 : X s ∈ (Ideal.span (Set.range G)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro y hy
      rw [aeval_X, h y fun i => by simpa using hy _ (Ideal.subset_span ⟨i, rfl⟩)]
      rfl
    exact h2
  choose n hn using h1
  choose p hp using fun s => Ideal.mem_span_range_iff_exists_fun.1
    (Ideal.pow_mem_of_pow_mem _ (hn s) (show n s ≤ Finset.univ.sup n + e from
      (Finset.le_sup (Finset.mem_univ s)).trans (Nat.le_add_right _ _)))
  refine ⟨Finset.univ.sup n, fun s i => homogeneousComponent _ (p s i),
    fun s i => homogeneousComponent_isHomogeneous _ _, fun s => ?_⟩
  have h2 := congrArg (fun A => (grading_algebra_map A).coeff (Finset.univ.sup n + e)) (hp s)
  simp only [grading_map_homogeneous_formula (isHomogeneous_X_pow s _), Polynomial.coeff_C_mul_X_pow, if_true] at h2
  rw [← h2, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, grading_map_homogeneous_formula (hG i), ← mul_assoc, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C,
    grading_map_coeff_equals_homogeneous_component]

end subalgebra_extension_existence

namespace homogeneous_injective_system
variable {k : Type} [Field k] {N : ℕ} (f g : homogeneous_injective_system k N)

def pull : hermitian_complex_structure k N →ₐ[k] hermitian_complex_structure k N := bind₁ f.F
def primrec_fst_of_tuple {L : Type} [CommRing L] [Algebra k L] (y : Fin (N + 1) → L) : Fin (N + 1) → L := fun i => aeval y (f.F i)
def to_matrix : hermitian_complex_structure k N := (Matrix.of fun i j => pderiv j (f.F i)).det

theorem pull_aeval_commute {L : Type} [CommRing L] [Algebra k L] (y : Fin (N + 1) → L) (A : hermitian_complex_structure k N) :
    aeval y (f.pull A) = aeval (f.primrec_fst_of_tuple y) A := aeval_bind₁ _ _ _
theorem pull_preserves_homogeneity {A : hermitian_complex_structure k N} {m : ℕ} (h : A.IsHomogeneous m) : (f.pull A).IsHomogeneous (f.d * m) :=
  h.aeval f.F f.hom

def one_2 (k : Type) [Field k] (N : ℕ) : homogeneous_injective_system k N where
  F := X
  d := 1
  d_pos := one_pos
  hom := isHomogeneous_X k
  factorial_from_nonvanishing y h := funext fun i => by simpa using h i

def compose_morphism_pullback_composition : homogeneous_injective_system k N where
  F i := f.pull (g.F i)
  d := f.d * g.d
  d_pos := mul_pos f.d_pos g.d_pos
  hom i := f.pull_preserves_homogeneity (g.hom i)
  factorial_from_nonvanishing y h := f.factorial_from_nonvanishing y fun i => congrFun (g.factorial_from_nonvanishing (f.primrec_fst_of_tuple y) fun j => (f.pull_aeval_commute y (g.F j)).symm.trans (h j)) i

def pow : ℕ → homogeneous_injective_system k N
  | 0 => one_2 k N
  | n + 1 => (pow n).compose_morphism_pullback_composition f

theorem ext_of_F_and_d {f g : homogeneous_injective_system k N} (h : f.F = g.F) (h' : f.d = g.d) : f = g := by
  cases f; cases g; simp_all

theorem compose_F_eq (i : Fin (N + 1)) : (f.compose_morphism_pullback_composition g).F i = f.pull (g.F i) := rfl

theorem compose_d_eq : (f.compose_morphism_pullback_composition g).d = f.d * g.d := rfl

theorem pow_succ_2 (n : ℕ) : f.pow (n + 1) = (f.pow n).compose_morphism_pullback_composition f := rfl

theorem pow_zero_morphism_pullback_composition : f.pow 0 = one_2 k N := rfl

theorem pull_X (i : Fin (N + 1)) : f.pull (X i) = f.F i := bind₁_X_right _ _

theorem pull_identity_morphism_pullback_composition (A : hermitian_complex_structure k N) : (one_2 k N).pull A = A := AlgHom.congr_fun bind₁_X_left A

theorem pderiv_pull_chain_rule (A : hermitian_complex_structure k N) (j : Fin (N + 1)) :
    pderiv j (f.pull A) = ∑ i, f.pull (pderiv i A) * pderiv j (f.F i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp =>
    simp only [map_mul, pderiv_mul, hp, pull_X, map_add, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single s]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm]; simp
      · simp

@[simp] theorem pow_degree (n : ℕ) : (f.pow n).d = f.d ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem compose_pull (A : hermitian_complex_structure k N) : (f.compose_morphism_pullback_composition g).pull A = f.pull (g.pull A) := (bind₁_bind₁ g.F f.F A).symm

theorem compose_eval_morphism_pullback_composition {L : Type} [CommRing L] [Algebra k L] (y : Fin (N + 1) → L) :
    (f.compose_morphism_pullback_composition g).primrec_fst_of_tuple y = g.primrec_fst_of_tuple (f.primrec_fst_of_tuple y) := funext fun _ => f.pull_aeval_commute y _

theorem pow_add_morphism_pullback_composition (m n : ℕ) : f.pow (m + n) = (f.pow m).compose_morphism_pullback_composition (f.pow n) := by
  induction n with
  | zero => exact ext_of_F_and_d (funext fun i => (pull_X _ i).symm) (mul_one _).symm
  | succ n ih =>
    rw [← add_assoc, pow_succ_2, pow_succ_2, ih]
    exact ext_of_F_and_d (funext fun i => by simp only [compose_F_eq, compose_pull])
      (by simp only [compose_d_eq, mul_assoc])

@[simp] theorem pow_one_2 : f.pow 1 = f := ext_of_F_and_d (funext fun i => by rw [pow_succ_2, pow_zero_morphism_pullback_composition, compose_F_eq, pull_identity_morphism_pullback_composition])
  (by rw [pow_degree, _root_.pow_one])

@[simp] theorem pow_zero_pull (A : hermitian_complex_structure k N) : (f.pow 0).pull A = A := pull_identity_morphism_pullback_composition A

theorem pow_eval_iterate {L : Type} [CommRing L] [Algebra k L] (n : ℕ) (y : Fin (N + 1) → L) : (f.pow n).primrec_fst_of_tuple y = f.primrec_fst_of_tuple^[n] y := by
  induction n with
  | zero => funext i; simp only [pow_zero_morphism_pullback_composition, primrec_fst_of_tuple, one_2, aeval_X, Function.iterate_zero, id]
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact compose_eval_morphism_pullback_composition _ _ _

theorem lin_map_smul {L : Type} [CommRing L] [Algebra k L] (c : L) (y : Fin (N + 1) → L) :
    f.primrec_fst_of_tuple (c • y) = c ^ f.d • f.primrec_fst_of_tuple y := funext fun i => aeval_smul_homogeneous_valuation_ring_hom_properties_8 (f.hom i) c y

theorem compose_jacobian : (f.compose_morphism_pullback_composition g).to_matrix = f.pull g.to_matrix * f.to_matrix := by
  unfold to_matrix
  rw [AlgHom.map_det, ← Matrix.det_mul]
  congr 1
  ext1 i j
  rw [Matrix.mul_apply]
  exact f.pderiv_pull_chain_rule _ j

theorem pow_jacobian_product (n : ℕ) : (f.pow n).to_matrix = ∏ s ∈ Finset.range n, (f.pow s).pull f.to_matrix := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero, to_matrix, ← Matrix.det_one (n := Fin (N + 1))]
    congr 1
    ext1 i j
    simp [pow, one_2, Matrix.one_apply, Pi.single_apply]
  | succ n ih => rw [Finset.prod_range_succ, ← ih, mul_comm]; exact compose_jacobian _ _

theorem jacobian_is_homogeneous : f.to_matrix.IsHomogeneous ((N + 1) * (f.d - 1)) := by
  rw [to_matrix, Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (C : k →+* hermitian_complex_structure k N)]
  refine IsHomogeneous.C_mul ?_ _
  simpa using IsHomogeneous.prod Finset.univ (fun i => pderiv i (f.F (σ i))) (fun _ => f.d - 1)
    fun i _ => (f.hom _).pderiv

theorem pderiv_pull (A : hermitian_complex_structure k N) (j : Fin (N + 1)) :
    pderiv j (f.pull A) = ∑ i, f.pull (pderiv i A) * pderiv j (f.F i) := f.pderiv_pull_chain_rule A j


variable [IsAlgClosed k]
theorem eval_nonzero {L : Type} [Field L] [Algebra k L] {y : Fin (N + 1) → L} (hy : y ≠ 0) : f.primrec_fst_of_tuple y ≠ 0 := by
  obtain ⟨M, q, -, hq⟩ := nullstellensatz_homogeneous f.F f.d f.hom f.factorial_from_nonvanishing
  refine fun h0 => hy (funext fun s => ?_)
  have h1 := congrArg (aeval y) (hq s)
  have h2 : ∀ i, aeval y (f.F i) = 0 := congrFun h0
  simp only [map_sum, map_mul, h2, mul_zero, Finset.sum_const_zero, map_pow, aeval_X] at h1
  exact eq_zero_of_pow_eq_zero h1.symm

theorem pull_range_finite_module : Module.Finite f.pull.range (hermitian_complex_structure k N) := by
  classical
  obtain ⟨M, q, hq, hq'⟩ := nullstellensatz_homogeneous f.F f.d f.hom f.factorial_from_nonvanishing
  let b : Fin (N + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => M + f.d
  let T := Submodule.span f.pull.range ((fun m => (monomial m 1 : hermitian_complex_structure k N)) '' Set.Icc 0 b)
  have key : ∀ (n : ℕ) (A : hermitian_complex_structure k N), A.IsHomogeneous n → A ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hA
    rw [A.as_sum]
    refine T.sum_mem fun m hm => ?_
    have h1 : m.degree = n := by_contra fun h => mem_support_iff.1 hm (hA.coeff_eq_zero h)
    rw [← mul_one (A.coeff m), ← C_mul_monomial]
    refine T.smul_mem (⟨C (A.coeff m), algebraMap_mem _ _⟩ : f.pull.range) ?_
    by_cases hb : m ≤ b
    · exact Submodule.subset_span ⟨m, ⟨bot_le, hb⟩, rfl⟩
    obtain ⟨s, hs⟩ := not_forall.1 hb
    obtain ⟨m', rfl⟩ := exists_add_of_le
      (Finsupp.single_le_iff.2 (not_le.1 hs).le : Finsupp.single s (M + f.d) ≤ m)
    rw [monomial_single_add, ← hq', Finset.sum_mul]
    refine T.sum_mem fun i _ => ?_
    rw [mul_comm (q s i), mul_assoc]
    refine T.smul_mem (⟨f.F i, X i, f.pull_X i⟩ : f.pull.range)
      (ih _ ?_ _ ((hq s i).mul (isHomogeneous_monomial 1 rfl)))
    have := f.d_pos
    rw [map_add, Finsupp.degree_single] at h1
    omega
  refine ⟨Submodule.fg_def.2 ⟨_, (Set.finite_Icc 0 b).image fun m => (monomial m 1 : hermitian_complex_structure k N),
    eq_top_iff.2 fun A _ => ?_⟩⟩
  rw [← sum_homogeneousComponent A]
  exact T.sum_mem fun i _ => key i _ (homogeneousComponent_isHomogeneous _ _)

theorem derivation_vanishing_polynomial {k A : Type} [CommRing k] [CommRing A] [IsDomain A] [CharZero A] [Algebra k A]
    (D : Derivation k A A) {x : A} (hx : D x ≠ 0) (n : ℕ) : ∀ p : Polynomial A, p.natDegree ≤ n →
      (∀ i, D (p.coeff i) = 0) → p.eval x = 0 → p = 0 := by
  have h0 : ∀ p : Polynomial A, p.natDegree = 0 → p.eval x = 0 → p = 0 := fun p h1 h2 => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1] at h2 ⊢
    rw [Polynomial.eval_C] at h2
    rw [h2, Polynomial.C_0]
  induction n with
  | zero => exact fun p h1 _ => h0 p (Nat.le_zero.1 h1)
  | succ n ih =>
    intro p h1 h2 h3
    have h4 : D (p.eval x) = p.derivative.eval x * D x := by
      rw [Polynomial.derivative_eval, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum, map_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp [h2, mul_assoc]
    rw [h3, map_zero] at h4
    refine h0 p (Polynomial.derivative_eq_zero.1 (ih _ ?_ (fun i => ?_)
      ((mul_eq_zero.1 h4.symm).resolve_right hx))) h3
    · have := Polynomial.natDegree_derivative_le p
      omega
    · simp [Polynomial.coeff_derivative, h2]

theorem pull_is_integral : f.pull.toRingHom.IsIntegral := by
  have := f.pull_range_finite_module
  exact RingHom.IsIntegral.trans f.pull.rangeRestrict.toRingHom (algebraMap f.pull.range (hermitian_complex_structure k N))
    (RingHom.isIntegral_of_surjective _ f.pull.rangeRestrict_surjective)
    (algebraMap_isIntegral_iff.2 inferInstance)

theorem pull_map_injective : Function.Injective f.pull := by
  have h1 : Algebra.IsAlgebraic f.pull.range (hermitian_complex_structure k N) := have := f.pull_range_finite_module; inferInstance
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range f.F)) (hermitian_complex_structure k N) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact h1
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k f.F
    (by rw [trdeg_of_isDomain, Cardinal.lift_id])).1

theorem pull_preserves_irreducibility_and_degree {A : hermitian_complex_structure k N} (hA : complex_structure_matrix A) : complex_structure_matrix (f.pull A) ∧ (f.pull A).totalDegree = f.d * A.totalDegree := complex_structure_matrix.is_nonzero_homogeneous_intro (f.pull_preserves_homogeneity hA.2) ((map_ne_zero_iff _ f.pull_map_injective).2 hA.1)

theorem nonzero_charzero [CharZero k] : f.to_matrix ≠ 0 := by
  intro h0
  obtain ⟨v, ratio_le_sum_cross, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let D : Derivation k (hermitian_complex_structure k N) (hermitian_complex_structure k N) := mkDerivation k v
  have hD : ∀ A, D A = ∑ j, pderiv j A * v j := by
    intro A
    induction A using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p s hp =>
      rw [Derivation.leibniz, hp, mkDerivation_X]
      simp only [pderiv_mul, add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single s]
        · simp
        · intro i _ hi
          rw [pderiv_X_of_ne hi.symm]; simp
        · simp
  have h2 : ∀ A, D (f.pull A) = 0 := by
    intro A
    induction A using MvPolynomial.induction_on with
    | C a => simp [pull]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p s hp =>
      have h3 : D (f.F s) = 0 := (hD _).trans (congrFun h1 s)
      rw [map_mul, Derivation.leibniz, hp, pull_X, h3]; simp
  refine ratio_le_sum_cross (funext fun j => by_contra fun hj => ?_)
  obtain ⟨p, hp, hp'⟩ := f.pull_is_integral (X j)
  exact (hp.map f.pull.toRingHom).ne_zero (derivation_vanishing_polynomial D (x := X j) (by rwa [mkDerivation_X]) _ _ le_rfl
    (fun i => by rw [Polynomial.coeff_map]; exact h2 _) (by rwa [Polynomial.eval_map]))

theorem exists_U_dividing_pull {A : hermitian_complex_structure k N} (hA : complex_structure_matrix A) : ∃ U, complex_structure_matrix U ∧ A ∣ f.pull U := by
  have h1 : Algebra.IsAlgebraic f.pull.range (hermitian_complex_structure k N) := have := f.pull_range_finite_module; inferInstance
  obtain ⟨⟨_, U, rfl⟩, hr, h2⟩ := (h1.isAlgebraic A).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hA.1)
  obtain ⟨n, hn, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ Finset.range (U.totalDegree + 1),
    homogeneousComponent i U ≠ 0 by
      rw [sum_homogeneousComponent]; rintro rfl; exact hr (Subtype.ext (map_zero _)))
  refine ⟨_, (complex_structure_matrix.is_nonzero_homogeneous_intro (homogeneousComponent_isHomogeneous n U) h3).1, ?_⟩
  have h4 : A ∣ homogeneousComponent (f.d * n) (f.pull U) := hA.homogeneous_divisor_divides_components h2 _
  rw [← sum_homogeneousComponent U, map_sum, map_sum, Finset.sum_eq_single_of_mem n hn fun i _ hi => by
    rw [homogeneousComponent_of_mem (f.pull_preserves_homogeneity (homogeneousComponent_isHomogeneous i U)),
      if_neg fun h => hi (Nat.eq_of_mul_eq_mul_left f.d_pos h).symm],
    homogeneousComponent_of_mem (f.pull_preserves_homogeneity (homogeneousComponent_isHomogeneous n U)),
    if_pos rfl] at h4
  exact h4

end homogeneous_injective_system

end
end E291425
