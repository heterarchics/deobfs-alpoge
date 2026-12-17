module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.pderiv_coeff_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial

section Norm
variable {σ : Type}

def mv_polynomial_l1_norm_polynomial_l1_norm_height (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem eq_sum_natAbs_coeff {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

theorem mv_polynomial_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P + Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P + mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  classical
  rw [eq_sum_natAbs_coeff (s := P.support ∪ Q.support) support_add,
    eq_sum_natAbs_coeff (P := P) Finset.subset_union_left,
    eq_sum_natAbs_coeff (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem mv_polynomial_l1_norm_neg (P : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (-P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, support_neg, Int.natAbs_neg]

theorem mv_polynomial_l1_norm_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mv_polynomial_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mv_polynomial_l1_norm_monomial (d : σ →₀ ℕ) (c : ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, hc]
  · simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, support_monomial, hc]

theorem nat_degree_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial a c * Q) ≤ c.natAbs * mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  classical
  have hs : (monomial a c * Q).support ⊆ Q.support.image (a + ·) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with ham
    · refine Finset.mem_image.2 ⟨m - a, ?_, add_tsub_cancel_of_le ham⟩
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_mul hm
    · exact absurd rfl hm
  rw [eq_sum_natAbs_coeff hs, Finset.sum_image fun x _ y _ h => add_left_cancel h, mv_polynomial_l1_norm_polynomial_l1_norm_height,
    Finset.mul_sum]
  exact (Finset.sum_congr rfl fun b _ => by rw [coeff_monomial_mul, Int.natAbs_mul]).le

theorem mv_polynomial_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P * Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P * mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  calc mv_polynomial_l1_norm_polynomial_l1_norm_height (P * Q) = mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ a ∈ P.support, monomial a (P.coeff a) * Q) := by
        rw [← Finset.sum_mul, ← as_sum]
    _ ≤ ∑ a ∈ P.support, mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial a (P.coeff a) * Q) := mv_polynomial_l1_norm_finset_sum_le _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * mv_polynomial_l1_norm_polynomial_l1_norm_height Q :=
        Finset.sum_le_sum fun a _ => nat_degree_monomial_mul_le _ _ _
    _ = mv_polynomial_l1_norm_polynomial_l1_norm_height P * mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by rw [← Finset.sum_mul]; rfl

theorem weight_rename_le {τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  calc mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ a ∈ P.support, monomial (a.mapDomain f) (P.coeff a)) := by
        conv_lhs => rw [as_sum P]
        rw [map_sum]
        simp only [rename_monomial]
    _ ≤ ∑ a ∈ P.support, mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial (a.mapDomain f) (P.coeff a)) := mv_polynomial_l1_norm_finset_sum_le _ _
    _ = mv_polynomial_l1_norm_polynomial_l1_norm_height P := Finset.sum_congr rfl fun a _ => mv_polynomial_l1_norm_monomial _ _

end Norm

section Bounded
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem bounded_iff_degree_and_coeff_sum : bounded_height_number_field_structure g P ↔ P.totalDegree ≤ g ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ 2 ^ g := Iff.rfl

theorem bounded_height_number_field_structure.mono (h : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem zero_polynomial_satisfies_property (g : ℕ) : bounded_height_number_field_structure g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem height_constant_number_field_approximation_and_witt_vectors (c : ℤ) (hc : c.natAbs ≤ 2 ^ g) : bounded_height_number_field_structure g (C c : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C c).le.trans (Nat.zero_le g), ?_⟩
  change mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
  rw [C_apply, mv_polynomial_l1_norm_monomial]
  exact hc

theorem constant_one_genericity (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]
  exact height_constant_number_field_approximation_and_witt_vectors 1 (by simpa using Nat.one_le_two_pow)

theorem monomial_genericity (i : σ) (N : ℕ) : bounded_height_number_field_structure N (X i ^ N : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow], ?_⟩
  change mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
  rw [X_pow_eq_monomial, mv_polynomial_l1_norm_monomial]
  exact Nat.one_le_two_pow

theorem degree_of_variable (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) := by
  simpa using monomial_genericity i 1

theorem bounded_height_number_field_structure.neg_mem_2 (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) := by
  rw [bounded_iff_degree_and_coeff_sum] at hP ⊢
  rwa [totalDegree_neg, mv_polynomial_l1_norm_neg]

theorem bounded_height_number_field_structure.add (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure (g + 1) (P + Q) := by
  rw [bounded_iff_degree_and_coeff_sum] at hP hQ ⊢
  refine ⟨(totalDegree_add P Q).trans
    (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  calc mv_polynomial_l1_norm_polynomial_l1_norm_height (P + Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P + mv_polynomial_l1_norm_polynomial_l1_norm_height Q := mv_polynomial_l1_norm_add_le P Q
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by rw [pow_succ, mul_two]

theorem bounded_height_number_field_structure.sub_2 (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg_mem_2

theorem bounded_height_number_field_structure.mul (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) : bounded_height_number_field_structure (g + g') (P * Q) := by
  rw [bounded_iff_degree_and_coeff_sum] at hP hQ ⊢
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  calc mv_polynomial_l1_norm_polynomial_l1_norm_height (P * Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P * mv_polynomial_l1_norm_polynomial_l1_norm_height Q := mv_polynomial_l1_norm_mul_le P Q
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

theorem bounded_height_number_field_structure.growth_bound_finset_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, bounded_height_number_field_structure g (f i)) : bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_polynomial_satisfies_property g
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← add_assoc]
    exact ((h i (Finset.mem_insert_self i s)).mono (Nat.le_add_right g s.card)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bounded_height_number_field_structure.finprod_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, bounded_height_number_field_structure g (f i)) : bounded_height_number_field_structure (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_one_genericity 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (s.card * g) g]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bounded_height_number_field_structure.rename {τ : Type} (f : σ → τ) (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g (MvPolynomial.rename f P) := by
  rw [bounded_iff_degree_and_coeff_sum] at hP ⊢
  exact ⟨(totalDegree_rename_le f P).trans hP.1, (weight_rename_le f P).trans hP.2⟩

theorem bounded_height_number_field_structure.bounded_pderiv (i : σ) (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure (2 * g) (MvPolynomial.pderiv i P) := by
  classical
  obtain ⟨total_coeff_degree, hsum⟩ := hP
  have wronskian_recurrence : MvPolynomial.pderiv i P =
      ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [pderiv_monomial]
  have term_qaoumw : ∀ a ∈ P.support, Finsupp.degree a ≤ g :=
    fun a ha => (le_totalDegree ha).trans total_coeff_degree
  rw [wronskian_recurrence]
  refine ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (term_qaoumw a ha).trans (Nat.le_mul_of_pos_left g two_pos)
  · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    simp only [mv_polynomial_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast]
    calc ∑ a ∈ P.support, (P.coeff a).natAbs * a i ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g :=
          Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul_left _ ((Finsupp.le_degree i a).trans (term_qaoumw a ha))
      _ = mv_polynomial_l1_norm_polynomial_l1_norm_height P * g := by rw [mv_polynomial_l1_norm_polynomial_l1_norm_height, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hsum Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem bounded_height_number_field_structure.det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, bounded_height_number_field_structure g (M i j)) : bounded_height_number_field_structure (Fintype.card n * (g + Fintype.card n)) M.det := by
  classical
  set N := Fintype.card n with hN
  have H_product_rule : ∀ τ : Equiv.Perm n, bounded_height_number_field_structure (N * g) (∏ i, M (τ i) i) := fun τ => by
    simpa using bounded_height_number_field_structure.finprod_2 Finset.univ (fun i => M (τ i) i) fun i _ => h _ _
  have log_height_bound : ∀ τ : Equiv.Perm n,
      bounded_height_number_field_structure (N * g) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := fun τ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
    · simpa using H_product_rule τ
    · simpa [Units.neg_smul] using (H_product_rule τ).neg_mem_2
  have hfac : N.factorial ≤ 2 ^ (N * N) :=
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow _
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  rw [Matrix.det_apply]
  refine ⟨totalDegree_finsetSum_le fun τ _ => ?_, ?_⟩
  · exact (log_height_bound τ).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    calc _ ≤ ∑ alg_hom : Equiv.Perm n, 2 ^ (N * g) := Finset.sum_le_sum fun τ _ => (log_height_bound τ).2
      _ = N.factorial * 2 ^ (N * g) := by simp [hN, Fintype.card_perm]
      _ ≤ 2 ^ (N * N) * 2 ^ (N * g) := Nat.mul_le_mul_right _ hfac
      _ = 2 ^ (N * (g + N)) := by rw [← pow_add, mul_add, add_comm]

theorem bounded_height_number_field_structure.v_bound_preserved_under_coeff_extraction {R : MvPolynomial (Option σ) ℤ} (hR : bounded_height_number_field_structure g R)
    (k : ℕ) : bounded_height_number_field_structure g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1, ?_⟩
  set tagged_rmk := (optionEquivLeft ℤ σ R).coeff k
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k :=
    Function.LeftInverse.injective (g := Finsupp.some) fun d => Finsupp.some_optionElim k d
  calc ∑ d ∈ tagged_rmk.support, (tagged_rmk.coeff d).natAbs
        = ∑ d ∈ tagged_rmk.support, (R.coeff (d.optionElim k)).natAbs :=
          Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ tagged_rmk.support.image fun d => d.optionElim k, (R.coeff e).natAbs :=
          (Finset.sum_image (f := fun e => (R.coeff e).natAbs) fun a _ b _ hab => hinj hab).symm
    _ ≤ ∑ e ∈ R.support, (R.coeff e).natAbs := by
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
          rw [MvPolynomial.mem_support_iff, ← optionEquivLeft_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hd
    _ ≤ 2 ^ g := hR.2

theorem bounded_height_number_field_structure.exists_derivative_nonvanishing_factor {F : Type} [Field F] [CharZero F] {x : σ → F}
    (hP : bounded_height_number_field_structure g P) (h0 : P ≠ 0) (hx : aeval x P = 0) (hg : g * (g + 1) ≤ g') :
    ∃ (H : MvPolynomial σ ℤ) (s : σ), bounded_height_number_field_structure g' H ∧ aeval x H = 0 ∧
      aeval x (MvPolynomial.pderiv s H) ≠ 0 := by
  obtain ⟨H, s, hd, hc, hH, hs⟩ :=
    valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.partial_derivative_coefficient_bounds.exists_derivative_nonvanishing_factor x h0 hP.1 hP.2 hx
  refine ⟨H, s, ⟨hd.trans ((Nat.le_mul_of_pos_right g g.succ_pos).trans hg), hc.trans ?_⟩, hH,
    hs⟩
  calc 2 ^ g * g ^ g ≤ 2 ^ g * 2 ^ (g * g) := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le g)
    _ = 2 ^ (g * (g + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg

end Bounded

section Mono
variable {g g' : ℕ}

theorem bounded_algebraic_dependence.mono {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : bounded_algebraic_dependence g t) : bounded_algebraic_dependence g' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, hb.mono h, hz⟩

theorem bounded_dependence_with_constant.mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  bounded_algebraic_dependence.mono h hx

theorem bounded_rational_expression.mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨p, q, hp, hq, kernel_nonzero, heq⟩ := hx
  exact ⟨p, q, hp.mono h, hq.mono h, kernel_nonzero, heq⟩

end Mono

end bounded_height_framework.V.algebraic_independence_bounding
