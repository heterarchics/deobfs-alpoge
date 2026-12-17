import Proofs.integral_closure_height

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure.step_down_property
open MvPolynomial

def upper_unipotent_3x3 {s : ℕ} (e : Fin s → ℕ) (P : mv_polynomial_int (s + 1)) : Polynomial (mv_polynomial_int s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
    Fin (s + 1) → mv_polynomial_int (s + 1)) P)

def update_add_monoid_hom {s : ℕ} (e : Fin s → ℕ) : mv_polynomial_int (s + 1) →+* Polynomial (mv_polynomial_int s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
      Fin (s + 1) → mv_polynomial_int (s + 1))).toRingHom

theorem succ_poly_eval_hom_eq_apply {s : ℕ} (e : Fin s → ℕ) (P : mv_polynomial_int (s + 1)) : update_add_monoid_hom e P = upper_unipotent_3x3 e P :=
  rfl

theorem fin_succ_equiv_maps_const {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  rw [finSuccEquiv_apply, eval₂Hom_C]
  rfl

theorem eval_maps_constant {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : upper_unipotent_3x3 e (C c) = Polynomial.C (C c) := by
  rw [upper_unipotent_3x3, aeval_C, MvPolynomial.algebraMap_eq, fin_succ_equiv_maps_const]

theorem map_zero_variable {s : ℕ} (e : Fin s → ℕ) : upper_unipotent_3x3 e (X 0) = Polynomial.X := by
  rw [upper_unipotent_3x3, aeval_X, Fin.cases_zero, finSuccEquiv_X_zero]

theorem map_succ_variable {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    upper_unipotent_3x3 e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [upper_unipotent_3x3, aeval_X, Fin.cases_succ, map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero,
    fin_succ_equiv_maps_const]

theorem map_variable_degree_at_most_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (upper_unipotent_3x3 e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [map_zero_variable]
    exact Polynomial.natDegree_X_le
  · rw [map_succ_variable, add_comm]
    exact Polynomial.natDegree_linear_le

theorem eval_X_zero_coeff_one {s : ℕ} (e : Fin s → ℕ) : (upper_unipotent_3x3 e (X 0)).coeff 1 = 1 := by
  rw [map_zero_variable, Polynomial.coeff_X_one]

theorem map_succ_variable_coeff_one {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (upper_unipotent_3x3 e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  simp [map_succ_variable]

theorem map_multivariate_polynomial_expansion {s : ℕ} (e : Fin s → ℕ) (H : mv_polynomial_int (s + 1)) :
    upper_unipotent_3x3 e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, upper_unipotent_3x3 e (X j) ^ a j := by
  rw [← succ_poly_eval_hom_eq_apply]
  conv_lhs => rw [H.as_sum]
  simp only [map_sum, monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    map_prod, map_pow]
  simp only [succ_poly_eval_hom_eq_apply, eval_maps_constant]

theorem product_linear_polynomials_degree_and_leading_coeff {R ι : Type} [CommRing R] (S : Finset ι)
    (g : ι → Polynomial R) (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    simpa using congrArg (· * _) (Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j))

theorem product_coeff_one_equals_product_e {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (upper_unipotent_3x3 e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  simp [Fin.prod_univ_succ, eval_X_zero_coeff_one, map_succ_variable_coeff_one]

theorem finsupp_sum_split_zero_tail {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  simp [Finsupp.sum_fintype, Fin.sum_univ_succ, Finsupp.tail_apply]

def homogeneous_part_drop_zero {s : ℕ} (H : mv_polynomial_int (s + 1)) : mv_polynomial_int s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree),
    monomial (Finsupp.tail a) (H.coeff a)

theorem eval_monomial_tail_polynomial_substitution_evaluation_2 {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  simp [eval_monomial, Finsupp.prod_fintype, Finsupp.tail_apply]

theorem map_degree_and_leading_coeff_bound {s : ℕ} (e : Fin s → ℕ) (H : mv_polynomial_int (s + 1)) :
    (upper_unipotent_3x3 e H).natDegree ≤ H.totalDegree ∧
      (upper_unipotent_3x3 e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (homogeneous_part_drop_zero H)) := by
  classical
  have key (a : Fin (s + 1) →₀ ℕ) : (∏ j, upper_unipotent_3x3 e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, upper_unipotent_3x3 e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := by
    obtain ⟨h1, h2⟩ := product_linear_polynomials_degree_and_leading_coeff Finset.univ (fun j => upper_unipotent_3x3 e (X j)) a
      (map_variable_degree_at_most_one e)
    exact ⟨h1, h2.trans (product_coeff_one_equals_product_e e a)⟩
  have hsum (a : Fin (s + 1) →₀ ℕ) : (a.sum fun _ k => k) = ∑ j, a j :=
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle (a) (ha : a ∈ H.support) : ∑ j, a j ≤ H.totalDegree :=
    (hsum a).symm.le.trans (le_totalDegree ha)
  rw [map_multivariate_polynomial_expansion]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finsetSum_coeff, homogeneous_part_drop_zero, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, eval_monomial_tail_polynomial_substitution_evaluation_2, map_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key a).1.trans_lt
      ((hle a ha).lt_of_ne (by rwa [hsum a] at h))), mul_zero]

theorem homogeneous_part_total_degree_bound {s : ℕ} (H : mv_polynomial_int (s + 1)) :
    (homogeneous_part_drop_zero H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (monomial_total_degree_le_sum _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := finsupp_sum_split_zero_tail a
  omega

theorem homogeneous_part_nonzero {s : ℕ} (H : mv_polynomial_int (s + 1)) (hH : H ≠ 0) : homogeneous_part_drop_zero H ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support (support_nonempty.2 hH)
    fun a => a.sum fun _ k => k
  have hcoeff : (homogeneous_part_drop_zero H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [homogeneous_part_drop_zero, coeff_sum, Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [coeff_monomial, ite_eq_right_iff]
      intro ht
      have h1 := finsupp_sum_split_zero_tail b
      have h2 := finsupp_sum_split_zero_tail a₀
      have hb' := (Finset.mem_filter.1 hb).2
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by rw [totalDegree] at hb'; omega
      exact (hba (by rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht])).elim
    · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hsup.symm⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem exists_evaluation_with_nonzero_leading_coeff {s : ℕ} (H : mv_polynomial_int (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧
    (upper_unipotent_3x3 e H).leadingCoeff = C h₀ := by
  classical
  set D := H.totalDegree
  obtain ⟨x, hxS, kernel_nonzero⟩ : ∃ x : Fin s → ℤ,
      (∀ i, x i ∈ (Finset.range (D + 1)).image fun k : ℕ => (k : ℤ)) ∧
        eval x (homogeneous_part_drop_zero H) ≠ 0 := by
    by_contra! hcon
    refine homogeneous_part_nonzero H hH (eq_zero_of_eval_zero_at_prod_finset _ _ (fun i => ?_) hcon)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree _ i).trans (homogeneous_part_total_degree_bound H)
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  obtain rfl : x = fun i => (k i : ℤ) := funext fun i => (hkx i).symm
  obtain ⟨h1, h2⟩ := map_degree_and_leading_coeff_bound k H
  have hc : (upper_unipotent_3x3 k H).coeff D ≠ 0 := by
    rw [h2]
    exact fun h => kernel_nonzero (C_injective (Fin s) ℤ (by rw [h, map_zero]))
  refine ⟨k, _, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), kernel_nonzero, ?_⟩
  rw [Polynomial.leadingCoeff, le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc), h2]

theorem eval2_substitution_identity {s : ℕ} (e : Fin s → ℕ) (P : mv_polynomial_int (s + 1)) (t : Fin (s + 1) → ℚ) :
    (upper_unipotent_3x3 e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom
      (t 0)).comp (update_add_monoid_hom e) = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [succ_poly_eval_hom_eq_apply, map_zero_variable]
    · simp [succ_poly_eval_hom_eq_apply, map_succ_variable]
  exact RingHom.congr_fun h P

theorem aeval_total_degree_bound_polynomial_substitution_evaluation_2 {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem coeff_preserves_bounded_valuation {X b s : ℕ} {f : mv_polynomial_int (s + 1)} (hf : size_constraints X b f) (k : ℕ) :
    size_constraints X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans
        ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) :=
      fun m m' h => by simpa using congrArg Finsupp.tail h
    calc mv_polynomial_l1_norm_polynomial_l1_norm_height ((finSuccEquiv ℤ s f).coeff k)
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩,
            (f.coeff m).natAbs := by
          simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, Finset.sum_map, finSuccEquiv_coeff_coeff]
      _ ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height f := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rwa [mem_support_iff, finSuccEquiv_coeff_coeff, ← mem_support_iff] at hm'

theorem fin_cases_total_degree_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j :
      mv_polynomial_int (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (totalDegree_X _).le
  · refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (monomial_total_degree_le_sum _ _).trans (by simp)

theorem fin_cases_bounded_valuation {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b)
    (j : Fin (s + 1)) :
    size_constraints X (b + 1) (Fin.cases (MvPolynomial.X 0)
      (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j : mv_polynomial_int (s + 1)) := by
  refine ⟨(fin_cases_total_degree_le_one e j).trans (by omega), ?_⟩
  have house_pow_le_pow_house := nat_le_pow_self_multivariate_polynomial_homogeneous hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · change multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (MvPolynomial.X 0 : mv_polynomial_int (s + 1)) ≤ _
    rw [multivariate_polynomial_homogeneous.nat_abs_sum_X]
    omega
  · simp only [Fin.cases_succ]
    refine (multivariate_polynomial_homogeneous.coeff_nat_abs_add_le _ _).trans ?_
    rw [multivariate_polynomial_homogeneous.nat_abs_sum_X, C_mul_X_eq_monomial, multivariate_polynomial_homogeneous.coeff_nat_abs_monomial, Int.natAbs_natCast]
    have := he i
    omega

theorem transformed_polynomial_degree_and_valuation (hSC : polynomial_height_closure_props) {X b s : ℕ} (e : Fin s → ℕ) (P : mv_polynomial_int (s + 1))
    (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (hP : size_constraints X b P) :
    poly_of_mv_poly_bounded_algebraic_height_bounds_5 X (b + b * (b + 1)) (upper_unipotent_3x3 e P) ∧ (upper_unipotent_3x3 e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP
    (fin_cases_bounded_valuation e hX he)
  have total_coeff_degree : (upper_unipotent_3x3 e P).natDegree ≤ b := by
    rw [upper_unipotent_3x3, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((aeval_total_degree_bound_polynomial_substitution_evaluation_2 _ (fin_cases_total_degree_le_one e) P).trans hP.1)
  exact ⟨⟨total_coeff_degree.trans (Nat.le_add_right _ _), coeff_preserves_bounded_valuation hsub⟩, total_coeff_degree⟩

end multivariate_polynomial_homogeneous.number_field_height_closure.step_down_property
