import Proofs.nullstellensatz_height_lift
import Proofs.height_degree_field_extension

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial _root_.NumberField _root_.diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding Module Height

private lemma log_height_scales_by_degree_witt_vector_approximation_2 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  have discrete_gaussian_lattice : (fun k => algebraMap F L (![x, 1] k)) = ![algebraMap F L x, 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (algebraMap F L x) = mulHeight₁ x ^ finrank F L := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← discrete_gaussian_lattice,
      polynomial_system_degree_bounds.mul_height_degree]
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow]

private lemma height_invariant_under_embedding_number_field_approximation_and_witt_vectors (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_norm_bound_2 : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have total_coeff_degree : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (finrank_mul_finrank ℚ F L).symm
  unfold ht
  rw [log_height_scales_by_degree_witt_vector_approximation_2, total_coeff_degree]
  field_simp

private lemma height_nonneg_valuation_evaluation_and_growth_bounds {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma height_zero_is_zero_number_field_approximation_and_witt_vectors {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, logHeight₁_zero]

private lemma base_expansion_unique {B : ℕ} : ∀ {n : ℕ} (d d' : Fin n → ℕ), (∀ j, d j < B) →
    (∀ j, d' j < B) → ∑ j, d j * B ^ (j : ℕ) = ∑ j, d' j * B ^ (j : ℕ) → d = d'
  | 0, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, d, d', hd, hd', hs => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have split : ∀ e : Fin (n + 1) → ℕ, ∑ j, e j * B ^ (j : ℕ) = e 0 + B * ∑ j : Fin n,
        e j.succ * B ^ (j : ℕ) := by
      intro e
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [split, split] at hs
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % B) hs
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0),
          Nat.mod_eq_of_lt (hd' 0)] at this
      exact this
    have hS := Nat.eq_of_mul_eq_mul_left hB (by omega : B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) =
      B * ∑ j : Fin n, d' j.succ * B ^ (j : ℕ))
    have ih := base_expansion_unique (fun j => d j.succ) (fun j => d' j.succ) (fun j => hd _)
        (fun j => hd' _) hS
    funext j
    exact Fin.cases h0 (fun j => congrFun ih j) j

private lemma base_expansion_bounded_witt_vector_approximation_2 {B : ℕ} : ∀ {n : ℕ} (d : Fin n → ℕ), (∀ j, d j < B) → ∑ j,
    d j * B ^ (j : ℕ) < B ^ n
  | 0, _, _ => by simp
  | n + 1, d, hd => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have e1 : ∑ j : Fin n, d j.succ * (B * B ^ (j : ℕ)) = B * ∑ j : Fin n,
        d j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have ih := Nat.mul_le_mul_left B (Nat.succ_le_of_lt
        (base_expansion_bounded_witt_vector_approximation_2 (fun j => d j.succ) (fun j => hd _)))
    have := hd 0
    rw [Nat.mul_succ] at ih
    omega

section Substitution

variable {F ι : Type} [Field F] [Fintype ι]

private def multideg_to_nat_encode (g : ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i, m i * (g + 1) ^ (Fintype.equivFin ι i : ℕ)

private def kron_id (g : ℕ) : MvPolynomial ι F →ₐ[F] Polynomial F :=
  aeval fun i => Polynomial.X ^ ((g + 1) ^ (Fintype.equivFin ι i : ℕ))

private lemma eval_monomial_formula_witt_vector_approximation_2_2 (g : ℕ) (m : ι →₀ ℕ) (c : F) :
    kron_id g (monomial m c) = Polynomial.C c * Polynomial.X ^ multideg_to_nat_encode g m := by
  rw [kron_id, aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, multideg_to_nat_encode]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma coeff_of_graded_map (g : ℕ) (Q : MvPolynomial ι F) (k : ℕ) :
    (kron_id g Q).coeff k = ∑ m ∈ Q.support, if k = multideg_to_nat_encode g m then Q.coeff m else 0 := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => by rw [eval_monomial_formula_witt_vector_approximation_2_2, Polynomial.coeff_C_mul_X_pow]

private lemma encoding_as_base_expansion (g : ℕ) (m : ι →₀ ℕ) :
    multideg_to_nat_encode g m = ∑ j, m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ) := by
  have := Equiv.sum_comp (Fintype.equivFin ι) fun j =>
      m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ)
  simp only [Equiv.symm_apply_apply] at this
  exact this

private lemma encoding_injective_witt_vector_approximation_2 (g : ℕ) {m m' : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) (hm' : ∀ i, m' i ≤ g)
    (h : multideg_to_nat_encode g m = multideg_to_nat_encode g m') : m = m' := by
  rw [encoding_as_base_expansion, encoding_as_base_expansion] at h
  have hd := base_expansion_unique _ _ (fun j => Nat.lt_succ_of_le (hm _))
      (fun j => Nat.lt_succ_of_le (hm' _)) h
  ext i
  simpa using congrFun hd (Fintype.equivFin ι i)

private lemma encode_bounded_above (g : ℕ) {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) :
    multideg_to_nat_encode g m < (g + 1) ^ Fintype.card ι := by
  rw [encoding_as_base_expansion]
  exact base_expansion_bounded_witt_vector_approximation_2 _ fun j => Nat.lt_succ_of_le (hm _)

omit [Fintype ι] in
private lemma g_prime_lower_bound {Q : MvPolynomial ι F} {g : ℕ} (hQ : Q.totalDegree ≤ g) :
    ∀ m ∈ Q.support, ∀ i, m i ≤ g :=
  fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree Q i).trans hQ)

private lemma coeff_recovered_at_encoded_index (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    {m : ι →₀ ℕ} (hm : m ∈ Q.support) : (kron_id g Q).coeff (multideg_to_nat_encode g m) = Q.coeff m := by
  rw [coeff_of_graded_map, Finset.sum_eq_single m]
  · simp
  · intro m' hm' kernel_nonzero
    rw [ite_eq_right_iff]
    intro h
    exact absurd (encoding_injective_witt_vector_approximation_2 g (hQ m' hm') (hQ m hm) h.symm) kernel_nonzero
  · intro h
    exact absurd hm h

private lemma coeff_of_eval_mvp (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    (k : ℕ) :
    (kron_id g Q).coeff k = 0 ∨ ∃ m ∈ Q.support, k = multideg_to_nat_encode g m ∧ (kron_id g Q).coeff k = Q.coeff m := by
  by_cases h : ∃ m ∈ Q.support, k = multideg_to_nat_encode g m
  · obtain ⟨m, hm, rfl⟩ := h
    exact Or.inr ⟨m, hm, rfl, coeff_recovered_at_encoded_index g hQ hm⟩
  · left
    rw [coeff_of_graded_map]
    exact Finset.sum_eq_zero fun m hm => ite_eq_right_iff.mpr fun hk => absurd ⟨m, hm, hk⟩ h

end Substitution

private def generic_polynomial_D (D : ℕ) : Polynomial (MvPolynomial (Fin (D + 1)) ℤ) :=
  ∑ k : Fin (D + 1), Polynomial.monomial (k : ℕ) (X k)

private lemma generic_polynomial_coeff (D j : ℕ) :
    (generic_polynomial_D D).coeff j = if h : j < D + 1 then X ⟨j, h⟩ else 0 := by
  rw [generic_polynomial_D, Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro hkj
      exact absurd (Fin.ext hkj) hk
    · simp
  · exact Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro hkj
      have := k.isLt
      omega

private lemma of_X_variable {σ : Type} {D : ℕ} (hD : 1 ≤ D) (k : σ) :
    main_estimates_and_descent D (X k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hD, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private lemma exists_bound_function_satisfies_property {D : ℕ} (hD : 1 ≤ D) : bounded_univariate_poly_of_mv D (generic_polynomial_D D) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun j => ?_⟩
  · rw [generic_polynomial_coeff]
    split_ifs
    · omega
    · rfl
  · rw [generic_polynomial_coeff]
    split_ifs
    · exact of_X_variable hD _
    · exact ⟨by simp, by simp⟩

private lemma root_height_bound_witt_vector_approximation_2 {G : ℕ → ℕ} (hR : bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds.log_height_bounds_2 G) {D : ℕ} (hD : 1 ≤ D) {L
    : Type}
    [Field L]
    [NumberField L] (q : Polynomial L) (hq : q ≠ 0) (total_coeff_degree : q.natDegree ≤ D) {x : L}
        (hx : q.IsRoot x) :
    ht x ≤ G D * (1 + ∑ k : Fin (D + 1), ht (q.coeff k)) := by
  refine hR D L (Fin (D + 1)) (fun k => q.coeff k) x (generic_polynomial_D D)
      (exists_bound_function_satisfies_property hD) ?_ ?_
  · refine ⟨q.natDegree, ?_⟩
    rw [generic_polynomial_coeff]
    split_ifs
    · rw [aeval_X]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq
    · omega
  · rw [generic_polynomial_D, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Fin.sum_univ_eq_sum_range (fun k => q.coeff k * x ^ k),
        ← Polynomial.eval_eq_sum_range' (by omega)]
    exact hx

private lemma weighted_sum_subadditive_house_gauss_norm_bounds {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Int.natAbs_add_le _ _

private lemma coeff_sum_finsum_le_height_bound_transcendence {σ α : Type} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ t ∈ s, f t).support, ((∑ t ∈ s, f t).coeff a).natAbs ≤
      ∑ t ∈ s, ∑ a ∈ (f t).support, ((f t).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (weighted_sum_subadditive_house_gauss_norm_bounds _ _).trans (Nat.add_le_add_left ih _)

private lemma esymm_is_homogeneous_witt_vector_approximation_2 (σ : Type) [Fintype σ] (j : ℕ) :
    (esymm σ ℤ j).IsHomogeneous j := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  simpa [(Finset.mem_powersetCard.mp hs).2] using
    IsHomogeneous.prod s (fun i => (X i : MvPolynomial σ ℤ)) (fun _ => 1) fun i _ =>
        isHomogeneous_X ℤ i

private lemma esymm_satisfies_bound {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    main_estimates_and_descent D (esymm σ ℤ j) := by
  classical
  refine ⟨(esymm_is_homogeneous_witt_vector_approximation_2 σ j).totalDegree_le.trans hj, ?_⟩
  rw [esymm_eq_sum_monomial]
  refine (coeff_sum_finsum_le_height_bound_transcendence _ _).trans ?_
  calc _ ≤ ∑ _t ∈ Finset.powersetCard j (Finset.univ : Finset σ), 1 :=
        Finset.sum_le_sum fun t _ => by simp [support_monomial]
    _ = (Fintype.card σ).choose j := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ 2 ^ Fintype.card σ := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hσ

private lemma neg_one_pow_esymm_satisfies_bound {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    main_estimates_and_descent D ((-1) ^ j * esymm σ ℤ j) := by
  obtain ⟨h1, h2⟩ := esymm_satisfies_bound (j := j) hσ hj
  rcases neg_one_pow_eq_or (MvPolynomial σ ℤ) j with h | h <;> rw [h]
  · rw [one_mul]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul]
    exact ⟨by rwa [totalDegree_neg], by simpa [support_neg, coeff_neg] using h2⟩

private lemma inverse_mul_eq {L : Type} [Field L] {c b a x : L} (h1 : 1 = c * b)
    (hx : x = c * a) :
    b ≠ 0 ∧ b * x = a := by
  refine ⟨fun hb => ?_, ?_⟩
  · rw [hb, mul_zero] at h1
    exact one_ne_zero h1
  · rw [hx, ← mul_assoc, mul_comm b c, ← h1, one_mul]

private lemma divisor_coeff_height_bound {G : ℕ → ℕ} (hR : bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds.log_height_bounds_2 G) (hQ :
    bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G) {D : ℕ}
    (hD : 1 ≤ D)
    {F : Type} [Field F] [NumberField F] (p w : Polynomial F) {h : ℝ} (hp : p ≠ 0)
    (total_coeff_degree : p.natDegree ≤ D)
    (hh : ∀ k, ht (p.coeff k) ≤ h) (hwp : w ∣ p) {k₀ : ℕ} (hk₀ : w.coeff k₀ = 1) (k : ℕ) :
    ht (w.coeff k) ≤ G D * (1 + D * (G D * (1 + (D + 1) * h))) := by
  classical
  have : CharZero p.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap F p.SplittingField).injective
  have : FiniteDimensional ℚ p.SplittingField := Module.Finite.trans F p.SplittingField
  have : NumberField p.SplittingField := ⟨⟩
  have h0 : 0 ≤ h := (height_nonneg_valuation_evaluation_and_growth_bounds _).trans (hh 0)
  have h_cast_nonneg_3 : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have nonneg_product_5 : (0 : ℝ) ≤ G D * (1 + (D + 1) * h) := by positivity
  have hpL : p.map (algebraMap F p.SplittingField) ≠ 0 := Polynomial.map_ne_zero hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hk₀
  have h_divisibility : w.map (algebraMap F p.SplittingField) ∣ p.map (algebraMap F p.SplittingField) :=
    Polynomial.map_dvd _ hwp
  have hsplit : (w.map (algebraMap F p.SplittingField)).Splits :=
    (Polynomial.SplittingField.splits p).of_dvd hpL h_divisibility
  have bounded_integral_power_and_root : ∀ x ∈ (p.map (algebraMap F p.SplittingField)).roots, ht x ≤
      G D * (1 + (D + 1) * h) := by
    intro x hx
    have h_discriminant_bound : (p.map (algebraMap F p.SplittingField)).natDegree ≤ D := by
      rw [Polynomial.natDegree_map]
      exact total_coeff_degree
    refine (root_height_bound_witt_vector_approximation_2 hR hD _ hpL h_discriminant_bound ((Polynomial.mem_roots hpL).mp hx)).trans ?_
    gcongr
    calc ∑ k : Fin (D + 1), ht ((p.map (algebraMap F p.SplittingField)).coeff k) ≤ ∑ _k :
          Fin (D + 1), h :=
          Finset.sum_le_sum fun k _ => by
            rw [Polynomial.coeff_map, height_invariant_under_embedding_number_field_approximation_and_witt_vectors]
            exact hh k
      _ = (D + 1) * h := by simp
  have h_det_eq_d : w.natDegree ≤ D := (Polynomial.natDegree_le_of_dvd hwp hp).trans total_coeff_degree
  by_cases hk : k ≤ w.natDegree
  swap
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), height_zero_is_zero_number_field_approximation_and_witt_vectors]
    positivity
  have h_degree_bound_8 : k₀ ≤ w.natDegree := by
    by_contra hc
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hk₀
    exact zero_ne_one hk₀
  have logHeight_nat_bound : (w.map (algebraMap F p.SplittingField)).natDegree = w.natDegree :=
      Polynomial.natDegree_map _
  have hcard : (w.map (algebraMap F p.SplittingField)).roots.card =
      (w.map (algebraMap F p.SplittingField)).natDegree := hsplit.natDegree_eq_card_roots.symm
  set l := (w.map (algebraMap F p.SplittingField)).roots.toList with hl
  have boolean_component_weight : Finset.univ.val.map l.get = (w.map (algebraMap F p.SplittingField)).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : l.length = w.natDegree := by
    rw [hl, Multiset.length_toList, hcard, logHeight_nat_bound]
  have hcoeff : ∀ j ≤ w.natDegree, algebraMap F p.SplittingField (w.coeff j) =
      (w.map (algebraMap F p.SplittingField)).leadingCoeff *
        aeval l.get ((-1) ^ (w.natDegree - j) * esymm (Fin l.length) ℤ (w.natDegree - j)) := by
    intro j hj
    rw [← Polynomial.coeff_map, Polynomial.coeff_eq_esymm_roots_of_card hcard (by rwa [logHeight_nat_bound]), logHeight_nat_bound,
        map_mul,
      map_pow, map_neg, map_one, aeval_esymm_eq_multiset_esymm, boolean_component_weight, mul_assoc]
  have hσ : Fintype.card (Fin l.length) ≤ D := by
    rw [Fintype.card_fin, hlen]
    exact h_det_eq_d
  have hquot : bounded_rational_expression D l.get (algebraMap F p.SplittingField (w.coeff k)) := by
    have h1 := hcoeff k₀ h_degree_bound_8
    rw [hk₀, map_one] at h1
    refine ⟨(-1) ^ (w.natDegree - k) * esymm (Fin l.length) ℤ (w.natDegree - k),
      (-1) ^ (w.natDegree - k₀) * esymm (Fin l.length) ℤ (w.natDegree - k₀),
      neg_one_pow_esymm_satisfies_bound hσ (by omega), neg_one_pow_esymm_satisfies_bound hσ (by omega), ?_, ?_⟩
    · exact (inverse_mul_eq h1 (hcoeff k hk)).1
    · exact (inverse_mul_eq h1 (hcoeff k hk)).2
  have hsum : ∑ i, ht (l.get i) ≤ D * (G D * (1 + (D + 1) * h)) := by
    calc ∑ i, ht (l.get i) ≤ ∑ _i : Fin l.length, (G D * (1 + (D + 1) * h) : ℝ) :=
          Finset.sum_le_sum fun i _ => bounded_integral_power_and_root _
            (Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpL h_divisibility)
                (Multiset.mem_toList.mp (List.get_mem _ _)))
      _ = l.length * (G D * (1 + (D + 1) * h)) := by simp
      _ ≤ D * (G D * (1 + (D + 1) * h)) := by
          gcongr
          rw [hlen]
          exact_mod_cast h_det_eq_d
  rw [← height_invariant_under_embedding_number_field_approximation_and_witt_vectors F p.SplittingField]
  refine (hQ D p.SplittingField (Fin l.length) l.get _ hquot).trans ?_
  gcongr

private lemma growth_function_comparison_witt_vector_approximation_2 {a : ℕ} {G G' : ℕ → ℕ} (hs : field_lifting_and_implicit_function a G G') {g D : ℕ} (hD : D ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g) :
    G D * (1 + D * (D + 1) * G D) ≤ G' g := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, h_sub_ne_zero⟩ := hs
  have fiber_product_construction : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (h_growth_axioms b)
  have tower_growth_result : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (fiber_product_construction _)
  have h_d_eq_eval : D ≤ G (G g) := hD.trans ((h_growth_axioms g).trans (fiber_product_construction _))
  have h_cast_nonneg_3 : G D ≤ G (G g) := hmono (hD.trans (h_growth_axioms g))
  have coefficients_realizable_as_mvpolynomials : G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) ≤ (G (G g) + 2) ^ 4 := by
    have : (G (G g) + 2) ^ 4 = G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) +
        (7 * G (G g) ^ 3 + 24 * G (G g) ^ 2 + 31 * G (G g) + 16) := by ring
    rw [this]
    exact Nat.le_add_right _ _
  have hfy : (G (G g) + 2) ^ 4 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a (G (G g)) := by
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    calc (G (G g) + 2) ^ 4 ≤ (a + G (G g) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + G (G g) + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (show 2 ≤ a + 10 by omega) 2))
  calc G D * (1 + D * (D + 1) * G D) ≤ G (G g) *
        (1 + G (G g) * (G (G g) + 1) * G (G g)) := by gcongr
    _ ≤ G (G (G g)) := coefficients_realizable_as_mvpolynomials.trans (hfy.trans (h_growth_axioms _))
    _ = G^[3] g := rfl
    _ ≤ G^[9] g := by
        rw [show 9 = 6 + 3 from rfl, Function.iterate_add_apply]
        exact tower_growth_result 6 _
    _ ≤ G' g := h_sub_ne_zero g

private lemma growth_function_comparison_with_h {a : ℕ} {G G' : ℕ → ℕ} (hs : field_lifting_and_implicit_function a G G') {g D : ℕ}
    (hD : D ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g) {h : ℝ}
    (hh : 0 ≤ h) : (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤ G' g * (1 + h) := by
  have hn : ((G D * (1 + D * (D + 1) * G D) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast growth_function_comparison_witt_vector_approximation_2 hs hD
  push_cast at hn
  have hG : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have norm_quotient_ge_one : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤
        (G D : ℝ) * (1 + D * (D + 1) * G D) * (1 + h) := by
        nlinarith [mul_nonneg hG hh, sq_nonneg ((D : ℝ) * G D)]
    _ ≤ G' g * (1 + h) := mul_le_mul_of_nonneg_right hn (by linarith)

private lemma power_le_growth_threshold (a g : ℕ) : (g + 1) ^ (2 * a + 1) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (g + 1) ^ (2 * a + 1) ≤ (a + g + 2) ^ (2 * a + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem divisor_height_bound_from_growth : divisor_height_prop_from_growth := by
  intro a G G' reduce_polynomial_identity_to_S hR hQ g F ι _ _ _ P W h hι hP total_coeff_degree h_deg h_intro_param house_one_le_one_house_function_and_theta_polynomials α
  classical
  obtain ⟨α₀, hα₀⟩ := house_one_le_one_house_function_and_theta_polynomials
  have hD : 1 ≤ (g + 1) ^ (2 * a + 1) := Nat.one_le_pow _ _ (Nat.succ_pos g)
  have h_w_nonneg : W ≠ 0 := by
    rintro rfl
    simp at hα₀
  have w_integral_x : W.totalDegree ≤ g := by
    obtain ⟨V, hV⟩ := h_intro_param
    have hV0 : V ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hV
      exact hP hV
    rw [hV, totalDegree_mul_of_isDomain h_w_nonneg hV0] at total_coeff_degree
    omega
  have hPb := g_prime_lower_bound total_coeff_degree
  have h_bound_40 := g_prime_lower_bound w_integral_x
  have exp_nilpotent_intertiner : ∀ m : ι →₀ ℕ, (∀ i, m i ≤ g) → multideg_to_nat_encode g m < (g + 1) ^ (2 * a + 1) := fun m hm =>
    (encode_bounded_above g hm).trans_le (Nat.pow_le_pow_right (Nat.succ_pos g) hι)
  have hp : kron_id (F := F) g P ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, m ∈ P.support := by
      by_contra hc
      push Not at hc
      exact hP (MvPolynomial.ext _ _ fun m => by simpa using hc m)
    intro h0
    have := coeff_recovered_at_encoded_index g hPb hm
    rw [h0, Polynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this.symm
  have hpdeg : (kron_id (F := F) g P).natDegree ≤ (g + 1) ^ (2 * a + 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rcases coeff_of_eval_mvp g hPb N with h0 | ⟨m, hm, rfl, _⟩
    · exact h0
    · exact absurd hN (not_lt.mpr (exp_nilpotent_intertiner m (hPb m hm)).le)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := (height_nonneg_valuation_evaluation_and_growth_bounds _).trans (h_deg 0)
  have hph : ∀ k, ht ((kron_id (F := F) g P).coeff k) ≤ h := fun k => by
    rcases coeff_of_eval_mvp g hPb k with h0 | ⟨m, _, _, he⟩
    · rw [h0, height_zero_is_zero_number_field_approximation_and_witt_vectors]
      exact height_bound_with_discriminant_height_and_lattice_definitions
    · rw [he]
      exact h_deg m
  have h_support_mem : α₀ ∈ W.support := MvPolynomial.mem_support_iff.mpr (by rw [hα₀]; exact one_ne_zero)
  have hk₀ : (kron_id (F := F) g W).coeff (multideg_to_nat_encode g α₀) = 1 := by
    rw [coeff_recovered_at_encoded_index g h_bound_40 h_support_mem, hα₀]
  have key := divisor_coeff_height_bound hR hQ hD _ _ hp hpdeg hph (map_dvd (kron_id g) h_intro_param) hk₀
  have hnum := growth_function_comparison_with_h reduce_polynomial_identity_to_S (power_le_growth_threshold a g) height_bound_with_discriminant_height_and_lattice_definitions
  by_cases hα : α ∈ W.support
  · rw [← coeff_recovered_at_encoded_index g h_bound_40 hα]
    exact (key _).trans (by exact_mod_cast hnum)
  · rw [MvPolynomial.notMem_support_iff.mp hα, height_zero_is_zero_number_field_approximation_and_witt_vectors]
    positivity

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
