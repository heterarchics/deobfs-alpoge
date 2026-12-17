module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private def polynomial_coefficient_norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private lemma norm_add_le_bounded_complexity_framework {σ : Type} (A B : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (A + B) ≤ polynomial_coefficient_norm A + polynomial_coefficient_norm B := by
  unfold polynomial_coefficient_norm
  calc ∑ a ∈ (A + B).support, ((A + B).coeff a).natAbs
      ≤ ∑ a ∈ (A + B).support, ((A.coeff a).natAbs + (B.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (A.coeff a) (B.coeff a)
    _ = ∑ a ∈ (A + B).support, (A.coeff a).natAbs + ∑ a ∈ (A + B).support, (B.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum_of_ne_zero fun a _ h => ?_)
          (Finset.sum_le_sum_of_ne_zero fun a _ h => ?_) <;>
        · rw [mem_support_iff]
          exact fun h' => h (by rw [h', Int.natAbs_zero])

private lemma norm_finset_sum_le_bounded_complexity_framework_3 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polynomial_coefficient_norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_coefficient_norm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (norm_add_le_bounded_complexity_framework _ _).trans (by gcongr)

private lemma norm_monomial_eq_natAbs {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : polynomial_coefficient_norm (monomial s c) = c.natAbs := by
  classical
  unfold polynomial_coefficient_norm
  rw [support_monomial]
  split_ifs with h <;> simp [h]

private lemma coeff_sum_neg_eq {σ : Type} (P : MvPolynomial σ ℤ) : polynomial_coefficient_norm (-P) = polynomial_coefficient_norm P := by
  simp [polynomial_coefficient_norm, support_neg]

private lemma norm_linear_map_bound {σ τ : Type} (L : MvPolynomial σ ℤ →ₗ[ℤ] MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ)
    (K k : ℕ) (hL : ∀ s ∈ P.support, polynomial_coefficient_norm (L (monomial s (P.coeff s))) ≤ K * (P.coeff s).natAbs ∧
      (L (monomial s (P.coeff s))).totalDegree ≤ P.totalDegree + k) :
    polynomial_coefficient_norm (L P) ≤ K * polynomial_coefficient_norm P ∧ (L P).totalDegree ≤ P.totalDegree + k := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, ← P.as_sum]
  refine ⟨(norm_finset_sum_le_bounded_complexity_framework_3 _ _).trans ?_, (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => (hL s hs).2)⟩
  rw [polynomial_coefficient_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs => (hL s hs).1

private lemma norm_partial_derivative_bound {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (pderiv i P) ≤ P.totalDegree * polynomial_coefficient_norm P ∧ (pderiv i P).totalDegree ≤ P.totalDegree := by
  simpa using norm_linear_map_bound (pderiv i).toLinearMap P P.totalDegree 0 fun s hs => by
    have total_coeff_degree : Finsupp.degree s ≤ P.totalDegree := le_totalDegree hs
    have hsi : s i ≤ Finsupp.degree s := by
      simpa using Finsupp.degree_mono (show Finsupp.single i (s i) ≤ s from fun j => by
        by_cases h : j = i <;> simp [h])
    refine ⟨?_, ?_⟩
    · change polynomial_coefficient_norm (pderiv i (monomial s (P.coeff s))) ≤ _
      simp only [pderiv_monomial, norm_monomial_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (hsi.trans total_coeff_degree)
    · change (pderiv i (monomial s (P.coeff s))).totalDegree ≤ P.totalDegree + 0
      rw [pderiv_monomial, add_zero]
      exact (totalDegree_monomial_le _ _).trans
        ((Finsupp.degree_mono tsub_le_self).trans total_coeff_degree)

private lemma norm_rename_le_bounded_complexity_framework {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (rename f P) ≤ polynomial_coefficient_norm P := by
  simpa using (norm_linear_map_bound (rename (R := ℤ) f).toLinearMap P 1 0 fun s hs => by
    refine ⟨by rw [AlgHom.toLinearMap_apply, rename_monomial, norm_monomial_eq_natAbs, one_mul], ?_⟩
    rw [AlgHom.toLinearMap_apply, add_zero]
    exact (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))).1

private lemma norm_mul_X_le_bounded_complexity_framework {σ : Type} (j : σ) (P : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (P * X j) ≤ polynomial_coefficient_norm P := by
  simpa using (norm_linear_map_bound (LinearMap.mulRight ℤ (X j : MvPolynomial σ ℤ)) P 1 1 fun s hs => by
    simp only [LinearMap.mulRight_apply, X, monomial_mul_monomial, mul_one, norm_monomial_eq_natAbs, one_mul, le_refl,
      true_and]
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    exact Nat.add_le_add_right (le_totalDegree hs) 1).1

private lemma derivation_polynomial_evaluation_formula {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (v : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ ℤ)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := ℤ) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

private lemma integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {a b : ℕ} (hab : a ≤ b) {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) :
    main_estimates_and_descent b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private lemma approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hx : bounded_dependence_with_constant a y x)
    (hab : a ≤ b) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hab hb, he⟩

private lemma growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

theorem lift_preserves_prop_k_main : lift_preserves_prop_k_bounded_complexity_framework := by
  intro G G' hL hA hR hS E g D x hD hx
  obtain ⟨P, hPb, hP0, hP1⟩ := hS E g x hx
  let v : Option E.τ → E.K := fun o => o.elim x E.y
  let w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i => D (E.y i)
  have hchain : aeval v (pderiv none P) * D x + ∑ i, aeval v (pderiv (some i) P) * D (E.y i) = 0 := by
    have := derivation_polynomial_evaluation_formula D v P
    rw [hP0, map_zero, Fintype.sum_option] at this
    exact this.symm
  let N : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)
  let B : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P)
  have hB : aeval w B = aeval v (pderiv none P) := by simp [B, w, aeval_rename]
  have hN : aeval w N = -∑ i, aeval v (pderiv (some i) P) * D (E.y i) := by simp [N, w, aeval_rename]
  set L := g + 2 * G g + 1 with hessian_def
  have hpd : ∀ o, polynomial_coefficient_norm (pderiv o P) ≤ G g * 2 ^ G g ∧ (pderiv o P).totalDegree ≤ G g := fun o => by
    obtain ⟨h1, h2⟩ := norm_partial_derivative_bound o P
    exact ⟨h1.trans (Nat.mul_le_mul hPb.1 hPb.2), h2.trans hPb.1⟩
  have house_pow_le_pow_house : G g * 2 ^ G g ≤ 2 ^ L ∧ g * (G g * 2 ^ G g) ≤ 2 ^ L := by
    have h1 : G g * 2 ^ G g ≤ 2 ^ G g * 2 ^ G g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have h2 : g * (G g * 2 ^ G g) ≤ 2 ^ g * (2 ^ G g * 2 ^ G g) := Nat.mul_le_mul Nat.lt_two_pow_self.le h1
    rw [← pow_add] at h1 h2
    rw [← pow_add] at h2
    exact ⟨h1.trans (Nat.pow_le_pow_right two_pos (by omega)), h2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  have h_extra_bound_3 : main_estimates_and_descent L B :=
    ⟨(totalDegree_rename_le _ _).trans ((hpd none).2.trans (by omega)),
      (norm_rename_le_bounded_complexity_framework _ _).trans ((hpd none).1.trans house_pow_le_pow_house.1)⟩
  have h_sc_reaches : main_estimates_and_descent L N := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans ?_)
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : _ → _ ⊕ E.τ) (pderiv (some i) P)).trans (hpd (some i)).2
      omega
    · show polynomial_coefficient_norm N ≤ 2 ^ L
      calc polynomial_coefficient_norm N = polynomial_coefficient_norm (∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)) := coeff_sum_neg_eq _
        _ ≤ ∑ i, polynomial_coefficient_norm (rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)) := norm_finset_sum_le_bounded_complexity_framework_3 _ _
        _ ≤ ∑ _i : E.τ, G g * 2 ^ G g := Finset.sum_le_sum fun i _ =>
            (norm_mul_X_le_bounded_complexity_framework _ _).trans ((norm_rename_le_bounded_complexity_framework _ _).trans (hpd _).1)
        _ = Fintype.card E.τ * (G g * 2 ^ G g) := by simp
        _ ≤ g * (G g * 2 ^ G g) := Nat.mul_le_mul_right _ hD.1
        _ ≤ 2 ^ L := house_pow_le_pow_house.2
  have hq : bounded_rational_expression L w (D x) :=
    ⟨N, B, h_sc_reaches, h_extra_bound_3, by rw [hB]; exact hP1, by rw [hB, hN]; linear_combination hchain⟩
  have hgg : g ≤ G g := by have := growth_function_lower_bound_b hL.1 g; omega
  have hw : ∀ l, bounded_dependence_with_constant L E.y (w l) := by
    rintro ((_ | i) | i)
    · exact approximation_monotone_in_degree_approximation_ring_operations hx (by omega)
    · exact approximation_monotone_in_degree_approximation_ring_operations ((hA E g x x hx hx).2.2.2.2.1 i) (by omega)
    · exact approximation_monotone_in_degree_approximation_ring_operations (hD.2.2 i) (by omega)
  refine approximation_monotone_in_degree_approximation_ring_operations ((hR E L _).1 w (D x) hw hq) ?_
  have fiber_product_construction : id ≤ G := fun b => by have := growth_function_lower_bound_b hL.1 b; simp only [id]; omega
  have h3 : G^[3] g ≤ G^[99] g := Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num : 3 ≤ 99) g
  have gamma_reduced_eq : L ≤ G (G g) := by have := growth_function_lower_bound_b hL.1 (G g); omega
  calc G L ≤ G (G (G g)) := hL.1.1 gamma_reduced_eq
    _ = G^[3] g := rfl
    _ ≤ G^[99] g := h3
    _ ≤ G' g := hL.2 g

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
