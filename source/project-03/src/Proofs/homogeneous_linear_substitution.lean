module
public import Mathlib

@[expose] public section

noncomputable section

namespace bounded_height_framework.ring_localization_derivation

open MvPolynomial

private theorem homogeneous_component_of_sum_ring_localization_derivation {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hg : ∀ i ∈ s, (g i).IsHomogeneous (d i)) (k : ℕ) :
    homogeneousComponent k (∑ i ∈ s, g i) = ∑ i ∈ s, if d i = k then g i else 0 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [homogeneousComponent_of_mem (hg i hi)]
  rcases eq_or_ne (d i) k with h | h
  · simp [h]
  · simp [h, Ne.symm h]

private theorem homogeneous_component_commutes_with_aeval {σ τ R : Type*} [CommSemiring R]
    (L : σ → MvPolynomial τ R) (hL : ∀ i, (L i).IsHomogeneous 1) (P : MvPolynomial σ R) (k : ℕ) :
    homogeneousComponent k (aeval L P) = aeval L (homogeneousComponent k P) := by
  conv_lhs => rw [← sum_homogeneousComponent (φ := P), map_sum]
  rw [homogeneous_component_of_sum_ring_localization_derivation _ _ id
    (fun d _ => by simpa using (homogeneousComponent_isHomogeneous d P).aeval L hL) k]
  simp only [id, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero (n := k) (φ := P) (by omega), map_zero]

private theorem homogeneous_component_mul_graded_flatness_complex {σ R : Type*} [CommSemiring R]
    (f g : MvPolynomial σ R) {e m : ℕ} (hg : g.IsHomogeneous e) (he : e ≤ m) :
    homogeneousComponent m (f * g) = homogeneousComponent (m - e) f * g := by
  conv_lhs => rw [← sum_homogeneousComponent (φ := f), Finset.sum_mul]
  rw [homogeneous_component_of_sum_ring_localization_derivation _ _ (fun d => d + e)
    (fun d _ => (homogeneousComponent_isHomogeneous d f).mul hg) m]
  have key : ∀ d, (d + e = m) ↔ (d = m - e) := fun d => by omega
  simp only [key, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero (n := m - e) (φ := f) (by omega), zero_mul]

private def linear_combination_eval_ring_localization_derivation {A J ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype J] (y : J → A)
    (l : ι → J → ℚ) : ι → A :=
  fun i => ∑ j, (l i j : ℂ) • y j

private def linear_combination_polynomial {J ι : Type*} [Fintype J] (l : ι → J → ℚ) : ι → MvPolynomial J ℂ :=
  fun i => ∑ j, (l i j : ℂ) • X j

private theorem linear_combination_polynomial_is_homogeneous_one {J ι : Type*} [Fintype J] (l : ι → J → ℚ) (i : ι) :
    (linear_combination_polynomial l i).IsHomogeneous 1 := by
  rw [← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℂ j))

private theorem aeval_composition_linear_combination {A J ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype J]
    (y : J → A) (l : ι → J → ℚ) (P : MvPolynomial ι ℂ) :
    aeval y (aeval (linear_combination_polynomial l) P) = aeval (linear_combination_eval_ring_localization_derivation y l) P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  simp [linear_combination_polynomial, linear_combination_eval_ring_localization_derivation]

private theorem homogeneous_component_vanishes_under_linear_substitution {A J ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype J]
    (y : J → A)
    (hy : ∀ P : MvPolynomial J ℂ, aeval y P = 0 → ∀ k, aeval y (homogeneousComponent k P) = 0)
    (l : ι → J → ℚ) (P : MvPolynomial ι ℂ) (hP : aeval (linear_combination_eval_ring_localization_derivation y l) P = 0) (k : ℕ) :
    aeval (linear_combination_eval_ring_localization_derivation y l) (homogeneousComponent k P) = 0 := by
  rw [← aeval_composition_linear_combination, ← homogeneous_component_commutes_with_aeval _ (linear_combination_polynomial_is_homogeneous_one l)]
  exact hy _ (by rwa [aeval_composition_linear_combination]) k

private theorem nonzero_polynomial_has_rational_nonzero_evaluation {σ : Type*} {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    ∃ v : σ → ℚ, eval (fun i => (v i : ℂ)) P ≠ 0 := by
  by_contra! h
  apply hP
  refine funext_set (fun _ => Set.range ((↑) : ℚ → ℂ))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective) fun x hx => ?_
  choose v boolean_component_weight using fun i => hx i (Set.mem_univ i)
  have hxv : x = fun i => (v i : ℂ) := funext fun i => (boolean_component_weight i).symm
  subst hxv
  simp [h v]

private theorem nat_degree_bound_product_polynomials {B ι : Type*} [CommRing B] (s : Finset ι)
    (g : ι → Polynomial B) (n : ι → ℕ) (h : ∀ i ∈ s, (g i).natDegree ≤ n i) :
    (∏ i ∈ s, g i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, g i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (g i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add ha' h1),
      by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ha' h1, h2]⟩

private theorem nat_degree_and_coeff_of_aeval_linear_substitution {B σ : Type*} [CommRing B] [Algebra ℂ B]
    (b : σ → B) (c : σ → ℂ) {P : MvPolynomial σ ℂ} {D : ℕ} (hP : P.IsHomogeneous D) :
    (aeval (fun k => Polynomial.C (b k) + Polynomial.C (algebraMap ℂ B (c k)) * Polynomial.X)
        P).natDegree ≤ D ∧
      (aeval (fun k => Polynomial.C (b k) + Polynomial.C (algebraMap ℂ B (c k)) * Polynomial.X)
        P).coeff D = algebraMap ℂ B (eval c P) := by
  set f : σ → Polynomial B :=
    fun k => Polynomial.C (b k) + Polynomial.C (algebraMap ℂ B (c k)) * Polynomial.X
  have hf1 : ∀ k, (f k).natDegree ≤ 1 := fun k => by
    simp only [f]; rw [add_comm]; exact Polynomial.natDegree_linear_le
  have hfc : ∀ k, (f k).coeff 1 = algebraMap ℂ B (c k) := fun k => by simp [f]
  have log_height_bound_2 : ∀ m ∈ P.support, (m.prod fun k e => f k ^ e).natDegree ≤ D ∧
      (m.prod fun k e => f k ^ e).coeff D = algebraMap ℂ B (∏ k ∈ m.support, c k ^ m k) := by
    intro m hm
    have hD := hP.degree_eq_sum_deg_support hm
    have key := nat_degree_bound_product_polynomials m.support (fun k => f k ^ m k) (fun k => m k) fun k _ => by
      simpa using Polynomial.natDegree_pow_le_of_le (m k) (hf1 k)
    rw [Finsupp.prod, hD]
    refine ⟨key.1, ?_⟩
    rw [key.2, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk := Polynomial.coeff_pow_of_natDegree_le (m := m k) (hf1 k)
    rw [mul_one] at hk
    rw [hk, hfc, map_pow]
  have hF : aeval f P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ B (P.coeff m)) * m.prod fun k e => f k ^ e := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    simp only [map_sum, aeval_monomial, Polynomial.algebraMap_apply]
  rw [hF]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_le _ _).trans (log_height_bound_2 m hm).1, ?_⟩
  rw [Polynomial.finsetSum_coeff, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.coeff_C_mul, (log_height_bound_2 m hm).2, map_mul]

private theorem integral_from_homogeneous_relation {A σ : Type*} [CommRing A] [Algebra ℂ A]
    (S : Subalgebra ℂ A) (s : A) (u : σ → A) (hu : ∀ k, u k ∈ S) (c : σ → ℂ)
    {P : MvPolynomial σ ℂ} {D : ℕ} (hP : P.IsHomogeneous D)
    (bounded_integral_power_and_root : aeval (fun k => u k + c k • s) P = 0) (hc : eval c P ≠ 0) : IsIntegral S s := by
  obtain ⟨total_coeff_degree, hcoeff⟩ := nat_degree_and_coeff_of_aeval_linear_substitution (B := S) (fun k => ⟨u k, hu k⟩) c hP
  set F := aeval (fun k => Polynomial.C (⟨u k, hu k⟩ : S) +
    Polynomial.C (algebraMap ℂ S (c k)) * Polynomial.X) P
  have hFs : Polynomial.aeval s F = 0 := by
    have h := congrArg (fun g => g P)
      (comp_aeval (R := ℂ) (fun k => Polynomial.C (⟨u k, hu k⟩ : S) +
        Polynomial.C (algebraMap ℂ S (c k)) * Polynomial.X)
        ((Polynomial.aeval s).restrictScalars ℂ))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
    rw [h, ← bounded_integral_power_and_root]
    congr 2
    funext k
    simp [Algebra.smul_def]
  set G := Polynomial.C (algebraMap ℂ S (eval c P)⁻¹) * F
  have hG : G.Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one D
      ((Polynomial.natDegree_C_mul_le _ _).trans total_coeff_degree) ?_
    rw [Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hc, map_one]
  refine ⟨G, hG, ?_⟩
  rw [← Polynomial.aeval_def, map_mul, hFs, mul_zero]

private theorem subalgebra_elements_integral_algebraic_independence_bounding {A : Type*} [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A)
    {x : A} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (x := (⟨x, hx⟩ : S))

private theorem integrality_transitivity_ring_localization_derivation {A : Type*} [CommRing A] [Algebra ℂ A]
    (S T : Subalgebra ℂ A) (hT : ∀ t ∈ T, IsIntegral S t) {x : A} (hx : IsIntegral T x) :
    IsIntegral S x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : T →+* integralClosure S A :=
    { toFun := fun t => ⟨(t : A), (mem_integralClosure_iff _ _).2 (hT t t.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC : IsIntegral (integralClosure S A) x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  exact isIntegral_trans (R := S) (A := integralClosure S A) x hC

private theorem integral_element_satisfies_monic_equation {A J : Type*} [CommRing A] [Nontrivial A]
    [Algebra ℂ A] [Fintype J] (y : J → A)
    (hy : ∀ P : MvPolynomial J ℂ, aeval y P = 0 → ∀ k, aeval y (homogeneousComponent k P) = 0)
    {r : ℕ} (l : Fin r → J → ℚ) (j : J)
    (hj : IsIntegral (Algebra.adjoin ℂ (Set.range (linear_combination_eval_ring_localization_derivation y l))) (y j)) :
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
      y j ^ m + ∑ i ∈ Finset.range m, aeval (linear_combination_eval_ring_localization_derivation y l) (Q (m - i)) * y j ^ i = 0 := by
  obtain ⟨p, hp, hpx⟩ := hj
  have hcoeff : ∀ i, ∃ c : MvPolynomial (Fin r) ℂ, aeval (linear_combination_eval_ring_localization_derivation y l) c = (p.coeff i : A) := by
    intro i
    have h : (p.coeff i : A) ∈ (aeval (R := ℂ) (linear_combination_eval_ring_localization_derivation y l)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff i).2
    exact (AlgHom.mem_range _).1 h
  choose c hc using hcoeff
  have heq : y j ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, aeval (linear_combination_eval_ring_localization_derivation y l) (c i) * y j ^ i = 0 := by
    rw [hp.as_sum] at hpx
    simpa [Polynomial.eval₂_finsetSum, hc] using hpx
  obtain ⟨m, m_def⟩ : ∃ m, m = p.natDegree := ⟨_, rfl⟩
  rw [← m_def] at heq
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at heq
      simp at heq
    · exact h
  have hF := hy (X j ^ m + ∑ i ∈ Finset.range m, aeval (linear_combination_polynomial l) (c i) * X j ^ i)
    (by
      simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_composition_linear_combination]
      exact heq) m
  have hsum : ∀ i ∈ Finset.range m,
      homogeneousComponent m (aeval (linear_combination_polynomial l) (c i) * X j ^ i) =
        aeval (linear_combination_polynomial l) (homogeneousComponent (m - i) (c i)) * X j ^ i := by
    intro i hi
    rw [homogeneous_component_mul_graded_flatness_complex _ _ (isHomogeneous_X_pow (R := ℂ) j i)
      (Finset.mem_range.1 hi).le, homogeneous_component_commutes_with_aeval _ (linear_combination_polynomial_is_homogeneous_one l)]
  rw [map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow (R := ℂ) j m),
    Finset.sum_congr rfl hsum] at hF
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_composition_linear_combination] at hF
  refine ⟨m, fun k => homogeneousComponent k (c (m - k)), hm,
    fun k => homogeneousComponent_isHomogeneous k _, Eq.trans ?_ hF⟩
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  rw [Nat.sub_sub_self (Finset.mem_range.1 hi).le]

private theorem algebraic_independent_integral_reindexing {A J : Type*} [CommRing A] [Nontrivial A]
    [Algebra ℂ A] [Fintype J] (y : J → A)
    (hy : ∀ P : MvPolynomial J ℂ, aeval y P = 0 → ∀ k, aeval y (homogeneousComponent k P) = 0)
    (n : ℕ) (l : Fin n → J → ℚ)
    (hl : ∀ j, IsIntegral (Algebra.adjoin ℂ (Set.range (linear_combination_eval_ring_localization_derivation y l))) (y j)) :
    ∃ (r : ℕ) (l' : Fin r → J → ℚ), AlgebraicIndependent ℂ (linear_combination_eval_ring_localization_derivation y l') ∧
      ∀ j, IsIntegral (Algebra.adjoin ℂ (Set.range (linear_combination_eval_ring_localization_derivation y l'))) (y j) := by
  induction n with
  | zero => exact ⟨0, l, algebraicIndependent_empty_type, hl⟩
  | succ n ih =>
    by_cases hind : AlgebraicIndependent ℂ (linear_combination_eval_ring_localization_derivation y l)
    · exact ⟨n + 1, l, hind, hl⟩
    set w := linear_combination_eval_ring_localization_derivation y l with h_w_def
    obtain ⟨P, sup_tangent_det_pos, hP0⟩ : ∃ P, aeval w P = 0 ∧ P ≠ 0 := by
      obtain ⟨P, hP⟩ := not_forall.1 (mt algebraicIndependent_iff.2 hind)
      exact ⟨P, (not_imp.1 hP).1, (not_imp.1 hP).2⟩
    obtain ⟨D, hD⟩ : ∃ D, homogeneousComponent D P ≠ 0 := by
      by_contra! h
      apply hP0
      rw [← sum_homogeneousComponent (φ := P)]
      exact Finset.sum_eq_zero fun i _ => h i
    have q_is_homogeneous := homogeneousComponent_isHomogeneous D P
    have h_lies_over : aeval w (homogeneousComponent D P) = 0 := homogeneous_component_vanishes_under_linear_substitution y hy l P sup_tangent_det_pos D
    have hD0 : D ≠ 0 := by
      rintro rfl
      apply hD
      rw [homogeneousComponent_zero, aeval_C] at h_lies_over
      rw [homogeneousComponent_zero, (algebraMap ℂ A).injective (h_lies_over.trans (map_zero _).symm),
        map_zero]
    obtain ⟨v, boolean_component_weight⟩ := nonzero_polynomial_has_rational_nonzero_evaluation hD
    obtain ⟨j₀, sieve_bound⟩ : ∃ j₀, v j₀ ≠ 0 := by
      by_contra! h
      apply boolean_component_weight
      have cons_le_sum_pairs : (fun i => (v i : ℂ)) = 0 := funext fun i => by simp [h i]
      rw [cons_le_sum_pairs, eval_zero, constantCoeff_eq]
      exact q_is_homogeneous.coeff_eq_zero (by simpa using Ne.symm hD0)
    set a : Fin (n + 1) → ℚ := fun k => v k / v j₀
    set l' : Fin n → J → ℚ := fun i j => l (j₀.succAbove i) j - a (j₀.succAbove i) * l j₀ j
    set u : Fin (n + 1) → A := fun k => w k - ((a k : ℚ) : ℂ) • w j₀
    have hw' : ∀ i, linear_combination_eval_ring_localization_derivation y l' i = u (j₀.succAbove i) := by
      intro i
      simp only [linear_combination_eval_ring_localization_derivation, l', u, w, Rat.cast_sub, Rat.cast_mul, sub_smul, mul_smul,
        Finset.sum_sub_distrib, Finset.smul_sum]
    set S' := Algebra.adjoin ℂ (Set.range (linear_combination_eval_ring_localization_derivation y l'))
    have hu : ∀ k, u k ∈ S' := by
      intro k
      rcases Fin.eq_self_or_eq_succAbove j₀ k with h | ⟨i, h⟩
      · have kernel_nonzero : (v j₀ : ℂ) ≠ 0 := by exact_mod_cast sieve_bound
        have h0 : u k = 0 := by simp [u,     a, h, div_self kernel_nonzero]
        rw [h0]
        exact S'.zero_mem
      · rw [h, ← hw']
        exact Algebra.subset_adjoin ⟨i, rfl⟩
    set s : A := ((v j₀ : ℂ))⁻¹ • w j₀
    have hws : ∀ k, w k = u k + (v k : ℂ) • s := by
      intro k
      simp only [u, s, a, smul_smul, div_eq_mul_inv, Rat.cast_mul, Rat.cast_inv, sub_add_cancel]
    have hs : IsIntegral S' s :=
      integral_from_homogeneous_relation S' s u hu (fun k => (v k : ℂ)) q_is_homogeneous
        (by rw [show (fun k => u k + (v k : ℂ) • s) = w from funext fun k => (hws k).symm]
            exact h_lies_over) boolean_component_weight
    have h_is_integral_adjoin : ∀ k, IsIntegral S' (w k) := fun k => by
      rw [hws k]
      exact (subalgebra_elements_integral_algebraic_independence_bounding S' (hu k)).add (hs.smul _)
    have hle : Algebra.adjoin ℂ (Set.range w) ≤ (integralClosure S' A).restrictScalars ℂ :=
      Algebra.adjoin_le (by
        rintro _ ⟨k, rfl⟩
        exact (Subalgebra.mem_restrictScalars ℂ).2 ((mem_integralClosure_iff _ _).2 (h_is_integral_adjoin k)))
    have hT : ∀ t ∈ Algebra.adjoin ℂ (Set.range w), IsIntegral S' t := fun t ht =>
      (mem_integralClosure_iff _ _).1 ((Subalgebra.mem_restrictScalars ℂ).1 (hle ht))
    exact ih l' fun j => integrality_transitivity_ring_localization_derivation S' _ hT (hl j)

theorem noether_normalization_with_integral_dependence {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] {J : Type*}
    [Fintype J] (y : J → A)
    (hy : ∀ P : MvPolynomial J ℂ, MvPolynomial.aeval y P = 0 →
      ∀ k, MvPolynomial.aeval y (MvPolynomial.homogeneousComponent k P) = 0) :
    ∃ (r : ℕ) (l : Fin r → J → ℚ), AlgebraicIndependent ℂ (fun i => ∑ j, (l i j : ℂ) • y j) ∧
      ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
        y j ^ m + ∑ i ∈ Finset.range m,
          MvPolynomial.aeval (fun i => ∑ j, (l i j : ℂ) • y j) (Q (m - i)) * y j ^ i = 0 := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let l₀ : Fin (Fintype.card J) → J → ℚ := fun i j => if j = e.symm i then 1 else 0
  have hl₀ : ∀ i, linear_combination_eval_ring_localization_derivation y l₀ i = y (e.symm i) := fun i => by
    simp [linear_combination_eval_ring_localization_derivation, l₀, apply_ite (fun q : ℚ => (q : ℂ)), ite_smul]
  obtain ⟨r, l, hind, hint⟩ := algebraic_independent_integral_reindexing y hy _ l₀ fun j => by
    apply subalgebra_elements_integral_algebraic_independence_bounding
    rw [← e.symm_apply_apply j, ← hl₀]
    exact Algebra.subset_adjoin ⟨e j, rfl⟩
  exact ⟨r, l, hind, fun j => integral_element_satisfies_monic_equation y hy l j (hint j)⟩

end bounded_height_framework.ring_localization_derivation
