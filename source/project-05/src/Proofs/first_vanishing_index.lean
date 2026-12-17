module
public import Proofs.homogeneous_poly_derivatives

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open MvPolynomial height_bound_framework

namespace rigid_pair

variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d) (β : F)

def first_nonvanishing_index (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  aeval ![a, 1] (f.difference_polynomial_resultant_iteration β i) = 0 ∧ ∀ s < i, aeval ![a, 1] (f.difference_polynomial_resultant_iteration β s) ≠ 0

def simple_root_at_index (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  f.first_nonvanishing_index β i a ∧ aeval ![a, 1] (pderiv 0 (f.difference_polynomial_resultant_iteration β i)) ≠ 0

theorem first_vanishing_index_unique {i j : ℕ} {a : AlgebraicClosure F} (hi : f.first_nonvanishing_index β i a)
    (hj : f.first_nonvanishing_index β j a) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

theorem finite_set_eventual_nonvanishing {E : Set (AlgebraicClosure F)} (hE : E.Finite) :
    ∃ L, ∀ i ≥ L, ∀ a ∈ E, ¬ f.first_nonvanishing_index β i a := by
  have hfin : {i | ∃ a ∈ E, f.first_nonvanishing_index β i a}.Finite := by
    refine (hE.biUnion fun a _ => Set.Subsingleton.finite (s := {i | f.first_nonvanishing_index β i a})
      fun i hi j hj => f.first_vanishing_index_unique β hi hj).subset ?_
    rintro i ⟨a, ha, h⟩
    exact Set.mem_biUnion ha h
  obtain ⟨L, hL⟩ := hfin.bddAbove
  exact ⟨L + 1, fun i hi a ha h => by have := hL ⟨a, ha, h⟩; omega⟩


theorem iterate_commutes_with_algebra_map (k : ℕ) (x : Fin 2 → F) :
    algebraMap F (AlgebraicClosure F) ∘ (f.apply^[k] x) = f.aeval_at_point^[k] (algebraMap F _ ∘ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext e
    simp only [Function.comp_apply, apply, aeval_at_point]
    rw [MvPolynomial.aeval_algebraMap_apply]
    rfl

theorem aeval_shift_under_iteration (s k : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval (f.aeval_at_point^[k] x) (f.difference_polynomial_resultant_iteration β s) = aeval x (f.difference_polynomial_resultant_iteration β (s + k)) := by
  rw [iterate_scaled_add_decomposition, aeval_bind₁, aeval_iterate_eq]

theorem eventual_nonvanishing_orbit : ∃ L, ∀ i ≥ L, ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
    ¬ f.first_nonvanishing_index β i (algebraMap F _ (ratio_of_pair (f.apply^[k] ![β, 1]))) := by
  set b : Fin 2 → AlgebraicClosure F := ![algebraMap F _ β, 1] with hb
  have key : ∀ i k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      f.first_nonvanishing_index β i (algebraMap F _ (ratio_of_pair (f.apply^[k] ![β, 1]))) →
      aeval b (f.difference_polynomial_resultant_iteration β (i + k)) = 0 ∧ ∀ s < i, aeval b (f.difference_polynomial_resultant_iteration β (s + k)) ≠ 0 := by
    intro i k hk h
    have hz : f.aeval_at_point^[k] b = algebraMap F _ ∘ (f.apply^[k] ![β, 1]) := by
      rw [iterate_commutes_with_algebra_map]
      congr 1
      funext e
      fin_cases e <;> simp [hb]
    have coordinate_satisfies_H : (f.aeval_at_point^[k] b) 1 ≠ 0 := by simpa [hz] using hk
    have key_choice : f.aeval_at_point^[k] b = (f.aeval_at_point^[k] b) 1 •
        ![algebraMap F _ (ratio_of_pair (f.apply^[k] ![β, 1])), 1] := by
      rw [hz]
      funext e
      fin_cases e
      · simp only [Function.comp_apply, ratio_of_pair, map_div₀, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        field_simp [by simpa using hk]
      · simp
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ s, aeval b (f.difference_polynomial_resultant_iteration β (s + k)) = (f.aeval_at_point^[k] b) 1 ^ d ^ s *
        aeval ![algebraMap F _ (ratio_of_pair (f.apply^[k] ![β, 1])), 1] (f.difference_polynomial_resultant_iteration β s) := by
      intro s
      rw [← aeval_shift_under_iteration, ← aeval_homogeneous_scaling_valuation_subring_evaluation_bounds
        (f.iterate_scaled_is_homogeneous β s), ← key_choice]
    exact ⟨by rw [eval2_homogeneous_scaling_compatible_embedding_lifting, h.1, mul_zero], fun s hs => by
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      exact mul_ne_zero (pow_ne_zero _ coordinate_satisfies_H) (h.2 s hs)⟩
  by_cases hper : ∃ m, 1 ≤ m ∧ aeval b (f.difference_polynomial_resultant_iteration β m) = 0
  · obtain ⟨m, hm1, hm⟩ := hper
    have hy : f.aeval_at_point^[m] b = (f.aeval_at_point^[m] b) 1 • b := by
      have hT := hm
      rw [show m = 0 + m by simp, ← aeval_shift_under_iteration] at hT
      simp only [difference_polynomial_resultant_iteration, iterated_polynomial_substitution_resultant_iteration, map_sub, map_mul, aeval_X, aeval_C] at hT
      funext e
      fin_cases e
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hb,
          Matrix.cons_val_zero]
        linear_combination hT
      · simp [hb]
    have hmul : ∀ q, aeval b (f.difference_polynomial_resultant_iteration β (q * m)) = 0 := by
      intro q
      induction q with
      | zero => simp [hb, difference_polynomial_resultant_iteration, iterated_polynomial_substitution_resultant_iteration]
      | succ q ih =>
        rw [Nat.succ_mul, ← aeval_shift_under_iteration, hy,
          aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (f.iterate_scaled_is_homogeneous β _), ih, mul_zero]
    refine ⟨m + 1, fun i hi k hk h => ?_⟩
    obtain ⟨-, exists_orthogonal_nilpotent_element⟩ := key i k hk h
    have h1 : k < k / m * m + m := Nat.lt_div_mul_add (by omega)
    have h2 : k / m * m ≤ k := Nat.div_mul_le_self k m
    refine exists_orthogonal_nilpotent_element ((k / m + 1) * m - k) (by rw [Nat.succ_mul]; omega) ?_
    rw [show (k / m + 1) * m - k + k = (k / m + 1) * m by rw [Nat.succ_mul]; omega]
    exact hmul _
  · push Not at hper
    exact ⟨1, fun i hi k hk h => hper (i + k) (by omega) (key i k hk h).1⟩

theorem coprime_factorization_from_roots {i D : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.simple_root_at_index β i a) (hD : D ≤ s.card) (kernel_nonzero : s.Nonempty)
    (h_remaining_cond : ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      ¬ f.first_nonvanishing_index β i (algebraMap F _ (ratio_of_pair (f.apply^[k] ![β, 1])))) :
    ∃ g h : Polynomial F, D ≤ g.natDegree ∧ f.good_factor_condition β i g ∧
      specialized_aeval (f.difference_polynomial_resultant_iteration β i) = g * h ∧ IsCoprime g h := by
  classical
  set P := specialized_aeval (f.difference_polynomial_resultant_iteration β i) with h_p_def_3
  set Q := Polynomial.derivative P * ∏ s ∈ Finset.range i, specialized_aeval (f.difference_polynomial_resultant_iteration β s) with q_zero_eq
  have hQ : ∀ a : AlgebraicClosure F, Polynomial.aeval a Q ≠ 0 ↔
      Polynomial.aeval a (Polynomial.derivative P) ≠ 0 ∧
        ∀ s < i, Polynomial.aeval a (specialized_aeval (f.difference_polynomial_resultant_iteration β s)) ≠ 0 := fun a => by
    simp [q_zero_eq, Finset.prod_ne_zero_iff]
  obtain ⟨a₀, ha₀⟩ := kernel_nonzero
  have hP0 : P ≠ 0 := fun h => (hs a₀ ha₀).2 (by
    rw [← aeval_dehomogenize, ← dehomogenize_derivative, ← h_p_def_3, h]; simp)
  set g := ((UniqueFactorizationMonoid.normalizedFactors P).filter fun q => IsCoprime q Q).prod
    with g_def_2
  have bounded_integral_power_and_root : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 ↔
      Polynomial.aeval a P = 0 ∧ Polynomial.aeval a Q ≠ 0 := fun a => by
    rw [g_def_2, map_multiset_prod, Multiset.prod_eq_zero_iff]
    constructor
    · rintro hmem
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hmem
      obtain ⟨hq, hcop⟩ := Multiset.mem_filter.1 hq
      refine ⟨Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq) hqa, ?_⟩
      exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) q
        Q).1 hcop a).resolve_left (not_not.mpr hqa)
    · rintro ⟨hPa, hQa⟩
      have H_product_rule : Polynomial.aeval a (UniqueFactorizationMonoid.normalizedFactors P).prod = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
          (UniqueFactorizationMonoid.prod_normalizedFactors hP0).symm.dvd hPa
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at H_product_rule
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 H_product_rule
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hcop : IsCoprime q Q := (Irreducible.coprime_iff_not_dvd hirr).2 fun hdvd =>
        hQa (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hqa)
      exact Multiset.mem_map.2 ⟨q, Multiset.mem_filter.2 ⟨hq, hcop⟩, hqa⟩
  have hmonic : g.Monic := by
    rw [g_def_2, ← Multiset.map_id' (Multiset.filter _ _)]
    refine Polynomial.monic_multiset_prod_of_monic _ _ fun q hq => ?_
    have hq := (Multiset.mem_filter.1 hq).1
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
  obtain ⟨h, hgh⟩ : g ∣ P := (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    (UniqueFactorizationMonoid.prod_normalizedFactors hP0).dvd
  have hderiv : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a (Polynomial.derivative g) * Polynomial.aeval a h ≠ 0 := fun a ha => by
    have := ((hQ a).1 ((bounded_integral_power_and_root a).1 ha).2).1
    rwa [hgh, Polynomial.derivative_mul, map_add, map_mul, map_mul, ha, zero_mul,
      add_zero] at this
  have hcop : ∀ p : Polynomial F, (∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a p ≠ 0) → IsCoprime g p := fun p hp =>
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) g p).2 fun a =>
      (em (Polynomial.aeval a g = 0)).elim (fun ha => Or.inr (hp a ha)) Or.inl
  refine ⟨g, h, ?_, ⟨hmonic, ?_, ⟨h, hgh⟩, fun t ht => ?_, fun k hk hc => ?_⟩, hgh, ?_⟩
  · refine hD.trans ((Finset.card_le_card
      (t := (g.map (algebraMap F (AlgebraicClosure F))).roots.toFinset) fun a ha => ?_).trans
      ((Multiset.toFinset_card_le _).trans ?_))
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      refine ⟨Polynomial.map_ne_zero hmonic.ne_zero, (bounded_integral_power_and_root a).2 ⟨?_, (hQ a).2 ⟨?_, ?_⟩⟩⟩
      · rw [h_p_def_3, aeval_dehomogenize]
        exact (hs a ha).1.1
      · rw [h_p_def_3, dehomogenize_derivative, aeval_dehomogenize]
        exact (hs a ha).2
      · intro t ht
        rw [aeval_dehomogenize]
        exact (hs a ha).1.2 t ht
    · exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · exact hcop _ fun a ha => left_ne_zero_of_mul (hderiv a ha)
  · exact hcop _ fun a ha => ((hQ a).1 ((bounded_integral_power_and_root a).1 ha).2).2 t ht
  · apply h_remaining_cond k hk
    have hz : Polynomial.aeval (algebraMap F (AlgebraicClosure F)
        (ratio_of_pair (f.apply^[k] ![β, 1]))) g = 0 := by
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hc, map_zero]
    obtain ⟨hPa, hQa⟩ := (bounded_integral_power_and_root _).1 hz
    refine ⟨by rwa [h_p_def_3, aeval_dehomogenize] at hPa, fun t ht => ?_⟩
    rw [← aeval_dehomogenize]
    exact ((hQ _).1 hQa).2 t ht
  · exact hcop _ fun a ha => right_ne_zero_of_mul (hderiv a ha)

end rigid_pair

end valuation_height_bounds_4
