import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.valuation_order_homogeneous_existence
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

section Regular

variable {R : Type} [CommRing R]

private def linear_form_bounded_holomorphic_subalgebra (l : Fin 3 → R) : quotient_etale_pderiv_vanishing R := ∑ i, C (l i) * MvPolynomial.X i

private lemma power_of_multivariate_monomial_homogeneous (l : Fin 3 → R) (m : ℕ) : (linear_form_bounded_holomorphic_subalgebra l ^ m).IsHomogeneous m := by
  have h : (linear_form_bounded_holomorphic_subalgebra l).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i
  simpa using h.pow m

private lemma aeval_linear_form_bounded_holomorphic_subalgebra (l : Fin 3 → R) (X : Fin 3 → R⸨X⸩) :
    aeval X (linear_form_bounded_holomorphic_subalgebra l) = ∑ i, l i • X i := by
  simp only [linear_form_bounded_holomorphic_subalgebra, map_sum, map_mul, aeval_C, aeval_X]
  exact Finset.sum_congr rfl fun i _ => (smul_eq_algebraMap_mul _ _).symm

private lemma valuation_add_valuation_order_homogeneous_existence {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : is_integral_over_adjoin X y) (hz : is_integral_over_adjoin X z) :
    is_integral_over_adjoin X (y + z) := by
  intro l hl
  obtain ⟨n, H, hH, h_witness_26⟩ := hy l hl
  obtain ⟨m, K, hK, z_in_closed_ball⟩ := hz l hl
  refine ⟨n + m, H * linear_form_bounded_holomorphic_subalgebra l ^ m + K * linear_form_bounded_holomorphic_subalgebra l ^ n, ?_, ?_⟩
  · refine (hH.mul (power_of_multivariate_monomial_homogeneous l m)).add ?_
    rw [add_comm]
    exact hK.mul (power_of_multivariate_monomial_homogeneous l n)
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_linear_form_bounded_holomorphic_subalgebra, ← h_witness_26, ← z_in_closed_ball]
    ring

private lemma valuation_mul_valuation_order_homogeneous_existence {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : is_integral_over_adjoin X y) (hz : is_integral_over_adjoin X z) :
    is_integral_over_adjoin X (y * z) := by
  intro l hl
  obtain ⟨n, H, hH, h_witness_26⟩ := hy l hl
  obtain ⟨m, K, hK, z_in_closed_ball⟩ := hz l hl
  refine ⟨n + m, H * K, hH.mul hK, ?_⟩
  rw [map_mul, ← h_witness_26, ← z_in_closed_ball]
  ring

private lemma valuation_algebra_map_valuation_order_homogeneous_existence (X : Fin 3 → R⸨X⸩) (r : R) : is_integral_over_adjoin X (algebraMap R R⸨X⸩ r) := by
  intro l _
  exact ⟨0, C r, isHomogeneous_C _ r, by simp⟩

private def convergent_power_series_subalgebra (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | is_integral_over_adjoin X y}
  mul_mem' := valuation_mul_valuation_order_homogeneous_existence
  add_mem' := valuation_add_valuation_order_homogeneous_existence
  algebraMap_mem' := valuation_algebra_map_valuation_order_homogeneous_existence X

private lemma mem_implies_valuation {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (h : y ∈ special_subalgebra X) : is_integral_over_adjoin X y :=
  Algebra.adjoin_le (S := convergent_power_series_subalgebra X) (fun _ h => h) h

end Regular


section l_function_analytic

variable {E : Type} [Field E]

private def has_order_and_leading_coeff (o : ℤ) (a : E) (y : E⸨X⸩) : Prop := y.coeff o = a ∧ ∀ n < o, y.coeff n = 0

private lemma has_order_and_leading_coeff.eq {o : ℤ} {a : E} {y : E⸨X⸩} (h : has_order_and_leading_coeff o a y) (ha : a ≠ 0) :
    y ≠ 0 ∧ y.order = o ∧ y.leadingCoeff = a := by
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (h.1.symm ▸ ha)
  have hle : y.order ≤ o := HahnSeries.order_le_of_coeff_ne_zero (h.1.symm ▸ ha)
  have independent_on_Z : o ≤ y.order := by
    by_contra hlt
    exact hy (HahnSeries.coeff_order_eq_zero.1 (h.2 _ (lt_of_not_ge hlt)))
  have ho : y.order = o := le_antisymm hle independent_on_Z
  exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩

private lemma has_order_self (y : E⸨X⸩) : has_order_and_leading_coeff y.order y.leadingCoeff y :=
  ⟨HahnSeries.leadingCoeff_eq.symm, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

private lemma has_order_and_leading_coeff.mul {o o' : ℤ} {a b : E} {y z : E⸨X⸩} (hy : has_order_and_leading_coeff o a y) (hz : has_order_and_leading_coeff o' b z) (ha : a ≠ 0)
    (hb : b ≠ 0) : has_order_and_leading_coeff (o + o') (a * b) (y * z) := by
  obtain ⟨hy0, hyo, opaque_theorem_in_namespace_Y⟩ := hy.eq ha
  obtain ⟨norm_nonneg_z, h_cross_block, h_eval_vanishes⟩ := hz.eq hb
  have h := has_order_self (y * z)
  rwa [HahnSeries.order_mul hy0 norm_nonneg_z, HahnSeries.leadingCoeff_mul, hyo, h_cross_block, opaque_theorem_in_namespace_Y, h_eval_vanishes] at h

private lemma has_order_and_leading_coeff.pow {k : ℕ} {y : E⸨X⸩} (hy : has_order_and_leading_coeff (-(k : ℤ)) 1 y) (j : ℕ) :
    has_order_and_leading_coeff (-((k * j : ℕ) : ℤ)) 1 (y ^ j) := by
  induction j with
  | zero => exact ⟨by simp, fun n hn => by simp only [Nat.mul_zero, Nat.cast_zero, neg_zero] at hn; simp [HahnSeries.coeff_one, hn.ne]⟩
  | succ j ih =>
    have h := ih.mul hy one_ne_zero one_ne_zero
    have e : (-((k * (j + 1) : ℕ) : ℤ)) = -((k * j : ℕ) : ℤ) + -(k : ℤ) := by push_cast; ring
    rw [mul_one] at h
    rw [pow_succ, e]
    exact h

private lemma has_order_and_leading_coeff.Le_add_right {o : ℤ} {a : E} {y w : E⸨X⸩} (h : has_order_and_leading_coeff o a y) (hw : ∀ n ≤ o, w.coeff n = 0) :
    has_order_and_leading_coeff o a (y + w) :=
  ⟨by rw [HahnSeries.coeff_add, h.1, hw o le_rfl, add_zero], fun n hn => by
    rw [HahnSeries.coeff_add, h.2 n hn, hw n hn.le, add_zero]⟩

private lemma valuation_implies_has_order {k : ℕ} {y : E⸨X⸩} (hy : leading_term_at_k k y) : has_order_and_leading_coeff (-(k : ℤ)) 1 y := hy

private lemma aeval_has_order {k : ℕ} (hk : 0 < k) {y : E⸨X⸩} (hy : leading_term_at_k k y) (P : Polynomial E) :
    has_order_and_leading_coeff (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (Polynomial.aeval y P) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  simp only [← smul_eq_algebraMap_mul]
  have htop : has_order_and_leading_coeff (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (P.coeff P.natDegree • y ^ P.natDegree) := by
    have h := (valuation_implies_has_order hy).pow P.natDegree
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_smul, h.1, smul_eq_mul, mul_one, Polynomial.coeff_natDegree]
    · rw [HahnSeries.coeff_smul, h.2 n hn, smul_zero]
  refine htop.Le_add_right fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : k * j < k * P.natDegree := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hk
  have : ((k * j : ℕ) : ℤ) < ((k * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hj'
  rw [HahnSeries.coeff_smul, ((valuation_implies_has_order hy).pow j).2 n (by linarith), smul_zero]

private lemma index_injectivity {K : ℕ} (hK : 0 < K) {i j : Fin K} {d d' : ℕ}
    (h : -((K * d : ℕ) : ℤ) + -(((K + 1) * (i : ℕ) : ℕ) : ℤ) = -((K * d' : ℕ) : ℤ) + -(((K + 1) * (j : ℕ) : ℕ) : ℤ)) :
    i = j := by
  push_cast at h
  have hij : ((i : ℕ) : ℤ) - (j : ℕ) = K * ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) := by linear_combination (-1 : ℤ) * h
  have hi : ((i : ℕ) : ℤ) < K := by exact_mod_cast i.2
  have hj : ((j : ℕ) : ℤ) < K := by exact_mod_cast j.2
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have hm : (d' : ℤ) - d - (i : ℕ) + (j : ℕ) = 0 := by
    rcases lt_trichotomy ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) 0 with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  rw [hm, mul_zero] at hij
  exact Fin.ext (by omega)

private lemma nonvanishing_polynomial_sum {g : ℕ} (hg : 0 < g) {y z : E⸨X⸩} (hy : leading_term_at_k (2 * g) y)
    (hz : leading_term_at_k (2 * g + 1) z) (P : Fin (2 * g) → Polynomial E) (hP : ∃ i, P i ≠ 0) :
    ∑ i, Polynomial.aeval y (P i) * z ^ (i : ℕ) ≠ 0 := by
  classical
  set o : Fin (2 * g) → ℤ := fun i =>
    -((2 * g * (P i).natDegree : ℕ) : ℤ) + -(((2 * g + 1) * (i : ℕ) : ℕ) : ℤ) with ho
  have hlead : ∀ i, P i ≠ 0 → has_order_and_leading_coeff (o i) ((P i).leadingCoeff * 1) (Polynomial.aeval y (P i) * z ^ (i : ℕ)) :=
    fun i hi => (aeval_has_order (by omega) hy (P i)).mul ((valuation_implies_has_order hz).pow i)
      (Polynomial.leadingCoeff_ne_zero.2 hi) one_ne_zero
  set s := Finset.univ.filter fun i => P i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hP
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i₀, h_i0_in_s, exists_orthogonal_nilpotent_element⟩ := s.exists_min_image o hs
  have hi₀ : P i₀ ≠ 0 := (Finset.mem_filter.1 h_i0_in_s).2
  intro hsum
  have hc := congrArg (fun w : E⸨X⸩ => w.coeff (o i₀)) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · rw [(hlead i₀ hi₀).1, mul_one] at hc
    exact Polynomial.leadingCoeff_ne_zero.2 hi₀ hc
  · intro i _ kernel_nonzero
    by_cases hi : P i = 0
    · simp [hi]
    · refine (hlead i hi).2 _ (lt_of_le_of_ne (exists_orthogonal_nilpotent_element i (by simp [s, hi])) fun heq => kernel_nonzero ?_)
      exact (index_injectivity (by omega) heq).symm
  · intro h
    exact absurd (Finset.mem_univ i₀) h

end l_function_analytic

section Generators

variable {E : Type} [Field E]

private lemma adjoin_element_existence (cells : pair_with_step_bound) {g : ℕ} (hg : 0 < g) (C : step_function_structure_matrix_step_filtration_foundations E g) (hC : C.good_hypotheses)
    {A : Subalgebra E E⸨X⸩} (cramer_rule_det : C.ring = A) {y z : E⸨X⸩} (hy : y ∈ A) (hz : z ∈ A) (integrality_result : leading_term_at_k (2 * g) y)
    (obtain_decomp : leading_term_at_k (2 * g + 1) z) {a : E⸨X⸩} (ha : a ∈ A) :
    ∃ r ∈ Algebra.adjoin E {y}, r ≠ 0 ∧ r * a ∈ Algebra.adjoin E {y, z} := by
  classical
  set y' : A := ⟨y, hy⟩
  set z' : A := ⟨z, hz⟩
  obtain ⟨hfin, hrank⟩ := ((cells.height_with_iff.h_order_valuation E g A).2 C hC cramer_rule_det).2.2 (2 * g) y' integrality_result (by omega)
  set S := Algebra.adjoin E {y'}
  let v : Fin (2 * g + 1) → A := Fin.cons ⟨a, ha⟩ (fun i : Fin (2 * g) => z' ^ (i : ℕ))
  have frame_derivative_formula : ¬ LinearIndependent S v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hrank, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 frame_derivative_formula
  rw [Fin.sum_univ_succ] at hc
  have complex_sign_to_zmod2 : ∀ (s : S) (w : A), ((s • w : A) : E⸨X⸩) = ((s : A) : E⸨X⸩) * w := fun s w => rfl
  have hc' := congrArg (fun w : A => (w : E⸨X⸩)) hc
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero, complex_sign_to_zmod2] at hc'
  have hmem : ∀ s : S, ((s : A) : E⸨X⸩) ∈ Algebra.adjoin E {y} := by
    intro s
    have is_unit_preserved_under_ring_map : S.map A.val = Algebra.adjoin E {y} := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← is_unit_preserved_under_ring_map]
    exact ⟨s, s.2, rfl⟩
  have kernel_nonzero : ∀ s : S, s ≠ 0 → ((s : A) : E⸨X⸩) ≠ 0 := fun s hs h =>
    hs (Subtype.ext (Subtype.ext h))
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have hz' : z ∈ Algebra.adjoin E {y, z} := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have h0 : c 0 ≠ 0 := by
    intro h0
    rw [h0] at hc'
    simp only [ZeroMemClass.coe_zero, zero_mul, zero_add] at hc'
    have hP : ∀ j : Fin (2 * g), ∃ P : Polynomial E, Polynomial.aeval y P = ((c j.succ : A) : E⸨X⸩) := by
      intro j
      have := hmem (c j.succ)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      exact this
    choose P hP using hP
    refine nonvanishing_polynomial_sum hg integrality_result obtain_decomp P ?_ ?_
    · induction i using Fin.cases with
      | zero => exact absurd h0 hi
      | succ j =>
        refine ⟨j, fun h_coset_prop => kernel_nonzero _ hi ?_⟩
        rw [← hP j, h_coset_prop, map_zero]
    · rw [← hc']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
      simp [v, z']
  refine ⟨((c 0 : A) : E⸨X⸩), hmem _, kernel_nonzero _ h0, ?_⟩
  have hra : ((c 0 : A) : E⸨X⸩) * a = -∑ j : Fin (2 * g), ((c j.succ : A) : E⸨X⸩) * z ^ (j : ℕ) := by
    rw [eq_neg_iff_add_eq_zero, ← hc']
    simp [v, z']
  rw [hra]
  exact neg_mem (Subalgebra.sum_mem _ fun j _ => mul_mem (hsub (hmem _)) (pow_mem hz' _))

theorem homogeneous_pair_existence_valuation_order_homogeneous_existence (cells : pair_with_step_bound) {g : ℕ} (hg : 0 < g) {G : quotient_etale_pderiv_vanishing E} {x : Fin 3 → E}
    {X : Fin 3 → E⸨X⸩} {ρ : E⸨X⸩} (hX : hensel_lift_data G x X ρ) (C : step_function_structure_matrix_step_filtration_foundations E g) (hC : C.good_hypotheses) (cramer_rule_det : C.ring = special_subalgebra X)
    (l : Fin 3 → E) (hl : ∑ i, l i * x i = 0) (h_le_bound : ∑ i, l i • X i ≠ 0) (c : E⸨X⸩) (hc : c ≠ 0)
    (c_le_x : ∀ j, c * X j ∈ special_subalgebra X) (y z : E⸨X⸩) (hy : y ∈ special_subalgebra X) (hz : z ∈ special_subalgebra X)
    (integrality_result : leading_term_at_k (2 * g) y) (obtain_decomp : leading_term_at_k (2 * g + 1) z) :
    ∃ (c' : E⸨X⸩) (n : ℕ) (H H' : quotient_etale_pderiv_vanishing E), c' ≠ 0 ∧ (∀ j, c' * X j ∈ Algebra.adjoin E {y, z}) ∧
      H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X H' ≠ 0 ∧ y * aeval X H' = z * aeval X H := by
  classical
  have norm_nonneg_z : z ≠ 0 := fun h => by simp [h, leading_term_at_k] at obtain_decomp
  have hl' : ∑ i, l i * (X i).coeff 0 = 0 := by simpa [fun i => (hX.2.1 i).1] using hl
  obtain ⟨n, lie_embedding_existence, h_elimination_bound, h_witness_26⟩ := mem_implies_valuation hy l hl'
  obtain ⟨m, bounded_integral_element_conjecture_hypothesis_coercions, h_coeff_degree_3, h_mem_17⟩ := mem_implies_valuation hz l hl'
  choose r hr hr0 hra using fun j => adjoin_element_existence cells hg C hC cramer_rule_det hy hz integrality_result obtain_decomp (c_le_x j)
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  refine ⟨(∏ k, r k) * c, n + m, lie_embedding_existence * linear_form_bounded_holomorphic_subalgebra l ^ m, bounded_integral_element_conjecture_hypothesis_coercions * linear_form_bounded_holomorphic_subalgebra l ^ n,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr0 k) hc, fun j => ?_,
    h_elimination_bound.mul (power_of_multivariate_monomial_homogeneous l m), ?_, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have e : r j * (∏ k ∈ Finset.univ.erase j, r k) * c * X j =
        (∏ k ∈ Finset.univ.erase j, r k) * (r j * (c * X j)) := by ring
    rw [e]
    exact mul_mem (Subalgebra.prod_mem _ fun k _ => hsub (hr k)) (hra j)
  · rw [add_comm]
    exact h_coeff_degree_3.mul (power_of_multivariate_monomial_homogeneous l n)
  · rw [map_mul, map_pow, aeval_linear_form_bounded_holomorphic_subalgebra, ← h_mem_17]
    exact mul_ne_zero (mul_ne_zero norm_nonneg_z (pow_ne_zero _ h_le_bound)) (pow_ne_zero _ h_le_bound)
  · rw [map_mul, map_pow, map_mul, map_pow, aeval_linear_form_bounded_holomorphic_subalgebra, ← h_witness_26, ← h_mem_17]
    ring

end Generators

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.valuation_order_homogeneous_existence
