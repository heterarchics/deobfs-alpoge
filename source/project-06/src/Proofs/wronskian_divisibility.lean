module
public import Proofs.subspace_theorem_height
import Proofs.fast_growing_iterate_bounds
import Proofs.wronskian_divisibility_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.lift_preserves_property_5
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties smooth_proper_scheme_over_field
open MvPolynomial

def pair_to_indep_data (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : alg_indep_data_algebraic_independence_bounding where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

def shift {P : Pair} {s : ℕ} (t : Fin s → P.K) (I : Fin P.n → Fin s) (S : Finset (Fin P.n)) : Fin P.n → P.K :=
  fun i => if i ∈ S then 1 + t (I i) else t (I i)

private theorem divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem divisibility_at_one_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (1 : K) := by
  classical
  have kernel_nonzero : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right kernel_nonzero.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair kernel_nonzero, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem pair_good_condition_monotone_in_degree {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h (hP.2.2.1 b),
    fun j => ⟨(hP.2.2.2 j).1.trans h, (hP.2.2.2 j).2.trans (Nat.pow_le_pow_right two_pos h)⟩⟩

theorem double_iterate_power {G G' : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {s : ℕ} {t : Fin s → P.K} {b : P.K}
    (hG : Lift G G') (hS : size_bound_class.entropy_admissibility G) (hP : pair_good_condition g P T) (hD : height_bound_implication_chain.pair_orthogonality_condition P T) (hs : s ≤ g)
    (ht : ∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j)) (hb : bounded_dependence_with_constant g (P.x ∘ T) b) :
    (pair_to_indep_data P T hP.2.1).good_tuple_structure_truncated_gauge_approximation (G^[3] g) t ∧
      (pair_to_indep_data P T hP.2.1).good_tuple_structure_truncated_gauge_approximation (G^[3] g) (fun I : Fin P.n → Fin s => b * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv (t ∘ I)) ∧
      G (G^[3] g) + (P.n + 1) * g ≤ G' g ∧ bounded_dependence_with_constant (G' g) (P.x ∘ T) b ∧
      (∀ j, bounded_dependence_with_constant (G' g) (P.x ∘ T) (t j)) ∧
      ∀ (I : Fin P.n → Fin s) (S : Finset (Fin P.n)), (∀ i, bounded_dependence_with_constant (G' g) (P.x ∘ T) (shift t I S i)) ∧
        bounded_dependence_with_constant (G' g) (P.x ∘ T) (wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv (t ∘ I)) ∧
        bounded_dependence_with_constant (G' g) (P.x ∘ T) (P.determinant_ratio (shift t I S)) := by
  classical
  have cone_satisfaction := hG.1
  have hn : P.n ≤ g := germ_implication_e.pair_size_bounded_by_degree hP
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hlift : ∀ {i x}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hG.le hx hi
  have bound_monotone_exponent : ∀ i, g ≤ G^[i] g := fun i => cone_satisfaction.iterate_growth_lower_bound_field_lifting_and_implicit_function i g
  set E := pair_to_indep_data P T hP.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have weighted_monomial_function : ∀ l, E.good_tuple_structure_truncated_gauge_approximation g fun i => P.shift_deriv l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn, by rw [hcard]; exact hn, fun i => ?_⟩
    change bounded_dependence_with_constant g (P.x ∘ T) (P.shift_deriv l (P.x (T i)))
    rw [hD i l]
    split_ifs
    · exact divisibility_at_one_divisibility_degree_wronskian_bound _ hg
    · exact divisibility_at_zero_divisibility_degree_wronskian_bound _ hg
  have det_ratio_eq : ∀ I : Fin P.n → Fin s, bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hS.2.1 E (G g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; exact hn.trans (bound_monotone_exponent 1))
      fun i l => hS.2.2.2.2.2.2.2.1 E g (P.shift_deriv l) (t (I i)) (weighted_monomial_function l) (ht (I i))
  have h_dependence : ∀ I : Fin P.n → Fin s, bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (b * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply']
    exact (hS.1 E (G^[2] g) _ _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (bound_monotone_exponent 2) hb) (det_ratio_eq I)).2.1
  have hshift : ∀ I S i, bounded_dependence_with_constant (G g) (P.x ∘ T) (shift t I S i) := by
    intro I S i
    unfold shift
    split_ifs
    · exact (hS.1 E g _ _ (divisibility_at_one_divisibility_degree_wronskian_bound _ hg) (ht (I i))).1
    · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (bound_monotone_exponent 1) (ht (I i))
  refine ⟨⟨by rw [hcard]; exact hn.trans (bound_monotone_exponent 3), by rw [Fintype.card_fin]; exact hs.trans (bound_monotone_exponent 3),
    fun j => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (bound_monotone_exponent 3) (ht j)⟩, ⟨by rw [hcard]; exact hn.trans (bound_monotone_exponent 3), ?_, h_dependence⟩, ?_,
    divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hlift (bound_monotone_exponent 0) (by norm_num)) hb, fun j => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hlift (bound_monotone_exponent 0) (by norm_num)) (ht j),
    fun I S => ⟨fun i => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hlift (i := 1) (by rw [Function.iterate_one]) (by norm_num)) (hshift I S i),
      ?_, ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact cone_satisfaction.up (cone_satisfaction.two_pow_q_le_C (i := 0) (by simpa using hs) (by simpa using hn)) (by norm_num)
  · have h4 : G (G^[3] g) ≤ G^[4] g := by rw [← Function.iterate_succ_apply' G 3]
    have h2 : (P.n + 1) * g ≤ G^[2] g :=
      cone_satisfaction.entropy_subadditive (i := 1) (by have := cone_satisfaction.lower_tail_sup g; simp only [Function.iterate_one]; omega) (bound_monotone_exponent 1)
    exact hlift (cone_satisfaction.c_plus_8_le_C h4 (cone_satisfaction.up h2 (by norm_num))) (by norm_num)
  · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hlift le_rfl (by norm_num)) (det_ratio_eq I)
  · have h := (germ_implication_e.divisibility_product_and_multiple cone_satisfaction hS (pair_good_condition_monotone_in_degree (bound_monotone_exponent 1) hP) hD
      (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (bound_monotone_exponent 1) hb) (hshift I S)).1
    rw [← Function.iterate_add_apply] at h
    exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hlift le_rfl (by norm_num)) h

end bounded_height_framework.distance_completeness.lift_preserves_property_5
