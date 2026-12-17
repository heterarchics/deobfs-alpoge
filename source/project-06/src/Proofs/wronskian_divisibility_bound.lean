module
public import Proofs.subspace_theorem_height
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.germ_implication_e
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties
open MvPolynomial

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

theorem pair_size_bounded_by_degree {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) : P.n ≤ g := by
  obtain ⟨hMr, hind, -, -⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have h0 : ∀ i, T i ≠ 0 := fun i hi => hind.transcendental i (by
    rw [Function.comp_apply, hi, P.x_zero]
    exact isAlgebraic_one)
  have hle : P.n ≤ P.M := by
    simpa using Fintype.card_le_of_injective (fun i => (T i).pred (h0 i))
      fun i j hij => hT (Fin.pred_inj.mp hij)
  omega

theorem divisibility_product_and_multiple {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) (hT : height_bound_implication_chain.pair_orthogonality_condition P T) {b : P.K} {u : Fin P.n → P.K}
    (hb : bounded_dependence_with_constant g (P.x ∘ T) b) (hu : ∀ i, bounded_dependence_with_constant g (P.x ∘ T) (u i)) :
    bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (P.determinant_ratio u) ∧ bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (b * P.determinant_ratio u) := by
  classical
  have hn := pair_size_bounded_by_degree hP
  let E : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have h2 : g ≤ G^[2] g := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g
  have h3 : g ≤ G^[3] g := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 g
  have weighted_monomial_function : ∀ j, E.good_tuple_structure_truncated_gauge_approximation g fun i => P.shift_deriv j (E.y i) := by
    intro j
    refine ⟨by change Fintype.card (Fin P.n) ≤ g; rw [Fintype.card_fin]; exact hn,
      by rw [Fintype.card_fin]; exact hn, fun l => ?_⟩
    have hg : 1 ≤ g := by have := l.pos; omega
    change bounded_dependence_with_constant g (P.x ∘ T) (P.shift_deriv j (P.x (T l)))
    rw [hT l j]
    split_ifs
    · exact divisibility_at_one_divisibility_degree_wronskian_bound _ hg
    · exact divisibility_at_zero_divisibility_degree_wronskian_bound _ hg
  have hdu : ∀ i j, bounded_dependence_with_constant (G g) (P.x ∘ T) (P.shift_deriv j (u i)) := fun i j =>
    hL.2.2.2.2.2.2.2.1 E g (P.shift_deriv j) (u i) (weighted_monomial_function j) (hu i)
  have hui : ∀ i, bounded_dependence_with_constant (G g) (P.x ∘ T) (u i)⁻¹ := fun i =>
    (hL.1 E g (u i) (u i) (hu i) (hu i)).2.2.2.1
  have h_p_divides : ∀ i j, bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (P.shift_deriv j (u i) / u i) := fun i j => by
    rw [div_eq_mul_inv, Function.iterate_succ_apply', Function.iterate_one]
    exact (hL.1 E (G g) _ _ (hdu i j) (hui i)).2.1
  have det_ratio_eq : bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (P.determinant_ratio u) := by
    rw [Function.iterate_succ_apply']
    exact (hL.2.1 E (G^[2] g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; omega) fun i j => h_p_divides i j
  refine ⟨det_ratio_eq, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[3] g) _ _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h3 hb) det_ratio_eq).2.1

end bounded_height_framework.distance_completeness.germ_implication_e
