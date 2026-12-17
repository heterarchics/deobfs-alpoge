module

public import Proofs.derivation_extension_bounds
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace approximability_minpoly

theorem approximation_monotone_in_degree_approximation_ring_operations {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, he⟩

theorem approximation_monotone_in_degree_vec {E : alg_indep_data_algebraic_independence_bounding} {g g' : ℕ} (h : g ≤ g') {ι : Type} [Fintype ι] {w : ι → E.K} (hw : E.good_tuple_structure_truncated_gauge_approximation g w) :
    E.good_tuple_structure_truncated_gauge_approximation g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => approximation_monotone_in_degree_approximation_ring_operations h (hw.2.2 l)⟩

theorem x_pow_is_approximable {σ : Type} (j : σ) {i g : ℕ} (h : i ≤ g) :
    main_estimates_and_descent g (MvPolynomial.X j ^ i : MvPolynomial σ ℤ) := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial]
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
    simpa using h
  · simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, Int.natAbs_one]
    exact Nat.one_le_two_pow

theorem pred_holds_for_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [← MvPolynomial.C_1]
  simp only [MvPolynomial.support_C, one_ne_zero, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem natDegree_le_of_isLinearProduct {G : ℕ → ℕ} (hL : size_bound_class.entropy_admissibility G) (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) {γ : Type} [Fintype γ] {c : γ → E.K}
    {x : E.K} (hc : E.good_tuple_structure_truncated_gauge_approximation g c) (hx : bounded_dependence_with_constant g E.y x) (halg : IsAlgebraic (gen c) x) :
    (minpoly (gen c) x).natDegree ≤ G g := by
  let z : Empty → E.K := fun e => e.elim
  have hz : E.good_tuple_structure_truncated_gauge_approximation g z := ⟨hc.1, by simp, fun l => l.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x := halg.isIntegral.tower_top
  obtain ⟨W, h_nat_degree_bound, total_coeff_degree, -, hW⟩ := hL.2.2.2.2.2.2.2.2.2.2.1 E g γ Empty c z x hc hz hx hint
  let e : MvPolynomial Empty (gen c) →+* gen c := (MvPolynomial.isEmptyAlgEquiv (gen c) Empty).toRingHom
  have he : (algebraMap (gen c) E.K).comp e = (MvPolynomial.aeval z).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [e]) (fun i => i.elim)
  have bounded_integral_power_and_root : Polynomial.aeval x (W.map e) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, he]
    exact hW
  have monic_preserved : (W.map e).Monic := h_nat_degree_bound.map e
  calc (minpoly (gen c) x).natDegree ≤ (W.map e).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ x bounded_integral_power_and_root) monic_preserved.ne_zero
    _ = W.natDegree := h_nat_degree_bound.natDegree_map e
    _ ≤ G g := total_coeff_degree

theorem minpoly_sum_equals_neg_top_coeff {F K : Type} [Field F] [Field K] [Algebra F K] {x : K} (hx : IsIntegral F x) :
    ∑ i : Fin (minpoly F x).natDegree, (minpoly F x).coeff i • x ^ (i : ℕ) = -x ^ (minpoly F x).natDegree := by
  have h := minpoly.aeval F x
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hx).coeff_natDegree, one_smul] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (minpoly F x).coeff i • x ^ i)]
  exact eq_neg_of_add_eq_zero_left h

end approximability_minpoly

open approximability_minpoly in
theorem lift_preserves_minpoly_degree_bound : lift_preserves_property_c_approximation_derivation_extension := by
  intro G G' h_iso hL E g γ _ c x hc hx halg
  have hG : good_function_structure_probabilistic_independence_bounds G := h_iso.1
  have hint : IsIntegral (gen c) x := halg.isIntegral
  have hn : (minpoly (gen c) x).natDegree ≤ G g := natDegree_le_of_isLinearProduct hL E g hc hx halg
  have hsum := minpoly_sum_equals_neg_top_coeff hint
  set n := (minpoly (gen c) x).natDegree with n_def
  have hg1 : g ≤ G g := (hG.lower_tail_sup g).le
  have hg2 : G g ≤ G (G g) := (hG.lower_tail_sup (G g)).le
  have h_lift_2 : G g ≤ G' g := h_iso.le (i := 1) le_rfl (by norm_num)
  refine ⟨hn.trans h_lift_2, ?_⟩
  have house_pow_le_pow_house : ∀ i ≤ n, bounded_dependence_with_constant (G (G g)) E.y (x ^ i) := by
    intro i hi
    refine (hL.2.1 E (G g) (Fin 1)).1 ![x] (x ^ i) (fun l => ?_) ?_
    · fin_cases l
      exact approximation_monotone_in_degree_approximation_ring_operations hg1 hx
    · refine ⟨MvPolynomial.X 0 ^ i, 1, x_pow_is_approximable 0 (hi.trans hn), pred_holds_for_one _, by simp, by simp⟩
  have hmem : x ^ n ∈ Submodule.span (gen c) (Set.range fun i : Fin n => x ^ (i : ℕ)) := by
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => -(minpoly (gen c) x).coeff i, ?_⟩
    simp only [neg_smul, Finset.sum_neg_distrib, hsum, neg_neg]
  have hzf : E.good_tuple_structure_truncated_gauge_approximation (G (G g)) (fun i : Fin n => x ^ (i : ℕ)) :=
    ⟨hc.1.trans (hg1.trans hg2), by simpa using hn.trans hg2, fun l => house_pow_le_pow_house l l.2.le⟩
  obtain ⟨a, ha, hxa⟩ := hL.2.2.2.2.2.1 E (G (G g)) γ (Fin n) c (fun i : Fin n => x ^ (i : ℕ)) (x ^ n)
    (approximation_monotone_in_degree_vec (hg1.trans hg2) hc) hzf (house_pow_le_pow_house n le_rfl) hmem
  have hcoeff : ∀ i : Fin n, ((minpoly (gen c) x).coeff i : E.K) = -a i := by
    intro i
    have hb : ∑ j : Fin n, (⟨a j, (ha j).1⟩ : gen c) • x ^ (j : ℕ) = x ^ n := by
      rw [hxa]
      rfl
    have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := gen c) x)
      (fun j => (minpoly (gen c) x).coeff j + ⟨a j, (ha j).1⟩)
      (by rw [Finset.sum_congr rfl fun j _ => add_smul _ _ _, Finset.sum_add_distrib, hsum, hb, neg_add_cancel]) i
    have h1 := congrArg (fun t : gen c => (t : E.K)) h0
    simp only [IntermediateField.coe_add, IntermediateField.coe_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have bounded_dep_transfer : ∀ f : E.K, bounded_dependence_with_constant (G (G (G (G g)))) E.y f → bounded_dependence_with_constant (G' g) E.y f :=
    fun f hf => approximation_monotone_in_degree_approximation_ring_operations (h_iso.le (i := 4) le_rfl (by norm_num)) hf
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → bounded_dependence_with_constant (G' g) E.y (m : E.K) := fun m hm =>
    approximation_monotone_in_degree_approximation_ring_operations (h_lift_2)
      ((hL.1 E g x x hx hx).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow))
  intro k
  rcases lt_trichotomy k n with hk | rfl | hk
  · have := hcoeff ⟨k, hk⟩
    simp only at this
    rw [this]
    exact bounded_dep_transfer _ ((hL.1 E _ _ _ (ha ⟨k, hk⟩).2 (ha ⟨k, hk⟩).2).2.2.1)
  · rw [(minpoly.monic hint).coeff_natDegree]
    simpa using hconst 1 le_rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    simpa using hconst 0 (by norm_num)

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
