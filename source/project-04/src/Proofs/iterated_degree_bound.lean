module
public import Proofs.wronskian_valuation_extension_2
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.relation_1_preserves_property
open bounded_height_framework.distance_completeness bounded_height_framework.V.algebraic_independence_bounding

private lemma mono_algebraic_independence_bounding_2 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, mono_algebraic_independence_bounding_2 h hb, hz⟩

private lemma iterate_growth_lower_bound_field_extension_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b r : ℕ) : b ≤ G^[r] b := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[r] b + 2 ≤ (G^[r] b + 2) ^ (G^[r] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[r] b)
    omega

theorem iterated_derivation_degree_bound_derivation_determinant_approximation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {K : Type} [Field K]
    [CharZero K] {n b : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ b)
    (d : Fin n → Derivation ℚ K K)
    (hd : ∀ l j, bounded_dependence_with_constant b τ (d l (τ j))) {h : K} (hh : bounded_dependence_with_constant b τ h) (L : List (Fin n)) :
    bounded_dependence_with_constant (G^[L.length] b) τ (iterated_derivation d L h) := by
  induction L with
  | nil => exact hh
  | cons l L ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    have hb : b ≤ G^[L.length] b := iterate_growth_lower_bound_field_extension_transfer hG b L.length
    let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := Fin n, y := τ, indep := hτ }
    have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G^[L.length] b) (fun j => d l (E.y j)) :=
      ⟨by simpa [E] using hn.trans hb, by simpa [E] using hn.trans hb,
        fun j => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound hb (hd l j)⟩
    exact hL.2.2.2.2.2.2.2.1 E (G^[L.length] b) (d l) (iterated_derivation d L h) weighted_monomial_function ih

end bounded_height_framework.distance_completeness.relation_1_preserves_property
