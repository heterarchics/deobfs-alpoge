module
public import Proofs.commuting_derivations_height
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval)
open Fintype (card)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hgh : g ≤ h) : main_estimates_and_descent h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : bounded_dependence_with_constant g y x) (hgh : g ≤ h) : bounded_dependence_with_constant h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hgh, he⟩

private theorem succ_at_zero {τ K : Type} [CommRing K] (y : τ → K) {h : ℕ} (hh : 1 ≤ h) :
    bounded_dependence_with_constant h y 0 := by
  refine ⟨X none, X_ne_zero _, integrality_degree_monotone_polynomial_homogenization_lift ⟨?_, ?_⟩ hh, by simp⟩
  · simp [totalDegree_X]
  · rw [support_X]
    simp

private abbrev mk_indep_data (X : filtration_data_structure_submodule_filtration_floor_decomposition) (hX : AlgebraicIndependent ℚ X.y) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX

private theorem approx_D {G : ℕ → ℕ} (hD : size_bound_class.derivation_preserves_bound G) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g h : ℕ}
    (hX : X.size_bound_class g) (hgh : g ≤ h) (D : Derivation ℚ X.K X.K) (hκ : ∀ y ∈ X.κ, D y = 0)
    (hT : ∀ i, bounded_dependence_with_constant g X.y (D (X.T i))) {x : X.K} (hx : bounded_dependence_with_constant h X.y x) :
    bounded_dependence_with_constant (G h) X.y (D x) := by
  have hS : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hX
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hS.card_le
    omega
  refine hD (mk_indep_data X hS.indep) h D x ⟨hcard.trans hgh, hcard.trans hgh, fun i => ?_⟩ hx
  cases i with
  | inl k =>
    have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    have hpos : 1 ≤ card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    show bounded_dependence_with_constant h X.y (D (X.y (.inl k)))
    simp only [filtration_data_structure_submodule_filtration_floor_decomposition.y, Sum.elim_inl, Function.comp_apply, hκ _ hmem]
    exact succ_at_zero _ (hpos.trans (hcard.trans hgh))
  | inr i => exact approximation_monotone_in_degree_approximation_ring_operations (hT i) hgh

private theorem iterated_derivation_cons_decomp {K : Type} [Field K] [CharZero K] {m : ℕ}
    (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    product_eval u x = u 0 (product_eval (fun j => u j.succ) x) := by
  simp only [product_eval, List.ofFn_succ, List.prod_cons]
  rfl

private theorem iterated_derivation_empty {K : Type} [Field K] [CharZero K] (u : Fin 0 → Derivation ℚ K K)
    (x : K) : product_eval u x = x := by
  simp [product_eval]

private theorem polynomial_inequality_final {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hD : size_bound_class.derivation_preserves_bound G) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ}
    (hX : X.size_bound_class g) : ∀ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K) (x : X.K),
      (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, bounded_dependence_with_constant g X.y (u a (X.T i))) →
        bounded_dependence_with_constant g X.y x → bounded_dependence_with_constant (G^[n] g) X.y (product_eval u x)
  | 0, u, x, _, hx => by
    rw [iterated_derivation_empty]
    exact hx
  | n + 1, u, x, hu, hx => by
    rw [iterated_derivation_cons_decomp, Function.iterate_succ_apply']
    exact approx_D hD X hX (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg n g) (u 0) (hu 0).1 (hu 0).2
      (polynomial_inequality_final hG hD X hX n (fun j => u j.succ) x (fun a => hu a.succ) hx)

theorem level_one_lift_preserves_derivation_valuation_bound_derivation_lift_properties : level_one_lift_preserves := by
  intro G G' left_kernel_of_one_minus_eps hL X g m u x hX hm hu hx
  have hD : size_bound_class.derivation_preserves_bound G := hL.2.2.2.2.2.2.2.1
  refine approximation_monotone_in_degree_approximation_ring_operations (polynomial_inequality_final left_kernel_of_one_minus_eps.1 hD X hX m u x hu hx) ?_
  calc G^[m] g ≤ iterated_99_composition G g := left_kernel_of_one_minus_eps.1.iterate_le_bounded_iterate (hm.trans (left_kernel_of_one_minus_eps.1.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 99 g))
    _ ≤ G' g := left_kernel_of_one_minus_eps.2 g

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
