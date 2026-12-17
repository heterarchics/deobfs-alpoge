module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_over_ideal
open Fintype (card)

namespace transcendence_basis_growth_transfer

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

theorem interpolated_element_is_algebraic {τ K : Type} [Field K] [CharZero K] {y : τ → K} {x : K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hx : bounded_dependence_with_constant g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, he⟩ := hx
  by_contra hT
  have hi : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    AlgebraicIndependent.option_iff.mpr ⟨hy, hT⟩
  have hz : aeval (fun o : Option τ => o.elim x y) (map (algebraMap ℤ ℚ) H) = 0 := by
    rw [aeval_map_algebraMap]
    exact he
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [algebraicIndependent_iff.mp hi _ hz, map_zero]))

theorem transcendence_basis_transfer_transcendence_basis_growth_transfer {τ ι K : Type} [Field K] [CharZero K] {y : τ → K} {b : ι → K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hb : IsTranscendenceBasis ℚ b) (hbs : ∀ i, bounded_dependence_with_constant g y (b i)) :
    IsTranscendenceBasis ℚ y := by
  rw [hy.isTranscendenceBasis_iff_isAlgebraic, hb.isAlgebraic_iff]
  exact fun i => interpolated_element_is_algebraic hy (hbs i)

theorem growth_condition_composition {G : ℕ → ℕ} (hD : size_bound_class.non_indep_bounded_is_small G) (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} [Fintype ι] {b : ι → E.K}
    (hb : IsTranscendenceBasis ℚ b) {g : ℕ} {t : E.K} (hτ : card E.τ ≤ g) (hι : card ι + 1 ≤ g)
    (ht : bounded_dependence_with_constant g E.y t) (hbs : ∀ i, bounded_dependence_with_constant g E.y (b i)) : bounded_dependence_with_constant (G g) b t := by
  refine hD E g (Option ι) (fun o => o.elim t b) ⟨hτ, by simpa using hι, ?_⟩ ?_
  · rintro (_ | i)
    exacts [ht, hbs i]
  · intro hi
    have := hb.isAlgebraic
    exact (AlgebraicIndependent.option_iff.mp hi).2 (Algebra.IsAlgebraic.isAlgebraic t)

theorem exists_wronskian_pair_injective (X : transcendence_data_diophantine_approximation_framework_2) {γ : Type} [Fintype γ] (c : γ → X.K) (hc : X.κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ), m ≤ card γ ∧ IsTranscendenceBasis ℚ (Sum.elim X.T (c ∘ j)) := by
  have hmem : ∀ k, c k ∈ X.κ := fun k => hc ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let f : γ → X.κ := fun k => ⟨c k, hmem k⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ z : X.κ, z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    intro z
    have is_unit_preserved_under_ring_map : (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val = gen c := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : X.K) ∈ (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val := by
      rw [is_unit_preserved_under_ring_map, ← hc]
      exact z.2
    obtain ⟨u, hu, he⟩ := (IntermediateField.mem_map _).mp hz
    rwa [show u = z from Subtype.ext he] at hu
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range f)) X.κ :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, cubic_diophantine_bound_for_helper_fn z⟩ : IntermediateField.adjoin ℚ (Set.range f))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range f)
  choose j₀ sieve_bound using fun z : t => height_one_spectrum_of_maximal z.2
  have hinj : Function.Injective j₀ := fun a a' h => Subtype.ext (by rw [← sieve_bound a, ← sieve_bound a', h])
  have : Finite t := Finite.of_injective j₀ hinj
  let e := Finite.equivFin t
  refine ⟨Nat.card t, j₀ ∘ e.symm, ?_, ?_⟩
  · rw [← Fintype.card_fin (Nat.card t)]
    exact Fintype.card_le_of_injective _ (hinj.comp e.symm.injective)
  · have hb := (ht.comp_equiv e.symm).sumElim_comp X.basis
    convert hb using 2
    funext k
    simp only [Function.comp_apply, IntermediateField.algebraMap_apply]
    rw [← sieve_bound (e.symm k)]

end transcendence_basis_growth_transfer

open transcendence_basis_growth_transfer in
theorem field_theory_lift_preservation_theorem : transcendence_basis_growth_transfer := by
  intro G G' hGG' hL g X τ γ ι _ _ _ y c w D hS hdc_2 h_d_in_adjoin x hx
  obtain ⟨h_extra_19, -, h_intro_ctx, -, -, -, -, h_theta_transform, -⟩ := hL
  obtain ⟨hG, hG'⟩ := hGG'
  have size_bound_3 : ∀ n, n + 1 ≤ G n := fun n => by
    have := Nat.le_self_pow (by omega : n + 2 ≠ 0) (n + 2)
    have := hG.2 n
    omega
  obtain ⟨m, j, hm, hb⟩ := exists_wronskian_pair_injective X c hS.base
  have hcard := hS.card_le
  let E₀ : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E₁ : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.s ⊕ Fin m, y := Sum.elim X.T (c ∘ j), indep := hb.1 }
  have hc₁ : card E₁.τ = X.s + m := by simp [E₁]
  have h₁ := size_bound_3 g
  have h₂ := size_bound_3 (G g)
  have h₃ := size_bound_3 (G (G g))
  have hbs : ∀ i, bounded_dependence_with_constant g y (E₁.y i) := by
    rintro (i | k)
    exacts [hS.size.2.2 i, hS.size.1 (j k)]
  have hy : ∀ i, bounded_dependence_with_constant (G g) y (y i) := fun i => (h_extra_19 E₀ g x x hx hx).2.2.2.2.1 i
  have up : ∀ t, bounded_dependence_with_constant (G g) y t → bounded_dependence_with_constant (G (G g)) E₁.y t := fun t ht =>
    growth_condition_composition h_intro_ctx E₀ hb (by change card τ ≤ G g; omega) (by simp; omega) ht
      fun i => approximation_monotone_in_degree_approximation_ring_operations (by omega) (hbs i)
  have rep_zero_witness : bounded_dependence_with_constant (G (G (G g))) E₁.y (D x) := by
    refine h_theta_transform E₁ (G (G g)) D x ⟨by omega, by omega, ?_⟩ (up x (approximation_monotone_in_degree_approximation_ring_operations (by omega) hx))
    rintro (i | k)
    exacts [up _ (approximation_monotone_in_degree_approximation_ring_operations (by omega) (h_d_in_adjoin i)), up _ (approximation_monotone_in_degree_approximation_ring_operations (by omega) (hdc_2 (j k)))]
  have h_choose_3 : IsTranscendenceBasis ℚ y := transcendence_basis_transfer_transcendence_basis_growth_transfer hS.indep hb hbs
  have h_rk_apply : bounded_dependence_with_constant (G (G (G (G g)))) y (D x) :=
    growth_condition_composition h_intro_ctx E₁ h_choose_3 (by omega) (by omega) rep_zero_witness fun i => approximation_monotone_in_degree_approximation_ring_operations (by omega) (up _ (hy i))
  refine approximation_monotone_in_degree_approximation_ring_operations ?_ h_rk_apply
  have fiber_product_construction : id ≤ G := fun n => by have := size_bound_3 n; simp only [id]; omega
  have h_id_le_iterate := Function.id_le_iterate_of_id_le fiber_product_construction 95 (G^[4] g)
  rw [id, ← Function.iterate_add_apply] at h_id_le_iterate
  exact h_id_le_iterate.trans (hG' g)

end bounded_height_framework.V.algebraic_independence_bounding.Field
