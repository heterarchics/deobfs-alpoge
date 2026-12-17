module
public import Proofs.witt_filtration_graded

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem implicit_function_data_witt_verschiebung_filtration.unit_product_eq_one_witt_verschiebung_filtration {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'

theorem eval2_aeval_composition_witt_verschiebung_filtration {R A σ : Type} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : σ → MvPolynomial σ R) (x : σ → A) (Q : MvPolynomial σ R) :
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q := by
  refine MvPolynomial.induction_on (motive := fun Q =>
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q) Q ?_ ?_ ?_
  · intro a
    simp [aeval_C, algebraMap_eq, eval₂_C]
  · intro P Q hP hQ
    simp only [map_add, eval₂_add, hP, hQ]
  · intro P v hP
    simp only [map_mul, eval₂_mul, aeval_X, eval₂_X, hP]

theorem eval2_substitution_formula {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {s m : ℕ} (i₀ : Fin s)
    (η : Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) (M' : R) (N : ℕ) (Q : mv_poly_ring_witt_verschiebung_filtration R s m) (x : Fin s × Fin m → A) :
    eval₂ φ x (up_succ_decomposition_operator_norm_indicator_properties i₀ η M' N Q) =
      φ M' ^ N * eval₂ φ (fun v => if v.1 = i₀ then eval₂ φ x (η v.2) else x v) Q := by
  rw [up_succ_decomposition_operator_norm_indicator_properties, eval₂_mul, eval₂_C, map_pow, eval2_aeval_composition_witt_verschiebung_filtration]
  congr 2
  funext v
  split_ifs <;> simp [eval₂_X]

end bounded_height_framework.height_bound_implications.bounded_pole_structure

open MvPolynomial bounded_height_framework.height_bound_implications.bounded_pole_structure in
theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.main_result_prime_field_2 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    bounded_height_framework.height_bound_implications.bounded_pole_structure.tree_evaluation_identity p K := by
  intro p _ K _ _ s g H m N B R _ _ _ Φ 𝒯 η hη Q₀ A _ _ z β
  have key : ∀ n β, 𝒯.rk β ≤ n →
      eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
        z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
          (tree_recursive_polynomial p K 𝒯 η N Q₀ n β) := by
    intro n
    induction n with
    | zero =>
      intro β hβ
      have hr : β = 𝒯.root := by
        by_contra h
        have hlt := (𝒯.step β h).1
        omega
      subst hr
      simp [tree_recursive_polynomial, 𝒯.root_product_eq_one]
    | succ n ih =>
      intro β hβ
      by_cases hr : β = 𝒯.root
      · subst hr
        simp [tree_recursive_polynomial, 𝒯.root_product_eq_one]
      · have hlt := (𝒯.step β hr).1
        have hsub : (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then
              eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (η β v.2)
            else (z.x β v.1).coeff ((v.2 : ℕ) + 1)) =
            fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1) := by
          funext v
          split_ifs with boolean_component_weight
          · rw [boolean_component_weight]
            exact (hη β hr A z.f (z.x (𝒯.par β) (𝒯.pos β)) (z.x β) (z.tag_of _ _) (z.tag_of β) (z.rel β hr) v.2).symm
          · exact (z.over_rationals_type β hr v.1 boolean_component_weight ((v.2 : ℕ) + 1) (by omega)).symm
        have m_le_m_sq : z.f (𝒯.E β hr).M ^ N * z.f (𝒯.E β hr).M' ^ N = 1 := by
          rw [← mul_pow, ← map_mul, implicit_function_data_witt_verschiebung_filtration.unit_product_eq_one_witt_verschiebung_filtration, map_one, one_pow]
        have hfe : tree_recursive_polynomial p K 𝒯 η N Q₀ (n + 1) β =
            up_succ_decomposition_operator_norm_indicator_properties (𝒯.pos β) (η β) (𝒯.E β hr).M' N (tree_recursive_polynomial p K 𝒯 η N Q₀ n (𝒯.par β)) := by
          simp only [tree_recursive_polynomial, dif_neg hr]
        rw [hfe, eval2_substitution_formula, hsub, ih (𝒯.par β) (by omega), 𝒯.nonroot_product_relation β hr, map_mul, mul_pow]
        linear_combination (-(z.f (𝒯.jac (𝒯.par β)) ^ N * eval₂ z.f.toRingHom
          (fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1)) (tree_recursive_polynomial p K 𝒯 η N Q₀ n (𝒯.par β)))) * m_le_m_sq
  exact key _ β le_rfl
