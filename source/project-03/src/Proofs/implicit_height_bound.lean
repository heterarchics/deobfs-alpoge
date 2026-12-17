module
public import Proofs.auxiliary_height_bounds
public import Proofs.multivariable_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.matrix_filtration_data
open NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

section Defs
variable {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def pair_relation_alg_closed (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval (Sum.elim z x) (ρ i) = 0) ∧
    (Matrix.of fun i j => aeval (Sum.elim z x) (pderiv (.inr (.inr j)) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval (Sum.elim z x) (pderiv (.inr l) (ρ i)) = 0

def hom_dense_approximation (N : ℕ) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) : Prop :=
  ∀ H : MvPolynomial σ F, H ≠ 0 → H.totalDegree ≤ N → ∃ p ∈ T, eval (p.1 ∘ .inl) H ≠ 0

open Classical in
def height_bound_condition_implicit_height_bound_framework [NumberField F] (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) : Prop :=
  ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
    (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
      ∑ w : InfinitePlace F, w.mult * Real.log (w (cauchy_determinant x v (a w))) +
        ∑ᶠ w : FinitePlace F, (Real.log (w (cauchy_determinant x v (b w))) -
          if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b w s)) ≠ 1 then affine_cover_data_matrix_quadratic_forms.local_height_weight w else 0) ≤ E
end Defs

def general_height_bound_framework (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (Z σ ν : Type) [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ), Fintype.card (Z ⊕ σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      ∀ (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), (∀ p ∈ T, pair_relation_alg_closed ρ z p.1 p.2) → hom_dense_approximation (N g) T →
        ∃ p ∈ T, height_bound_condition_implicit_height_bound_framework z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|))

def unconditional_height_bound_implicit_height_bound_framework (G : ℕ → ℕ) : Prop := general_height_bound_framework G (fun _ _ => True) fun g d L => G (g + d) * (1 + L)

def degree_constrained_height_bound (G : ℕ → ℕ) : Prop := general_height_bound_framework G (fun g d => d ≤ g) fun g _ L => L / (g + 1) + G g

def pderiv_bound_preservation : Prop := ∀ (g : ℕ) (Z F : Type) [Fintype Z] [DecidableEq Z] [Field F] [CharZero F] (U : Finset Z)
  (H : Z → MvPolynomial Z ℤ) (z : Z → F), (∀ j, main_estimates_and_descent g (H j)) → jacobian_nondegeneracy_algebraic_independence_bounding U H z → has_small_degree_annihilator g (fun j : U => z j) →
    ∃ j ∈ U, ∃ H' : Z → MvPolynomial Z ℤ, (∀ i, main_estimates_and_descent (2 ^ g * g) (H' i)) ∧ jacobian_nondegeneracy_algebraic_independence_bounding (U.erase j) H' z

def multiple_solution_extension : Prop := ∀ (e r : ℕ) (U σ ν F : Type) [Fintype U] [Fintype σ] [Field F] (z : U → F)
  (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), ¬ has_small_degree_annihilator e z →
    hom_dense_approximation (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ)) T →
      ∃ p : Fin r → (σ ⊕ ν → F) × (σ → σ ⊕ ν → F), (∀ i, p i ∈ T) ∧
        ¬ has_small_degree_annihilator e (Sum.elim z fun q : Fin r × σ => (p q.1).1 (.inl q.2))

def product_formula_combination : Prop := ∀ (g r : ℕ) (Z σ ν F : Type) [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field F] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (U : Finset Z) (H : Z → MvPolynomial Z ℤ)
  (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F), (∀ i, main_estimates_and_descent g (ρ i)) → (∀ j, main_estimates_and_descent g (H j)) →
    jacobian_nondegeneracy_algebraic_independence_bounding U H z → (∀ i, pair_relation_alg_closed ρ z (x i) (v i)) →
      ∃ (R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ)
        (V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F), (∀ i, main_estimates_and_descent g (R i)) ∧
        let X : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F :=
          Sum.elim (Sum.elim (fun j => z j) fun q => x q.1 (.inl q.2)) (Sum.elim (fun j => z j) fun q => x q.1 (.inr q.2))
        trivial_square_zero_spec R X V ∧ ∀ I : Fin r → σ → σ ⊕ ν, cauchy_determinant X V (Sum.elim (fun j => .inl (.inl j)) fun q =>
          (I q.1 q.2).elim (fun s => .inl (.inr (q.1, s))) fun n => .inr (.inr (q.1, n))) =
            (∏ j : U, (z j)⁻¹) * ∏ i, cauchy_determinant (x i) (v i) (I i)

def iterated_growth_nonvanishing : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → pderiv_bound_preservation → multiple_solution_extension → product_formula_combination → ∀ G G' : ℕ → ℕ, level_relation 1 G G' →
  ((auxiliary_height_bound_multivariable G fun g d => G (g + d)) → unconditional_height_bound_implicit_height_bound_framework G') ∧ (height_bound_multivariable G G → degree_constrained_height_bound G')

end valuation_height_bounds_3.matrix_filtration_data
