module
public import Proofs.valuation_heights_kahler

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open NumberField Module Polynomial IntermediateField bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

def sextic_embedding_and_finite_extension : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  entropy_axioms_full G t y → ∀ (Γ : Finset K) (h_integral_valuation_lift : Finset k), ∃ (Γ₀ : Finset k) (B : k[X]), h_integral_valuation_lift ⊆ Γ₀ ∧ B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : pointed_stalk_hom k F), has_basis_decomposition z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (lift_polynomial_heights_valuations_kahler z₀ B).eval t' ≠ 0 → ∃ z : pointed_stalk_hom K F, has_basis_decomposition z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y'

def valuation_derivation_defect : Prop := sextic_embedding_and_finite_extension → field_lifting_and_implicit_function

def valuation_integral_closure : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : witt_polynomial_data k K), entropy_axioms_full G t y → 𝓑.t = t → ∃ (Γ : Finset k) (Γ' : Finset K),
    ∀ (F : Type) [Field F] [CharZero F] (z : pointed_stalk_hom k F), has_basis_decomposition z Γ → ∀ (K' : Type) [Field K'] [Algebra F K']
      (t' y' : K'), entropy_axioms_full (spec z G) t' y' → ∀ w : pointed_stalk_hom K K', has_basis_decomposition w Γ' →
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) →
        w.val t = t' → w.val y = y' →
          ∃ (h_frobenius_limit : witt_polynomial_data F K') (e : 𝓑.witt_polynomial_data_index_type ≃ h_frobenius_limit.witt_polynomial_data_index_type), h_frobenius_limit.t = t' ∧ ∀ a, w.val (𝓑.s a) = h_frobenius_limit.s (e a)

def valuation_lifting_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : witt_polynomial_data k K), transcendental_extension_class_derivation_conductor_valuation k K → entropy_axioms_full G t y → 𝓑.t = t → 𝓑.smooth_lift_on_base → ∀ Γ'' : Finset K,
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : pointed_stalk_hom k F), has_basis_decomposition z Γ → ∀ (K' : Type) [Field K']
      [Algebra F K'] (t' y' : K'), entropy_axioms_full (spec z G) t' y' → ∃ w : pointed_stalk_hom K K', has_basis_decomposition w Γ'' ∧
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) ∧
        w.val t = t' ∧ w.val y = y' ∧ ∀ a, delta_decomposition_property F t' (w.val (𝓑.s a))

def valuation_extension_kahler : Prop := implicit_function_data_main_multivariable_approximation → field_lifting_and_implicit_function → valuation_lifting_property

def dependent_choice_transfer_2 : Prop := valuation_integral_closure → valuation_extension_kahler → prop_triple_implies_heights_valuations_kahler_2

end bounded_height_framework.valuation_transcendence_main
