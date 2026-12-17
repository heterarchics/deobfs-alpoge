import Proofs.equigeneric_ideal_classes

noncomputable section

open MvPolynomial ideal_saturation_main_theorems.good_ideal_structure_2 ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity

namespace ideal_saturation_main_theorems.finite_bertini_kolmogorov_classification_2

def theta_algebraicity_bound_property (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, entropy_axioms_full n d a b I →
    linear_generation_condition I → (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → good_ideal_up_to_gal n O I) →
      ∃ g : GL (Fin N) K, move g I ∈ s

def computable_ideal_bound_exists_computable_ideal_enumeration : Prop := ∀ a, 0 < a → theta_algebraicity_bound_property a 0

def computable_ideal_bound_two_params : Prop := ∀ a b, 0 < a → 0 < b → theta_algebraicity_bound_property a b

def bounded_degree_ideal {N : ℕ} {K : Type} [Field K] (n d : ℕ) (T : Finset K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  good_ideal_structure n I ∧ (∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), good_point_bounded_degree_ideal_equigenericity I x → GT.transcendence_basis_derivation_property K R) ∧
      ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → good_ideal_up_to_gal n O I

def effective_bounded_finiteness : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, bounded_degree_ideal n d T I → ∃ J ∈ s, equigeneric_ideals K I J

end ideal_saturation_main_theorems.finite_bertini_kolmogorov_classification_2
