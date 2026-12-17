module
public import Proofs.bounded_parametric_solvability

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open Fintype (card)

def bounded_family_properties : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    bounded_parametric_solution P b → bounded_parametric_solution P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → bounded_parametric_solution P b → bounded_parametric_solution Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, bounded_parametric_solution (P j) b) → bounded_parametric_solution (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)

def monic_divisibility_iff : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    f ^ W.natDegree %ₘ W = 0)

def bounded_degree_witness : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → bounded_univariate_poly_of_mv b W → bounded_univariate_poly_of_mv b D →
  bounded_univariate_poly_of_mv b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, main_estimates_and_descent ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        poly_eval_via_split_hom (algebraMap S S' ∘ c) t ϑ W = 0 → poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)

def implies_monic_to_witness : Prop := monic_divisibility_iff → bounded_degree_witness

def derivative_condition_witness : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), dominates_tower a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.size_bound_class ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) ⊕ Fin s) ℤ), bounded_univariate_poly_of_mv (G g) D ∧
      bounded_univariate_poly_of_mv (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let wronskian_growth_bound := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.place_good_condition c' t ϑ → ∑ l, aeval (𝒮.submodule_finite_support_basis c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.submodule_finite_support_basis c' t ϑ l * 𝒮.partial_derivative_log_ratio c' t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) 0) l) = 0) ↔
          (poly_eval_via_split_hom c' t ϑ 𝒮.W = 0 → poly_eval_via_split_hom wronskian_growth_bound t ϑ D ≠ 0 → poly_eval_via_split_hom wronskian_growth_bound t ϑ P = 0))

def evaluation_condition_witness : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), dominates_tower a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.size_bound_class ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) ⊕ Fin s) ℤ), bounded_univariate_poly_of_mv (G g) D ∧
      bounded_univariate_poly_of_mv (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let wronskian_growth_bound := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.place_good_condition c' t ϑ → ∀ y, 𝒮.next_lead_determinant c' t ϑ I ≠ 0 →
            let v := 𝒮.partial_derivative_log_ratio c' t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.next_lead_determinant c' t ϑ I' / 𝒮.next_lead_determinant c' t ϑ I) (polynomial_family_construction u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (poly_eval_via_split_hom c' t ϑ 𝒮.W = 0 → poly_eval_via_split_hom wronskian_growth_bound t ϑ D ≠ 0 → poly_eval_via_split_hom wronskian_growth_bound t ϑ P = 0))

def triple_iteration_bounded : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), dominates_tower a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.size_bound_class ρ g →
    bounded_parametric_solution (fun S _ _ c (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) => universal_solution_property 𝒮 ρ c n (base_variable_extraction u) (polynomial_family_construction u)) (G^[3] g)

def implies_triple_iteration : Prop := bounded_family_properties → bounded_degree_witness → derivative_condition_witness → evaluation_condition_witness → triple_iteration_bounded

def single_iteration_bounded_bounded_solvability_iteration_2 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), dominates_tower a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.size_bound_class ρ g →
    bounded_parametric_solution (fun S _ _ c (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) =>
      𝒮.place_good_condition c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) ∧ 𝒮.bounded_basis_structure c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (base_variable_extraction u)) (G g)

def solution_decomposition : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) b I l k, (polynomial_family_construction u b I l k).totalDegree ≤ n ∧
    ∀ α, (polynomial_family_construction u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (h_total_degree_bound_7 : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : variable_index_type_bounded_solvability_iteration γ σ s r n → S, base_variable_extraction u = z ∧ polynomial_family_construction u = q ∧ auxiliary_variable_extraction u = t₀ ∧ nonarchimedean_abs_val_pow u = h_total_degree_bound_7

def implies_growth_transfer : Prop := bounded_family_properties → solution_decomposition → single_iteration_bounded_bounded_solvability_iteration_2 → triple_iteration_bounded →
  ∀ a G G', matrix_reduction_relation a G G' → parameterization_transfer a G'

def hilbert_nullstellensatz_property : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), dominates_tower a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.size_bound_class ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, bounded_univariate_poly_of_mv (G g) (D j) ∧ bounded_univariate_poly_of_mv (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.place_good_condition c t ϑ → (∀ i, aeval (𝒮.submodule_finite_support_basis c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.submodule_finite_support_basis c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, poly_eval_via_split_hom c t ϑ 𝒮.W = 0 → poly_eval_via_split_hom (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          poly_eval_via_split_hom (Sum.elim c Empty.elim) t ϑ (P j) = 0)

def effective_nullstellensatz_implication_bounded_solvability_iteration : Prop := bounded_degree_witness → hilbert_nullstellensatz_property → ∀ a G G', matrix_reduction_relation a G G' → definability_of_solution_set a G'

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
