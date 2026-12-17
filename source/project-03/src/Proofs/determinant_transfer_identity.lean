module
public import Proofs.admissible_structure
public import Proofs.derivation_existence_frobenius

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting Matrix

variable {k E Θ : Type} [Field k] {𝒮 : graded_ring_data k}

abbrev rational_approximation_data (𝒮 : graded_ring_data k) : Type := (Fin 𝒮.rank → 𝒮.Func) × (Option (Fin 𝒮.rank) → 𝒮.monic_homogeneous_degree_condition)

section Model
variable {T : Type} [CommRing T] [Algebra k T] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T)

def build_triple (l : rational_approximation_data 𝒮) (ω : M.polynomial_dual_number_geometry.triple_from_pair) : T := (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
  M.dual_number_component_extraction.form (l.2 i) (j.elim ω fun b => M.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (M.dual_number_component_extraction.func (l.1 b)))).det

def weighted_determinant_sum (p : ℕ) (l : rational_approximation_data 𝒮) (η : Fin 𝒮.dim → M.poly_system_type) (ϖ : Fin 𝒮.dim → M.polynomial_dual_number_geometry.triple_from_pair) : T :=
  ∑ a, M.polynomial_dual_number_geometry.base (η a) ^ p * build_triple M l (ϖ a)

def polynomial_system_existence_admissible_structure_main_existence (p : ℕ) (η : E → Fin 𝒮.dim → M.poly_system_type) (P₀ : rational_approximation_data 𝒮 → 𝒮.Frame → E → T)
    (P : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Coord → T) : Prop :=
  ∃ (δ : M.poly_system_type → T) (chosen_elem : 𝒮.Frame → Fin 𝒮.dim → M.polynomial_dual_number_geometry.triple_from_pair)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.polynomial_dual_number_geometry.triple_from_pair), p_derivative_structure p M.polynomial_dual_number_geometry.base 1 δ ∧
    (∀ f, M.polynomial_dual_number_geometry.frobenius_congruence_condition_descent_data_frobenius_lifting p (M.comm_ring_polynomial_derivative_structure f) δ (chosen_elem f) (ϖ f)) ∧
    ∀ l f e, P₀ l f e = weighted_determinant_sum M p l (η e) (chosen_elem f) ∧ ∀ i, P l f e i = weighted_determinant_sum M p l (η e) (ϖ f i)
end Model

def transfer_identity_admissible_structure_main_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E T T' : Type) [Field k] [CharP k p] [CommRing T]
  [Algebra k T] [CommRing T'] [Nontrivial T'] [Algebra k T'] (𝒮 : graded_ring_data k) (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T) (M' : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T')
  (φ : M.polynomial_dual_number_geometry.morphism_of_descent_data M'.polynomial_dual_number_geometry) (η : E → _) (η' : E → Fin 𝒮.dim → M'.poly_system_type) (u v s : T') P₀ P δ' h_param_14,
  polynomial_system_existence_admissible_structure_main_existence M p η P₀ P → M.dual_number_component_extraction.scaling_condition_determinant_construction_bilinear_forms M'.dual_number_component_extraction φ u v →
  (∀ e, φ.matrix *ᵥ (fun i => φ.map_coeff_addHom (M.polynomial_dual_number_geometry.base (η e i))) = fun i => s * M'.polynomial_dual_number_geometry.base (η' e i)) →
  p_derivative_structure p (φ.map_coeff_addHom.comp M.polynomial_dual_number_geometry.base) 1 δ' → φ.frobenius_splitting_condition p 1 δ' h_param_14 → ∀ l f e,
    φ.map_coeff_addHom (P₀ l f e) + ∑ i, φ.map_coeff_addHom (P l f e i) * δ' (algebraMap _ _ (𝒮.frame f i)) =
      u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * s ^ p * φ.map_coeff_addHom (M.coord (𝒮.red (𝒮.jacobian f))) ^ p * weighted_determinant_sum M' p l (η' e) h_param_14

def derivation_transfer_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) (ℓ : Fin g → ι → S),
  (∀ b c c', 𝒟.red (ℓ b c) - 𝒟.red (ℓ b c') ∈ 𝒟.overlap c c') → ∃ χ : Fin g → 𝒟.triple_from_pair,
    ∀ (D : Derivation ℤ B B) (v : Matrix (Fin g) (Fin g) B) (d : ι → Derivation ℤ S S),
      (∀ c b, d c (algebraMap B S b) = algebraMap B S (D b)) → (∀ c, ∀ z ∈ 𝒟.jacobian_alg_hom c, d c z ∈ 𝒟.jacobian_alg_hom c) →
      (∀ c z, d c z = d 𝒟.origin z - ∑ a, ∑ b, v a b • (ℓ b c * 𝒟.derivation_family a z)) →
        𝒟.frobenius_splitting_condition p 0 (fun b => 𝒟.base (D b) ^ p) fun a => ∑ b, 𝒟.base (v a b) ^ p • χ b

variable [Fintype Θ] {𝒜 : extended_polynomial_valuation_conditions 𝒮} {Λ : lambda_data 𝒮.Base E Θ 𝒮.dim}

def algebra_has_derivations (η : admissible_structure_admissible_structure_main_existence 𝒜 Λ) (p : ℕ) (P₀ : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Red)
    (P : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red) : Prop :=
  polynomial_system_existence_admissible_structure_main_existence 𝒜.gen p η.gen.η (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) ∧
    ∀ a, polynomial_system_existence_admissible_structure_main_existence (𝒜.loc a) p (η.loc a).η (fun l f e => (𝒜.loc a).coord (P₀ l f e))
      fun l f e i => (𝒜.loc a).coord (P l f e i)

def property_holds_for_all_odd_primes (Q : ∀ (_ : ℕ) {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : graded_ring_data k}
    {𝒜 : extended_polynomial_valuation_conditions 𝒮} {Λ : lambda_data 𝒮.Base E Θ 𝒮.dim}, admissible_structure_admissible_structure_main_existence 𝒜 Λ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E] [DecidableEq E] [Fintype Θ]
    (𝒮 : graded_ring_data k) (𝒜 : extended_polynomial_valuation_conditions 𝒮) (Λ : lambda_data 𝒮.Base E Θ 𝒮.dim) (η : admissible_structure_admissible_structure_main_existence 𝒜 Λ), p ≠ 2 → Q p η

def existence_of_compatible_coordinates : Prop := property_holds_for_all_odd_primes fun p _ _ _ _ _ _ _ _ _ _ η => ∃ P₀ P, algebra_has_derivations η p P₀ P
def coordinate_bound_property : Prop := property_holds_for_all_odd_primes fun p _ _ _ _ _ _ _ 𝒮 _ _ η => ∀ P₀ P, algebra_has_derivations η p P₀ P → ∀ b : ℕ,
  𝒮.rank * 𝒮.graded_degree + (𝒮.rank + 1) * 𝒮.helper_composition_qt = b → valuation_division p b P₀ P
def joint_coordinate_properties : Prop := property_holds_for_all_odd_primes fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, algebra_has_derivations η p P₀ P →
  determinant_expansion_condition Λ p P₀ P ∧ jacobian_compatibility_condition 𝒜 p P₀ P
def coordinate_property_P_only : Prop := property_holds_for_all_odd_primes fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, algebra_has_derivations η p P₀ P → derivation_vanishing_condition_admissible_structure_main_existence 𝒜 Λ p P
def coordinate_property_P0_and_P : Prop := property_holds_for_all_odd_primes fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, algebra_has_derivations η p P₀ P → linear_independence_condition_admissible_structure_main_existence 𝒜 Λ P₀ P

def polynomial_approximation_vanishing : Prop := transfer_identity_admissible_structure_main_existence → existence_of_compatible_coordinates
def sum_distributivity_frobenius : Prop := transfer_identity_admissible_structure_main_existence → coordinate_bound_property
def derivation_implies_coordinate_property_admissible_structure_main_existence_2 : Prop := derivation_transfer_property → coordinate_property_P_only

theorem main_result_admissible_structure_main_existence_2 (h₁ : existence_of_compatible_coordinates) (h₂ : coordinate_bound_property) (h₃ : joint_coordinate_properties) (h₄ : coordinate_property_P_only)
    (h₅ : coordinate_property_P0_and_P) : main_existence_statement_admissible_structure_main_existence := fun p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ b hp η hb =>
  have ⟨P₀, P, h⟩ := h₁ p k E Θ 𝒮 𝒜 Λ η hp
  ⟨_, P₀, P, h₂ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h b hb, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).1, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).2,
    h₄ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h, h₅ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h⟩

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
