import Proofs.algebraic_group_decomposition
import Proofs.cayley_transform_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Top
open Matrix Complex MvPolynomial

abbrev filtration_structure_filtration_weight_decomposition := IntermediateField ℚ ℂ
structure main_hypothesis_bundle_derivation_property_equivalence (D : data_bundle_almost_complex_lattice_automorphic) (E : filtration_structure_filtration_weight_decomposition) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → nat_le_mul_class D.n
  P : ∀ j, Lie.root_data_structure D.L D.y₀ E (A j) (U j)
  cm : Lie.matrix_entrywise_bounded_analytic E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.exists_commute (U j)
  opaque_composition_claim : ∀ j, (P j).normalization_structure ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def main_hypothesis_bundle_derivation_property_equivalence.holds_free_lattice_evaluation {D : data_bundle_almost_complex_lattice_automorphic} {E : filtration_structure_filtration_weight_decomposition} (p : main_hypothesis_bundle_derivation_property_equivalence D E) : Prop :=
  ∀ j σ μ, Lie.W_x_T_l (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def is_zero_or_monomial (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∃ E, ∃ p : main_hypothesis_bundle_derivation_property_equivalence D E, p.holds_free_lattice_evaluation
def weight_data_structure_analytic_structural_axioms (r n : ℕ) (E : filtration_structure_filtration_weight_decomposition) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def complex_structure_matrix (D : data_bundle_almost_complex_lattice_automorphic) (U₀ : nat_le_mul_class D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : sq_matrix D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def good_subspace_with_prime_rank (D : data_bundle_almost_complex_lattice_automorphic) (U₀ : nat_le_mul_class D.n) : Prop := complex_structure_matrix D U₀ ∧ ∃ E, ∃ p : main_hypothesis_bundle_derivation_property_equivalence D E, p.holds_free_lattice_evaluation ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ weight_data_structure_analytic_structural_axioms r (Module.finrank ℚ U₀) E
structure morphism_data_spectral_diophantine_framework (D D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : vec_2 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  exists_commute : ad D'.L ℝ z * map_to_real_x α = 0 ∧ D'.shift_deriv (D'.minimal_sub_object z) = ⊥
  mem : ∀ y ∈ D.X, map_to_real_x α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0
def polynomial_growth_bound_spectral_diophantine_framework (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (O : Set (vec_2 D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  ∃ N, D.bound_predicate y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def prop_universe_bound (S : zeta_measure_structure) : Prop := ∀ D U₀, good_subspace_with_prime_rank D U₀ → polynomial_growth_bound_spectral_diophantine_framework S D (real_span_lie U₀)

def diagonal_matrix_factorization : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : structure_alt_jac n)
  (e : 𝔤 ≃ₗ[ℚ] vec_2 n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def step_5_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (m : ℕ) (F : Fin m → data_bundle_almost_complex_lattice_automorphic) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.finite_dg_structure (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0
def existence_of_main_setup : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) E r A (P : Lie.root_data_structure D.L D.y₀ E (r := r) A ⊤), Lie.matrix_entrywise_bounded_analytic E → P.normalization_structure → D.y₀ ≠ 0 →
  Lie.Ab A (Set.range P.μ) → ∃ D' α z, morphism_data_spectral_diophantine_framework D D' α z ∧ Nonempty (main_hypothesis_bundle_derivation_property_equivalence D' E)
def prime_field_extension : Prop := ∀ (s : Finset filtration_structure_filtration_weight_decomposition) (n : ℕ), (∀ E ∈ s, Lie.matrix_entrywise_bounded_analytic E) → ∃ (r : ℕ) (E : filtration_structure_filtration_weight_decomposition), r.Prime ∧ 3 < r ∧ Lie.matrix_entrywise_bounded_analytic E ∧ weight_data_structure_analytic_structural_axioms r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def direct_sum_construction : Prop := ∀ (m : ℕ) (F : Fin m → data_bundle_almost_complex_lattice_automorphic), ∃ (D : data_bundle_almost_complex_lattice_automorphic) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, vec_2 (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, vec_2 (F j).n ℝ, ∑ j, map_to_real_x (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.matrix_entrywise_bounded_analytic E → (∀ j, ∃ p : main_hypothesis_bundle_derivation_property_equivalence (F j) E, p.holds_free_lattice_evaluation) → ∃ p : main_hypothesis_bundle_derivation_property_equivalence D E, p.holds_free_lattice_evaluation
def ultrafilter_limit_structure_probabilistic_independence_bounds_3 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) E', Nonempty (main_hypothesis_bundle_derivation_property_equivalence D E') → ∃ n : ℕ, ∀ E, Lie.matrix_entrywise_bounded_analytic E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, morphism_data_spectral_diophantine_framework D D' α 0 ∧ complex_structure_matrix D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : main_hypothesis_bundle_derivation_property_equivalence D' E, p.holds_free_lattice_evaluation
def reduction_existence : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ D' α z U₀, morphism_data_spectral_diophantine_framework D D' α z ∧ good_subspace_with_prime_rank D' U₀ ∧ ∀ y ∈ D.X, map_to_real_x α *ᵥ y + z ∈ real_span_lie U₀
def main_proposal_statement : Prop := Lie.main_structural_properties → Lie.coefficient_integral_formula → Lie.coefficient_valuation_transfer → Lie.algebra_extension_step → Lie.abelian_or_exceptional_root_system → step_5_property → existence_of_main_setup → prime_field_extension → direct_sum_construction → ultrafilter_limit_structure_probabilistic_independence_bounds_3 → reduction_existence

def pushout_property : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : filtration_structure_filtration_weight_decomposition) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : filtration_structure_filtration_weight_decomposition) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def height_transfer_under_map : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) α z, morphism_data_spectral_diophantine_framework D D' α z → ∃ c : ℕ, ∀ y k η, C.monotone_predicate_le k y → C.bounded_growth_embeddings k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.monotone_predicate_le k' (map_to_real_x α *ᵥ y + z) ∧
    C'.bounded_growth_embeddings k' (map_to_real_x α *ᵥ y + z) (c * (η + 1))
def order_bound_under_map : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) α z, morphism_data_spectral_diophantine_framework D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.bound_predicate (map_to_real_x α *ᵥ y + z) N' →
  ∃ N, D.bound_predicate y N ∧ N ≤ (N' + 2) ^ c
def final_consequence_chain : Prop := reduction_existence → height_transfer_under_map → order_bound_under_map → ∀ S, prop_universe_bound S → bounded_N_property S

end almost_complex_lattice_automorphic.Top
