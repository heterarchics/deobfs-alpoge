import Proofs.algebraic_group_decomposition
import Proofs.cayley_transform_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Top
open Matrix Complex MvPolynomial

abbrev bounded_height_hom_structure := IntermediateField ℚ ℂ
structure exterior_clifford_module_structure (D : flatness_data) (E : bounded_height_hom_structure) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → rational_submodule D.n
  P : ∀ j, Lie.root_data_structure D.L D.y₀ E (A j) (U j)
  cm : Lie.trivial_ad_span_condition E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.center_submodule (U j)
  bprime_vanishes_on_shifted_rep : ∀ j, (P j).normalization_structure ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def exterior_clifford_module_structure.holds_free_lattice_evaluation {D : flatness_data} {E : bounded_height_hom_structure} (p : exterior_clifford_module_structure D E) : Prop :=
  ∀ j σ μ, Lie.W_x_T_l (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def is_zero_or_monomial (D : flatness_data) : Prop := ∃ E, ∃ p : exterior_clifford_module_structure D E, p.holds_free_lattice_evaluation
def weight_data_structure_analytic_structural_axioms (r n : ℕ) (E : bounded_height_hom_structure) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def complex_structure_matrix (D : flatness_data) (U₀ : rational_submodule D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : sq_matrix D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def strong_diophantine_condition (D : flatness_data) (U₀ : rational_submodule D.n) : Prop := complex_structure_matrix D U₀ ∧ ∃ E, ∃ p : exterior_clifford_module_structure D E, p.holds_free_lattice_evaluation ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ weight_data_structure_analytic_structural_axioms r (Module.finrank ℚ U₀) E
structure morphism_data_spectral_diophantine_framework (D D' : flatness_data) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : vec_2 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  center_submodule : ad D'.L ℝ z * rational_to_real_matrix α = 0 ∧ D'.shift_deriv (D'.minimal_sub_object z) = ⊥
  mem : ∀ y ∈ D.X, rational_to_real_matrix α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0
def polynomial_growth_bound_spectral_diophantine_framework (S : graded_system) (D : flatness_data) (O : Set (vec_2 D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).closure_under_ops_analytic_closure_operations k y → (S.C D).bounded_growth_embeddings k y η →
  ∃ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def uniform_growth_bound_property (S : graded_system) : Prop := ∀ D U₀, strong_diophantine_condition D U₀ → polynomial_growth_bound_spectral_diophantine_framework S D (real_span_lie U₀)

def bounded_isomorphism_conjecture : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : structure_alt_jac n)
  (e : 𝔤 ≃ₗ[ℚ] vec_2 n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def diophantine_approximation_existence_spectral_diophantine_framework : Prop := ∀ D : flatness_data, ∃ (m : ℕ) (F : Fin m → flatness_data) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.finite_dg_structure (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0
def extension_with_nonvanishing : Prop := ∀ (D : flatness_data) E r A (P : Lie.root_data_structure D.L D.y₀ E (r := r) A ⊤), Lie.trivial_ad_span_condition E → P.normalization_structure → D.y₀ ≠ 0 →
  Lie.Ab A (Set.range P.μ) → ∃ D' α z, morphism_data_spectral_diophantine_framework D D' α z ∧ Nonempty (exterior_clifford_module_structure D' E)
def omitted_set_continuity : Prop := ∀ (s : Finset bounded_height_hom_structure) (n : ℕ), (∀ E ∈ s, Lie.trivial_ad_span_condition E) → ∃ (r : ℕ) (E : bounded_height_hom_structure), r.Prime ∧ 3 < r ∧ Lie.trivial_ad_span_condition E ∧ weight_data_structure_analytic_structural_axioms r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def direct_sum_decomposition_property : Prop := ∀ (m : ℕ) (F : Fin m → flatness_data), ∃ (D : flatness_data) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, vec_2 (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, vec_2 (F j).n ℝ, ∑ j, rational_to_real_matrix (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.trivial_ad_span_condition E → (∀ j, ∃ p : exterior_clifford_module_structure (F j) E, p.holds_free_lattice_evaluation) → ∃ p : exterior_clifford_module_structure D E, p.holds_free_lattice_evaluation
def ultrafilter_limit_structure_probabilistic_independence_bounds_2 : Prop := ∀ (D : flatness_data) E', Nonempty (exterior_clifford_module_structure D E') → ∃ n : ℕ, ∀ E, Lie.trivial_ad_span_condition E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, morphism_data_spectral_diophantine_framework D D' α 0 ∧ complex_structure_matrix D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : exterior_clifford_module_structure D' E, p.holds_free_lattice_evaluation
def affine_translation_into_set : Prop := ∀ D : flatness_data, ∃ D' α z U₀, morphism_data_spectral_diophantine_framework D D' α z ∧ strong_diophantine_condition D' U₀ ∧ ∀ y ∈ D.X, rational_to_real_matrix α *ᵥ y + z ∈ real_span_lie U₀
def main_implication_chain_spectral_diophantine_framework : Prop := Lie.main_structural_properties → Lie.gaussian_integral_decomposition → Lie.existence_of_root_data_with_weight → Lie.field_extension_lift_root_data → Lie.abelian_or_exceptional_root_system → diophantine_approximation_existence_spectral_diophantine_framework → extension_with_nonvanishing → omitted_set_continuity → direct_sum_decomposition_property → ultrafilter_limit_structure_probabilistic_independence_bounds_2 → affine_translation_into_set

def complement_existence_property : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : bounded_height_hom_structure) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : bounded_height_hom_structure) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def height_transfer_under_map : Prop := ∀ (D D' : flatness_data) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) α z, morphism_data_spectral_diophantine_framework D D' α z → ∃ c : ℕ, ∀ y k η, C.closure_under_ops_analytic_closure_operations k y → C.bounded_growth_embeddings k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.closure_under_ops_analytic_closure_operations k' (rational_to_real_matrix α *ᵥ y + z) ∧
    C'.bounded_growth_embeddings k' (rational_to_real_matrix α *ᵥ y + z) (c * (η + 1))
def order_bound_under_map : Prop := ∀ (D D' : flatness_data) α z, morphism_data_spectral_diophantine_framework D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.low_rank_decomposition_circuit_complexity_encoding_3 (rational_to_real_matrix α *ᵥ y + z) N' →
  ∃ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N ∧ N ≤ (N' + 2) ^ c
def final_consequence_chain : Prop := affine_translation_into_set → height_transfer_under_map → order_bound_under_map → ∀ S, uniform_growth_bound_property S → bounded_N_property S

end almost_complex_lattice_automorphic.Top
