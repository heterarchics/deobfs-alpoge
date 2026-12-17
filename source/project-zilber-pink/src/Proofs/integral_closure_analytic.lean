import Proofs.patching_lipschitz_bounds
import Proofs.frobenius_height_conjectures

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open MvPolynomial
open W (bounded_integral_element_conjecture_hypothesis_coercions)

abbrev combined_structural_conditions_analytic_coordinate_subalgebra : Subring ℂ := (integralClosure ℤ ℂ).toSubring
abbrev bounded_degree_at_power : Subring ℂ := matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C.toSubring
section
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R) (δ : σ → Derivation ℂ R R)
  (𝔇 : MvPolynomial σ ℂ) (d : ℕ)
def eval2_hom_from_subring (K : Subring ℂ) : MvPolynomial σ K →+* R := eval₂Hom ((algebraMap ℂ R).comp K.subtype) x
def integral_matrix (K : Subring ℂ) (r : R) : Prop := (eval2_hom_from_subring x K).IsIntegralElem r
def def_root_group_frobenius : List σ → R →ₗ[ℂ] R
  | [] => .id
  | i :: l => (δ i).toLinearMap ∘ₗ def_root_group_frobenius l - ((l.length : R) * aeval x (pderiv i 𝔇)) • def_root_group_frobenius l
structure auxiliary_structure_analytic_functions_and_graded_rings : Prop where
  dom : IsDomain R ∧ ∀ r, integral_matrix x ⊤ r
  to_onnf_abbrev : 1 ∈ V 0 ∧ (∀ i, x i ∈ V 1) ∧ ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k)
  ind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0
  shift_deriv : ∀ i, (∀ k, ∀ r ∈ V k, δ i r ∈ V (k + d)) ∧ δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0
  indicator_vec : 𝔇.IsHomogeneous (d + 1) ∧ aeval x 𝔇 ≠ 0 ∧ ∀ μ, 𝔇.coeff μ ∈ combined_structural_conditions_analytic_coordinate_subalgebra
def finite_generation_bound (T : Set R) (n : ℕ) : Prop := ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ T) →
  ∃ P : Fin (n + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0
def delta_nu_condition (Δ ν : ℕ) : Prop := finite_generation_bound x Set.univ ν ∧ ∃ R₀ : Subalgebra ℂ R, (∀ i, x i ∈ R₀) ∧ finite_generation_bound x R₀ Δ ∧ ∀ k, ∀ r ∈ V k,
  ∃ m : Multiset R, r ∈ m ∧ ∀ j, (m.map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ R₀
variable [Fintype σ]
def is_compatible_galois_descent_and_valuation_bounds (B : ℝ) (k : ℕ) (r : R) : Prop := ∀ (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ), (∀ c, χ (algebraMap ℂ R c) = τ c) →
  ‖χ r‖ ≤ Real.exp B * ‖χ ∘ x‖ ^ k
variable [DecidableEq σ]
def and_for_large_k (l : List σ) : ℕ := ∏ i, (l.count i).factorial
def graph_is_open (n : ℕ) (l : List σ) (r : R) : R := ((n : ℂ) ^ (2 * l.length) / and_for_large_k l) • def_root_group_frobenius x δ 𝔇 l r
def smul_degree_class (n : ℕ) (P B : ℝ) (k : ℕ) (F : R) : Prop := F ∈ V k ∧ ∀ l, integral_matrix x combined_structural_conditions_analytic_coordinate_subalgebra (graph_is_open x δ 𝔇 n l F) ∧
  is_compatible_galois_descent_and_valuation_bounds x (B + l.length * P) (k + l.length * d) (graph_is_open x δ 𝔇 n l F)
variable {m : ℕ} (φ : Fin m → R) (κ : Fin m → ℕ)
def def_dense_subspace_set (k : ℕ) : Set R := {g | ∃ (a : Fin m) (μ : σ →₀ ℕ), μ.degree + κ a = k ∧ g = aeval x (monomial μ (1 : ℂ)) * φ a}
def TransferData (K : Set ℂ) (k : ℕ) (r : R) : Prop := r ∈ AddSubmonoid.closure {u | ∃ c ∈ K, ∃ g ∈ def_dense_subspace_set x φ κ k, u = c • g}
structure valuation_order_structure {A : Type} (ev : A → ℂ → R →ₐ[ℂ] ℂ) (O : A → ℕ → Ideal R) : Prop where
  hom : ∀ y t k, ∀ r ∈ V k, ev y t r = t ^ k * ev y 1 r
  ord : ∀ y, O y 0 = ⊤ ∧ ∀ j, ∀ r ∈ O y (j + 1), r ∈ O y j ∧ ev y 1 r = 0
  shift_deriv : ∀ y j k, ∀ r ∈ V k, (r ∈ O y (j + 1) → ∀ i, δ i r ∈ O y j) ∧
    (ev y 1 (aeval x 𝔇) ≠ 0 → ev y 1 r = 0 → (∀ i, δ i r ∈ O y j) → r ∈ O y (j + 1))
structure growth_bound_structure (n : ℕ) (P C : ℝ) (K : IntermediateField ℚ ℂ) : Prop where
  pos : 0 < n ∧ FiniteDimensional ℚ K ∧ ∀ a, integral_matrix x combined_structural_conditions_analytic_coordinate_subalgebra (φ a)
  gen : ∀ k, (∀ r ∈ V k, integral_matrix x bounded_degree_at_power r → TransferData x φ κ Set.univ k r) ∧ ∀ g ∈ def_dense_subspace_set x φ κ k, smul_degree_class V x δ 𝔇 d n P (C + k * P) k g ∧
    ∀ l, TransferData x φ κ K (k + l.length * d) (def_root_group_frobenius x δ 𝔇 l g)
end
def uniform_in_R (P : ∀ (_ e : ℕ) {R : Type} [CommRing R] [Algebra ℂ R], (ℕ → Submodule ℂ R) → (Fin (e + 1) → R) →
    (Fin (e + 1) → Derivation ℂ R R) → MvPolynomial (Fin (e + 1)) ℂ → ℕ → Prop) : Prop :=
  ∀ e, ∃ c, ∀ (R : Type) [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) x δ 𝔇 d, auxiliary_structure_analytic_functions_and_graded_rings V x δ 𝔇 d → P c e V x δ 𝔇 d

def sc_algebraic_structure_property : Prop := uniform_in_R fun _ _ R _ _ V x δ 𝔇 d => AlgebraicIndependent ℂ x ∧ (∀ l l', l.Perm l' → def_root_group_frobenius x δ 𝔇 l = def_root_group_frobenius x δ 𝔇 l') ∧
  (∀ k l, ∀ r ∈ V k, def_root_group_frobenius x δ 𝔇 l r ∈ V (k + l.length * d)) ∧ ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O, valuation_order_structure V x δ 𝔇 ev O →
    ∀ y k j, ∀ r ∈ V k, (∀ l, r ∈ O y (j + l.length) → def_root_group_frobenius x δ 𝔇 l r ∈ O y j) ∧
      (ev y 1 (aeval x 𝔇) ≠ 0 → (∀ l, l.length < j → ev y 1 (def_root_group_frobenius x δ 𝔇 l r) = 0) → r ∈ O y j)
def transcendence_and_height_property : Prop := uniform_in_R fun _ _ R _ _ V x _ _ _ => (∀ B k r, integral_matrix x combined_structural_conditions_analytic_coordinate_subalgebra r → is_compatible_galois_descent_and_valuation_bounds x B k r → ∀ (A : Type) (X : Set A) a b,
    (∀ y ∈ X, ∃ χ : R →ₐ[ℂ] ℂ, χ r = a y ∧ χ ∘ x = b y) → W.structure_ambient_group_axioms X B k a b) ∧ ∀ k, ∀ r ∈ V k, integral_matrix x bounded_degree_at_power r → ∃ C, is_compatible_galois_descent_and_valuation_bounds x C k r
def exists_torsion_bound : Prop := uniform_in_R fun _ _ R _ _ V x δ _ _ => ∀ ν, finite_generation_bound x Set.univ ν → (∀ i r, integral_matrix x bounded_degree_at_power r → integral_matrix x bounded_degree_at_power (δ i r)) ∧
  ∃ (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), (∀ a, φ a ∈ V (κ a) ∧ integral_matrix x combined_structural_conditions_analytic_coordinate_subalgebra (φ a)) ∧ ∀ k, ∀ r ∈ V k, integral_matrix x bounded_degree_at_power r → TransferData x φ κ bounded_degree_at_power k r
def trace_norm_inequality : Prop := uniform_in_R fun c _ R _ _ _ x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ (Y C₀ : ℝ), (∀ a, is_compatible_galois_descent_and_valuation_bounds x C₀ (κ a) (φ a) ∧
    ∀ i, TransferData x φ κ bounded_degree_at_power (κ a + d) (δ i (φ a))) → (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions Y (𝔇.coeff μ)) → (d + 2 : ℝ) ≤ Y →
  ∃ (C : ℝ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K ∧ ∀ k, ∀ g ∈ def_dense_subspace_set x φ κ k, ∀ l,
    TransferData x φ κ K (k + l.length * d) (def_root_group_frobenius x δ 𝔇 l g) ∧ is_compatible_galois_descent_and_valuation_bounds x (C + (k + l.length) * Y ^ c) (k + l.length * d) (graph_is_open x δ 𝔇 1 l g)
def integrality_under_hasderivative_property : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (A : ValuationSubring F) (π : A) (T : ℕ → E →+ E), ¬ IsUnit π → (∀ a : A, a ≠ 0 → ∃ k, a ∣ π ^ k) → π ≠ 0 →
  T 0 = AddMonoidHom.id E → (∀ m f g, T m (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, T p.1 f * T p.2 g) →
  (∀ m (a : A), IsIntegral A (T m (algebraMap F E a))) → ∀ m f, IsIntegral A f →
    IsIntegral A ((Module.finrank F E * algebraMap F E π ^ 3) ^ (2 * m) * T m f)
def integrality_transfer_property_analytic_functions_and_graded_rings : Prop := ∀ (σ F E : Type) [Fintype σ] [DecidableEq σ] [Field F] [Field E] [Algebra (MvPolynomial σ bounded_degree_at_power) F]
  [IsFractionRing (MvPolynomial σ bounded_degree_at_power) F] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (j : MvPolynomial σ bounded_degree_at_power →+* E)
  (i₀ : combined_structural_conditions_analytic_coordinate_subalgebra →+* bounded_degree_at_power) (D : σ → Derivation ℤ E E), (∀ p, j p = algebraMap F E (algebraMap _ F p)) → (∀ a, (i₀ a : ℂ) = a) →
  (∀ i p, D i (j p) = j (pderiv i p)) → ∀ (f y : E) (l : List σ) p, (j.comp (map i₀)).IsIntegralElem f →
  and_for_large_k l * y = j (map i₀ p) * Module.finrank F E ^ (2 * l.length) * l.foldr (D ·) f → j.IsIntegralElem y →
    (j.comp (map i₀)).IsIntegralElem y
def integrality_implication : Prop := integrality_under_hasderivative_property → integrality_transfer_property_analytic_functions_and_graded_rings
def bounded_degree_of_iterated_derivations : Prop := uniform_in_R fun _ _ R _ _ V x δ 𝔇 _ => ∀ Δ ν (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), delta_nu_condition V x Δ ν →
  (∀ a, φ a ∈ V (κ a) ∧ integral_matrix x combined_structural_conditions_analytic_coordinate_subalgebra (φ a)) → ∃ n, 0 < n ∧ n ≤ ν ^ Δ ∧ ∀ k, ∀ g ∈ def_dense_subspace_set x φ κ k, ∀ l, integral_matrix x combined_structural_conditions_analytic_coordinate_subalgebra (graph_is_open x δ 𝔇 n l g)
def main_implication_chain_1_analytic_functions_and_graded_rings : Prop := sc_algebraic_structure_property → exists_torsion_bound → integrality_transfer_property_analytic_functions_and_graded_rings → bounded_degree_of_iterated_derivations
def existence_of_growth_bound_data_analytic_functions_and_graded_rings : Prop := uniform_in_R fun c _ R _ _ V x δ 𝔇 d => ∀ (Δ ν : ℕ) (Y : ℝ), delta_nu_condition V x Δ ν → (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions Y (𝔇.coeff μ)) →
  d + 2 + Δ + Real.log ν ≤ Y → ∃ (m : ℕ) (φ : Fin m → R), ∃ κ n C K, growth_bound_structure V x δ 𝔇 d φ κ n (Y ^ c) C K
def main_implication_chain_2_analytic_functions_and_graded_rings : Prop := transcendence_and_height_property → exists_torsion_bound → trace_norm_inequality → bounded_degree_of_iterated_derivations → existence_of_growth_bound_data_analytic_functions_and_graded_rings
def divisibility_covering_bound : Prop := uniform_in_R fun _ _ R _ _ V x δ 𝔇 d => ∀ (𝔭 : Ideal R) (J : Finset _) (h : ℕ → ℕ), Monotone h →
  (∀ k, ∀ g ∈ V k, g ∈ 𝔭 → (∀ i ∈ J, δ i g ∈ 𝔭) → ∀ i, δ i g ∈ 𝔭) →
  (∀ k (f : Fin (h k + 1) → R), (∀ i, f i ∈ V k) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∑ i, a i • f i ∈ 𝔭) → ∀ k j,
    ∃ Λ : R →ₗ[ℂ] Fin (j ^ J.card * h (k + j * d)) → ℂ, ∀ r ∈ V k, Λ r = 0 → ∀ l, l.length < j → def_root_group_frobenius x δ 𝔇 l r ∈ 𝔭
def congruence_entry_bound : Prop := uniform_in_R fun _ _ R _ _ V x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ n P C K (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O
  (Ξ : Finset A) (η : ℝ) (N : ℕ), growth_bound_structure V x δ 𝔇 d φ κ n P C K → valuation_order_structure V x δ 𝔇 ev O → 0 ≤ P → 0 ≤ η →
  (∀ b ∈ Ξ, ev b 1 (aeval x 𝔇) ≠ 0 ∧ W.nonvanishing_up_to_scalar η (ev b 1 ∘ x)) → ∃ C' : ℝ, ∀ (k j q ρ : ℕ) (Λ : R →ₗ[ℂ] Fin ρ → ℂ)
    (E : Fin N → Submodule ℂ R), 0 < q → V k ≤ Submodule.span ℂ {r ∈ V k | integral_matrix x bounded_degree_at_power r} →
    (∀ r ∈ V k, Λ r = 0 → ∀ b ∈ Ξ, r ∈ O b j) → (∀ t, ∃ f : Fin ((q + 1) * ρ + 1) → R, (∀ i, f i ∈ V k) ∧
      ∀ a : _ → ℂ, ∑ i, a i • f i ∈ E t → a = 0) →
    ∃ F, smul_degree_class V x δ 𝔇 d n P (C' + k * (P + 1) + (k + j) * (P + (d + 1) * η) / q) k F ∧ (∀ b ∈ Ξ, F ∈ O b j) ∧ ∀ t, F ∉ E t
def main_condition_implication_analytic_functions_and_graded_rings_2 : Prop := E.determinant_action_invariance → sc_algebraic_structure_property → congruence_entry_bound
def fourier_decomposition_existence : Prop := uniform_in_R fun _ _ R _ _ V x δ 𝔇 d => ∀ N, ∃ C : ℝ, ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) n P B k F j,
  valuation_order_structure V x δ 𝔇 ev O → T.card ≤ N → 0 < n → 0 ≤ P → smul_degree_class V x δ 𝔇 d n P B k F → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∉ O b j) →
  ∃ G ∈ V (k + j * d), integral_matrix x combined_structural_conditions_analytic_coordinate_subalgebra G ∧ is_compatible_galois_descent_and_valuation_bounds x (C + B + j * P) (k + j * d) G ∧ (∀ b ∈ T, ev b 1 G ≠ 0) ∧
    ∀ y i, F ∈ O y (i + j) → G ∈ O y i
def schwarz_lemma_type_analytic_functions_and_graded_rings : Prop := ∀ (σ : Type) [Fintype σ] (S : Finset (σ → ℂ)) (Φ : MvPolynomial σ ℂ) (m r : ℕ), Φ ≠ 0 →
  (∀ a ∈ S, Φ ∈ RingHom.ker (eval a) ^ m) → Fintype.card σ * Φ.totalDegree < (r + 1) * m →
  ∃ Ψ : MvPolynomial σ ℂ, Ψ ≠ 0 ∧ Ψ.totalDegree ≤ r ∧ ∀ a ∈ S, eval a Ψ = 0
def homogeneous_vanishing_condition : Prop := uniform_in_R fun _ e R _ _ V x δ 𝔇 _ => ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) ν k, ∀ F ∈ V k,
  valuation_order_structure V x δ 𝔇 ev O → finite_generation_bound x Set.univ ν → 0 < k → F ≠ 0 → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∈ O b k) →
  ∃ j ≤ (e + 1) * ν, ∃ Ψ : MvPolynomial _ ℂ, Ψ ≠ 0 ∧ Ψ.IsHomogeneous j ∧ ∀ b ∈ T, ev b 1 (aeval x Ψ) = 0
def homogeneous_vanishing_implication : Prop := sc_algebraic_structure_property → schwarz_lemma_type_analytic_functions_and_graded_rings → homogeneous_vanishing_condition

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
