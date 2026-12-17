import Proofs.weight_lattice_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic MvPolynomial

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p) {M : ℕ} (N : ℕ) (a a' : matrix_degree_bounded.refined_local_solution_data e.w C e.s M)
  (κ : sq_matrix D.n (contraction_like_map p)) {A : Type} [CommRing A] (j : e.W →+* A)
abbrev projection_pair_data := MvPolynomial (a.R ⊕ a'.R ⊕ Fin e.s.N × Fin e.s.N) e.W
def val (x : a.R →+* A) (x' : a'.R →+* A) (Γ : sq_matrix e.s.N A) (f : projection_pair_data e a a') : A :=
  eval₂ j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2)) f
def principal_element_conditions (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V) (Γ : sq_matrix e.s.N e.w.V) : Prop :=
  matrix_degree_bounded.multiplier_structure D D (p ^ (2 * N)) α ∧ p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p α) κ ∧ ∃ E E', a.is_pull_family x y E ∧ a'.is_pull_family x' (matrix_degree_bounded.transpose_2 α y) E' ∧
    (p : ℂ) ^ (2 * N) • (E' * matrix_degree_bounded.le_pow_base_bound α) = Γ.map e.w.V.subtype * E
def bounded_coefficient_condition_bounded_growth_radical (x : a.R →+* A) (x' : a'.R →+* A) (Γ : sq_matrix e.s.N A) : Prop :=
  ∀ f, (∀ α y ξ index_map_2 Γ', principal_element_conditions e N a a' κ α y ξ index_map_2 Γ' → val e a a' e.ι ξ index_map_2 Γ' f = 0) → val e a a' j x x' Γ f = 0
def weight_lattice_closure (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) : Prop := ∃ d β β' τ h, Nat.Coprime d p ∧ matrix_degree_bounded.multiplier_structure D D d β ∧ matrix_degree_bounded.multiplier_structure D D d β' ∧
  y = matrix_degree_bounded.transpose_2 β D.y₀ ∧ matrix_degree_bounded.toroidal_decomposition_data e.w e.𝔱 3 h τ ∧ matrix_degree_bounded.multiplier_structure D D (p ^ N) τ ∧ h ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie e.𝔱 : Set (vec_2 D.n ℝ))) ∧
  (∀ x, (∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) ∧ α * β = β' * (τ * e.δ ^ N)
def pairing_with_nu_definition (x : a.R →+* A) (x' : a'.R →+* A) (Γ : sq_matrix e.s.N A) : Prop := ∀ (i : ℕ) f, (∀ α y ξ index_map_2 Γ', weight_lattice_closure e N α y →
  principal_element_conditions e N a a' κ α y ξ index_map_2 Γ' → (p : e.w.V) ^ i ∣ val e a a' e.ι ξ index_map_2 Γ' f) → (p : A) ^ i ∣ val e a a' j x x' Γ f
def maximal_ideal_lift_condition (φ : A →+* A) : Prop := p_adic_complete_regular p A ∧ Lift p φ ∧ φ.comp j = j.comp e.sigma_on_W ∧ (Ideal.span {(p : A)}).IsMaximal
def e7_structure (x : a.R →+* A) : Prop := ∃ ξ y E, a.is_pull_family ξ y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w, e.ι w = ξ c ∧ x c = j w
def lift_compatibility_condition (φ : A →+* A) (x : a.R →+* A) (G : sq_matrix e.s.N A) : Prop := ∃ φ₀, matrix_degree_bounded.Lift a φ₀ ∧ is_eisenstein_conjugate p e.H (e.prod_pow_units a φ₀) φ x G
def iterate_map_multiply {n : ℕ} (φ : A →+* A) (G : sq_matrix n A) : ℕ → sq_matrix n A
  | 0 => 1
  | N + 1 => (iterate_map_multiply φ G N).map φ * G
def admissible_automorphism (Γ₀ : sq_matrix e.s.N A) : Prop := ∀ (F : Type) [Field F] [CharZero F] (f : A →+* F),
  ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring F), Γ₀.map f = (p : F) ^ N • g
def fixes_low_vectors {k : Type} [Field k] (ρ : A →+* LaurentSeries k) {R : Type} [CommRing R] (x : R →+* A) : Prop :=
  ∀ f, ρ (x f) ∈ (algebraMap (PowerSeries k) (LaurentSeries k)).range
def uniform_predicate_hypothesis (Q : ∀ {M : ℕ} (_ : matrix_degree_bounded.refined_local_solution_data e.w C e.s M) (O : Type) [CommRing O], (e.W →+* O) → (O →+* O) → Prop) : Prop :=
  ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ (O : Type) [CommRing O] j φ, maximal_ideal_lift_condition e j φ → Q a O j φ
structure main_inductive_structure_p_adic_valuation_galois_2 : Prop where
  existence_of_theta : uniform_predicate_hypothesis e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k) N x G G' Γ₀,
    Function.Surjective ρ → ρ p = 0 → e7_structure e a j x → fixes_low_vectors ρ x → lift_compatibility_condition e a φ x G → IsUnit (restricted_submatrix_determinant e.H e.μ G) →
    index_type_third_coproduct p e.H e.μ ⊤ G' → IsUnit (restricted_submatrix_determinant e.H e.μ G') → admissible_automorphism e N Γ₀ → commutes_with_all_tovs φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ unit_approximation_set D p 3, ∃ x' g G₂, fixes_low_vectors ρ x' ∧ Lie.is_good_transform e.H.L g ∧
      pairing_with_nu_definition e N a a' κ j x x' (g * (Γ₀.map (φ ^ N : O →+* O) * iterate_map_multiply φ G N)) ∧ lift_compatibility_condition e a' φ x' G₂ ∧
      commutes_with_all_tovs φ (G'.map (φ ^ N : O →+* O)) G₂ g
  teichm_ller_lift : uniform_predicate_hypothesis e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ unit_approximation_set D p 3, ∀ κ₂ ∈ unit_approximation_set D p 3,
    ∀ x₁ x₂ Γ (g : sq_matrix e.s.N O), lift_compatibility_condition e a φ x G → IsUnit (restricted_submatrix_determinant e.H e.μ G) → IsUnit g → pairing_with_nu_definition e N a a₁ κ₁ j x x₁ Γ →
      pairing_with_nu_definition e N a a₂ κ₂ j x x₂ (g * Γ) → pairing_with_nu_definition e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
  power_series_convergence_condition_holds : uniform_predicate_hypothesis e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ unit_approximation_set D p 3, ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → lift_compatibility_condition e a φ' x G → lift_compatibility_condition e a' φ' x' G' → IsUnit (restricted_submatrix_determinant e.H e.μ G) →
    commutes_with_all_tovs φ' G G' Γ → strict_weight_vanishing e.H e.μ Γ → pairing_with_nu_definition e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → pairing_with_nu_definition e N a a' κ (PowerSeries.C.comp j) x x' Γ
  alg : uniform_predicate_hypothesis e fun {M} a O _ j _ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ x x' Γ, bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ →
    (∀ i, IsAlgebraic ↥(x.range ⊔ j.range) (x' (a'.t i))) ∧ ∀ i i', IsAlgebraic ↥(x.range ⊔ j.range) (Γ i i')
  vanishing_set_closure : ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M), ∀ N κ ξ index_map_2 Γ, bounded_coefficient_condition_bounded_growth_radical e N a a' κ e.ι ξ index_map_2 Γ →
    ∃ α y, principal_element_conditions e N a a' κ α y ξ index_map_2 Γ
def extension_step_statement : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => main_inductive_structure_p_adic_valuation_galois_2 e

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
