import Proofs.adic_etale_lift_conjecture
import Proofs.adic_over_ring_existence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : transcendental_witness p) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (s : CoefficientData) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l)
  (𝒜 : ∀ M, Set (refined_local_solution_data v C s M)) (Φ : ∀ {M} (a : refined_local_solution_data v C s M), (a.R →+* a.R) → sq_matrix s.N a.R)
def is_invariant_element : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), Lift a φ →
  ∃ g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def pure_shimura_bounds_composite_structure : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.near_frobenius_condition σ ∨ v.valuation_ring_contraction σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : sq_matrix s.N ℂ), multiplier_structure D D d α → a.is_pull_family x y E → b.is_pull_family x₁ (transpose_2 α y) E₁ → C.is_Galois_equivariant_pair σ y y' u →
    C.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 β y') u₁ → canonical_submodule_pair u u₁ α β → a.is_pull_family (σ'.comp x) y' E' → b.is_pull_family (σ'.comp x₁) (transpose_2 β y') E₁' →
    E₁ * le_pow_base_bound α = k * E → E₁' * le_pow_base_bound β = k.map σ * E'
def compatibility_lift_condition : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V) M, v.near_frobenius_condition σ → (∀ x, (σ' x : ℂ) = σ x) →
  ∀ a ∈ 𝒜 M, ∀ a' ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ b' ∈ 𝒜 M, ∀ (ι : b.R ≃+* a.R) (ι' : b'.R ≃+* a'.R),
  (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) → (∀ i, ι' (b'.t i) = a'.t i ∧ ∀ c, ι' (b'.A i c) = a'.A i c) →
  ∀ u₀ h_u_prime, (∀ x y E y' u, a.is_pull_family x y E → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) u₀ → ∃ E', b.is_pull_family ((σ'.comp x).comp ι.toRingHom) y' E') →
  (∀ x y E y' u, a'.is_pull_family x y E → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) h_u_prime → ∃ E', b'.is_pull_family ((σ'.comp x).comp ι'.toRingHom) y' E') →
  ∀ d α β x y E x' E' y₁ u u' E₁ E₁' (Γ : sq_matrix s.N ℂ), multiplier_structure D D d α → a.is_pull_family x y E → a'.is_pull_family x' (transpose_2 α y) E' → C.is_Galois_equivariant_pair σ y y₁ u →
    C.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 β y₁) u' → canonical_submodule_pair u u' α β → congruent_mod_n M (u M) u₀ → congruent_mod_n M (u' M) h_u_prime →
    b.is_pull_family ((σ'.comp x).comp ι.toRingHom) y₁ E₁ → b'.is_pull_family ((σ'.comp x').comp ι'.toRingHom) (transpose_2 β y₁) E₁' →
    E' * le_pow_base_bound α = Γ * E → E₁' * le_pow_base_bound β = Γ.map σ * E₁
structure main_structure_adic_valuation_splitting {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (tale_data_structure C s K N)) (c : vec_2 D.n ℝ) (δ : sq_matrix D.n ℚ) : Prop
    extends adic_lift_properties C s v H 𝒢 δ 𝒜 Φ where
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → multiplier_structure D D d α → a.is_pull_family x (transpose_2 α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  exists_gamma_beta_factorization : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → strict_weight_vanishing (Φ a φ) → Nat.Coprime d p → multiplier_structure D D d β → a.is_pull_family x (transpose_2 β c) E →
    ∃ γ ∈ D.tag_of 3, ∃ β', multiplier_structure D D d β' ∧ δ * map_int_to_rat γ.1 * β = β' * δ ∧ shift_le_x a a p φ (Φ a φ) (δ * map_int_to_rat γ.1) x (transpose_2 β c)
  inr : is_invariant_element v C s H 𝒜 Φ
  sg : pure_shimura_bounds_composite_structure v C s 𝒜
  compat_lift_cond : compatibility_lift_condition v C s 𝒜
  tg : approximation_germ_main 𝒜
  W_property_under_hypotheses : over_ring_existence 𝒜
def main_existence_statement_adic_valuation_splitting (S : zeta_measure_structure) : Prop := ∀ D c 𝔱, growth_param_conditions D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), s.L = H.L ∧ algebraic_group_decomposition.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ good_cover_properties (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : transcendental_witness p, (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, main_structure_adic_valuation_splitting v (S.C D) s H 𝒜 Φ 𝒢 c δ))

end almost_complex_lattice_automorphic.matrix_degree_bounded
