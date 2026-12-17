import Proofs.tale_solvability_condition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix MvPolynomial NumberField

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (s : CoefficientData) (K : IntermediateField ℚ ℂ) (N : ℕ)
structure tale_data_structure where
  R : Type
  [ring : CommRing R]
  dom : IsDomain R
  o : 𝓞 K →+* R
  un : IsUnit (N : R)
  t : Fin s.m → R
  etale_and_subring : (eval₂Hom o t).Etale
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → vec_2 s.N R
  valuation_implies : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  global_lift_condition : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  i : Fin (C.r 3)
  f : Fin (C.r 3) → R
  Z_F_family : ∃ T ∈ C.𝒯 3, ∀ j ∈ T, IsUnit (f j)
  eta : ∃ h : Rˣ, h.1 ∈ Subring.closure (Set.range o ∪ Set.range f) ∧
    (Subring.closure (insert h⁻¹.1 (Set.range o ∪ Set.range f))).subtype.Etale
  is_pull_family : (R →+* ℂ) → vec_2 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  all : ∀ x, (∃ y E, is_pull_family x y E) ↔ ∀ a, x (o a) = (a : K)
  fr : ∀ x y E, is_pull_family x y E → y ∈ D.X ∧ Frame s y E ∧ (∀ j, x (f j) * C.θ 3 y i = C.θ 3 y j) ∧ ∀ y' E', is_pull_family x y' E' ↔
    ∃ γ ∈ D.tag_of 3, y' = multiplicative_action_instance γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  analytic_at_coefficient : ∀ x y E w, is_pull_family x y E → D.is_good_embedding_p_adic_galois_framework w → w 0 = y → ∃ (ξ : ℂ → R →+* ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), ξ 0 = x ∧ F 0 = E ∧
    ∀ᶠ z in nhds (0 : ℂ), is_pull_family (ξ z) (w z) (F z) ∧ (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
      ((ad s.L ℂ (∑ j, deriv (ξ · (t j)) z • fun c' => ξ z (A j c')) * F z) c k) z
attribute [instance] tale_data_structure.ring
variable {K N}
structure good_cover_properties (𝒢 : Set (tale_data_structure C s K N)) : Prop where
  fin : 𝒢.Finite ∧ FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K
  gen : ∀ y ∈ D.X, ∃ g ∈ 𝒢, ∃ x E, g.is_pull_family x y E
  block_to_move_alt : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : transcendental_witness p) y, has_good_index v C y → ∃ g ∈ 𝒢, ∃ x E, g.is_pull_family x y E ∧ ∀ r, x r ∈ v.V
  p_adic_main_theorem : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ (σ : ℂ ≃+* ℂ) d α β x x' y y' E E' F F' u u' (c : sq_matrix s.N ℂ), (∀ a ∈ K, σ a = a) → multiplier_structure D D d α →
    C.is_Galois_equivariant_pair σ y y' u → C.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 β y') u' → canonical_submodule_pair u u' α β → g.is_pull_family x y E → g'.is_pull_family x' (transpose_2 α y) E' →
    g.is_pull_family (σ.toRingHom.comp x) y' F → g'.is_pull_family (σ.toRingHom.comp x') (transpose_2 β y') F' → E' * le_pow_base_bound α = c * E → F' * le_pow_base_bound β = c.map σ * F
  int : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : transcendental_witness p), ∀ d ∈ admissible_moduli D.n p, ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ α x x' y E E' (c : sq_matrix s.N ℂ),
    multiplier_structure D D d α → g.is_pull_family x y E → g'.is_pull_family x' (transpose_2 α y) E' → (∀ r, x r ∈ v.V) → (∀ r, x' r ∈ v.V) → E' * le_pow_base_bound α = c * E → ∀ i j, c i j ∈ v.V
variable {p : ℕ} [Fact p.Prime] (v : transcendental_witness p) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l)
structure adic_lift_properties (𝒢 : Set (tale_data_structure C s K N)) (δ : sq_matrix D.n ℚ) (𝒜 : ∀ M, Set (refined_local_solution_data v C s M))
    (Φ : ∀ {M} (a : refined_local_solution_data v C s M), (a.R →+* a.R) → sq_matrix s.N a.R) : Prop extends coherent_family_structure v C s H δ 𝒜 Φ where
  neighborhood_property_conclusion : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.is_pull_family (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.is_pull_family ξ y' E' ↔ g.is_pull_family (v.V.subtype.comp (ξ.comp j)) y' E'
  cocycle_ray_open : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', total_variable_type a i f → total_variable_type b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (index_map_2 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = index_map_2 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = index_map_2
def main_conjecture_statement_adic_valuation_splitting (S : zeta_measure_structure) : Prop := ∀ D c 𝔱, growth_param_conditions D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), s.L = H.L ∧ algebraic_group_decomposition.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ good_cover_properties (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : transcendental_witness p, (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, adic_lift_properties (S.C D) s v H 𝒢 δ 𝒜 Φ))
def p_adic_group_card_bound : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun H c Λ => ∀ (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ) ν (s : Finset _), c < p → ϖ.1 = p →
  (∀ i, |H.wt i ⬝ᵥ ν| ≤ 1) → (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν = 1) → Set.encard {S : Set (sq_matrix _ ℚ_[p]) |
    ∃ k ∈ algebraic_group_decomposition.G H Λ (PadicInt.subring p), S = (k * H.nat_poly_bound_growth_bound_predicates ν ϖ * ·) '' algebraic_group_decomposition.G H Λ (PadicInt.subring p)} < (2 * p ^ s.card : ℕ)

end almost_complex_lattice_automorphic.matrix_degree_bounded
