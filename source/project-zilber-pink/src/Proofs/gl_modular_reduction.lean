import Proofs.weight_decomposition_proximity_2
import Proofs.modular_forms_vanishing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix NumberField
open L (parabolic_automorphism_structure left_mult_conjugation)
open frobenius_lift_framework (is_clearable_by_scaling)
open E (vector_field_and_frame_conditions valuation_det_bounds)
open lie_adjugation_intertwining (is_integer_matrix_integer_matrix_properties height_growth_structure circuit_element toroidal_decomposition_data paired_relation_structure orthogonal_idempotent_decomposition_spectral_decomposition_core closure_transfer_across_spans complex_analytic_bound scaled_integrality irreducible_set_property structure_lt_m scalar_congruence_on_submodule filtration_pair covering_by_dependence existence_large_set ad_invariant_submodule_filtration_weight_decomposition auxiliary_large_condition compatible_embedding_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula evaluation_norm_bound exists_good_decomposition_basis_existence_decomposition)
open W (irreducibility_and_nonzero theta_functoriality integrality_conditions_main embedding_data_automorphic_transfer_framework over_morphism_component_properties)

abbrev e7_structure := Nat.Primes
abbrev algebraic_group_decomposition (n : ℕ) := GL (Fin n) ℚ
section
variable {n : ℕ}
def shifted_finsupp_construction (l : ℕ) [Fact l.Prime] : algebraic_group_decomposition n →* degree_bound_transfer n l := GeneralLinearGroup.map (Rat.castHom ℚ_[l])
def parameterized_level_map : gl_int n →* algebraic_group_decomposition n := GeneralLinearGroup.map (Int.castRingHom ℚ)
def rho_commutes_with_smul {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) : degree_bound_transfer n l →* GL (Fin n) ℂ := GeneralLinearGroup.map v.κ
def matrix_int_cast {a b : Type} (R : Type) [CommRing R] (A : Matrix a b ℤ) : Matrix a b R := A.map Int.cast
def derivation_basis_structure (L : structure_alt_jac n) (a : vec_2 n ℂ) (u : ℂ) (g : sq_matrix n ℂ) : Prop := ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = u ^ i • y
end
def Q (D : data_bundle_almost_complex_lattice_automorphic) : Subgroup (algebraic_group_decomposition D.n) := G D.L ℚ ⊓ .closure {g | D.Hom D g.1}
def q_properties : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ g ∈ G D.L ℚ, (∀ l : e7_structure, shifted_finsupp_construction l g ∈ G D.L ℚ_[l]) ∧ (g ∈ Q D ↔ D.matroid_isomorphism D g.1) ∧
    ((∃ x ∈ D.X, integrality_conditions_main g.1 x ∈ D.X) → g ∈ Q D)) ∧
  (∀ (M : ℕ) g, 0 < M → ((∀ l : e7_structure, shift_le_out (p_adic_val l) ‖(M : ℚ_[l])‖⁻¹ (shifted_finsupp_construction l g)) ↔ is_clearable_by_scaling M g.1) ∧ (3 ∣ M →
    (g ∈ (D.tag_of M).map parameterized_level_map ↔ g ∈ Q D ∧ ∀ l : e7_structure, shifted_finsupp_construction l g ∈ bounded_kernel_set D.L (p_adic_val l) ‖(M : ℚ_[l])‖))) ∧
  ∀ (q : ℕ) α, D.Hom D α → q.Coprime 3 → frobenius_lift_framework.Eqv q 3 α 1 → ∃ g ∈ Q D, g.1 = α
def heat_kernel_expansion : Prop := ∀ D, irreducibility_and_nonzero D → ∀ (T : Finset e7_structure) (g : ∀ l : e7_structure, degree_bound_transfer D.n l) (M : ℕ), 0 < M → (∀ l ∈ T, g l ∈ unipotent_radical_subgroup D.L ℚ_[l]) →
  (∀ l ∉ T, g l = 1) → ∃ q ∈ Q D, ∀ l : e7_structure, (g l)⁻¹ * shifted_finsupp_construction l q ∈ bounded_kernel_set D.L (p_adic_val l) ‖(M : ℚ_[l])‖

structure local_data_structure_weight_decomposition_proximity (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (δ w : algebraic_group_decomposition D.n) where
  (K' P : ∀ l : e7_structure, Subgroup (degree_bound_transfer D.n l))
  t : ∀ l : e7_structure, degree_bound_transfer D.n l
  e : ∀ l : e7_structure, sq_matrix D.n ℚ_[l]
  (I J : e7_structure → ℕ)
  T : Finset e7_structure
  pos : irreducibility_and_nonzero D ∧ 0 < M ∧ 3 ∣ M ∧ ∀ l, l ∈ T ↔ l.1 ∣ M
  lo : ∀ l, covering_condition_weight_decomposition_proximity D.L (K' l) (P l) (shifted_finsupp_construction l δ) (shifted_finsupp_construction l w) (t l) (e l) (M.factorization l) (I l) (J l)
  q0 : ∃ q ∈ Q D, ∀ l, (t l)⁻¹ * shifted_finsupp_construction l q ∈ K' l
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {δ w : algebraic_group_decomposition D.n} (g : local_data_structure_weight_decomposition_proximity D M δ w)
def local_data_structure_weight_decomposition_proximity.Γ : Subgroup (gl_int D.n) := D.tag_of 3 ⊓ ⨅ l, (g.K' l).comap ((shifted_finsupp_construction l).comp parameterized_level_map)
def local_data_structure_weight_decomposition_proximity.pure_shimura_bounds_composite_structure : Set (algebraic_group_decomposition D.n) := {q | q ∈ Q D ∧ ∀ l, ∃ k ∈ g.P l, (k * g.t l)⁻¹ * shifted_finsupp_construction l q ∈ g.K' l}
def local_data_structure_weight_decomposition_proximity.good_element_structure_valuation_integral_closure_convergence (R : Finset (algebraic_group_decomposition D.n)) : Prop := ↑R ⊆ g.pure_shimura_bounds_composite_structure ∧ ∀ q ∈ R, ∀ q' ∈ R, (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧
  (shifted_finsupp_construction l q')⁻¹ * d * shifted_finsupp_construction l q ∈ base_case_prop D.L l) → q = q'
end
def main_covering_bound_weight_decomposition_proximity : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M δ w (g : local_data_structure_weight_decomposition_proximity D M δ w), filtration_pair D g.Γ M ∧ (∀ q ∈ g.pure_shimura_bounds_composite_structure, is_clearable_by_scaling M q.1) ∧ ∃ R R' : Finset (algebraic_group_decomposition D.n),
  R' ⊆ R ∧ ↑R ⊆ g.pure_shimura_bounds_composite_structure ∧ R.card ≤ 2 * M ^ (3 * D.n ^ 2) ∧ (∀ q ∈ g.pure_shimura_bounds_composite_structure, ∃ q' ∈ R, q'⁻¹ * q ∈ g.Γ.map parameterized_level_map) ∧ g.good_element_structure_valuation_integral_closure_convergence R' ∧
    R'.card = ∏ l ∈ g.T, g.J l
def orbit_covering_bound : Prop := ∀ n, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : algebraic_group_decomposition D.n × algebraic_group_decomposition D.n → Set (algebraic_group_decomposition D.n)), D.n ≤ n →
  embedding_data_automorphic_transfer_framework D 3 k z Δ → filtration_pair D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ is_clearable_by_scaling N a.1) ∧
                                                ∀ γ ∈ (D.tag_of 3).map parameterized_level_map, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (algebraic_group_decomposition D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map parameterized_level_map) →
  covering_by_dependence D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, integrality_conditions_main δ.1.1 x = x ∧ integrality_conditions_main δ.2.1 x = x ∧ y = integrality_conditions_main g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def specialized_covering_bound : Prop := ∀ n, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : local_data_structure_weight_decomposition_proximity D M δ w), D.n ≤ n → embedding_data_automorphic_transfer_framework D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ is_clearable_by_scaling N a.1 ∧ integrality_conditions_main a.1 x = x) →
  covering_by_dependence D g.Γ {y | ∃ q ∈ g.pure_shimura_bounds_composite_structure, y = integrality_conditions_main q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)

structure transfer_data_structure_weight_decomposition_proximity (D D₁ : data_bundle_almost_complex_lattice_automorphic) (F : vector_field_and_frame_conditions) (ε : sq_matrix D.n ℂ) (q : ℕ) where
  ι : Matrix (Fin D₁.n) (Fin D.n) ℤ
  J : Matrix (Fin D₁.n) (Fin D.n) ℂ
  J' : Matrix (Fin D.n) (Fin D₁.n) ℂ
  m : ℕ
  O : Fin m → sq_matrix D₁.n ℤ
  X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ
  s : Finset (ℂ ≃+* ℂ)
  quarter_min : irreducibility_and_nonzero D₁ ∧ 0 < q ∧ theta_functoriality D D₁ (matrix_int_cast ℚ ι) 1 q ∧ (transpose_relation D₁.L ℤ).det ∣ q ∧ ∀ ω ∈ W.commutant_of_lie_element D, ∃ ω' ∈ W.commutant_of_lie_element D₁, matrix_int_cast ℚ ι * ω = ω' * matrix_int_cast ℚ ι
  one : ∑ i, O i * ι * X i = 1 ∧ ∀ i, E.commutant_of_lie_element D₁ ⊤ (O i)
  pair_element : J' * J = ε ∧ J * ε = J ∧ ε * J' = J' ∧ J * J' * matrix_int_cast ℂ ι = J ∧ J * J' ∈ exists_commute D₁.L ℂ ∧ (∀ ω ∈ exists_commute D₁.L ℂ, ∃ z : ℂ, ω * J = z • J) ∧
    ∀ a, ad D₁.L ℂ (J *ᵥ a) = J * ad D.L ℂ a * J'
  rat : matrix_entries_in_field_weight_decomposition_proximity F J ∧ matrix_entries_in_field_weight_decomposition_proximity F J' ∧ is_integer_matrix_shimura_heights_and_zariski_topology q J ∧ is_integer_matrix_shimura_heights_and_zariski_topology q J' ∧ (∀ σ : ℂ ≃+* ℂ, (¬ is_vanishing_on_set F σ (.refl ℂ) → J' * J.map σ = 0) ∧ ∃! τ, τ ∈ s ∧ is_vanishing_on_set F σ τ) ∧
    ∑ σ ∈ s, (J * J').map σ = 1
def structure_morphism_data (F : vector_field_and_frame_conditions) : Prop := FiniteDimensional ℚ F ∧ ∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z
def transfer_existence_weight_decomposition_proximity : Prop := ∀ D, irreducibility_and_nonzero D → ∀ f, ∃ c : ℕ, ∀ (F : vector_field_and_frame_conditions) [NumberField F] (ε : sq_matrix D.n ℂ), structure_morphism_data F → Module.finrank ℚ F ≤ f → matrix_entries_in_field_weight_decomposition_proximity F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ exists_commute D.L ℂ → (∀ ω ∈ exists_commute D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)
section
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)
def transfer_data_structure_weight_decomposition_proximity.ext (R : Type) [CommRing R] (k : sq_matrix D.n R) : sq_matrix D₁.n R := ∑ i, matrix_int_cast R (b.O i * b.ι) * k * matrix_int_cast R (b.X i)
def transfer_data_structure_weight_decomposition_proximity.p_adic_field_data (A : algebraic_group_decomposition D₁.n) (A₀ : sq_matrix D.n ℂ) : Prop := A ∈ G D₁.L ℚ ∧ b.J' * map_ofReal_formula A.1 = A₀ * b.J'
def transfer_data_structure_weight_decomposition_proximity.transpose_2 (R : Finset (algebraic_group_decomposition D₁.n)) : Finset (compatible_embedding_structure D D₁) := R.image fun a => a⁻¹.1 * matrix_int_cast ℚ b.ι
structure transfer_data_structure_weight_decomposition_proximity.germ_data_structure {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) (L : vector_field_and_frame_conditions) (e₀ : sq_matrix D.n ℂ) (h₀ x₀ : vec_2 D.n ℂ) (e₁ e : sq_matrix D₁.n ℚ_[l])
    (h h' x : vec_2 D₁.n ℚ_[l]) : Prop where
  on : b.J' * e₁.map v.κ = b.J' ∧ b.J' * e.map v.κ = e₀ * b.J' ∧ b.J' *ᵥ (v.κ ∘ h) = h₀ ∧ b.J' *ᵥ (v.κ ∘ x) = x₀
  off : ∀ σ : ℂ ≃+* ℂ, (¬ ∃ ρ, v.direct_sum_decomposition ρ ∧ is_vanishing_on_set F σ ρ) → b.J'.map σ * e₁.map v.κ = 0 ∧
    (is_vanishing_on_set L σ (.refl ℂ) → b.J'.map σ *ᵥ (v.κ ∘ h') = h₀) ∧ (b.J'.map σ *ᵥ (v.κ ∘ h') = 0 ∨
      ∃ ρ, v.direct_sum_decomposition ρ ∧ is_vanishing_on_set (L ⊓ F) σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h') = ρ ∘ h₀)
end
def uniform_bound_with_transfer (P : ∀ {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ}, transfer_data_structure_weight_decomposition_proximity D D₁ F ε q → Prop) : Prop :=
  ∀ D D₁ F ε q (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q), ε ∈ exists_commute D.L ℂ → P b
def algebra_extension_step : Prop := uniform_bound_with_transfer fun {D D₁ F ε _} b => (∀ (K : Type) [Field K] (κ : K →+* ℂ), ∃ Φ : G D.L K →* G D₁.L K, ∀ k,
    (Φ k).1.1 = b.ext K k.1.1 ∧ (Φ k).1.1 * matrix_int_cast K b.ι = matrix_int_cast K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ) ∧
  (∀ A₀ ∈ G D.L ℂ, matrix_entries_in_field_weight_decomposition_proximity F A₀.1 → ∃ A, b.p_adic_field_data A A₀.1) ∧ ∀ (σ : ℂ ≃+* ℂ), ∀ k ∈ G D₁.L ℂ, ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ

structure monotone_predicate_le (D D' : data_bundle_almost_complex_lattice_automorphic) where
  (y x x' : vec_2 D.n ℝ)
  (U 𝔱 hecke_witness : nat_le_mul_class D.n)
  t : vec_2 D.n ℤ
  U' : nat_le_mul_class D'.n
  β : compatible_embedding_structure D D'
  e : sq_matrix D.n ℂ
  e' : sq_matrix D'.n ℂ
  ψ : Matrix (Fin D'.n) (Fin D.n) ℂ
  (p p' N : ℕ)
  F : vector_field_and_frame_conditions
structure braid_structure {D D' : data_bundle_almost_complex_lattice_automorphic} (i : monotone_predicate_le D D') (c q : ℕ) where
  (δ δ' : sq_matrix D.n ℚ)
  R : weight_space_structure D.L (cons_bit i.𝔱)
  R' : weight_space_structure D.L (cons_bit i.hecke_witness)
  (L L' : vector_field_and_frame_conditions)
  ε : sq_matrix D.n ℂ
  μ : vec_2 D.n ℂ
  w : GL (Fin D.n) ℂ
  u : ℂ
  hy : irreducibility_and_nonzero D ∧ D.stewart_theorem_identity i.U i.y ∧ paired_relation_structure i.ψ i.U i.U' i.β i.e i.e' ∧ i.p.Prime ∧ i.p'.Prime ∧ (i.p * i.p').Coprime 3 ∧
    i.p * i.p' ∣ q ∧ irreducible_set_property D i.F i.e i.hecke_witness ∧ IsLeast {N | scaled_integrality i.ψ (i.p * i.p') N} i.N
  scaling_factor_existence : triangular_group_structure i.x δ R L q ∧ triangular_group_structure i.x' δ' R' L' q ∧ Module.finrank ℚ ↥(L ⊔ L') ≤ c
  determinant_nat_abs : decomposition_data_weight_decomposition_proximity D i.U i.𝔱 i.t i.e ε μ w q ∧ complex_analytic_bound D i.U i.t ≤ i.hecke_witness ∧ analytic_path_structure D.L D'.L i.e i.e' i.ψ ∧ R.bounded_by_s_class i.e ∧ R'.bounded_by_s_class i.e ∧ is_integer_matrix_shimura_heights_and_zariski_topology q i.e
  pd : ∀ v : Val ℂ, v.ν (i.p * i.p') = 1 → subspace_data_structure D'.L R v R' c (v.ν q)⁻¹ i.e i.e' i.ψ
  fl : structure_morphism_data i.F ∧ (∀ z ∈ L, star z = z → z ∈ i.F) ∧ matrix_entries_in_field_weight_decomposition_proximity (L ⊓ i.F) i.e ∧ matrix_entries_in_field_weight_decomposition_proximity (L ⊓ i.F) ε ∧ matrix_entries_in_field_weight_decomposition_proximity (L ⊓ i.F) i.ψ ∧
    (∀ (l : e7_structure) (v : transcendental_witness l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧ ∀ σ, v.direct_sum_decomposition σ → ∃ τ ∈ s, is_vanishing_on_set i.F σ τ) ∧
    ∃ (_ : NumberField i.F) (_ : NumberField ↥(L ⊔ i.F)), (discr i.F).natAbs + (discr ↥(L ⊔ i.F)).natAbs ≤ q
  un : u ∈ L ∧ u * star u = 1 ∧ IsIntegral ℤ (q * u) ∧ ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1
def existence_of_main_setup : Prop := ∀ D D' : data_bundle_almost_complex_lattice_automorphic, irreducibility_and_nonzero D → ∃ c₀, ∀ c, c₀ ≤ c → ∀ f, ∃ n C : ℕ, ∀ P : Polynomial ℚ, ∃ (K : vector_field_and_frame_conditions) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → toroidal_decomposition_data D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' hecke_witness δ' N, height_growth_structure D y U t B → valuation_det_bounds D' U' y' →
      (∃ N ≤ B, D'.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D' U') N) → paired_relation_structure ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → orthogonal_idempotent_decomposition_spectral_decomposition_core ψ p E δ →
      toroidal_decomposition_data D y U t E x' hecke_witness δ' → orthogonal_idempotent_decomposition_spectral_decomposition_core ψ p' E δ' → irreducible_set_property D K e hecke_witness → IsLeast {N | scaled_integrality ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (braid_structure ⟨y, x, x', U, 𝔱, hecke_witness, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
section
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q : ℕ}
structure auxiliary_data_weight_decomposition_proximity (s : braid_structure i c q) where
  (h x E F hw : vec_2 D.n ℂ)
  B : Prop
  𝓛 : Finset e7_structure
  a : e7_structure → ℕ
  v : ∀ l : e7_structure, transcendental_witness l
  r : e7_structure → ℝ
  top_level_sigma_equals_base : auxiliary_element_data s.R (cons_bit i.hecke_witness) c i.e s.μ h x E F hw B
  pl : ∀ l ∈ 𝓛, ¬ l.1 ∣ i.p * i.p' ∧ 0 < a l ∧ l.1 ^ a l ∣ i.N ∧ 0 < r l ∧ r l * l.1 ^ (2 * a l - 2) < 1 ∧
    r l ^ c ^ 3 * l.1 ^ a l ≤ 1 ∧ shift_le_x D.L (v l).toVal (cons_bit i.𝔱) c i.e i.ψ h hw (r l)
def auxiliary_data_weight_decomposition_proximity.N {s : braid_structure i c q} (τ : auxiliary_data_weight_decomposition_proximity s) : ℕ := ∏ l ∈ τ.𝓛, l.1 ^ τ.a l
structure approximation_data_weight_decomposition_proximity {s : braid_structure i c q} (τ : auxiliary_data_weight_decomposition_proximity s) (c₁ C C' q₁ : ℕ) where
  D₁ : data_bundle_almost_complex_lattice_automorphic
  b : transfer_data_structure_weight_decomposition_proximity D D₁ i.F s.ε q₁
  M : ℕ
  (δ w : algebraic_group_decomposition D₁.n)
  g : local_data_structure_weight_decomposition_proximity D₁ M δ w
  d : ∀ l ∈ τ.𝓛, bounded_valuation_data D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (shifted_finsupp_construction l δ) (shifted_finsupp_construction l w) (g.t l)
  num : q ∣ q₁ ∧ D₁.n + c ≤ c₁ ∧ Module.finrank ℚ i.F ≤ c₁ ∧ M.Coprime (i.p * i.p') ∧ M ∣ q₁ ^ C' * τ.N ^ 2
  downward_map : δ ≠ 1 ∧ b.p_adic_field_data w s.w.1 ∧ ∀ a ∈ [δ, w], a ∈ Q D₁ ∧ is_clearable_by_scaling q₁ a.1 ∧ integrality_conditions_main a.1 (integrality_conditions_main (matrix_int_cast ℚ b.ι) i.x) = integrality_conditions_main (matrix_int_cast ℚ b.ι) i.x
  on : ∀ l (m : l ∈ τ.𝓛), l ∈ g.T ∧ g.K' l = (d l m).K' ∧ g.P l = (d l m).P C ∧ g.e l = (d l m).e ∧
    g.I l * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * g.J l ∧ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 ∧
    b.germ_data_structure (τ.v l) s.L i.e τ.h τ.x (d l m).e₁ (d l m).e (d l m).h (d l m).h' (d l m).x
  off : ∀ l ∉ τ.𝓛, g.K' l = base_case_prop D₁.L l ∧ g.P l = bounded_kernel_set D₁.L (p_adic_val l) (l.1 ^ (3 * M.factorization l))⁻¹ ∧ g.e l = 0 ∧ g.I l = 1 ∧ g.J l = 1
end
def uniform_existence (P : ℕ → ∀ {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q : ℕ}, braid_structure i c q → Prop) : Prop := ∀ D D' : data_bundle_almost_complex_lattice_automorphic, ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (i : monotone_predicate_le D D') q (s : braid_structure i c q), P C s
def N_bound_property : Prop := uniform_existence fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : auxiliary_data_weight_decomposition_proximity s, i.N ≤ (q * τ.N) ^ C
def transfer_bounded_covering : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : data_bundle_almost_complex_lattice_automorphic) (i : monotone_predicate_le D D') c q q₁ (s : braid_structure i c q) (τ : auxiliary_data_weight_decomposition_proximity s) (b : transfer_data_structure_weight_decomposition_proximity D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (transpose_relation D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.p_adic_field_data w s.w.1 → b.p_adic_field_data δ δ₀ → derivation_basis_structure D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).direct_sum_decomposition ρ → is_vanishing_on_set i.F ρ (.refl ℂ) → is_vanishing_on_set s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : bounded_valuation_data D₁.L l c₁ (τ.a l) β τ.B (shifted_finsupp_construction l δ) (shifted_finsupp_construction l w) t₀), d.t₀ = t₀ ∧ b.germ_data_structure (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def global_element_property : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : data_bundle_almost_complex_lattice_automorphic) (i : monotone_predicate_le D D') c q q₁ (s : braid_structure i c q) (τ : auxiliary_data_weight_decomposition_proximity s) (b : transfer_data_structure_weight_decomposition_proximity D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).direct_sum_decomposition ρ → is_vanishing_on_set i.F ρ (.refl ℂ) → is_vanishing_on_set s.L ρ (.refl ℂ)) →
  ∃ (δ w t : algebraic_group_decomposition D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.p_adic_field_data w s.w.1 ∧ b.p_adic_field_data δ δ₀ ∧ derivation_basis_structure D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ is_clearable_by_scaling (q₁ ^ C) a.1 ∧ integrality_conditions_main a.1 (integrality_conditions_main (matrix_int_cast ℚ b.ι) i.x) = integrality_conditions_main (matrix_int_cast ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ monotone_sub {δ.1, w.1} ∧
    ∀ l : e7_structure, (l.1 ∣ i.p * i.p' → shift_le_out (p_adic_val l) 1 (shifted_finsupp_construction l t)) ∧ (l ∉ τ.𝓛 → shift_le_out (p_adic_val l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (shifted_finsupp_construction l t)) ∧ (l ∈ τ.𝓛 →
      shift_le_out (p_adic_val l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (shifted_finsupp_construction l t) ∧ ∀ β t₀ (d : bounded_valuation_data D₁.L l c₁ (τ.a l) β τ.B (shifted_finsupp_construction l δ) (shifted_finsupp_construction l w) t₀),
        b.germ_data_structure (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → shift_le_out (p_adic_val l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * shifted_finsupp_construction l t))
def approximation_existence_weight_decomposition_proximity : Prop := ∀ D D' : data_bundle_almost_complex_lattice_automorphic, ∀ c f, ∃ c₁ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ (i : monotone_predicate_le D D') q (s : braid_structure i c q) (τ : auxiliary_data_weight_decomposition_proximity s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : auxiliary_data_weight_decomposition_proximity s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (approximation_data_weight_decomposition_proximity τ' c₁ C C' q₁)
def simplified_uniform_bound (P : ℕ → ∀ {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s} {c₁ C C' q₁ : ℕ}, approximation_data_weight_decomposition_proximity τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, ∃ C₀, ∀ C C', C₀ ≤ C → ∃ k, ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (i : monotone_predicate_le D D') q (s : braid_structure i c q) (τ : auxiliary_data_weight_decomposition_proximity s) q₁ (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁), P k κ
end almost_complex_lattice_automorphic.weight_decomposition_proximity
