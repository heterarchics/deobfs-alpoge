import Proofs.frobenius_valuation_index

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open matrix_degree_bounded (multiplier_structure Eqv toroidal_decomposition_data good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2)

def sc_reaches_class {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (p : ℕ) : Prop := (∀ β ∈ 𝓗, β⁻¹ ∈ 𝓗 ∧ (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧
  ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ Γ) ∧ ∃ S : Finset G, S.card ≤ p + 1 ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def transfer_principle_theta_series_lie_algebra : Prop := universal_property_at_level_3 fun T m _ V p _ _ _ _ r _ => T.galois_invariance_graded_algebra_evaluation_complex → m.integrality_expansion V → ∀ 𝓗, sc_reaches_class m.Γ 𝓗 p → ∀ δ ∈ 𝓗, ∀ (s : ℂˣ) x, s.1 ∈ algebraic_closure_Q_in_C →
  V.valuation (s.1 * p ^ T.k) = 1 → bounded_by_s_class m m V s δ x → (∃ Φ φ, polynomial_function_family p s δ Φ r r φ) ∧ ∀ N ≤ m.Γ, (N.subgroupOf m.Γ).Normal →
    ¬ p ∣ N.relIndex m.Γ → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ * β' ∈ m.Γ
def modular_bilinear_vanishing : Prop := ∀ (n p : ℕ) (κ B B' : sq_matrix n ℤ) (x : vec_2 n (ZMod p)), p.Prime → p ≠ 2 → κᵀ = κ →
  (∀ A ∈ ({B, B'} : Set (sq_matrix n ℤ)), congruent_mod_n (p ^ 2) (Aᵀ * κ * A) 0 ∧ ∃ u, u ≠ 0 ∧ A.map Int.cast = vecMulVec x u) → congruent_mod_n (p ^ 2) (Bᵀ * κ * B') 0
def isotropic_subspace_structure : Prop := ∀ (n p : ℕ) [Fact p.Prime] (κ : sq_matrix n (ZMod p)) (W : Submodule (ZMod p) (vec_2 n (ZMod p))), p ≠ 2 → κᵀ = κ →
  Module.finrank (ZMod p) W ≤ 3 → (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) → (∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → x ⬝ᵥ κ *ᵥ x = 0 →
    x ⬝ᵥ κ *ᵥ y = 0 → y ⬝ᵥ κ *ᵥ y = 0 → ∃ c : ZMod p, y = c • x) ∧ ∃ S : Finset (vec_2 n (ZMod p)), S.card ≤ p + 1 ∧
      ∀ y ∈ W, y ⬝ᵥ κ *ᵥ y = 0 → y ≠ 0 → ∃ x ∈ S, ∃ c : ZMod p, y = c • x
structure triangular_group_structure (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) where
  r : ℕ
  e : Module.Basis (Fin r × Fin 3) ℂ (vec_2 D.n ℂ)
  alg : ∀ i j, IsAlgebraic ℚ (e i j)
  tor : ∀ σ, e (σ, 1) ∈ cons_bit 𝔱
  wt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i
  ω : sq_matrix D.n ℤ
  a : Fin r → ℂ
  exists_commute : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ e i = a i.1 • e i
  J : Fin (good_dim D.L D.y₀) ↪ Fin r
  specialized_chart_implication : Complex.I • unit_conjugate D.y₀ = ∑ j, e (J j, 1)
def One (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) : Prop := growth_param_conditions D D.y₀ 𝔱 ∧ good_submodule_condition D.y₀ 𝔱 ⊤
def one_implies_rho : Prop := ∀ D 𝔱, One D 𝔱 → Nonempty (triangular_group_structure D 𝔱)
def ad_image_span_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M, 0 < M → 3 ∣ M → D.stewart_theorem_identity ⊤ D.y₀ → ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (int_vec_to_rat '' (D.tag_of M : Set (gl_int D.n)))
def triangular_group_structure.H {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} (ρ : triangular_group_structure D 𝔱) (V : ValuationSubring ℂ) (p M : ℕ) (σ : Fin ρ.r) : Set (sq_matrix D.n ℚ) :=
  {β | multiplier_structure D D p β ∧ Eqv p M β 1 ∧ Commute β (map_int_to_rat ρ.ω) ∧ (∀ i j, ((ρ.ω.map Int.cast - ρ.a σ • 1) * le_pow_base_bound β : sq_matrix D.n ℂ) i j ∈ V) ∧ ∃ i j, le_pow_base_bound β i j ∉ V}
def m_def_7 : Prop := ∀ D 𝔱 (ρ : triangular_group_structure D 𝔱) M, 0 < M → 3 ∣ M → D.stewart_theorem_identity ⊤ D.y₀ → holds_for_all_large_primes_def fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* sq_matrix D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.tag_of M, μ g = map_int_to_rat γ.1) → (∀ γ ∈ D.tag_of M, map_int_to_rat γ.1 ∈ Set.range μ) →
      sc_reaches_class Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → multiplier_structure D D d η → η * η' = 1 → Commute η (map_int_to_rat ρ.ω) →
    toroidal_decomposition_data ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def uniform_property_wrapper (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (_ : triangular_group_structure D 𝔱) (_ : ℕ) (T : structure_equiv_lift), arithmetic_data_structure_arithmetic_galois_representation_data T D → T.main_structure_graded_algebra_evaluation_complex → Prop) : Prop :=
  ∀ D 𝔱 ρ (C : D.galois_descent_data_approximation_admissibility) M T o m, One D 𝔱 → 0 < M → 3 ∣ M → Is o 1 C M m → P D 𝔱 ρ M T o m
def m_def_2 : Prop := uniform_property_wrapper fun _ _ _ _ _ _ m => holds_for_all_large_primes_def fun _ V => m.integrality_expansion V
def commutation_vanishing : Prop := uniform_property_wrapper fun D _ ρ _ T o m => ∃ x, o.pr x = D.y₀ ∧ m.rational_point_def algebraic_closure_Q_in_C x ∧ ∀ d f, T.cyclic_vector_property_cartan_subalgebra_spectral d f →
  (∀ g, Commute (o.mat g) (map_int_to_rat ρ.ω) → T.ev (g • x) f = 0) → f = 0
def torus_eigenvalue_factorization_condition : Prop := uniform_property_wrapper fun D 𝔱 ρ _ T o m => ∀ x, o.pr x = D.y₀ → ∃ v, structure_main_conditions m x v ∧ ∀ δ, (∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) →
  ∃ (s : ℂˣ) (l : Fin ρ.r → ℂ), (∀ σ, le_pow_base_bound (o.mat δ) *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0)) ∧ s.1 * (∏ j, l (ρ.J j)) ^ T.k = 1 ∧
    s • δ • x = x ∧ (∀ Φ, rho_structure s δ Φ → ∀ i f, v i (Φ f) = l (ρ.J (i.cast o.can.2)) * v i f) ∧
      ∀ δ', (∀ a ∈ 𝔱, o.mat δ' *ᵥ a = a) → Commute δ δ'
def m_def_11 : Prop := uniform_property_wrapper fun D 𝔱 ρ M T o m => ∃ (K : IntermediateField ℚ ℂ) (d : ℕ) (x : T.X), FiniteDimensional ℚ K ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ m.rational_point_def K x ∧ holds_for_all_large_primes_def fun p V => hypothesis_structure_nonzero_weights m V p ∧ m.integrality_expansion V ∧ m.triplet_structure V x ∧ (∀ σ, sc_reaches_class m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    ((∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1) → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), divisibility_structure r →
      (∀ j, toroidal_decomposition_data ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, compatible_family_truncated_gauge_approximation p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) = (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) ^ p)
def composite_implication_bilinear_form_shift_operator : Prop := uniform_good_prime_statement → cross_sum_definition → bounded_degree_integrality → finite_witness_existence_derivations_valuations_frobenius → extension_step_statement → transfer_principle_theta_series_lie_algebra → m_def_7 → m_def_2 → commutation_vanishing → torus_eigenvalue_factorization_condition → m_def_11

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
