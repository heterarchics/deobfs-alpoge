import Proofs.frobenius_valuation_index

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open scoped Classical

variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ)
abbrev fixed_weight_structure (T : structure_equiv_lift) := T.R ≃ₐ[algebraic_closure_Q_in_C] T.R
abbrev root_system_parameters (T : structure_equiv_lift) := T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ
def OpSubgroupStructure (A : Subgroup T.G) : Prop := A ∈ T.Op ∧ A ≤ m.Γ ∧ (A.subgroupOf m.Γ).Normal
abbrev matrix_conjugate (g : T.G) (A : Subgroup T.G) : Subgroup T.G := A.comap (MulAut.conj g).toMonoidHom
structure special_point_condition (q : ℕ) (s : ℂˣ) (g : T.G) (Φ : fixed_weight_structure T) (x : T.X) (I : separating_model_data m) (τ : root_system_parameters T) : Prop where
  is_rat_of : bounded_spectrum_degree m V x I τ ∧ m.rational_point_def algebraic_closure_Q_in_C x
  pb : rho_structure s g Φ ∧ s • g • x = x
  fr : ∀ i, lifting_data_pade_approximation_main V (τ (Φ (m.z i))) ∧ ∀ j, theta_function_properties_trace_identities_and_valuation_bounds V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def function_definable (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a ^ q) < 1
def pushforward_x (σ : ℂ ≃+* ℂ) (Ψ : T.R ≃+* T.R) (A : Subgroup T.G) (x : T.X) : Prop :=
  T.approximation_property_teichmuller_lift_congruence σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧ (∀ f, Ψ f ∈ T.span_implies A ↔ f ∈ T.span_implies A) ∧ T.projector_pair_structure σ Ψ A x x
def p_adic_condition (τ : root_system_parameters T) (w : ValuationSubring T.Ω) : Prop :=
  m.height_bound_system V w ∧ ∀ f, lifting_data_pade_approximation_main V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ theta_function_properties_trace_identities_and_valuation_bounds V (τ f))
def is_pull_family (w : ValuationSubring T.Ω) (A : Subgroup T.G) (y : T.X) : Prop :=
  m.triplet_structure V y ∧ ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → V.valuation (T.ev y f) < 1
def PerfectoidData (Φ : fixed_weight_structure T) (A : Subgroup T.G) (y : T.X) : Prop := ∃ e ∈ m.B V A, V.valuation (T.ev y e) = 1 ∧ ∀ i, e * Φ (m.z i) ∈ m.B V A

namespace measurable_bounded_measurable_bounded_integrability
def primitive_root_conjugation : Prop := minimal_model_quantifier fun _ m V p => ∀ A, OpSubgroupStructure m A → ¬ p ∣ A.relIndex m.Γ → m.frame_structure_pade_approximation_main V A
def equivalence_under_conjugation_subgroup_valuation_equivalence : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) V p (g : T.G) A A', T.galois_invariance_graded_algebra_evaluation_complex → hypothesis_structure_nonzero_weights m V p → hypothesis_structure_nonzero_weights m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.frame_structure_pade_approximation_main V A →
  m'.frame_structure_pade_approximation_main V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.triplet_structure V (s • x)) ↔ ∃ s : ℂˣ, m'.triplet_structure V (s • g • x)) → m.matroid_isomorphism V m' g
def universal_equivalence_and_implication_subgroup_valuation_equivalence : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex), (∀ g, holds_for_all_large_primes_def fun _ V => m.matroid_isomorphism V m' g) ∧ ∀ x, m.rational_point_def algebraic_closure_Q_in_C x → holds_for_all_large_primes_def fun _ V => m.triplet_structure V x
def prime_valuation_condition_subgroup_valuation_equivalence : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex), T.galois_invariance_graded_algebra_evaluation_complex → holds_for_all_large_primes_def fun p V => hypothesis_structure_nonzero_weights m V p
end measurable_bounded_measurable_bounded_integrability

def compatibility_of_orbit_translations : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) A, A ∈ T.Op → (∀ (L : Type) [CommRing L] [IsDomain L] (a b : T.R →+* L) B, B ≤ m.Γ →
    (∀ f ∈ T.span_implies B, a f = b f) → ∃ γ ∈ B, ∀ f ∈ T.span_implies A, a f = b (T.ρ γ f)) ∧
  ∀ a : T.R →ₐ[algebraic_closure_Q_in_C] ℂ, (∃ c ∈ m.χ, a (m.monomial_two_var c) ≠ 0) → ∃ y, ∀ f ∈ T.span_implies A, a f = T.ev y f
def group_ring_decomposition : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) A, OpSubgroupStructure m A → ∀ c ∈ m.χ, ∃ (N l : ℕ) (d : Fin l → ℕ) (a b : Fin l → T.R),
  (∀ i, a i ∈ T.span_implies A ∧ b i ∈ T.span_implies A ∧ T.cyclic_vector_property_cartan_subalgebra_spectral (d i) (a i)) ∧ ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (b i) = if γ ∈ A then m.monomial_two_var c ^ N else 0
def invariant_element_integral_closure : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (E : Set T.R) f, E.Finite → (∀ γ ∈ m.Γ, (∀ e ∈ E, T.ρ γ e = e) → T.ρ γ f = f) →
  T.ι f ∈ morphism_data_spectral_diophantine_framework T ⊤ (.range m.z ∪ E)
def lie_bound_existence : Prop := minimal_model_quantifier fun T m V _ => ∀ A x I τ, A ∈ T.Op → A ≤ m.Γ → bounded_spectrum_degree m V x I τ → ∀ τ' : root_system_parameters T,
  (∀ f ∈ T.span_implies A, constantCoeff (τ' f) = T.ev x f) → (∀ b, τ' (m.z (I b)) = τ (m.z (I b))) → ∀ f ∈ T.span_implies A, τ' f = τ f
def coefficient_integrality_and_semilinear : Prop := minimal_model_quantifier fun T m V _ => ∀ x I τ, bounded_spectrum_degree m V x I τ → (m.rational_point_def algebraic_closure_Q_in_C x → ∀ f a, coeff a (τ f) ∈ algebraic_closure_Q_in_C) ∧
  ∀ σ Ψ, ∀ A ∈ T.Op, A ≤ m.Γ → T.approximation_property_teichmuller_lift_congruence σ Ψ → (∀ i, Ψ (m.z i) = m.z i) → T.projector_pair_structure σ Ψ A x x → ∀ f ∈ T.span_implies A,
    τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f)
def power_series_valuation_criterion_valuation_frobenius_approximation : Prop := ∀ (V : ValuationSubring ℂ) (r : ℕ) (F d : MvPowerSeries (Fin r) ℂ), d ≠ 0 → (∀ a, coeff a F ∈ algebraic_closure_Q_in_C ∧ coeff a d ∈ algebraic_closure_Q_in_C) →
  (∀ n, lifting_data_pade_approximation_main V (d * F ^ n)) → lifting_data_pade_approximation_main V F
def subgroup_homomorphism_uniqueness : Prop := minimal_model_quantifier fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.frame_structure_pade_approximation_main V A → (∀ x I τ, bounded_spectrum_degree m V x I τ → ∀ f ∈ m.B V A, lifting_data_pade_approximation_main V (τ f)) ∧
  ∀ (L : Type) [CommRing L] [IsDomain L] (𝔪 : Ideal L) (a b : m.B V A →+* L), 𝔪 ≠ ⊤ → (∀ f, f.1 ∈ m.A V ⊤ → a f = b f) →
    (∃ c ∈ m.χ, ∀ f, f.1 = m.monomial_two_var c → IsUnit (a f)) → (∀ f, a f - b f ∈ 𝔪) → a = b
def integral_basis_decomposition_valuation_frobenius_approximation : Prop := minimal_model_quantifier fun T m V _ => m.B V m.Γ = m.A V ⊤ ∧ ∀ A f, (f ∈ m.B V A ↔ f ∈ T.span_implies A ∧ IsIntegral (m.A V ⊤) f) ∧
  (f ∈ m.B V A → ∃ (N : ℕ) (u : ℕ → T.R), (∀ j, T.cyclic_vector_property_cartan_subalgebra_spectral j (u j) ∧ u j ∈ m.B V A) ∧ f = ∑ j ∈ Finset.range N, u j)
def existence_of_special_element_valuation_frobenius_approximation : Prop := minimal_model_quantifier fun _ m V _ => ∀ x I τ, bounded_spectrum_degree m V x I τ → ∃ w, p_adic_condition m V τ w
def operator_action_property : Prop := minimal_model_quantifier fun T m V _ => ∀ w, m.height_bound_system V w → ∀ A ∈ T.Op, ∀ y, m.triplet_structure V y → ∃ γ ∈ m.Γ, is_pull_family m V w A (γ • y)

def finite_set_extension_valuation_frobenius_approximation : Prop := minimal_model_quantifier fun T m V _ => ∀ x I τ, bounded_spectrum_degree m V x I τ → m.rational_point_def algebraic_closure_Q_in_C x → ∀ E : Finset T.R,
  (∀ f ∈ E, ∀ γ ∈ m.Γ, lifting_data_pade_approximation_main V (τ (T.ρ γ f))) → ∃ A, OpSubgroupStructure m A ∧ m.frame_structure_pade_approximation_main V A ∧ ∀ f ∈ E, f ∈ T.span_implies A
def product_ratio_condition : Prop := universal_property_at_level_3 fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ, compatible_family_truncated_gauge_approximation p r x s δ Φ φ →
  (∀ j l, (List.ofFn φ).prod (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) = (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) ^ p) → ∀ (t : ℂˣ) I τ,
    bounded_spectrum_degree m V (t • x) I τ → m.rational_point_def algebraic_closure_Q_in_C (t • x) → ∃ s' Φ', special_point_condition m V p s' (List.ofFn δ).prod Φ' (t • x) I τ

def uniformly_expressible_family : Prop := minimal_model_quantifier fun T m V p => ∀ s g Φ x I τ A, special_point_condition m V p s g Φ x I τ → OpSubgroupStructure m A →
  (∀ γ ∈ m.Γ, (∀ f ∈ T.span_implies A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) → m.frame_structure_pade_approximation_main V A
def uniform_bound_with_transfer (P : ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (_ : ValuationSubring ℂ) (_ : ℕ) (_ : ℂˣ) (_ : T.G) (_ : fixed_weight_structure T) (_ : root_system_parameters T)
    (_ : ℂ ≃+* ℂ) (_ : T.R ≃+* T.R), Subgroup T.G → Prop) : Prop := minimal_model_quantifier fun T m V p => ∀ (e : ℕ) s g Φ x I τ σ Ψ A,
  special_point_condition m V (p ^ e) s g Φ x I τ → function_definable V (p ^ e) σ → pushforward_x m σ Ψ A x → OpSubgroupStructure m A → m.frame_structure_pade_approximation_main V A → P T m V (p ^ e) s g Φ τ σ Ψ A
def valuation_membership_condition_valuation_frobenius_approximation : Prop := uniform_bound_with_transfer fun T m V q _ _ Φ τ _ Ψ A => (∀ f, Ψ f ∈ m.B V A ↔ f ∈ m.B V A) ∧ ∀ j, ∀ f ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral j f →
  lifting_data_pade_approximation_main V (τ (Φ (Ψ f))) ∧ ∀ i, theta_function_properties_trace_identities_and_valuation_bounds V (τ (m.z i ^ (q * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ q))
def subgroup_intersection_property : Prop := uniform_bound_with_transfer fun T m V _ _ g _ _ _ Ψ A => m.integrality_expansion V → ∀ γ ∈ m.Γ, ∃ d ∈ m.Γ ⊓ matrix_conjugate g m.Γ,
  d⁻¹ * γ ^ (fintype_index m m g).factorial ∈ A ∧ ∀ f ∈ T.span_implies A, Ψ (T.ρ d f) = T.ρ (g * d * g⁻¹) (Ψ f)
def integral_congruence_property : Prop := uniform_bound_with_transfer fun T m V q s g Φ τ σ Ψ A => ∀ w A' y y', p_adic_condition m V τ w → A' ≤ A ⊓ matrix_conjugate g A → is_pull_family m V w A' y → m.triplet_structure V (s • g • y) →
  PerfectoidData m V Φ A' y → T.projector_pair_structure σ Ψ A y y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev y f) - T.ev y f ^ q) < 1) →
    ∃ t : ℂˣ, m.congruent_mod_n V A (t • g • y) y'

variable {m} in
def good_dim (x : T.X) (I : separating_model_data m) (τ : root_system_parameters T) (F : fixed_weight_structure T) : Matrix (Fin T.n) (Fin T.n) ℂ := of fun b c =>
  coeff (.single c.succ 1) (τ (F (m.z (I b.succ)))) - T.ev x (m.z (I b.succ)) * coeff (.single c.succ 1) (τ (F (m.z (I 0))))
def compatible_embedding_structure (p : ℕ) (Φ : fixed_weight_structure T) (τ : root_system_parameters T) : Prop := ∀ i j a, coeff a (τ (Φ (m.z i) * m.z j ^ p - Φ (m.z j) * m.z i ^ p)) / p ∈ V
def nonsingular_matrix_diagonalization : Prop := minimal_model_quantifier fun T m V _ => ∀ x I τ v, bounded_spectrum_degree m V x I τ → T.ev x (m.z (I 0)) = 1 → structure_main_conditions m x v → ∃ P : Matrix _ _ ℂ, P.det ≠ 0 ∧
  ∀ s g F (l : Fin T.n → ℂ), rho_structure s g F → s • g • x = x → (∀ i f, v i (F f) = l i * v i f) → good_dim x I τ F * P = P * diagonal l
def prime_division_valuation : Prop := ∀ (V : ValuationSubring ℂ) (p : ℕ) (a : ℂ), p.Prime → V.valuation p < 1 → a ∈ algebraic_closure_Q_in_C → V.valuation a < 1 →
  (∀ σ, function_definable V 1 σ → σ a = a) → a / p ∈ V
def global_solution_property : Prop := ∀ (V : ValuationSubring ℂ) (p r : ℕ) (π : ℂ) (ψ : Fin r → MvPowerSeries (Fin r) ℂ) (S₀ : Fin r → ℂ)
  (𝒪 : Subring (MvPowerSeries (Fin r) ℂ)), p.Prime → V.valuation p < 1 → π ^ (p - 1) = -p →
  (∀ F, F ∈ 𝒪 ↔ lifting_data_pade_approximation_main V F ∧ ∀ a, coeff a F ∈ algebraic_closure_Q_in_C) → (∀ b, ψ b ∈ 𝒪 ∧ constantCoeff (ψ b) = 0 ∧ S₀ b ∈ V ∧ S₀ b ∈ algebraic_closure_Q_in_C ∧
    V.valuation (S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c) < 1) →
  V.valuation (of fun b c => coeff (.single c 1) (ψ b)).det = 1 → ∃ ε : 𝒪 →+* ℂ, (∀ F a, F.1 = C a → ε F = a) ∧
    (∀ F G : 𝒪, F.1 = subst (fun b => MvPowerSeries.X b ^ p + p • ψ b) G.1 → ε F = constantCoeff G.1) ∧ ∀ F, ε F ∈ algebraic_closure_Q_in_C →
      V.valuation ((ε F - constantCoeff F.1) / π - ∑ c, coeff (.single c 1) F.1 * S₀ c) < 1
def approximation_with_valuation_bound_valuation_frobenius_approximation : Prop := minimal_model_quantifier fun T m V p => ∀ s g Φ x I τ A (π : ℂ) (S₀ : Fin T.n → ℂ), special_point_condition m V p s g Φ x I τ → compatible_embedding_structure m V p Φ τ →
  T.ev x (m.z (I 0)) = 1 → V.valuation ((p : ℂ)⁻¹ • good_dim x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ → (∀ f ∈ m.B V A, lifting_data_pade_approximation_main V (τ f)) →
  π ^ (p - 1) = -p → (∀ b, S₀ b ∈ V ∧ S₀ b ∈ algebraic_closure_Q_in_C ∧ V.valuation (S₀ b ^ p - (((p : ℂ)⁻¹ • good_dim x I τ Φ) *ᵥ S₀) b) < 1) →
  ∃ y, (∃ a ∈ A, ∃ t : ℂˣ, t • g • y = a • x) ∧ m.rational_point_def algebraic_closure_Q_in_C y ∧ ∀ f ∈ T.span_implies A, lifting_data_pade_approximation_main V (τ f) →
    V.valuation ((T.ev y f - T.ev x f) / π - ∑ c : Fin T.n, coeff (.single c.succ 1) (τ f) * S₀ c) < 1
def matrix_valuation_comparison : Prop := minimal_model_quantifier fun T m V p => ∀ s g Φ x I τ A (π : ℂ) s' θ Θ σ, special_point_condition m V p s g Φ x I τ → compatible_embedding_structure m V p Φ τ → T.ev x (m.z (I 0)) = 1 →
  V.valuation ((p : ℂ)⁻¹ • good_dim x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ ⊓ matrix_conjugate θ m.Γ → (∀ f ∈ m.B V A, lifting_data_pade_approximation_main V (τ f)) → π ^ (p - 1) = -p →
  rho_structure s' θ Θ → s' • θ • x = x → (∀ i, lifting_data_pade_approximation_main V (τ (Θ (m.z i)))) → function_definable V 1 σ → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
  (∀ a ∈ A, ∃ t : ℂ, ∀ i, σ (T.ev (g⁻¹ • a • x) (m.z i)) = t * T.ev (θ • g⁻¹ • a • x) (m.z i)) →
    ∀ b c, V.valuation (good_dim x I τ Θ b c - if b = c then σ π / π else 0) < 1

def divisibility_at_point (Δ : Subgroup T.G) (x : T.X) (f : T.R) : Prop := ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → V.valuation (T.ev (t • η • x) f) < 1
def is_clearable_by_scaling (Δ : Subgroup T.G) (x : T.X) : Prop := ∀ a : m.A V ⊤, divisibility_at_point V Δ x a.1 → a ∈ m.closure_transfer_across_spans V ⊤
def nilpotent_triple_condition (f : T.R) : Prop := ∀ w, m.height_bound_system V w → w.valuation (T.ι f) < 1
def peirce_condition (Δ : Subgroup T.G) : Prop := ∀ η ∈ Δ, m.matroid_isomorphism V m η ∧ ∀ y I τ, bounded_spectrum_degree m V y I τ → ∀ i, lifting_data_pade_approximation_main V (τ (T.ρ η (m.z i)))
def main_implication_statement_valuation_frobenius_approximation : Prop := minimal_model_quantifier fun T m V _ => ∀ Δ x I τ, peirce_condition m V Δ → bounded_spectrum_degree m V x I τ → (∀ j, ∀ f ∈ m.B V ⊥, T.cyclic_vector_property_cartan_subalgebra_spectral j f →
  (∀ y I τ, bounded_spectrum_degree m V y I τ → lifting_data_pade_approximation_main V (τ f)) → divisibility_at_point V Δ x f → ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → is_clearable_by_scaling m V Δ x
def auxiliary_conditions_statement : Prop := minimal_model_quantifier fun T m V _ => (∀ f ∈ m.B V ⊥, nilpotent_triple_condition m V f → ∀ y, m.triplet_structure V y → V.valuation (T.ev y f) < 1) ∧
  ∀ Δ x, peirce_condition m V Δ → m.Γ ≤ Δ → m.triplet_structure V x → is_clearable_by_scaling m V Δ x → (∀ f ∈ m.B V ⊥, divisibility_at_point V Δ x f → nilpotent_triple_condition m V f) ∧
    (m.integrality_expansion V → m.rational_point_def algebraic_closure_Q_in_C x → ∀ Δ' : Subgroup T.G, Δ'.relIndex Δ ≠ 0 → ∀ f ∈ m.B V ⊥, ∀ f' ∈ m.B V ⊥,
      (∀ y I τ, bounded_spectrum_degree m V y I τ → m.rational_point_def algebraic_closure_Q_in_C y → lifting_data_pade_approximation_main V (τ f) ∧ lifting_data_pade_approximation_main V (τ f')) → divisibility_at_point V Δ' x (f * f') → nilpotent_triple_condition m V f ∨ nilpotent_triple_condition m V f')
structure lifting_condition_integrality_embedding_bounded (T T₁ : structure_equiv_lift) where
  l : T₁.X → T.X
  N : ℕ
  lam : Fin N → T.R →ₐ[algebraic_closure_Q_in_C] T₁.R
  s : Fin N → T₁.X → ℂ
  b : ℕ
  ev : 0 < b ∧ ∀ a j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T₁.cyclic_vector_property_cartan_subalgebra_spectral (b * j) (lam a f) ∧ ∀ y, T₁.ev y (lam a f) = s a y ^ j * T.ev (l y) f
  block_to_move_alt : ∀ y, ∃ a, s a y ≠ 0
def step_2_commutator_property : Prop := ∀ (T T₁ : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (m₁ : T₁.main_structure_graded_algebra_evaluation_complex) (L : lifting_condition_integrality_embedding_bounded T T₁), (holds_for_all_large_primes_def fun _ V => (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧
    ∀ y, m₁.triplet_structure V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.triplet_structure V (t • L.l y)) ∧
  ∀ V p x I τ a y (t : ℂˣ) (τ₁ : root_system_parameters T₁), hypothesis_structure_nonzero_weights m V p → bounded_spectrum_degree m V x I τ → t.1 = L.s a y → x = t • L.l y →
    (∀ f, constantCoeff (τ₁ f) = T₁.ev y f) → ∀ f c, coeff (.single c 1) (τ₁ (L.lam a f)) =
      ∑ b, coeff (.single b 1) (τ f) * coeff (.single c 1) (τ₁ (L.lam a (m.z (I b))))

def galois_fixing_property : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (E : Finset T.R), holds_for_all_large_primes_def fun _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.triplet_structure V x →
  m.rational_point_def k x → (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    ∀ f ∈ E, σ (T.ev x f) = T.ev x f
structure Ext {T' : structure_equiv_lift} (m' : T'.main_structure_graded_algebra_evaluation_complex) where
  x : T'.X ≃ T.X
  g : T'.G ≃* T.G
  r : T.R →ₐ[algebraic_closure_Q_in_C] T'.R
  κ : m'.κ ≃ m.κ
  n : T'.n = T.n
  act : ∀ y, (∀ t : ℂˣ, x (t • y) = t • x y) ∧ (∀ a, x (a • y) = g a • x y) ∧ ∀ f, T'.ev y (r f) = T.ev (x y) f
  product_height : (∀ i, m'.z i = r (m.z (κ i))) ∧ (∀ a, a ∈ m'.Γ ↔ g a ∈ m.Γ) ∧ (∀ c, c ∈ m'.χ ↔ c.mapDomain κ ∈ m.χ) ∧
    ∀ I, m'.J I = r (m.J fun b => κ (I (b.cast (congrArg (· + 1) n.symm))))
def ext_transfer_statement : Prop := ∀ (T T' : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (m' : T'.main_structure_graded_algebra_evaluation_complex) (e : Ext m m') V p, hypothesis_structure_nonzero_weights m V p → hypothesis_structure_nonzero_weights m' V p →
  (∀ y, m'.triplet_structure V y ↔ m.triplet_structure V (e.x y)) ∧ (m.integrality_expansion V → m'.integrality_expansion V) ∧ ∀ Δ, (peirce_condition m V Δ → peirce_condition m' V (Δ.comap e.g.toMonoidHom)) ∧
    ∀ y, is_clearable_by_scaling m V Δ (e.x y) → is_clearable_by_scaling m' V (Δ.comap e.g.toMonoidHom) y

end almost_complex_lattice_automorphic.valuation_frobenius_approximation
