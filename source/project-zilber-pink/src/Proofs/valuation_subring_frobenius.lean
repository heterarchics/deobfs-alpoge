import Proofs.arithmetic_galois_repr

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

section
variable {Ω : Type} [Field Ω] (K L : Subfield Ω) (w : ValuationSubring Ω)
def filtered_ring_structure_witt_verschiebung_filtration (N : ℕ) : Prop := K ≤ L ∧ ∃ b : Fin N → Ω, ∀ y ∈ L, y ∈ Submodule.span K (Set.range b)
def valuation_subring (π : Ω) : Prop := π ∈ K ∧ π ≠ 0 ∧ w.valuation π < 1 ∧ (∀ a ∈ K, w.valuation a < 1 → w.valuation a ≤ w.valuation π) ∧
  ∀ y, ∃ j : ℕ, π ^ j * y ∈ w
def is_good_basis {f : ℕ} (x : Fin f → Ω) : Prop := (∀ i, x i ∈ L ∧ x i ∈ w) ∧ ∀ c : Fin f → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) →
  w.valuation (∑ i, c i * x i) < 1 → ∀ i, w.valuation (c i) < 1
def p_condition (p : ℕ) (π : Ω) {ι : Type} (t : ι → Ω) : Prop := (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
  (∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y ^ p - a) < 1) ∧ ∃ b, ∀ a ∈ K, 1 ≤ w.valuation (t b - a)
end
def jet_extension_local : Prop := ∀ (Ω : Type) [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) y, (∀ i, P.coeff i ∈ S ∧
  P.coeff i ∈ w) → (∃ i, w.valuation (P.coeff i) = 1) → P.eval y = 0 → y ∈ w → ∃ s ∈ Subring.closure (insert y (S : Set Ω)),
    w.valuation s = 1 ∧ ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O
def complex_factorization : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) N, filtered_ring_structure_witt_verschiebung_filtration K L N → ∀ (r : ℕ) (w : Fin r → ValuationSubring Ω)
  (f : Fin r → ℕ) (x : ∀ i, Fin (f i) → Ω), (∀ i j, ∀ a ∈ K, a ∈ w i → a ∈ w j) →
  (∀ i j, (∀ y ∈ L, y ∈ w i ↔ y ∈ w j) → i = j) → (∀ i, is_good_basis K L (w i) (x i)) → ∑ i, f i ≤ N
def refinement_generator_step : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π N, filtered_ring_structure_witt_verschiebung_filtration K L N → valuation_subring K w π → ∀ θ : Ω →+ Ω,
  (∀ a ∈ L, ∀ b ∈ L, a ∈ w → b ∈ w → θ (a * b) - a * θ b - b * θ a ∈ w) → (∀ a ∈ K, a ∈ w → θ a ∈ w) →
    ∃ C : ℕ, ∀ y ∈ L, y ∈ w → π ^ C * θ y ∈ w
def nonarchimedean_approximation : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π (p : ℕ), p.Prime → filtered_ring_structure_witt_verschiebung_filtration K L (p + 1) → valuation_subring K w π →
  w.valuation p < 1 → ∀ (r : ℕ) (D : Fin r → Derivation ℤ Ω Ω) (t : Fin r → Ω), (∀ i, D i π = 0 ∧ t i ∈ L ∧ t i ∈ w ∧
    ∀ a ∈ K, a ∈ w → D i a ∈ w) → w.valuation (p * (of fun i b => D i (t b)).det) ≤ 1 ∧
  (w.valuation (p * (of fun i b => D i (t b)).det) = 1 → p_condition K L w p π t ∧ ∀ P : MvPolynomial (Fin r) ℤ,
    w.valuation (MvPolynomial.aeval t P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)

variable {T : structure_equiv_lift} (m m' : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ)
abbrev separating_model_data := Fin (T.n + 1) → m.κ
abbrev analytic_path_structure (T : structure_equiv_lift) (R : Type) := MvPowerSeries (Fin (T.n + 1)) R
def hypothesis_structure_nonzero_weights (p : ℕ) : Prop := p.Prime ∧ ∃ K π s, m.filtration_submodule_set K ∧ m.good_function_structure_probabilistic_independence_bounds V K π s p
def h_lift_zmod (c : m.κ →₀ ℕ) (I : separating_model_data m) : T.R := m.monomial_two_var c * (m.z (I 0) * m.J I)
def tau_condition (x : T.X) (I : separating_model_data m) (τ : T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ) : Prop :=
  (∀ f, constantCoeff (τ f) = T.ev x f) ∧ ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b
def lifting_data_pade_approximation_main {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, coeff a F ∈ V
def theta_function_properties_trace_identities_and_valuation_bounds {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, V.valuation (coeff a F) < 1
def bounded_spectrum_degree (x : T.X) (I : separating_model_data m) (τ : T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ) : Prop :=
  m.triplet_structure V x ∧ (∃ c ∈ m.χ, V.valuation (T.ev x (h_lift_zmod m c I)) = 1) ∧ tau_condition m x I τ
def rho_structure (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R) : Prop := ∀ x f, T.ev x (Φ f) = T.ev (s • g • x) f
def make_tuple (Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R) (w : ValuationSubring T.Ω) : ValuationSubring T.Ω := w.comap (T.ext Φ.toRingEquiv).toRingHom
def morphism_data_spectral_diophantine_framework (T : structure_equiv_lift) (K : IntermediateField ℚ ℂ) (u : Set T.R) : Subfield T.Ω := .closure (T.ι '' ((T.ring_hom_agreement_on_vanishing_elements ⊤ K : Set T.R) ∪ u))
abbrev small_nats_distinct_mod_p_private (T : structure_equiv_lift) (a : algebraic_closure_Q_in_C) : T.Ω := T.ι (algebraMap algebraic_closure_Q_in_C T.R a)
def auxiliary_structure_hypotheses_transcendence_flatness_framework (P : IntermediateField ℚ ℂ → algebraic_closure_Q_in_C → Prop) : Prop := ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
  FiniteDimensional ℚ K → ∀ π : algebraic_closure_Q_in_C, π.1 ∈ K → π ≠ 0 → V.valuation π.1 < 1 → (∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V) → P K π
def minimal_model_quantifier (P : ∀ (T : structure_equiv_lift) (_ : T.main_structure_graded_algebra_evaluation_complex), ValuationSubring ℂ → ℕ → Prop) : Prop := ∀ T m V p, hypothesis_structure_nonzero_weights m V p → P T m V p

def axiom_set_for_main_theorem : Prop := ∀ T : structure_equiv_lift, (∀ f, (∀ x, T.ev x f = 0) → f = 0) ∧ (∃ γ : T.R →ₐ[algebraic_closure_Q_in_C] Polynomial T.R,
  ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f) ∧ ∀ (s : ℂˣ) (g : T.G), s.1 ∈ algebraic_closure_Q_in_C → ∃ Φ, rho_structure s g Φ
def cross_sum_definition : Prop := minimal_model_quantifier fun T m V p => (∃ w, m.height_bound_system V w) ∧ (∀ f : T.R, (∃ j : ℕ, IsIntegral (m.A V ⊤) (p ^ j * f)) ∧
    ((∀ w, m.height_bound_system V w → T.ι f ∈ w) → IsIntegral (m.A V ⊤) f) ∧ (IsIntegral (m.A V ⊤) f → ∃ N : ℕ,
      ∀ w, m.height_bound_system V w → w.valuation (T.ι f) < 1 → w.valuation (T.ι f) ^ N ≤ w.valuation p)) ∧
  ∀ w, m.height_bound_system V w → ∀ y, ∃ c : algebraic_closure_Q_in_C, w.valuation y = w.valuation (small_nats_distinct_mod_p_private T c)
def adjoin_closure_property : Prop := minimal_model_quantifier fun _ m V p => ∀ (L : Type) [Field L] (χ : m.A V ⊤ →+* L) (y : Fin (_ + 1) → m.A V ⊤) (I : separating_model_data m),
  (∀ b, (y b).1 = m.z (I b)) → (∀ a ∈ m.closure_transfer_across_spans V ⊤, χ a = 0) → (∀ P : MvPolynomial _ ℤ, χ (MvPolynomial.aeval y P) = 0 →
    ∀ μ, (p : ℤ) ∣ P.coeff μ) → ∀ a, χ a = 0 → a ∈ m.closure_transfer_across_spans V ⊤
def upper_sub : Prop := minimal_model_quantifier fun T m V _ => ∀ c ∈ m.χ, ∀ I (M : Type) [AddCommGroup M],
  (∀ [Module T.R M] (δ : T.R →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) → (∀ a, δ (algebraMap algebraic_closure_Q_in_C T.R a) = 0) →
    (∀ b, δ (m.z (I b)) = 0) → ∀ f, ∃ N : ℕ, h_lift_zmod m c I ^ N • δ f = 0) ∧
  ∀ [Module (m.A V ⊤) M] (δ : m.A V ⊤ →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) →
    (∀ a, a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ ∨ a.1 ∈ Set.range (m.z ∘ I) → δ a = 0) → ∀ f h : m.A V ⊤, h.1 = h_lift_zmod m c I → ∃ N : ℕ, h ^ N • δ f = 0
structure section_retraction_structure (c : m.κ →₀ ℕ) (I : separating_model_data m) (Θ : T.Ω →+* analytic_path_structure T T.Ω) : Prop where
  c0 : ∀ y, constantCoeff (Θ y) = y
  cs : ∀ a, Θ (small_nats_distinct_mod_p_private T a) = C (small_nats_distinct_mod_p_private T a)
  co : ∀ b, Θ (T.ι (m.z (I b))) = C (T.ι (m.z (I b))) + X b
  reg : ∀ f a, ∃ (N : ℕ) (g : T.R), T.ι (h_lift_zmod m c I ^ N) * coeff a (Θ (T.ι f)) = T.ι g ∧ (f ∈ m.A V ⊤ → g ∈ m.A V ⊤)
  ev : ∀ x, T.ev x (h_lift_zmod m c I) ≠ 0 → ∃ τ, tau_condition m x I τ ∧ ∀ f a h g, T.ι h * coeff a (Θ (T.ι f)) = T.ι g →
    T.ev x h * coeff a (τ f) = T.ev x g
def quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation : Prop := minimal_model_quantifier fun _ m V _ => ∀ c ∈ m.χ, ∀ I, h_lift_zmod m c I ≠ 0 → ∃ Θ, section_retraction_structure m V c I Θ
def rank_preserving_integrality : Prop := minimal_model_quantifier fun T m _ _ => ∀ c ∈ m.χ, ∀ x I τ, T.ev x (h_lift_zmod m c I) ≠ 0 → tau_condition m x I τ → ∀ (r : ℕ)
  (σ : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries (Fin r) ℂ), (∀ f, constantCoeff (σ f) = T.ev x f) →
    ∀ f, σ f = subst (fun b => σ (m.z (I b)) - C (T.ev x (m.z (I b)))) (τ f)
def good_point_characterization_derivations_valuations_frobenius : Prop := minimal_model_quantifier fun _ m V _ => ∀ x, (m.triplet_structure V x → ∃ I τ, bounded_spectrum_degree m V x I τ) ∧ ∀ I τ, bounded_spectrum_degree m V x I τ →
  ∀ a : m.A V ⊤, lifting_data_pade_approximation_main V (τ a.1) ∧ (theta_function_properties_trace_identities_and_valuation_bounds V (τ a.1) ↔ a ∈ m.closure_transfer_across_spans V ⊤)
def transfer_data_property : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) s g Φ s' g' Φ' (a a' : algebraic_closure_Q_in_C), T.galois_invariance_graded_algebra_evaluation_complex → rho_structure s g Φ → rho_structure s' g' Φ' → a.1 = s.1 → a'.1 = s'.1 →
  ∀ (I : separating_model_data m) (I' : separating_model_data m') (D : Fin (T.n + 1) → Derivation ℤ T.Ω T.Ω), (of fun i b => D i (T.ι (Φ (m.z (I b))))) = 1 →
    small_nats_distinct_mod_p_private T a * T.ι (Φ' (m'.J I')) = small_nats_distinct_mod_p_private T a' * T.ι (Φ (m.J I)) * (of fun i b => D i (T.ι (Φ' (m'.z (I' b))))).det ^ T.k
def subring_containment_property : Prop := (∀ (T : structure_equiv_lift) V (p : ℕ) P, p.Prime → V.valuation p < 1 → auxiliary_structure_hypotheses_transcendence_flatness_framework V P → ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ morphism_data_spectral_diophantine_framework T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ morphism_data_spectral_diophantine_framework T K (u i)) ∧
  minimal_model_quantifier fun T m V _ => ∀ A ∈ T.Op, ∀ u ⊆ T.span_implies A, u.Finite → auxiliary_structure_hypotheses_transcendence_flatness_framework V fun K π =>
    filtered_ring_structure_witt_verschiebung_filtration (morphism_data_spectral_diophantine_framework T K (.range m.z)) (morphism_data_spectral_diophantine_framework T K (.range m.z ∪ u)) (A.relIndex m.Γ) ∧
      ∀ w, m.height_bound_system V w → valuation_subring (morphism_data_spectral_diophantine_framework T K (.range m.z)) w (small_nats_distinct_mod_p_private T π) ∧ ∀ y ∈ morphism_data_spectral_diophantine_framework T K (.range m.z), y ∈ w →
        ∃ a b : m.A V ⊤, b ∉ m.closure_transfer_across_spans V ⊤ ∧ y * T.ι b.1 = T.ι a.1

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
