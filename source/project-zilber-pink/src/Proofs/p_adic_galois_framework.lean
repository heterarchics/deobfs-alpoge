import Proofs.p_adic_valuation_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework
open Matrix Filter Topology
open frobenius_lift_framework (rule_entry)

abbrev fixed_weight_structure := ℂ ≃+* ℂ
structure p_adic_field_data (p : ℕ) [Fact p.Prime] where
  v : rule_entry p
  K : Subfield ℂ
  W : Subring ℂ
  j : ℚ_[p] →+* ℂ
  hW : ∀ a, a ∈ W ↔ a ∈ K ∧ v.ν a ≤ 1
  hj : ∀ a, j a ∈ K ∧ v.ν (j a) = ‖a‖
  exists_compl_x : ∀ x : ℕ → ℂ, Tendsto (fun i => v.ν (x (i + 1) - x i)) atTop (𝓝 0) →
    ∃ a, Tendsto (fun i => v.ν (x i - a)) atTop (𝓝 0) ∧ ((∀ i, x i ∈ K) → a ∈ K)
  div_p_in_V : (∀ a ∈ K, v.ν a < 1 → v.ν a ≤ (p : ℝ)⁻¹) ∧ ∀ a, v.ν a ≤ 1 → ∃ b ∈ K, v.ν (a - b) < 1
  den : ∀ a (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ v.ν (a - b) < ε
  sigma_is_unit : ∀ a, v.σ a ∈ K ↔ a ∈ K
variable {p n : ℕ} [Fact p.Prime] (u : p_adic_field_data p)
def p_adic_field_data.G (b : Finset ℂ) : Set fixed_weight_structure := {σ | (∀ a, u.v.ν (σ a) = u.v.ν a) ∧ (∀ a ∈ u.K, σ a = a) ∧ ∀ a ∈ b, σ a = a}
def p_adic_field_data.vanishing_ideal_cone_geometry (b : Finset ℂ) : Prop := ∀ a ∈ b, IsAlgebraic u.K a
def lie_algebra_data (G : Set fixed_weight_structure) (vanishing_ideal_cone_geometry : Finset ℂ → Prop) (ρ : fixed_weight_structure → sq_matrix n ℤ_[p]) : Prop := ρ 1 = 1 ∧ (∀ σ ∈ G, ∀ τ ∈ G, ρ (σ * τ) = ρ σ * ρ τ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ b, vanishing_ideal_cone_geometry b ∧ ∀ σ ∈ G, (∀ a ∈ b, σ a = a) → ∀ i i', ‖(ρ σ - 1) i i'‖ < ε
def p_adic_field_data.structure_lt_m (b : Finset ℂ) (ρ : fixed_weight_structure → sq_matrix n ℤ_[p]) : Prop := u.vanishing_ideal_cone_geometry b ∧ lie_algebra_data (u.G b) u.vanishing_ideal_cone_geometry ρ
def pos_sqrt_matrix (A : sq_matrix n ℤ_[p]) : sq_matrix n ℚ_[p] := A.map (↑)
abbrev hermitian_complex_structure (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin n × Fin n) R
def ev {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (Q : hermitian_complex_structure n ℚ_[p]) (A : sq_matrix n R) : R := MvPolynomial.eval₂ j (fun i => A i.1 i.2) Q
def shifted_lattice_map (j : ℚ_[p] →+* ℂ) (Q : hermitian_complex_structure n ℚ_[p]) (Θ : sq_matrix n ℂ) : Prop := ∀ N, Polynomial.X ^ N ∣ ev (Polynomial.C.comp j) Q
  (∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C))
def acts_as_p_power_frobenius (σ : fixed_weight_structure) (z : ℤ_[p]ˣ) : Prop := ∀ (i : ℕ) (ζ : ℂ), ζ ^ p ^ i = 1 → σ ζ = ζ ^ z.1.appr i
def rep_compatible_with_ring_map (O : Subring ℂ) (s : O →+* ℂ) (G G' : Set fixed_weight_structure) (ρ ρ' : fixed_weight_structure → sq_matrix n ℤ_[p]) : Prop := ∀ σ ∈ G, ∀ σ' ∈ G',
  (∀ a a' : O, σ a = a' → σ' (s a) = s a') → ρ' σ' = ρ σ
structure is_good_embedding_p_adic_galois_framework (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) : Prop where
  inj : Function.Injective e
  alg : ∀ a : ℂ, IsAlgebraic e.range a
  int : ∀ a, a ∈ O ↔ IsIntegral e.range a
def fixing_group {A : Type} [CommRing A] (e : A →+* ℂ) : Set fixed_weight_structure := {σ | ∀ f, σ (e f) = e f}
def is_p_adic_valuation_cond (e : PowerSeries u.W →+* ℂ) (u' : p_adic_field_data p) (s : ℂ →+* ℂ) : Prop :=
  ∀ f, s (e f) ∈ u'.W ∧ (u'.v.ν (s (e f)) < 1 ↔ (p : PowerSeries u.W) ∣ f)
structure is_axiomatic_p_adic_lfun (S : p_adic_field_data p → (fixed_weight_structure → sq_matrix n ℤ_[p]) → sq_matrix n ℂ) : Prop where
  galois_image_membership : ∀ (u : p_adic_field_data p) b ρ ρ' (h : sq_matrix n ℚ_[p]), u.structure_lt_m b ρ → u.structure_lt_m b ρ' → (∀ σ ∈ u.G b, h * pos_sqrt_matrix (ρ σ) = pos_sqrt_matrix (ρ' σ) * h) →
    h.map u.j * S u ρ = S u ρ' * h.map u.j
  nat : ∀ (u u' : p_adic_field_data p) (s : ℂ →+* ℂ) b b' ρ ρ', (∀ a, u'.v.ν (s a) = u.v.ν a) → (∀ a ∈ u.K, s a ∈ u'.K) → u.structure_lt_m b ρ →
    u'.structure_lt_m b' ρ' → rep_compatible_with_ring_map ⊤ (s.comp (Subring.subtype ⊤)) (u.G b) (u'.G b') ρ ρ' → S u' ρ' = (S u ρ).map s
  contractive_algebra_hom_continuous : ∀ (u : p_adic_field_data p) b ρ, u.structure_lt_m b ρ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ ρ', u.structure_lt_m b ρ' →
    (∀ σ ∈ u.G b, ∀ i i', ‖(ρ' σ - ρ σ) i i'‖ < η) → ∀ i i', u.v.ν ((S u ρ' - S u ρ) i i') < ε
  loc : ∀ (u : p_adic_field_data p) b ρ Q, u.structure_lt_m b ρ → (∀ σ ∈ u.G b, ev (RingHom.id _) Q (pos_sqrt_matrix (ρ σ)) = 0) → shifted_lattice_map u.j Q (S u ρ)
  cyc : ∀ (u : p_adic_field_data p) b ρ (w : Fin n → ℤ), u.structure_lt_m b ρ → (∀ σ ∈ u.G b, ∀ z : ℤ_[p]ˣ, acts_as_p_power_frobenius σ z → ρ σ = diagonal fun i => (z ^ w i).1) →
    S u ρ = diagonal fun i => (w i : ℂ)
  perturbed_matrix : ∀ (u : p_adic_field_data p) (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (s₀ : O →+* ℂ) ρ ρ₀ (Q : hermitian_complex_structure n ℚ_[p]), is_good_embedding_p_adic_galois_framework u e O → lie_algebra_data (fixing_group e) (fun _ => True) ρ →
    (∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) → (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ fixing_group e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1) →
    (∀ f (a : O), a.1 = e f → s₀ a = (PowerSeries.constantCoeff f : u.W).1) → u.structure_lt_m ∅ ρ₀ → rep_compatible_with_ring_map O s₀ (fixing_group e) (u.G ∅) ρ ρ₀ →
    (∀ (u' : p_adic_field_data p) (s : ℂ →+* ℂ) ρ', is_p_adic_valuation_cond u e u' s → u'.structure_lt_m ∅ ρ' → rep_compatible_with_ring_map ⊤ (s.comp (Subring.subtype ⊤)) (fixing_group e) (u'.G ∅) ρ ρ' → ev u'.j Q (S u' ρ') = 0) →
    ev u.j Q (S u ρ₀) = 0
def exists_axiomatic_p_adic_lfun : Prop := ∀ (p n : ℕ) [Fact p.Prime], 2 < p → ∃ S, is_axiomatic_p_adic_lfun (p := p) (n := n) S
def is_p_adic_int_cond : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : p_adic_field_data p) (a : ℂ), 2 < p → ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧
  (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)

def structure_involution_properties (D : data_bundle_almost_complex_lattice_automorphic) (Q : MvPolynomial (Fin D.n) ℚ) : Prop := ∀ x : vec_2 D.n ℚ,
  ∑ i, MvPolynomial.pderiv i Q * ((ad D.L ℚ x).map MvPolynomial.C *ᵥ MvPolynomial.X) i = 0
def structure_special_element_closure_congruence {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (σ : fixed_weight_structure) (y y' : vec_2 D.n ℝ) (a : sq_matrix D.n ℤ_[p]) : Prop := ∃ w, C.is_Galois_equivariant_pair σ y y' w ∧
  ∀ j i i', (p : ℤ_[p]) ^ j ∣ a i i' - (w (p ^ j) i i' : ℤ_[p])
def specialization_condition_p_adic_galois_framework (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ y k, (S.C D).monotone_predicate_le k y → ∀ r : ℕ, 0 < r → ∃ (p : ℕ) (_ : Fact p.Prime) (j : ℚ_[p] →+* ℂ)
  (θ : vec_2 D.n ℂ) (ε : ℤˣ), ¬ p ∣ r ∧ (∀ Q, structure_involution_properties D Q → MvPolynomial.aeval θ Q = MvPolynomial.aeval (ε • Complex.I • unit_conjugate D.y₀) Q) ∧
    ∀ (k' : Top.filtration_structure_filtration_weight_decomposition) (Q : hermitian_complex_structure D.n ℚ_[p]), FiniteDimensional ℚ k' →
      (∀ σ a, (∀ z ∈ k', σ z = z) → structure_special_element_closure_congruence (S.C D) σ y y a → ev (RingHom.id _) Q (pos_sqrt_matrix a) = 0) → shifted_lattice_map j Q (ad D.L ℂ θ)

end almost_complex_lattice_automorphic.p_adic_galois_framework
