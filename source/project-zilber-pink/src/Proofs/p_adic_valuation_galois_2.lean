import Proofs.p_adic_specialization_transfer
import Proofs.adic_lift_axioms

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix MvPowerSeries
open frobenius_lift_framework (graded_structure)

abbrev diophantine_approximation_data_diophantine_homogeneous_fraction_bounds (m : ℕ) (A : Type) := MvPowerSeries (Fin m) A
def prime_power_divisibility_property (p : ℕ) (A : Type) [CommRing A] : Prop := ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a
def truncation_cone_approximation {A B : Type} [CommRing A] [CommRing B] (p : ℕ) (β : A →+* B) : Prop := ∀ a, (p : B) ∣ β a → (p : A) ∣ a
section
variable (p : ℕ) {n l m : ℕ} (H : graded_structure n l) (μ : Fin l → ℤ) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) {A R : Type} [CommRing A] [CommRing R]
def p_adic_field_data (N : ℕ) (Γ : sq_matrix n A) : Prop := (∀ x, (p : A) ^ N • (Γ * ad H.L A x) = ad H.L A (Γ *ᵥ x) * Γ) ∧
  (∃ Γ', Γ * Γ' = (p : A) ^ (2 * N) • 1) ∧ ∀ i j, Γ i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def exponent_q_P (φ : A →+* A) (G Γ₀ : sq_matrix n A) (N : ℕ) : sq_matrix n A := Γ₀.map (φ ^ N : A →+* A) * iterate_map_multiply φ G N
structure Pair (φ : A →+* A) (N : ℕ) (G G' γ : sq_matrix n A) : Prop where
  wn : index_type_third_coproduct p H μ Λ G ∧ index_type_third_coproduct p H μ Λ G'
  up : p_adic_field_data p H Λ N γ
  mapped_G_satisfies_condition : commutes_with_all_tovs φ G G' γ
def is_good_embedding_p_adic_galois_framework (φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) (G₀ G₀' γ : sq_matrix n A) (G G' Γ : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A)) : Prop := ∃ g₀ α α' β β', G₀ = weight_condition_commute_frobenius p H μ A * g₀ ∧
  (∀ k ∈ ({α, α', β, β'} : Set _), weight_condition_and_lattice_diff H Λ k ∧ k.map constantCoeff = 1) ∧ α' * γ.map C = γ.map C * α ∧
  β' * (γ.map C * weight_condition_commute_frobenius p H μ _) = γ.map C * weight_condition_commute_frobenius p H μ _ * β ∧ G = weight_condition_commute_frobenius p H μ _ * ((β.map φ)⁻¹ * g₀.map C * α) ∧
  G' * β' = G₀'.map C * α' ∧ Γ = β' * γ.map C
def filtered_ring_structure_witt_verschiebung_filtration (d : ℕ) (G : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A)) : Prop := ∀ i j (s : Fin 1 →₀ ℕ), d < s 0 → coeff s (G i j) = 0
def compatible_family_truncated_gauge_approximation (a : matrix_inverse_data n m R) (φ : A →+* A) (G : sq_matrix n A) (x : R →+* A) (k : sq_matrix n A) : Prop :=
  weight_condition_and_lattice_diff H Λ k ∧ strict_weight_vanishing H μ k ∧ ∃ G₁, is_eisenstein_conjugate p H a φ x G₁ ∧ commutes_with_all_tovs φ G₁ G k
def matrix_inverse_data.theta_function_properties_trace_identities_and_valuation_bounds (a : matrix_inverse_data n m R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (a.t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (a.t i) = τ i
end
structure PerfectoidData {p : ℕ} (e : Loc p) where
  O : Type
  [ring : CommRing O]
  ι : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* O
  φ₁ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W
  φ : O →+* O
  τ : Oˣ
  ρ : O →+* LaurentSeries (IsLocalRing.ResidueField e.W)
  A : ℕ → Subring O
  nat_poly_bound_growth_bound_predicates : frobenius_lift_condition_p_adic_valuation_galois_2 p e.sigma_on_W φ₁ ∧ φ.comp ι = ι.comp φ₁ ∧ τ.1 = ι (X 0)
  local_ring_lift_condition : p_adic_complete_regular p O ∧ Lift p φ ∧ (Ideal.span {(p : O)}).IsMaximal ∧ truncation_cone_approximation p ι
  res : Function.Surjective ρ ∧ ρ p = 0 ∧ ρ τ = HahnSeries.single 1 1 ∧
    ∀ y, (∃ f, HahnSeries.ofPowerSeries ℤ _ f = ρ y) ↔ ∃ s, (p : O) ∣ y - ι s
  mem : ∀ d, ∃ θ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) →+* O, θ.comp C = ι ∧ θ (X 0) = p * τ⁻¹.1 ^ d ∧ A d = θ.range
  sg : ∃ s : O →+* O, s.comp ι = ι.comp (MvPowerSeries.map e.sigma_on_W) ∧ s.comp φ = φ.comp s
attribute [instance] PerfectoidData.ring
def PerfectoidData.set_indicator_representation {p : ℕ} {e : Loc p} (r : PerfectoidData e) (d : ℕ) (t : e.w.V) (ev : r.A d →+* e.w.V) : Prop := e.v.ν t.1 < 1 ∧
  (p : ℝ)⁻¹ < e.v.ν t.1 ^ d ∧ (∀ c h, ev ⟨r.ι (C c), h⟩ = e.ι c) ∧ ∀ h, ev ⟨r.τ.1, h⟩ = t
def uniform_property_across_locals (Q : ∀ {p : ℕ} (e : Loc p), PerfectoidData e → ℕ → Prop) : Prop := universal_property_over_primes fun e c => ∀ r, Q e r c

def power_series_ring_properties : Prop := ∀ (p m : ℕ) (A : Type) [CommRing A] (φ₀ : A →+* A), p.Prime → p_adic_complete_regular p A → Lift p φ₀ →
  (∃! φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A, frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ) ∧ (∀ φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A, frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ → Lift p φ) ∧ p_adic_complete_regular p (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) ∧
  (prime_power_divisibility_property p A → prime_power_divisibility_property p (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A)) ∧ (∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : A →+* B) (τ : Fin m → B),
    (∀ i, τ i ∈ I) → ∃! f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* B, f.comp C = j ∧ ∀ i, f (X i) = τ i) ∧
  IsAdicComplete (Ideal.span (Set.range (X : _ → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A))) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) ∧ IsAdicComplete (Ideal.span (insert (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) (Set.range X))) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) ∧
  p_adic_complete_regular p (PowerSeries A) ∧ ∃ φ : PowerSeries A →+* PowerSeries A, Lift p φ ∧ φ .X = .X ^ p ∧ ∀ c, φ (.C c) = .C (φ₀ c)
def p_adic_completion_uniqueness : Prop := ∀ (p : ℕ) (A : Type) [CommRing A] (φ : A →+* A) (h : A), p.Prime → IsRegular (p : A) → Lift p φ →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B), p_adic_complete_regular p B ∧ Lift p ψ ∧ ψ.comp i = i.comp φ ∧ IsUnit (i h) ∧
    (∀ b, ∃ a k, (p : B) ∣ i h ^ k * b - i a) ∧ (∀ a, (p : B) ∣ i a → ∃ k, (p : A) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (f : A →+* T), IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! g : B →+* T, g.comp i = f
def nonempty_perfectoid_data : Prop := universal_property_over_primes fun e _ => Nonempty (PerfectoidData e)
def filtration_pair_condition : Prop := uniform_property_across_locals fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ subspace_data_structure p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.set_indicator_representation d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.set_indicator_representation d t ev → ev y = 0) → y = 0
def algebraic_range_condition : Prop := uniform_property_across_locals fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def algebra_extension_step : Prop := uniform_property_across_locals fun {p} _ r _ => ∀ n (c : sq_matrix n r.O) (B B' : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 _), c = c₀.map r.ι
def polynomial_step_bound : Prop := uniform_property_across_locals fun {p} e r _ => ∃ (φ₂ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* _) (embed_single_coord : Fin 2 → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (pr : Fin 2 → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W)
  (β : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* PowerSeries r.O), frobenius_lift_condition_p_adic_valuation_galois_2 p e.sigma_on_W φ₂ ∧ truncation_cone_approximation p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (embed_single_coord 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (embed_single_coord i) = (embed_single_coord i).comp φ₂ ∧ constantCoeff.comp (embed_single_coord i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (embed_single_coord i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff

def pair_induction_condition : Prop := uniform_predicate_for_all_primes fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : sq_matrix n A), p_adic_complete_regular p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (exponent_q_P φ G γ N) ∧
    (∀ k, weight_condition_and_lattice_diff H Λ k → strict_weight_vanishing H μ γ → (strict_weight_vanishing H μ (k * γ) ↔ strict_weight_vanishing H μ k)) ∧
    ∀ m (ψ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) G₁ galois_group_eq Γ, frobenius_lift_condition_p_adic_valuation_galois_2 p φ ψ → is_good_embedding_p_adic_galois_framework p H μ Λ ψ G G' γ G₁ galois_group_eq Γ → Pair p H μ Λ ψ N G₁ galois_group_eq Γ ∧
      G₁.map constantCoeff = G ∧ galois_group_eq.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def local_ring_membership_condition_p_adic_valuation_galois_2 : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], algebraic_group_decomposition.base_change_data c (⊤ : Subring A) → ∀ g : sq_matrix _ A,
  weight_condition_and_lattice_diff H Λ g → algebraic_group_decomposition.comparison_condition (IsLocalRing.maximalIdeal A) g 1 → g ∈ algebraic_group_decomposition.G H Λ ⊤
def pair_lift_existence_condition : Prop := uniform_predicate_for_all_primes fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : sq_matrix n B), p_adic_complete_regular p B → Lift p φ →
  prime_power_divisibility_property p B → Pair p H μ Λ φ N G G' Γ → IsUnit (restricted_submatrix_determinant H μ G) → IsUnit (restricted_submatrix_determinant H μ G') →
  ∃ Z, main_arithmetic_geometry_results H μ Λ Z ∧ strict_weight_vanishing H μ (ex H ((p : B) • Z) * exponent_q_P φ G Γ N)
variable {p : ℕ} (e : Loc p)
def Loc.unit_congruence_pair (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) (b h : sq_matrix e.s.N e.K) (G : sq_matrix e.s.N e.W) : Prop := h ∈ algebraic_group_decomposition.G e.H Λ ⊤ ∧ index_type_third_coproduct p e.H e.μ Λ G ∧
  b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
def iterated_pair_data (r : PerfectoidData e) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) (N : ℕ) (b h h' : sq_matrix e.s.N e.K) (G G' Γ : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) : Prop := ∃ G₀ G₀' γ,
  e.unit_congruence_pair Λ b h G₀ ∧ e.unit_congruence_pair Λ b h' G₀' ∧ h' * γ.map e.W.subtype = (p : e.K) ^ N • h ∧ Pair p e.H e.μ Λ e.sigma_on_W N G₀ G₀' γ ∧
  is_good_embedding_p_adic_galois_framework p e.H e.μ Λ r.φ₁ G₀ G₀' γ G G' Γ ∧ ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ G ∧ ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ G'
variable {e} in
def PerfectoidData.cross_term_type (r : PerfectoidData e) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) (j : ℕ) (Γ : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) : Prop := ∃ Z, main_arithmetic_geometry_results e.H e.μ Λ Z ∧
  strict_weight_vanishing e.H e.μ (ex e.H ((p : r.O) • Z) * Γ.map r.ι) ∧ ∀ i, r.τ.1 ^ j * Z i ∈ r.A j
def trace_norm_inequality : Prop := uniform_property_across_locals fun {p} e r c => ∀ Λ b, (∀ h, e.full_theorem_hypotheses_bundle Λ e.μ b h → ∃ k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring, ∃ G, e.unit_congruence_pair Λ b (h * k) G) ∧
  (∀ h G, e.unit_congruence_pair Λ b h G → b ∈ algebraic_group_decomposition.G e.H Λ ⊤ → e.full_theorem_hypotheses_bundle Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.full_theorem_hypotheses_bundle Λ e.μ b h → e.unit_congruence_pair Λ b h G₀ → e.unit_congruence_pair Λ b h' G₀' → e.spectral_gap_data N (h⁻¹ * h') →
    ∃ G G' Γ, iterated_pair_data e r Λ N b h h' G G' Γ ∧ filtered_ring_structure_witt_verschiebung_filtration (c * p) G ∧ filtered_ring_structure_witt_verschiebung_filtration c Γ
def uniform_bound_condition : Prop := ∀ c₀ : ℕ, uniform_property_across_locals fun {p} e r c => ∀ Λ N b h h' G G' Γ, iterated_pair_data e r Λ N b h h' G G' Γ →
  ∃ j, r.cross_term_type Λ j (exponent_q_P r.φ₁ G Γ N) ∧ (filtered_ring_structure_witt_verschiebung_filtration (c₀ * p) G → filtered_ring_structure_witt_verschiebung_filtration c₀ Γ → j ≤ c * p ^ N)
def lie_algebra_approximation_condition : Prop := uniform_property_across_locals fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data _ m R) x G₂ (G : sq_matrix _ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) g, a.base_change_data p e.H e.μ ⊤ →
  a.theta_function_properties_trace_identities_and_valuation_bounds p → fixes_low_vectors r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.is_good_transform e.H.L g →
  index_type_third_coproduct p e.H e.μ ⊤ G → is_eisenstein_conjugate p e.H a r.φ x G₂ → commutes_with_all_tovs r.φ (G.map r.ι) G₂ g → ∃ f k, compatible_family_truncated_gauge_approximation p e.H e.μ ⊤ a r.φ₁ G f k ∧
    weight_decomposition_data e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
