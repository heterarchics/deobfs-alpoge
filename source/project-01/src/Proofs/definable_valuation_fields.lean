import Proofs.homogeneous_substitution_finiteness
import Proofs.finite_orbit_homogeneous_forms

noncomputable section

open Polynomial IntermediateField

namespace derivation_frame_existence

def galois_ramification_condition {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ : Ω → Ω) : Prop := ∀ x ∈ O, O.valuation (σ x - x) < 1

def definable_by_approx_fixed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : Set K) (y : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ∀ σ : Ω ≃ₐ[K] Ω, galois_ramification_condition O σ → σ y = y

def existence_of_contracting_extension (K : Type) [Field K] : Prop := ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K) (r : ℕ),
  T.Finite → ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧
    ∀ y : Ω, (minpoly K y).natDegree ≤ r → definable_by_approx_fixed T y → y ∈ M

def algebraic_part_over_rational_function (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] : IntermediateField (RatFunc k) Ω :=
  adjoin (RatFunc k) {c : Ω | IsAlgebraic k c}

def valuation_extension_property_derivation_frame_existence : Prop := ∀ (K E Ω : Type) [Field K] [Field E] [CharZero E] [Field Ω] [Algebra K E] [Algebra K Ω]
  [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosure E Ω] (h_valuation_subring_6 : ValuationSubring E) (σ₀ : E ≃ₐ[K] E), galois_ramification_condition h_valuation_subring_6 σ₀ →
    ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), O.comap (algebraMap E Ω) = h_valuation_subring_6 ∧ galois_ramification_condition O σ ∧
      ∀ x, σ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x)

def minkowski_lattice_approximation : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K)
  (s : Finset Ω), (∀ y ∈ s, definable_by_approx_fixed T y) → ∃ M : IntermediateField K Ω, M = adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) ∧
    FiniteDimensional K M ∧ IsGalois K M ∧ Module.finrank K M ≤ ∏ y ∈ s, (minpoly K y).natDegree.factorial ∧
    (∀ y ∈ M, definable_by_approx_fixed T y) ∧
      ∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap K M t ∈ O) → ∀ σ : M ≃ₐ[K] M, galois_ramification_condition O σ → σ = 1

def bounded_finite_dim_over_rationals : Prop := existence_of_contracting_extension ℚ

def property_transfer_finite_extension : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [Algebra K₀ K] [FiniteDimensional K₀ K],
  existence_of_contracting_extension K₀ → existence_of_contracting_extension K

def integral_data : Prop := ∀ S : Set ℂ, S.Finite →
  (∃ (s : ℕ) (U : Fin s → Set ℂ), (∀ a, IsOpen (U a) ∧ Convex ℝ (U a)) ∧ ⋃ a, U a = Sᶜ) ∧
  ∀ (f : ℂ → ℂ) (P : ℂ[X][X]), DifferentiableOn ℂ f Sᶜ → P.Monic → (∀ t ∉ S, P.eval₂ (evalRingHom t) (f t) = 0) →
    ∃ p : ℂ[X], ∀ t ∉ S, f t = p.eval t

structure covering_structure (k : Type) {B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G]
    (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ) : Prop where
  transcendental_x : Transcendental k x
  fixed : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}
  free : ∀ (φ : B →ₐ[k] ℂ) (g : G), φ x ∈ V → (∀ b, φ (ρ g b) = φ b) → g = 1

def bounded_with_local_conditions {k B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] (x : B) (U : Set ℂ)
    (Φ : ℂ → B →ₐ[k] ℂ) : Prop := (∀ t ∈ U, Φ t x = t) ∧ ∀ b, DifferentiableOn ℂ (fun t => Φ t b) U

def local_embedding_existence_and_classification : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ), covering_structure k ρ x V →
  (∀ t ∈ V, ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ bounded_with_local_conditions x U Φ) ∧
    ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b)

def convex_embedding_existence_and_uniqueness : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V U : Set ℂ), covering_structure k ρ x V → IsOpen U → Convex ℝ U → U ⊆ V →
  (U.Nonempty → ∃ Φ : ℂ → B →ₐ[k] ℂ, bounded_with_local_conditions x U Φ) ∧
    ∀ Φ Ψ : ℂ → B →ₐ[k] ℂ, bounded_with_local_conditions x U Φ → bounded_with_local_conditions x U Ψ → ∃ g, ∀ t ∈ U, ∀ b, Ψ t b = Φ t (ρ g b)

def uniform_bounded_galois_interpolation_derivation_frame_existence_3 : Prop := ∀ S : Set ℂ, S.Finite → ∃ s : ℕ, ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B]
  [Algebra k B] [Group G] [Finite G] (ρ : G →* B ≃ₐ[k] B) (x : B), covering_structure k ρ x Sᶜ → ∃ g : Fin s → G, ∀ b,
    (∀ i, ρ (g i) b = b) → ∃ p : ℂ[X], ∀ t ∉ S, ∃ φ : B →ₐ[k] ℂ, φ x = t ∧ φ b = p.eval t

def bounded_galois_fixed_point_in_algebraic_part : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ s : ℕ,
    ∀ (M : IntermediateField (RatFunc k) Ω) [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M],
      (∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap (RatFunc k) M t ∈ O) →
        ∀ σ : M ≃ₐ[RatFunc k] M, galois_ramification_condition O σ → σ = 1) →
      ∃ g : Fin s → M ≃ₐ[RatFunc k] M, ∀ y : M, (∀ i, g i y = y) → (y : Ω) ∈ algebraic_part_over_rational_function k Ω

def finite_group_closure_bound : Prop := ∀ s r : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G] (g : Fin s → G),
  (∀ a : G, a ≠ 1 → ∃ (X : Type) (_ : Finite X) (f : G →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1) →
    Nat.card (Subgroup.closure (Set.range g)) ≤ b

def algebraic_elements_in_bottom : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)) (r : ℕ), T.Finite →
    ∃ s : Finset Ω, (∀ y ∈ s, definable_by_approx_fixed T y) ∧ ∀ y : Ω, (minpoly (RatFunc k) y).natDegree ≤ r → definable_by_approx_fixed T y →
      y ∈ adjoin (RatFunc k) (s : Set Ω) ⊔ algebraic_part_over_rational_function k Ω

def valuation_aeval_commutes : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ T' : Set k,
    T'.Finite ∧ ∀ c : algebraicClosure k Ω, (definable_by_approx_fixed T (c : Ω) → definable_by_approx_fixed T' c) ∧
      (minpoly k c).natDegree = (minpoly (RatFunc k) (c : Ω)).natDegree

def intermediate_field_algebraic_decomposition : Prop := ∀ (k K Ω : Type) [Field k] [CharZero k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω] (M₁ M₂ : IntermediateField K Ω) (y : Ω), M₁ ≤ M₂ → y ∈ M₂ →
    y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c} → y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂}

def property_preserved_under_rational_function : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ], existence_of_contracting_extension k → existence_of_contracting_extension (RatFunc k)

def property_from_finitely_generated_over_q : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → existence_of_contracting_extension K

def adelic_transcendence_setup : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → ramification_condition_ramification_uniformization O F → ramification_condition_ramification_uniformization O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

def finite_stabilizer_homogeneous : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (F : MvPolynomial (Fin n) L), 3 ≤ d → F.IsHomogeneous d →
  nondegenerate_polynomial F → {g : GL (Fin n) L | subst g.val F = F}.Finite

def finite_orbit_representatives : Prop := ∀ (n d : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Set K) (𝓕 : Set (MvPolynomial (Fin n) K)), 3 ≤ d → existence_of_contracting_extension K → T.Finite →
  (∀ F ∈ 𝓕, F.IsHomogeneous d ∧ ∀ O : ValuationSubring K, T ⊆ O → ramification_condition_ramification_uniformization O F) →
  (∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, ∃ g : GL (Fin n) Ω,
    MvPolynomial.map (algebraMap K Ω) F' = subst g.val (MvPolynomial.map (algebraMap K Ω) F)) →
      ∃ s ⊆ 𝓕, s.Finite ∧ ∀ F ∈ 𝓕, ∃ F₀ ∈ s, ∃ γ : GL (Fin n) K, F = subst γ.val F₀

structure main_proof_bundle_derivation_frame_existence : Prop where
  valuation_ext_prop : valuation_extension_property_derivation_frame_existence
  hull : valuation_extension_property_derivation_frame_existence → minkowski_lattice_approximation
  bounded_finite_dim : trace_span_decomposition → minkowski_lattice_approximation → bounded_finite_dim_over_rationals
  prop_transfer : property_transfer_finite_extension
  half_module : integral_data
  local_embedding_exists : local_embedding_existence_and_classification
  h_convex_implies : local_embedding_existence_and_classification → convex_embedding_existence_and_uniqueness
  monodromy : integral_data → convex_embedding_existence_and_uniqueness → uniform_bounded_galois_interpolation_derivation_frame_existence_3
  generation : uniform_bounded_galois_interpolation_derivation_frame_existence_3 → bounded_galois_fixed_point_in_algebraic_part
  finite_closure_bound : finite_group_closure_bound
  galois_group_fixing_set : minkowski_lattice_approximation → bounded_galois_fixed_point_in_algebraic_part → finite_group_closure_bound → algebraic_elements_in_bottom
  constants : valuation_extension_property_derivation_frame_existence → valuation_aeval_commutes
  irrational : intermediate_field_algebraic_decomposition
  prop_preserved_under_rat_fn : minkowski_lattice_approximation → algebraic_elements_in_bottom → valuation_aeval_commutes → intermediate_field_algebraic_decomposition → property_preserved_under_rational_function
  prop_fg_over_q : bounded_finite_dim_over_rationals → property_transfer_finite_extension → property_preserved_under_rational_function → property_from_finitely_generated_over_q
  invariant_2 : subst_operational_identities → adelic_transcendence_setup
  h_subst_to_finite_stab : subst_operational_identities → adelic_transcendence_setup → finite_stabilizer_homogeneous
  h_finite_orbit : subst_operational_identities → adelic_transcendence_setup → finite_stabilizer_homogeneous → finite_orbit_representatives
  generated : subst_operational_identities → finite_homogeneous_substitution_property_derivation_frame_existence_3 → property_from_finitely_generated_over_q → adelic_transcendence_setup → finite_orbit_representatives → field_galois_approximation.bounded_generation

theorem main_conclusion_derivation_frame_existence (l : main_proof_bundle_derivation_frame_existence) (s : subst_operational_identities) (t : trace_span_decomposition) (p : finite_homogeneous_substitution_property_derivation_frame_existence_3) : property_from_finitely_generated_over_q ∧ field_galois_approximation.bounded_generation :=
  have h := l.hull l.valuation_ext_prop
  have a := l.prop_fg_over_q (l.bounded_finite_dim t h) l.prop_transfer (l.prop_preserved_under_rat_fn h (l.galois_group_fixing_set h
    (l.generation (l.monodromy l.half_module (l.h_convex_implies l.local_embedding_exists))) l.finite_closure_bound) (l.constants l.valuation_ext_prop) l.irrational)
  ⟨a, l.generated s p a (l.invariant_2 s) (l.h_finite_orbit s (l.invariant_2 s) (l.h_subst_to_finite_stab s (l.invariant_2 s)))⟩

end derivation_frame_existence
