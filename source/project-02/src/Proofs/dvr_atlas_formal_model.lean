import Proofs.dedekind_valuation_rank

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 Module IntermediateField Polynomial TensorProduct KaehlerDifferential IsLocalRing

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def good_parametrization_structure (B : Subalgebra R K) (z : K) : Prop :=
  IsFractionRing B K ∧ ∃ h : z ∈ B, (aeval (⟨z, h⟩ : B) : R[X] →ₐ[R] B).toRingHom.Etale

structure atlas_condition (𝒜 : Set (Subalgebra R K × K)) : Prop where
  local_deriv_bound : ∀ c ∈ 𝒜, good_parametrization_structure c.1 c.2
  cover : ∀ W : ValuationSubring K, Over R W → ∃ c ∈ 𝒜, (c.1 : Set K) ⊆ W
  separated : ∀ W : ValuationSubring K, ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, (c.1 : Set K) ⊆ W → (c'.1 : Set K) ⊆ W →
    ∀ b ∈ c'.1, ∃ s ∈ c.1, W.valuation s = 1 ∧ s * b ∈ c.1

def valuation_dominance_condition_main_multivariable_approximation (W : ValuationSubring K) (A : Set K) : Prop := A ⊆ W ∧ ∀ f ∈ A, W.valuation f = 1 → f⁻¹ ∈ A

def dominates_at_j (ψ : K) (A : Subalgebra R K) (t : K) : Prop :=
  t ∈ A ∧ ∀ a ∈ A, (∃ c : R, c ≠ 0 ∧ c • (a * ψ) ∈ A) ↔ ∃ a' ∈ A, a = t * a'

end

structure auxiliary_polynomial_system_height_bound_transcendence : Type 1 where
  O : Type
  F : Type
  K : Type
  [ring : CommRing O]
  [domain : IsDomain O]
  [discrete : IsDiscreteValuationRing O]
  [small : Field F]
  [cubic_growth_dominance : Field K]
  [algebra₁ : Algebra O F]
  [algebra₂ : Algebra F K]
  [h_alg_instance : Algebra O K]
  [sub_fin_succ : IsScalarTower O F K]
  [fraction : IsFractionRing O F]
  [h_perfect_field : PerfectField F]
  [h_perfect_residue : PerfectField (ResidueField O)]
  function : purely_transcendental F K
  torsor_construction : Set (Subalgebra O K × K)
  atlas : atlas_condition torsor_construction

attribute [instance] auxiliary_polynomial_system_height_bound_transcendence.ring auxiliary_polynomial_system_height_bound_transcendence.domain auxiliary_polynomial_system_height_bound_transcendence.discrete auxiliary_polynomial_system_height_bound_transcendence.small auxiliary_polynomial_system_height_bound_transcendence.cubic_growth_dominance auxiliary_polynomial_system_height_bound_transcendence.algebra₁ auxiliary_polynomial_system_height_bound_transcendence.algebra₂
  auxiliary_polynomial_system_height_bound_transcendence.h_alg_instance auxiliary_polynomial_system_height_bound_transcendence.sub_fin_succ auxiliary_polynomial_system_height_bound_transcendence.fraction auxiliary_polynomial_system_height_bound_transcendence.h_perfect_field auxiliary_polynomial_system_height_bound_transcendence.h_perfect_residue

abbrev auxiliary_polynomial_system_height_bound_transcendence.residue_field_of_lift (M : auxiliary_polynomial_system_height_bound_transcendence) : Type := ResidueField M.O

structure pullback_context (M : auxiliary_polynomial_system_height_bound_transcendence) : Type 1 where
  V : ValuationSubring M.K
  L : Type
  [field : Field L]
  [algebra : Algebra M.residue_field_of_lift L]
  ρ : V →+* L
  surjective_cover : Function.Surjective ρ
  base : Over M.O V
  const : ∀ a, ρ ⟨_, base a⟩ = algebraMap M.residue_field_of_lift L (residue M.O a)
  lifted_polynomial : ∃ c ∈ M.torsor_construction, (c.1 : Set M.K) ⊆ V ∧ ∃ z : V, z.1 = c.2 ∧ Transcendental M.residue_field_of_lift (ρ z)

attribute [instance] pullback_context.field pullback_context.algebra

structure good_chart_condition {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : pullback_context M) (Q : ValuationSubring Γ.L) (A : Subalgebra M.O M.K) : Prop where
  base : Over M.residue_field_of_lift Q
  le : (A : Set M.K) ⊆ Γ.V
  image : Γ.ρ '' {f | f.1 ∈ A} = Q
  unit : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) = 1 → f.1⁻¹ ∈ A
  noetherian : IsNoetherianRing A
  countable_intersection_nonempty : ∀ f ∈ Γ.V, ∀ a : M.O, a ≠ 0 → a • f ∈ A → f ∈ A
  normal : ∀ f, (∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → f ∈ P) → ∃ a : M.O, a ≠ 0 ∧ a • f ∈ A
  local_deriv_bound : ∃ c ∈ M.torsor_construction, c.1 ≤ A ∧ ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1

def witt_vanishing_criterion {M : auxiliary_polynomial_system_height_bound_transcendence} (ψ : M.K) (A : Subalgebra M.O M.K) (x : M.K) : Prop :=
  ∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → ψ ∉ P → ψ * x ∈ P

structure divisor_chart_data {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : pullback_context M) (ψ : M.K) : Type where
  A : ValuationSubring Γ.L → Subalgebra M.O M.K
  t : ValuationSubring Γ.L → Γ.V
  S : Finset (ValuationSubring Γ.L)
  germ : ∀ Q, Over M.residue_field_of_lift Q → good_chart_condition Γ Q (A Q) ∧ dominates_at_j ψ (A Q) (t Q).1
  divisor : special_element_property M.residue_field_of_lift (fun Q => Γ.ρ (t Q)) S

def noetherian_integrally_closed_transcendental : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [Field K]
  [Algebra R K] (B : Subalgebra R K) (z : K), good_parametrization_structure B z →
    IsNoetherianRing B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType R B ∧ Transcendental R z

def etal_specialization_property : Prop := ∀ (k B L : Type) [Field k] [CommRing B] [Algebra k B] [Field L] [Algebra k L] (z : B)
  (χ : B →ₐ[k] L), (aeval z : k[X] →ₐ[k] B).toRingHom.Etale → Transcendental k (χ z) → IsFractionRing χ.range L →
    dedekind_fraction_ring_structure χ.range ∧ transcendental_separable_field_extension_valuation k (χ z) ∧ FiniteDimensional k⟮χ z⟯ L ∧
      ∃ e, IsIdempotentElem e ∧ RingHom.ker χ = Ideal.span {e}

def covering_data_structure_derivation_height_main : Prop := ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (z : B),
  (aeval z : R[X] →ₐ[R] B).toRingHom.Etale → ∃ δ : Derivation R B B, δ z = 1 ∧ ∀ b, D R B b = δ b • D R B z

def adic_completion_exists : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], ∃ (O' : Type)
  (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O'),
    IsAdicComplete (maximalIdeal O') O' ∧ (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' ∧
      Module.FaithfullyFlat O O' ∧ ∀ (n : ℕ) (y : O'), ∃ x, y - algebraMap O O' x ∈ maximalIdeal O' ^ n

def dvr_predicate_wrapper (P : ∀ (O F : Type) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F], Prop) : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F], P O F

def bounded_height_number_field_structure : Prop := dvr_predicate_wrapper fun O F _ _ _ _ => IsAdicComplete (maximalIdeal O) O → ∀ (E : Type) [AddCommGroup E]
  [Module F E] [Module O E] [IsScalarTower O F E] [FiniteDimensional F E] (N : Submodule O E),
  (∀ e : E, (∀ c : F, c • e ∈ N) → e = 0) → N.FG

def l_function_analytic : Prop := dvr_predicate_wrapper fun O F _ _ _ _ => ∀ (E ι : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [Finite ι] (C : ι → Subalgebra O E),
  (∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i) → (Pairwise fun i j => C i ⊔ C j = ⊤) →
    ∀ e : ι → E, ∃ b, ∀ i, b - e i ∈ C i

def local_kahler_spanning : Prop := dvr_predicate_wrapper fun O F _ _ _ _ => ∀ (E : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] (C : Subalgebra O E), (∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) → C ≠ ⊤ →
    ∃ (Ω : Type) (_ : Field Ω) (χ : E →+* Ω) (w : ValuationSubring Ω), Function.Surjective χ ∧ (∀ e ∈ C, χ e ∈ w) ∧
      ∀ a ∈ maximalIdeal O, w.valuation (χ (algebraMap O E a)) < 1

def valuation_ring_homomorphism_property : Prop := ∀ (K L : Type) [Field K] [Field L] (V : ValuationSubring K) (ρ : V →+* L)
  (Q : ValuationSubring L), Function.Surjective ρ → (∀ f, ρ f = 0 ↔ V.valuation f.1 < 1) ∧ ∃ W ≤ V,
    ∀ f : V, (f.1 ∈ W ↔ ρ f ∈ Q) ∧ (W.valuation f.1 = 1 ↔ Q.valuation (ρ f) = 1)

def adjoin_torsion_free_property : Prop := ∀ M : auxiliary_polynomial_system_height_bound_transcendence, ∀ c ∈ M.torsor_construction, dedekind_fraction_ring_structure (Algebra.adjoin M.F (c.1 : Set M.K)) ∧
  transcendental_separable_field_extension_valuation M.F c.2 ∧ ∀ f, f ∈ Algebra.adjoin M.F (c.1 : Set M.K) ↔ ∃ a : M.O, a ≠ 0 ∧ a • f ∈ c.1

def structure_nonempty_property : Prop := ∀ M : auxiliary_polynomial_system_height_bound_transcendence, Nonempty (pullback_context M)

def good_hypothesis : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M), IsDiscreteValuationRing Γ.V ∧ transcendental_extension_field_extension_valuation M.residue_field_of_lift Γ.L ∧
  (∀ f, ∃ a, Γ.V.valuation f = Γ.V.valuation (algebraMap M.F M.K a)) ∧
  (∀ a, algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range) ∧ ∀ c ∈ M.torsor_construction, (c.1 : Set M.K) ⊆ Γ.V →
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ ∀ z : Γ.V, z.1 = c.2 → Transcendental M.residue_field_of_lift (Γ.ρ z)

def subalgebra_image_property : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M), ∀ c ∈ M.torsor_construction, (c.1 : Set M.K) ⊆ Γ.V →
  (∃ B : Subalgebra M.residue_field_of_lift Γ.L, (B : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ c.1} ∧ dedekind_fraction_ring_structure B) ∧ ∃ u : Γ.V, u.1 ∈ c.1 ∧
    Γ.ρ u = 1 ∧ ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f = 0 → ∃ a ∈ maximalIdeal M.O, ∃ b ∈ c.1, u.1 * f.1 = a • b

def germ_structure_exists : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (Q : ValuationSubring Γ.L), Over M.residue_field_of_lift Q → ∃ A, good_chart_condition Γ Q A

def finite_separation_property : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ Γ' : pullback_context M) Q Q' A A', good_chart_condition Γ Q A → good_chart_condition Γ' Q' A' →
  (∀ W, valuation_dominance_condition_main_multivariable_approximation W (A : Set M.K) → valuation_dominance_condition_main_multivariable_approximation W (A' : Set M.K) → A = A') ∧ (A = A' → Γ.V = Γ'.V)

def derivative_eval_index_type : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) Q A (ψ : M.K), good_chart_condition Γ Q A → Transcendental M.F ψ →
  (∃ t, dominates_at_j ψ A t) ∧ ∀ t, dominates_at_j ψ A t → Γ.V.valuation t = 1 ∧
    (∀ m, ∀ f ∈ Γ.V, f ∈ integral_submodule_height_bound_conjectures_3 M.F ψ m → t ^ m * f ∈ A) ∧ ∀ W : ValuationSubring M.K, (A : Set M.K) ⊆ W →
      W.valuation t < 1 → (∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1) → valuation_dominance_condition_main_multivariable_approximation W (A : Set M.K)

def indexed_family_property_field_extension_valuation (P : ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (ι : Type) [Fintype ι] (Γ : ι → pullback_context M) (_ : ∀ i, ValuationSubring (Γ i).L)
    (_ : ι → Subalgebra M.O M.K) (_ : M.K), Prop) : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (ι : Type) [Fintype ι] (Γ : ι → pullback_context M) Q A ψ,
  (∀ i, good_chart_condition (Γ i) (Q i) (A i)) → Function.Injective A → Transcendental M.F ψ → P M ι Γ Q A ψ

def inverse_approximation_property : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) Q A (ψ : M.K), good_chart_condition Γ Q A → Transcendental M.F ψ →
  (∀ b ∈ convex_closure M.F ψ⁻¹, ∃ c : M.O, c ≠ 0 ∧ ∃ a ∈ A, witt_vanishing_criterion ψ A (c • b - a)) ∧
    ∀ (a : M.K) (c : M.O) (y : M.F), c ≠ 0 → c • a ∈ A → ∃ b ∈ convex_closure M.F ψ⁻¹, witt_vanishing_criterion ψ A (b - a) ∧
      ∀ P : ValuationSubring M.K, Over M.F P → ¬ (A : Set M.K) ⊆ P → ψ ∉ P → ψ * (b - algebraMap M.F M.K y) ∈ P

def span_intersection_property : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ Γ' : pullback_context M) Q Q' A A' (ψ : M.K) (Ω : Type) [Field Ω] (χ : convex_closure M.F ψ⁻¹ →+* Ω)
  (w : ValuationSubring Ω), good_chart_condition Γ Q A → good_chart_condition Γ' Q' A' → Transcendental M.F ψ → Function.Surjective χ →
  (∀ b, b.1 = ψ⁻¹ → χ b = 0) → (∀ b, ∀ a ∈ maximalIdeal M.O, b.1 = algebraMap M.O M.K a → w.valuation (χ b) < 1) →
  (∀ b, ∀ a ∈ A, witt_vanishing_criterion ψ A (b.1 - a) → χ b ∈ w) → (∀ b, ∀ a ∈ A', witt_vanishing_criterion ψ A' (b.1 - a) → χ b ∈ w) → A = A'

def simultaneous_approximation_property_field_extension_valuation : Prop := indexed_family_property_field_extension_valuation fun M ι _ _ _ A ψ => ∀ a : ι → M.K, (∀ i, ∃ c : M.O, c ≠ 0 ∧ c • a i ∈ A i) →
  ∃ b ∈ convex_closure M.F ψ⁻¹, ∀ i, ∃ a' ∈ A i, witt_vanishing_criterion ψ (A i) (b - a i - a')

def entropy_structure : Prop := indexed_family_property_field_extension_valuation fun M _ _ Γ Q A ψ => ∀ t : ∀ i, (Γ i).V, (∀ i, dominates_at_j ψ (A i) (t i).1) →
  ∑ i, finrank_quotient_I_eq_a M.residue_field_of_lift (Q i) ((Γ i).ρ (t i)) ≤ finrank M.F⟮ψ⟯ M.K

def padic_integrality : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (E : Submodule M.F M.K) (N : Submodule M.O M.K),
  FiniteDimensional M.F E → (∀ f ∈ N, f ∈ E ∧ f ∈ Γ.V) → N.FG

def quotient_trdeg_lemmas : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (E : Submodule M.F M.K), FiniteDimensional M.F E →
  ∃ E' : Submodule M.residue_field_of_lift Γ.L, (E' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ E} ∧ finrank M.residue_field_of_lift E' = finrank M.F E

def transcendental_element_has_nonempty_witness : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (ψ : M.K), Transcendental M.F ψ → Nonempty (divisor_chart_data Γ ψ)

def transcendental_sum_equals_finrank_and_derivation_lift : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (ψ : M.K) (Z : divisor_chart_data Γ ψ), Transcendental M.F ψ →
  ∑ Q ∈ Z.S, finrank_quotient_I_eq_a M.residue_field_of_lift Q (Γ.ρ (Z.t Q)) = finrank M.F⟮ψ⟯ M.K ∧
    ∀ m, ∀ f : Γ.V, f.1 ∈ integral_submodule_height_bound_conjectures_3 M.F ψ m → Γ.ρ f ∈ valuation_power_stabilizer M.residue_field_of_lift (fun Q => Γ.ρ (Z.t Q)) m

def configuration_valuation_subring_determined : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ Γ' : pullback_context M), Γ.V = Γ'.V

def derivation_integral_closure : Prop := dvr_predicate_wrapper fun O F _ _ _ _ => ∀ h : O[X], h.Monic → Irreducible (h.map (residue O)) →
  Irreducible (h.map (algebraMap O F)) ∧ ∃ (_ : IsDomain (AdjoinRoot h)) (_ : IsDiscreteValuationRing (AdjoinRoot h)),
    (maximalIdeal O).map (AdjoinRoot.of h) = maximalIdeal (AdjoinRoot h) ∧
      (PerfectField (ResidueField O) → PerfectField (ResidueField (AdjoinRoot h)))

def adjoin_root_family_preservation : Prop := ∀ (R K K' : Type) [CommRing R] [Field K] [Algebra R K] [Field K'] (h : R[X])
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K') (𝒜 : Set (Subalgebra R K × K)), h.Monic →
  (∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a))) →
  algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _) → atlas_condition 𝒜 → atlas_condition ((fun c : Subalgebra R K × K =>
    (Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2))) '' 𝒜)

def adjoin_root_injectivity_and_irreducibility : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) → ∃ (M' : auxiliary_polynomial_system_height_bound_transcendence)
  (e : AdjoinRoot h ≃+* M'.O) (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K),
    (∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) = i (AdjoinRoot.of _ (algebraMap M.O M.K a))) ∧
    algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _) ∧ ∀ c ∈ M.torsor_construction,
      (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2)) ∈ M'.torsor_construction

def valuation_subring_uniqueness_from_adjoin_root : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) →
  ∃ (K' : Type) (_ : Field K') (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* K'), ∀ W W' : ValuationSubring K',
    (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) → (∀ f, i (AdjoinRoot.of _ f) ∈ W' ↔ f ∈ Γ.V) → W = W'

def configuration_lattice_is_well_founded : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M), purely_transcendental M.residue_field_of_lift Γ.L

def derivation_nondegeneracy : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (z : Γ.V), ∀ c ∈ M.torsor_construction, (c.1 : Set M.K) ⊆ Γ.V → z.1 = c.2 →
  ∃ δ : Derivation M.F M.K M.K, δ z.1 = 1 ∧ (∀ f, D M.F M.K f = δ f • D M.F M.K z.1) ∧
    (∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P) ∧ D M.residue_field_of_lift Γ.L (Γ.ρ z) ≠ 0 ∧
      ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧ D M.residue_field_of_lift Γ.L (Γ.ρ f) = Γ.ρ f' • D M.residue_field_of_lift Γ.L (Γ.ρ z)

def derivation_image_preserves_opaque_ideal : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (s z : Γ.V),
  s.1 • D M.F M.K z.1 ∈ intermediate_submodule_field_extension_valuation M.F M.K → Γ.ρ s • D M.residue_field_of_lift Γ.L (Γ.ρ z) ∈ intermediate_submodule_field_extension_valuation M.residue_field_of_lift Γ.L

def valuation_bound_and_surjectivity : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) g g', transcendental_growth_condition M.F M.K g → transcendental_growth_condition M.residue_field_of_lift Γ.L g' → g ≤ g'

def is_fixed_by_group_element : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) g, transcendental_growth_condition M.F M.K g → transcendental_growth_condition M.residue_field_of_lift Γ.L g ∧
  ∃ φ : Γ.V, Transcendental M.residue_field_of_lift (Γ.ρ φ) ∧ finrank M.residue_field_of_lift⟮Γ.ρ φ⟯ Γ.L = finrank M.F⟮φ.1⟯ M.K

def valuation_subring_membership_iff_finite_place_le_one_field_extension_valuation_2 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : F),
    a ∈ (l.valuation F).valuationSubring ↔ NumberField.FinitePlace.mk l a ≤ 1

def reduction_data_structure_perturbed_var_map_bounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (w : NumberField.FinitePlace F)
  (O : ValuationSubring F) (𝒜 : Set (Subalgebra O K × K)) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (IsDiscreteValuationRing O ∧ Finite (ResidueField O)) ∧ (atlas_condition 𝒜 → transcendental_growth_condition F K g → local_growth_realization K g w.1)

def formal_smoothness_dvr_valuation : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (w : NumberField.FinitePlace F) (O : ValuationSubring F) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) → transcendental_growth_condition F K g →
  local_growth_realization K g w.1 → ∃ φ : K, Transcendental F φ ∧ ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth O (convex_closure O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

end bounded_height_framework.smooth_proper_integral_curve
