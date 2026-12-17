import Proofs.subalgebra_dimension_formula
import Proofs.transcendental_place_correspondence

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 Module IntermediateField Filter Polynomial TensorProduct KaehlerDifferential
open scoped LaurentSeries

section
variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K]

abbrev Over (W : ValuationSubring K) : Prop := ∀ c : R, algebraMap R K c ∈ W

def convex_closure (t : K) : Subalgebra R K := (integralClosure (Algebra.adjoin R {t}) K).restrictScalars R

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure dedekind_fraction_ring_structure (A : Subalgebra k K) : Prop where
  finiteType : Algebra.FiniteType k A
  is_dedekind_domain_2 : IsDedekindDomain A
  fraction : IsFractionRing A K

def ratio_set_condition (A B : Subalgebra k K) : Prop := dedekind_fraction_ring_structure A ∧ dedekind_fraction_ring_structure B ∧
  ∀ W : ValuationSubring K, Over k W → (A : Set K) ⊆ W ∨ (B : Set K) ⊆ W

abbrev Quot (M N : Submodule k K) : Type := M ⧸ N.submoduleOf M

abbrev H (A B : Subalgebra k K) : Type := Quot (A ⊔ B).toSubmodule (A.toSubmodule ⊔ B.toSubmodule)

variable (k)

def bounded_degree_set (Q : ValuationSubring K) (τ : K) : Submodule k K := Submodule.span k {f | Q.valuation f ≤ Q.valuation τ}

def finrank_quotient_I_eq_a (Q : ValuationSubring K) (τ : K) : ℕ := finrank k (Quot (bounded_degree_set k Q 1) (bounded_degree_set k Q τ))

def special_element_property (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) : Prop := (∀ Q ∈ S, Over k Q) ∧
  ∀ Q, Over k Q → τ Q ≠ 0 ∧ τ Q ∈ Q ∧ (Q.valuation (τ Q) < 1 ↔ Q ∈ S)

def valuation_power_stabilizer (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K :=
  Submodule.span k {y | ∀ Q, Over k Q → τ Q ^ m * y ∈ Q}

def transcendental_separable_field_extension_valuation (t : K) : Prop := Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K

def lattice_pairing_integer_def (t s : K) : Prop := ∀ f ∈ convex_closure k t, (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}

end

def holds_for_perfect_base (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K], transcendental_extension_field_extension_valuation k K → P k K

def conjecture_main_properties : Prop := holds_for_perfect_base fun k K _ _ _ => (∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) ∧
  (∃ t : K, transcendental_separable_field_extension_valuation k t) ∧ ∀ t : K, transcendental_separable_field_extension_valuation k t → Function.Bijective fun s : K => s • D k K t

def dedekind_valuation_properties : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  (∀ C, A ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) → f ∈ C) ∧
  (∀ f, {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧ ∀ W : ValuationSubring K, (A : Set K) ⊆ W →
    (∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) ∧ (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)

def uniformly_bounded_params : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  ∀ (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K), (∀ P ∈ S, (A : Set K) ⊆ P) →
    ∃ f, (∀ P ∈ S, c * (f - a P) ∈ P) ∧ ∀ P ∉ S, (A : Set K) ⊆ P → f ∈ P

def transcendental_valuation_structure : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ t : K, Transcendental k t → ratio_set_condition (convex_closure k t) (convex_closure k t⁻¹) ∧
  (∀ W : ValuationSubring K, Over k W → ((convex_closure k t : Set K) ⊆ W ↔ t ∈ W)) ∧
  (∀ f, f ∈ convex_closure k t ⊔ convex_closure k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ convex_closure k t) ∧
  (∀ m f, f ∈ integral_submodule_height_bound_conjectures_3 k t m ↔ ∀ W : ValuationSubring K, Over k W → W.valuation f ≤ max 1 (W.valuation t) ^ m) ∧
  finrank k (Quot (convex_closure k t).toSubmodule ((convex_closure k t).toSubmodule.map (LinearMap.mulLeft k t))) = finrank k⟮t⟯ K

def valuation_transfer_main : Prop := holds_for_perfect_base fun k K _ _ _ => (∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite) ∧
  (∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f) ∧
  FiniteDimensional k (algebraicClosure k K) ∧ ∀ W : ValuationSubring K, Over k W →
    (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧ ∀ τ : K, (∀ f, f ∈ bounded_degree_set k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Quot (bounded_degree_set k W 1) (bounded_degree_set k W τ)))

def modular_pairing_condition : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ A B A' B' : Subalgebra k K, ratio_set_condition A B → ratio_set_condition A' B' →
  Nonempty (H A B ≃ₗ[k] H A' B')

def herbrand_dimension_formula : Prop := holds_for_perfect_base fun k K _ _ _ => purely_transcendental k K → ∀ t : K, Transcendental k t →
  FiniteDimensional k (H (convex_closure k t) (convex_closure k t⁻¹)) ∧ ∀ᶠ m in atTop,
    finrank k (integral_submodule_height_bound_conjectures_3 k t m) + finrank k (H (convex_closure k t) (convex_closure k t⁻¹)) = m * finrank k⟮t⟯ K + 1

def short_element_data : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ (t : K) (N : Submodule k K), transcendental_separable_field_extension_valuation k t →
  (∀ s, s ∈ N ↔ lattice_pairing_integer_def k t s ∧ lattice_pairing_integer_def k t⁻¹ (t ^ 2 * s)) → Nonempty (N ≃ₗ[k] Dual k (H (convex_closure k t) (convex_closure k t⁻¹)))

def existence_monic_witness : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ (t : K) (W : ValuationSubring K), transcendental_separable_field_extension_valuation k t → Over k W →
  t ∈ W → ∃ x ∈ convex_closure k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
    ∀ b ∈ convex_closure k t, u * b ∈ Algebra.adjoin k {t, x}

def derivative_valuation_criterion : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ (t x : K) (W : ValuationSubring K) (f : k[X][X]), transcendental_separable_field_extension_valuation k t →
  Over k W → t ∈ W → x ∈ W → f.Monic → f.natDegree = finrank k⟮t⟯ K → aevalAeval t x f = 0 →
  (∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧ u * y ∈ Algebra.adjoin k {t, x}) →
    ∀ s : K, s • D k K t ∈ kaehler_submodule_span_bounded_height_framework k (W : Set K) ↔ s * aevalAeval t x (derivative f) ∈ W

def trace_pairing_injectivity : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ t s : K, transcendental_separable_field_extension_valuation k t →
  (lattice_pairing_integer_def k t s ↔ ∀ W : ValuationSubring K, Over k W → t ∈ W → s • D k K t ∈ kaehler_submodule_span_bounded_height_framework k (W : Set K))

def herbrand_rank_characterization_field_extension_valuation_2 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ g, transcendental_growth_condition k K g ↔ purely_transcendental k K ∧ finrank k (intermediate_submodule_field_extension_valuation k K) = g) ∧ (purely_transcendental k K →
    FiniteDimensional k (intermediate_submodule_field_extension_valuation k K) ∧ ∀ A B : Subalgebra k K, ratio_set_condition A B →
      FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (intermediate_submodule_field_extension_valuation k K))

def smooth_algebras_and_standard_smooth_map : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ A : Subalgebra k K, dedekind_fraction_ring_structure A → Algebra.Smooth k A ∧
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)

def geometric_structure_bundle : Prop := holds_for_perfect_base fun k K _ _ _ => purely_transcendental k K →
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (Ω ⊗[k] K)

def induction_on_field_towers (P : ∀ (k K k' K' : Type) [Field k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'], Prop) : Prop :=
  ∀ (k K k' K' : Type) [Field k] [PerfectField k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'],
    purely_transcendental k K → Algebra.IsAlgebraic k k' → adjoin k' (Set.range (algebraMap K K')) = ⊤ → P k K k' K'

def pushout_preserves_transcendence_and_degree : Prop := induction_on_field_towers fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => Algebra.IsPushout k K k' K' ∧
  purely_transcendental k' K' ∧ ∀ φ : K, Transcendental k φ →
    Transcendental k' (algebraMap K K' φ) ∧ finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K

def transfer_of_property_field_extension_valuation : Prop := induction_on_field_towers fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ g, transcendental_growth_condition k K g → transcendental_growth_condition k' K' g

def number_field_compositum : Prop := ∀ (k K k' : Type) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k'],
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Algebra k' K') (_ : Algebra k K') (_ : IsScalarTower k K K')
    (_ : IsScalarTower k k' K'), adjoin k' (Set.range (algebraMap K K')) = ⊤

def reduced_matrix_place_bounds : Prop := holds_for_perfect_base fun k K _ _ _ => purely_transcendental k K → ∀ Q : ValuationSubring K, Over k Q → Q ≠ ⊤ →
  ∃ y ∉ Q, ∀ Q' ≠ Q, Over k Q' → y ∈ Q'

def hydra_step_closure_properties : Prop := holds_for_perfect_base fun k K _ _ _ => ∃ c : ℕ, ∀ (τ : ValuationSubring K → K) S (m : ℕ), special_element_property k τ S →
  FiniteDimensional k (valuation_power_stabilizer k τ m) ∧ finrank k (valuation_power_stabilizer k τ m) ≤ c + m * ∑ Q ∈ S, finrank_quotient_I_eq_a k Q (τ Q)

def transcendental_element_degree_bound_field_extension_valuation : Prop := holds_for_perfect_base fun k K _ _ _ => purely_transcendental k K → ∀ (τ : ValuationSubring K → K) S,
  special_element_property k τ S → S.Nonempty → ∃ (e : ℕ) (y : K), 0 < e ∧ Transcendental k y ∧
    finrank k⟮y⟯ K ≤ e * ∑ Q ∈ S, finrank_quotient_I_eq_a k Q (τ Q) ∧ ∀ m, integral_submodule_height_bound_conjectures_3 k y m = valuation_power_stabilizer k τ (e * m)

def power_degree_formula : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ (ψ : K) (m : ℕ), Transcendental k ψ →
  FiniteDimensional k (integral_submodule_height_bound_conjectures_3 k ψ m) ∧ (0 < m → finrank k⟮ψ ^ m⟯ K = m * finrank k⟮ψ⟯ K) ∧
    ∀ φ ∈ integral_submodule_height_bound_conjectures_3 k ψ m, Transcendental k φ → finrank k⟮φ⟯ K ≤ m * finrank k⟮ψ⟯ K

def discrete_valuation_rings_and_embeddings : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], (∀ P ∈ nonempty_extension_existence_valuation_ideal_multiplicative_properties k K,
  IsDiscreteValuationRing P → ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, ∃ P ∈ nonempty_extension_existence_valuation_ideal_multiplicative_properties k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P

def surjective_ring_hom_preserves_transcendence : Prop := ∀ (k K κ L : Type) [Field k] [Field K] [Algebra k K] [Field κ] [Field L] [Algebra κ L]
  (V : ValuationSubring K) (ρ : V →+* L) (φ : V), Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range → Transcendental κ (ρ φ) → Transcendental k φ.1 ∧
    (FiniteDimensional k⟮φ.1⟯ K → FiniteDimensional κ⟮ρ φ⟯ L ∧ finrank κ⟮ρ φ⟯ L ≤ finrank k⟮φ.1⟯ K)

def wedge_base_change : Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
  (g : ℕ), (transcendental_growth_condition k K' g → transcendental_growth_condition k K g) ∧
    (∀ w : AbsoluteValue k ℝ, local_growth_realization K' g w → local_growth_realization K g w) ∧
    ∀ j : K' →ₐ[k] k⸨X⸩, valuation_adjoin_subalgebra (j.comp (e : K →ₐ[k] K')) = valuation_adjoin_subalgebra j

def valuation_subring_units_and_extensions : Prop := ∀ (F K k L : Type) [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
  [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosure F k]
  (g : ℕ) (w : NumberField.FinitePlace F), adjoin k (Set.range (algebraMap K L)) = ⊤ → transcendental_growth_condition F K g →
  local_growth_realization K g w.1 → ∃ (index_degree sum_type_with_bool_pair : Type) (_ : Field index_degree) (_ : Field sum_type_with_bool_pair) (_ : Algebra index_degree sum_type_with_bool_pair) (_ : IsAlgClosed index_degree)
    (W : ValuationSubring L) (ρ : W →+* sum_type_with_bool_pair) (τ : W.comap (algebraMap k L) →+* index_degree) (x : W), Function.Surjective ρ ∧
    Function.Surjective τ ∧ (∀ a : W.comap (algebraMap k L), ρ ⟨algebraMap k L a, a.2⟩ = algebraMap index_degree sum_type_with_bool_pair (τ a)) ∧
    (∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1) ∧ transcendental_growth_condition index_degree sum_type_with_bool_pair g ∧ x.1 ∈ (algebraMap K L).range ∧
    Transcendental index_degree (ρ x) ∧ finrank index_degree⟮ρ x⟯ sum_type_with_bool_pair = finrank k⟮x.1⟯ L ∧
    adjoin index_degree (ρ '' {f | f.1 ∈ (algebraMap K L).range}) = ⊤

end bounded_height_framework.smooth_proper_integral_curve
