import Proofs.diophantine_field_automorphism
import Proofs.valuation_lifting_main

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open evaluation_subspace (matroid_isomorphism)
open Subring (inclusion)

def diophantine_approximation_property_integral_extension_automorphism : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ M, ∀ γ ∈ D.tag_of M, multiplier_structure D D 1 (map_int_to_rat γ.1) ∧ congruent_mod_n M γ.1 1 ∧ (∀ y, transpose_2 (D := D) (D' := D) (map_int_to_rat γ.1) y = multiplicative_action_instance γ y) ∧
    ∀ M', congruent_mod_n M' γ.1 1 → γ ∈ D.tag_of M') ∧ (∀ d α, multiplier_structure D D d α → IsUnit α ∧ multiplier_structure D D d α⁻¹ ∧ (∀ d' β, multiplier_structure D D d' β → multiplier_structure D D (d * d') (α * β)) ∧
    ∀ M, ∀ γ ∈ D.tag_of (M * d ^ 2), ∃ γ' ∈ D.tag_of M, α * map_int_to_rat γ.1 = map_int_to_rat γ'.1 * α) ∧
  (∀ d M, chain_threshold_structure M → ∃ A : Finset (sq_matrix D.n ℚ), ∀ α, multiplier_structure D D d α → ∃ β ∈ A, ∃ γ ∈ D.tag_of M, α = map_int_to_rat γ.1 * β) ∧
  ∀ d α, multiplier_structure D D d α → (∀ x, ∀ y ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D y ((α - 1) *ᵥ x)) → (∀ a, (∀ y ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D y a) → α *ᵥ a = a) → α = 1
def period_axiom : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ d α y y' u, multiplier_structure D D d α → C.is_Galois_equivariant_pair σ y y' u →
  (∀ y'' u'', C.is_Galois_equivariant_pair σ (transpose_2 α y) y'' u'' → ∃ β, multiplier_structure D D d β ∧ canonical_submodule_pair u u'' α β ∧ y'' = transpose_2 β y') ∧
  (∀ y'' y₁ u'' β, C.is_Galois_equivariant_pair σ y₁ y'' u'' → canonical_submodule_pair u u'' α β → (∀ β', canonical_submodule_pair u u'' α β' → β' = β) ∧
    (∀ a, (∀ x ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D x a) → β *ᵥ a = α *ᵥ a) ∧ (∀ p j M : ℕ, d = p ^ j → M.Coprime p → 0 < M → congruent_mod_n M (u M) 1 → congruent_mod_n M (u'' M) 1 →
      Eqv p M β α) ∧ ∀ A B, map_int_to_rat A = (d : ℚ) • α → map_int_to_rat B = (d : ℚ) • β → ∀ M, 0 < M → congruent_mod_n M (u'' M * A) (B * u M)) ∧
  ∀ β A B w M, multiplier_structure D D d β → map_int_to_rat A = (d : ℚ) • α → map_int_to_rat B = (d : ℚ) • β → chain_threshold_structure M → congruent_mod_n 3 w 1 → congruent_mod_n (M * d ^ 2) (w * A) (B * u (M * d ^ 2)) →
    ∃ u'', C.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 β y') u'' ∧ canonical_submodule_pair u u'' α β ∧ congruent_mod_n M (u'' M) w
def valuation_compatibility_integral_extension_automorphism : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (p : ℕ) [Fact p.Prime] (v : transcendental_witness p) σ d α β y y' x x' u u', main_structure_valuation_subgroup_factorization p v.V → multiplier_structure D D d α →
  C.is_Galois_equivariant_pair σ y y' u → C.is_Galois_equivariant_pair σ x x' u' → canonical_submodule_pair u u' α β → renaming_disjoint_prop v D α → renaming_disjoint_prop v D β

def main_conclusion_scheme (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} (_ : arithmetic_data_bundle_integral_extension_automorphism D C s K) {l : ℕ}, frobenius_lift_framework.graded_structure s.N l → ℕ → Prop) : Prop :=
  ∀ D C s K W l H N, main_axioms_valuation_subring_equivalence W H N → @Q D C s K W l H N
def property_holds_on_set (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} (_ : arithmetic_data_bundle_integral_extension_automorphism D C s K) {l : ℕ} (_ : frobenius_lift_framework.graded_structure s.N l) (_ : ℕ) {p : ℕ} [Fact p.Prime],
    transcendental_witness p → Prop) : Prop := main_conclusion_scheme fun W _ H N => ∀ (p : ℕ) [Fact p.Prime] (v : transcendental_witness p), W.valuation_subring_properties N v → Q W H N v
def embedding_existence_property : Prop := main_conclusion_scheme fun {D _ _ K} W _ _ _ => ∀ j, (∀ O M (S : Subring W.F) (ε : S →+* ℂ), W.S j ≤ S → W.growth_bound_structure O M (W.i j) S → ∃ (σ : ℂ ≃+* ℂ) (y : _),
    W.triplet_structure y (σ.symm.toRingHom.comp ε)) ∧ (∀ ε : W.S j →+* ℂ, ((∃ y, W.triplet_structure y ε) ↔ ∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → ε b = (a : K)) ∧
      ∀ y y', W.triplet_structure y ε → (W.triplet_structure y' ε ↔ ∃ γ ∈ D.tag_of 3, y' = multiplicative_action_instance γ y)) ∧ ∀ V M (S : Subring W.F) (ε : S →+* ℂ), W.valuation_subring_data_valuation_subring_equivalence V M j S →
    ((∀ (b : S) (c : algebraic_closure_Q_in_C), b.1 = algebraMap _ _ c → ε b = c) → ∃ y, W.triplet_structure y ε) ∧ ∀ y y', W.triplet_structure y ε → (W.triplet_structure y' ε ↔ ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y)
def ring_closure_property : Prop := main_conclusion_scheme fun {D _ _ _} W _ _ _ => ∀ j j', (∀ b, ∀ a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤), W.d j b a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤)) ∧
  (∀ γ ∈ D.tag_of 3, ∀ a b, (W.c j j' (map_int_to_rat γ.1))⁻¹ a b ∈ W.S j ⊔ W.S j' ∧ W.c j j' (map_int_to_rat γ.1) a b ∈ W.S j ⊔ W.S j') ∧
  ∀ d α, multiplier_structure D D d α → W.strong_etale_finite ⊤ d ∧ ∀ O, W.strong_etale_finite O d → let Q := W.OpSubgroupStructure (3 * d ^ 2) ⊓ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ W.pS α (W.S j') ⊔ ring_hom_agreement_on_vanishing_elements W.F O)
    (∀ a b, (W.c j j' α)⁻¹ a b ∈ Q ∧ W.c j j' α a b ∈ Q) ∧ W.h (W.i j) j' α ≠ 0 ∧ (W.h (W.i j) j' α)⁻¹ ∈ Q ∧ W.pS α (W.S j') ≤ Q ∧
      ∀ a ∈ Q, ∃ n, W.h (W.i j) j' α ^ (n + 1) * a ∈ W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)
def galois_action_on_lattices : Prop := main_conclusion_scheme fun {D C s K} W _ _ _ => ∀ j j' σ d α β y y' u u', stabilizer_of_coloring K σ → multiplier_structure D D d α → C.is_Galois_equivariant_pair σ y y' u →
  C.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 β y') u' → canonical_submodule_pair u u' α β → multiplier_structure D D d β ∧ (∀ a b z, W.set_indicator_representation y (W.c j j' α a b) z → W.set_indicator_representation y' (W.c j j' β a b) (σ z)) ∧
    (∀ i l z, W.set_indicator_representation y (W.ζ α l / W.ζ 1 i) z → W.set_indicator_representation y' (W.ζ β l / W.ζ 1 i) (σ z)) ∧ ∀ (g g' k : sq_matrix s.N ℂ), W.S j ≤ W.L y →
      W.S j' ≤ W.L (transpose_2 α y) → g' * W.E j' (transpose_2 α y) * le_pow_base_bound α = k * (g * W.E j y) →
        g'.map σ * W.E j' (transpose_2 β y') * le_pow_base_bound β = k.map σ * (g.map σ * W.E j y')
def valuation_nonvanishing_property : Prop := property_holds_on_set fun {D C _ K} W _ _ _ _ _ v => ∀ j d α (Q : Subring W.F) (G : Fin (C.r 3) → Q) w, multiplier_structure D D d α → W.S j ≤ Q →
  (∀ l, (G l).1 = w * W.ζ α l) → ∀ (k : Type) [Field k] (O : ValuationSubring k) (z : Q →+* k), (∀ a : Q, a.1 ∈ W.S j → z a ∈ O) →
    (∀ (a : Q) (b : 𝓞 K), a.1 = W.κ b → v.V.valuation (b : K) = 1 → O.valuation (z a) = 1) → (∃ l, z (G l) ≠ 0) →
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (G l) ≠ 0 ∧ ∀ l', z (G l') / z (G l) ∈ O
def subring_containment_property : Prop := property_holds_on_set fun W _ _ _ p _ v => ∀ M j (E : Finset W.F), chain_threshold_structure M → M.Coprime p → (∀ a ∈ E, a ∈ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧
  ∀ σ, direct_sum_decomposition v.V σ → W.compatible_data σ M 1 a a) → ∃ S, W.valuation_subring_data_valuation_subring_equivalence v.V M j S ∧ S ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧ ∀ a ∈ E, a ∈ S
def algebraic_element {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} (W : arithmetic_data_bundle_integral_extension_automorphism D C s K) (j j' : Fin W.n) (α : sq_matrix D.n ℚ) (S : Subring W.F) : Prop :=
  W.pS α (W.S j') ≤ S ∧ ∀ a b, (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S
def main_existence_property_integral_extension_automorphism_2 : Prop := property_holds_on_set fun {D C _ _} W _ _ _ p _ v => ∀ j, W.valuation_subring_data_valuation_subring_equivalence v.V 3 j (W.S j) ∧ (∀ M S, W.valuation_subring_data_valuation_subring_equivalence v.V M j S →
    (∀ j', W.valuation_subring_data_valuation_subring_equivalence v.V M j (S ⊔ W.S j')) ∧ (∀ γ ∈ D.tag_of 3, W.valuation_subring_data_valuation_subring_equivalence v.V M j (W.pS (map_int_to_rat γ.1) S)) ∧
    ∀ σ y y' u Ψ, direct_sum_decomposition v.V σ → C.is_Galois_equivariant_pair σ y y' u → W.group_action_on_matroid σ u Ψ → W.valuation_subring_data_valuation_subring_equivalence v.V M j (S.map Ψ.toRingHom)) ∧
  ∀ j' d α M, multiplier_structure D D d α → M.Coprime p → (3 * d ^ 2 ∣ M → ∃ S, W.valuation_subring_data_valuation_subring_equivalence v.V M j S ∧ algebraic_element W j j' α S ∧
      S ≤ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ W.pS α (W.S j') ⊔ ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring)) ∧ ∀ S (h : algebraic_element W j j' α S), W.valuation_subring_data_valuation_subring_equivalence v.V M j S → (inclusion h.1).Etale ∧
    ∀ M' S', M' * d ^ 2 ∣ M → W.valuation_subring_data_valuation_subring_equivalence v.V M' j' S' → W.valuation_subring_data_valuation_subring_equivalence v.V M j (S ⊔ W.pS α S')

def uniform_property_wrapper (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} (W : arithmetic_data_bundle_integral_extension_automorphism D C s K) {p : ℕ} [Fact p.Prime] (v : transcendental_witness p) {M : ℕ} {R : Type}
    [CommRing R], W.quaternion_structure v M R → Prop) : Prop := property_holds_on_set fun W _ _ _ _ _ v => ∀ M (R : Type) [CommRing R] (δ : W.quaternion_structure v M R), Q W v δ
def specialized_data_property : Prop := uniform_property_wrapper fun {_ C _ _} W p _ v M R _ δ => (∃ δ' : W.quaternion_structure v 3 R, δ.theta_function_properties_trace_identities_and_valuation_bounds δ' (.id R) ∧ δ'.S = W.S δ.j ∧
    ∀ x y, δ'.shift_le_x x y ↔ W.triplet_structure y ((orbit_embedding v x).comp δ.φ)) ∧ (∀ x, (M = 3 → ∃ y, δ.shift_le_x x y) ∧ ∀ y, W.triplet_structure y ((orbit_embedding v x).comp δ.φ) →
      matrix_inverse_data v C (W.i δ.j) y ∧ ∃ δ' : W.quaternion_structure v M R, δ.theta_function_properties_trace_identities_and_valuation_bounds δ' (.id R) ∧ δ'.shift_le_x x y) ∧
  (∀ σ y₀ a_unit_element u₀, direct_sum_decomposition v.V σ → C.is_Galois_equivariant_pair σ y₀ a_unit_element u₀ → ∃ δ' : W.quaternion_structure v M R, δ.theta_function_properties_trace_identities_and_valuation_bounds δ' (.id R) ∧ ∀ (x x' : R →+* v.V) y y' u, δ.shift_le_x x y →
    (∀ r, (x' r : ℂ) = σ (x r)) → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) (u₀ M) → δ'.shift_le_x x' y') ∧
  ∀ (Q : Type) [CommRing Q] (η : R →+* Q), fast_growing_structure p (η.comp δ.φ ∘ (W.P δ.j).t) → ∀ r, ¬ (p : Q) ∣ r → ∃ (x : Q →+* v.V) (y : _), δ.shift_le_x (x.comp η) y ∧ IsUnit (x r)
def pushout_property : Prop := uniform_property_wrapper fun {D _ _ _} W p _ v M R _ δ => ∀ M' (R' : Type) [CommRing R'] (δ' : W.quaternion_structure v M' R'),
  (∀ (A : Type) [CommRing A] (I : Ideal A) (ξ : R →+* A) (index_map_2 : R' →+* A), I.IsPrime → (p : A) ∈ I → (∀ a ∈ I, IsUnit (1 + a)) →
    IsHausdorff (Ideal.span {(p : A)}) A → (∀ l l' (a b : W.S δ.j) (a' b' : W.S δ'.j), a.1 = W.f (W.i δ.j) l → b.1 = W.f (W.i δ.j) l' → a'.1 = W.f (W.i δ'.j) l →
      b'.1 = W.f (W.i δ'.j) l' → ξ (δ.φ a) * index_map_2 (δ'.φ b') = ξ (δ.φ b) * index_map_2 (δ'.φ a')) →
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.quaternion_structure v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* A), δ₁.equivalence_conditions δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ ∧ ζ.comp η' = index_map_2) ∧
  ∀ d α (η' : R' →+* R) (x : R →+* v.V) y, multiplier_structure D D d α → M' * d ^ 2 ∣ M → algebraic_element W δ.j δ'.j α δ.S → (∀ (a : W.S δ'.j) (b : δ.S), W.π α a.1 = b.1 → η' (δ'.φ a) = δ.lam b) →
    δ.shift_le_x x y → δ'.shift_le_x (x.comp η') (transpose_2 α y) → ∃ δ₁ : W.quaternion_structure v M R, δ₁.equivalence_conditions δ' α η' ∧ δ₁.shift_le_x x y ∧
      ∀ M₀ (R₀ : Type) [CommRing R₀] (δ₀ : W.quaternion_structure v M₀ R₀) β η, δ.equivalence_conditions δ₀ β η → δ₁.equivalence_conditions δ₀ β η
def global_solution_property : Prop := property_holds_on_set fun {_ C _ K} W _ _ N p _ v => (∀ y, has_good_index v C y → ∃ j, ∃ ε : W.S j →+* v.V, W.triplet_structure y (orbit_embedding v ε)) ∧
  (∀ M j S (h : W.valuation_subring_data_valuation_subring_equivalence v.V M j S) (ε : S →+* v.V) y (R : Type) [CommRing R] (φ : W.S j →+* R) g (x : R →+* v.V), M.Coprime p → W.triplet_structure y (orbit_embedding v ε) →
    φ.Etale → matroid_isomorphism (W.P j) W.𝒬 φ g → x.comp φ = ε.comp (inclusion h.le) → ∃ (Q : Type) (_ : CommRing Q) (δ : W.quaternion_structure v M Q) (η : R →+* Q)
      (x' : Q →+* v.V) (e : j = δ.j), δ.S = S ∧ δ.g = g.map η ∧ (∀ a, η (φ a) = δ.φ ⟨a.1, e ▸ a.2⟩) ∧ x'.comp η = x ∧ δ.shift_le_x x' y ∧
        ∀ q, ∃ a ∈ η.range ⊔ δ.lam.range, (p : Q) ∣ q - a) ∧
  ∀ 𝒢, W.is_complete_family N 𝒢 → ∀ M, chain_threshold_structure M → M.Coprime p → ∃ (n : ℕ) (R : Fin n → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.quaternion_structure v M (R a)),
    (∀ y, has_good_index v C y → ∃ a x, (δ a).shift_le_x x y) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k] (ξ : W.S j →+* k),
      (∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → v.V.valuation (a : K) < 1 → ξ b = 0) →
        ∃ a, ∃ (e : j = (δ a).j) (x : R a →+* k), ∀ b, ξ b = x ((δ a).φ ⟨b.1, e ▸ b.2⟩)
def isomorphism_extension_property_integral_extension_automorphism : Prop := uniform_property_wrapper fun {_ C s _} _ p _ v M R _ δ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), has_relatively_compact_range p ι →
  ∃ (a : refined_local_solution_data v C s M) (e : R' ≃+* a.R), compatibility_condition_extension_data_boundedness a δ (e.toRingHom.comp ι)
def simplified_uniform_bound (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} (W : arithmetic_data_bundle_integral_extension_automorphism D C s K) {p : ℕ} [Fact p.Prime] (v : transcendental_witness p) {M : ℕ} {R : Type}
    [CommRing R] (_ : W.quaternion_structure v M R) (a : refined_local_solution_data v C s M), (R →+* a.R) → Prop) : Prop :=
  uniform_property_wrapper fun W _ _ v _ _ _ δ => ∀ a ι, compatibility_condition_extension_data_boundedness a δ ι → Q W v δ a ι
def uniqueness_compatibility_property : Prop := simplified_uniform_bound fun W _ _ v _ R _ δ a ι => ∀ M' (R' : Type) [CommRing R'] (δ' : W.quaternion_structure v M' R') (b : refined_local_solution_data v _ _ M') ι' (h_complexity_nn : R' →+* R), compatibility_condition_extension_data_boundedness b δ' ι' →
  (∃! η : b.R →+* a.R, η.comp ι' = ι.comp h_complexity_nn) ∧ ∀ η : b.R →+* a.R, η.comp ι' = ι.comp h_complexity_nn → (∀ α, δ.equivalence_conditions δ' α h_complexity_nn → ∃ c, Over a b η c α) ∧
    (δ.theta_function_properties_trace_identities_and_valuation_bounds δ' h_complexity_nn → (∀ x y, δ.shift_le_x x y → δ'.shift_le_x (x.comp h_complexity_nn) y) → bool_eq a b η)
def localization_property : Prop := simplified_uniform_bound fun W p _ v _ _ _ δ a ι => (∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.is_pull_family x y E ∧ IsUnit (x r)) ∧
  (∀ r, (∀ x y E, a.is_pull_family x y E → x r = 0) → r = 0) ∧ (∀ f₀ : _ → W.S δ.j, (∀ l, (f₀ l).1 = W.f (W.i δ.j) l) →
    total_variable_type a (W.i δ.j) (fun l => ι (δ.φ (f₀ l))) ∧ ∀ i f, total_variable_type a i f → ∀ l, f l * ι (δ.φ (f₀ i)) = ι (δ.φ (f₀ l))) ∧
  ∃ κ : ↥(W.S δ.j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v)) →+* Localization.Away (p : a.R), κ.comp (inclusion le_sup_left) = (algebraMap _ _).comp (ι.comp δ.φ) ∧
    ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.is_pull_family x y E → z.comp (algebraMap _ _) = orbit_embedding v x → W.triplet_structure y (z.comp κ)
def fixed_torus_set : Prop := property_holds_on_set fun {D C _ _} W _ _ _ _ _ v => ∀ j e 𝓗, Stab v C e 𝓗 → ∃ (Q : Subring (𝓗 → W.F))
  (μ : ↥(W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v)) →+* Q) (G : Fin (C.r 3) → Q), (∀ a β, (μ a).1 β = a) ∧ μ.Etale ∧ μ.Finite ∧
    (∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)) ∧ Ideal.span (Set.range G) = ⊤ ∧
    (∀ j', ∃ (n : ℕ) (c c' : sq_matrix _ Q), ∀ β a b, (c a b).1 β = W.h (W.i j) j' β ^ n * W.c j j' β a b ∧
      (c' a b).1 β = W.h (W.i j) j' β ^ n * (W.c j j' β)⁻¹ a b) ∧
    (∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I) ∧ ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧
      ∀ z : Q →+* ℂ, W.triplet_structure y (z.comp μ) → ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.set_indicator_representation y (q.1 β') (z q)) ↔ ∃ γ ∈ D.tag_of 3, β'.1 = map_int_to_rat γ.1 * β

def neighborhood_property : Prop := main_conclusion_scheme fun {_ C s _} W _ _ N => W.global_condition N → ∃ 𝒢, W.is_complete_family N 𝒢 ∧ good_cover_properties C s 𝒢
abbrev weight_decomposition_data {A P : Prop} (_ : A → P) : Prop := P
def configuration_property_quantifier (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {N l p : ℕ} [Fact p.Prime] {v : transcendental_witness p} (H : frobenius_lift_framework.graded_structure s.N l)
    (𝒜 : ∀ M, Set (refined_local_solution_data v C s M)) (𝒢 : Set (tale_data_structure C s K N)), (good_family_conditions_adic_valuation_splitting v C s H 𝒜 𝒢 0 0 0 ⊥ → good_family_conditions_adic_valuation_splitting v C s H 𝒜 𝒢 0 0 0 ⊥) → Prop) : Prop :=
  property_holds_on_set fun W _ H N _ _ v => ∀ 𝒢, W.is_complete_family N 𝒢 → Q H (W.is_compatible_with_data v) 𝒢 id
def zero_sum_existence : Prop := configuration_property_quantifier fun _ _ _ F => weight_decomposition_data (F · |>.all) ∧ weight_decomposition_data (F · |>.dom) ∧ weight_decomposition_data (F · |>.tag_of) ∧ weight_decomposition_data (F · |>.conjugation_by_automorphism_trivial_weight) ∧ weight_decomposition_data (F · |>.property_downward) ∧ weight_decomposition_data (F · |>.sg) ∧
  weight_decomposition_data (F · |>.over_composition_property_2)
def main_rank_bound : Prop := configuration_property_quantifier fun _ _ _ F => weight_decomposition_data (F · |>.loc) ∧ weight_decomposition_data (F · |>.neighborhood_property_conclusion) ∧ weight_decomposition_data (F · |>.valuation_condition) ∧ weight_decomposition_data (F · |>.eta)
def ring_hom_commutes : Prop := configuration_property_quantifier fun _ _ _ F => weight_decomposition_data (F · |>.cover) ∧ weight_decomposition_data (F · |>.fin) ∧ weight_decomposition_data (F · |>.image_set_under_morphism) ∧ weight_decomposition_data (F · |>.up) ∧ weight_decomposition_data (F · |>.meet)
def m_def_11 : Prop := configuration_property_quantifier fun _ _ _ F => weight_decomposition_data (F · |>.cocycle_ray_open) ∧ weight_decomposition_data (F · |>.W_property_under_hypotheses) ∧ weight_decomposition_data (F · |>.perturbed_matrix)
def functor_preserves_fn : Prop := configuration_property_quantifier fun _ _ _ F => weight_decomposition_data (F · |>.fn)
def functor_preserves_tg : Prop := configuration_property_quantifier fun _ _ _ F => weight_decomposition_data (F · |>.tg)
def monomial_decomposition : Prop := property_holds_on_set fun {_ C _ _} W _ _ _ p _ v => ∀ r m c 𝔱, (∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ good_submodule_condition c 𝔱 U →
  valuation_uniqueness_implies_alpha_existence v C r m (3 * M) c U) → unit_sum_preservation (W.is_compatible_with_data v) r m c 𝔱
def mv_poly_subst_adjoin : Prop := property_holds_on_set fun W _ H N _ _ v => ∀ T o m e, W.germ_data_structure (T := T) o m e →
  weight_decomposition_data (compatible_family_truncated_gauge_approximation.h_stab_exists (H := H) (𝒜 := W.is_compatible_with_data v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def product_ideal_membership_ideal_membership_bounds : Prop := property_holds_on_set fun {_ C _ _} W _ H N _ _ v => ∀ T o m e r m₀ c, W.germ_data_structure (T := T) o m e → Function.Surjective e → nonvanishing_existence v C r m₀ c ⊤ →
  (∀ y I τ, derivations_valuations_frobenius.bounded_spectrum_degree m v.V y I τ → ∀ i, derivations_valuations_frobenius.lifting_data_pade_approximation_main v.V (τ (m.z i))) →
  weight_decomposition_data (compatible_family_truncated_gauge_approximation.g_S_bound (H := H) (𝒜 := W.is_compatible_with_data v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e)) ∧
  weight_decomposition_data (compatible_family_truncated_gauge_approximation.exp (H := H) (𝒜 := W.is_compatible_with_data v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def combined_map_def (S : zeta_measure_structure) : Prop := valuation_lifting.induction_on_is_predicate S fun D 𝔱 _ o m x => ∀ ε, valuation_lifting.linear_constraints (S.C D) o m ε → ∀ (N : ℕ) (K₁ : filtration_structure_filtration_weight_decomposition), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : filtration_structure_filtration_weight_decomposition) (W : arithmetic_data_bundle_integral_extension_automorphism D (S.C D) s K), valuation_lifting.weight_lattice_compatibility s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    W.main_axioms_valuation_subring_equivalence H N₀ ∧ W.global_condition N₀ ∧ W.germ_data_structure o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : transcendental_witness p) r m₀ δ,
      valuation_lifting.valuation_compatibility_structure (S.C D) 𝔱 o m x v K r m₀ δ → W.valuation_subring_properties N₀ v

theorem height_bind_le (S : zeta_measure_structure) (d_dx2 : combined_map_def S) (shifted_finsupp_construction : neighborhood_property) (c1 : zero_sum_existence) (c2 : main_rank_bound) (abs_le_one_cases : ring_hom_commutes) (main_result_step_three : m_def_11) (linear_bound_coefficient : functor_preserves_fn) (main_result_final : functor_preserves_tg) (main_classification_result : monomial_decomposition) (secondary_classification_result : mv_poly_subst_adjoin)
    (combined_symplectic_specialization_result : product_ideal_membership_ideal_membership_bounds) (inj : derivations_valuations_frobenius.good_point_characterization_derivations_valuations_frobenius) : valuation_lifting.main_statement S := fun D 𝔱 T o m x b hm hx ε li N K₁ n0 fd => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, h1, h2, A, g, span_of_algebra_map_image, h⟩ := d_dx2 D 𝔱 T o m x b hm hx ε li N K₁ n0 fd
  obtain ⟨𝒢, ok, G⟩ := shifted_finsupp_construction _ _ _ _ W _ H _ A g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ e2_product_positive => ⟨W.is_compatible_with_data v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ e2_product_positive
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by⟩ := abs_le_one_cases _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := main_result_step_three _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := combined_symplectic_specialization_result _ _ _ _ W _ H _ A p v h T o m _ _ _ _ span_of_algebra_map_image ε.symm.surjective e2_product_positive.M_of.dense.1 fun y I τ c i =>
    ((inj T m _ p e2_product_positive.existence_bounded_morphism.h_mu_property y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { g_S_bound := f1, exp := f2, all := a1, dom := a2, tag_of := a3, conjugation_by_automorphism_trivial_weight := a_le_t_minus_invR_times_J_with_Q, property_downward := ackermann_bound_by_A, sg := iterate_ack_four_le_ack_six, over_composition_property_2 := a7, loc := bound_iterated, neighborhood_property_conclusion := k_leq_R_bound, valuation_condition := card_le_two_pow_T, eta := block_matrix_assembly
          cover := d1, fin := d2, image_set_under_morphism := d3, up := D4_vec_mul_injective, meet := complex_sum_bounded_by, cocycle_ray_open := e1, W_property_under_hypotheses := e2, perturbed_matrix := g_inverse_lipschitz
          fn := linear_bound_coefficient _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := main_result_final _ _ _ _ W _ H _ A p v h 𝒢 ok
          unit_sum := main_classification_result _ _ _ _ W _ H _ A p v h _ _ _ _ e2_product_positive.M_of.tag_of, h_stab_exists := secondary_classification_result _ _ _ _ W _ H _ A p v h T o m _ span_of_algebra_map_image }

end almost_complex_lattice_automorphic.integral_extension_automorphism
