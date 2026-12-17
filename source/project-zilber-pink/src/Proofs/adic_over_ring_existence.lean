import Proofs.tale_solvability_condition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : transcendental_witness p) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {M : ℕ}
def renaming_disjoint_prop (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) : Prop := ∀ x : vec_2 D.n ℂ, (∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) → ((∀ i, x i ∈ v.V) ↔ ∀ i, (le_pow_base_bound α *ᵥ x) i ∈ v.V)
def local_data_structure_local_embedding_approximation_2 (D : data_bundle_almost_complex_lattice_automorphic) (M j : ℕ) (o : Prop) (α₀ : sq_matrix D.n ℚ) : Set (sq_matrix D.n ℚ) := {α | multiplier_structure D D (p ^ j) α ∧ Eqv p M α α₀ ∧ (o → renaming_disjoint_prop v D α)}
variable {v} (a a' : refined_local_solution_data v C s M)
structure structure_main_conditions (𝓗 : Set (sq_matrix D.n ℚ)) (B : Type) [CommRing B] (ι : a.R →+* B) (ι' : a'.R →+* B) (ω : B) (ζ : v.V) (e : ℕ)
    (c : sq_matrix s.N B) : Prop where
  fin : (ι.range ⊔ ι'.range).subtype.Finite ∧ ∃ q : ℕ, q.Coprime p ∧ ω ^ q = 1 ∧ ζ ^ q = 1
  special_mu_set : ∀ x x' (Γ : sq_matrix s.N ℂ), (∃ z : B →+* v.V, z ω = ζ ∧ z.comp ι = x ∧ z.comp ι' = x' ∧ Γ = c.map fun b => (z b : ℂ)) ↔
    ∃ α ∈ 𝓗, ∃ y E E', a.is_pull_family x y E ∧ a'.is_pull_family x' (transpose_2 α y) E' ∧ (p : ℂ) ^ e • (E' * le_pow_base_bound α) = Γ * E
  lie : strict_weight_vanishing c ∧ commutation_scaling_condition s ((p : B) ^ e) c
  shift_deriv : ∀ i, ∃ (k : ℕ) (d : Derivation ℤ B B), (∀ f, d (ι f) = p ^ k * ι (a.d i f)) ∧
    (∀ f, d (ι' f) = ∑ j, ι' (a'.d j f) * d (ι' (a'.t j))) ∧ c.map d + c * ad s.L B ((p : B) ^ k • fun r => ι (a.A i r)) =
      ad s.L B (∑ j, d (ι' (a'.t j)) • fun r => ι' (a'.A j r)) * c
  alg : ∀ b, (b ∈ Set.range (ι' ∘ a'.t) ∨ ∃ i j, b = c i j) → (∃ P : Polynomial a.R, P ≠ 0 ∧ P.eval₂ ι b = 0) ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : B →+* F), IsAlgebraic (z.comp ι).range (z b)
  extract_witness_from_existential_bounded_field_degree_framework : ∀ i f, total_variable_type a' i f → ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (z : B →+* K), (∀ r, z (ι r) ∈ O) →
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (ι' (f l)) ≠ 0 ∧ ∀ l', z (ι' (f l')) / z (ι' (f l)) ∈ O
def approximation_germ_main (𝒜 : ∀ M, Set (refined_local_solution_data v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ a' ∈ 𝒜 (3 * M), ∀ j o α₀,
  ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ e c, structure_main_conditions a a' (local_data_structure_local_embedding_approximation_2 v D (3 * M) j o α₀) B ι ι' ω ζ e c
def adic_compatibility_condition {A : Type} [CommRing A] {W₀ : Subring v.V} (j : W₀ →+* A) (ξ : a.R →+* A) : Prop :=
  ∃ x y E, a.is_pull_family x y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w : W₀, w.1 = x c ∧ ξ c = j w
def over_ring_existence (𝒜 : ∀ M, Set (refined_local_solution_data v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ b ∈ 𝒜 (3 * M), ∀ i f i' f', total_variable_type a i f →
  total_variable_type b i' f' → ∀ (A : Type) [CommRing A] (W₀ : Subring v.V) (j : W₀ →+* A) ξ index_map_2, IsAdicComplete (Ideal.span {(p : A)}) A →
    IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ c ∈ 𝒜 (3 * M), ∀ x y E r, c.is_pull_family x y E → (∀ i, c.d i r = 0) → x r ∈ W₀) →
    adic_compatibility_condition a j ξ → adic_compatibility_condition b j index_map_2 → (∀ l l', ξ (f l) * index_map_2 (f' l') = ξ (f l') * index_map_2 (f' l)) → ∃ γ ∈ D.tag_of 3, ∃ c ∈ 𝒜 (3 * M),
      ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' (map_int_to_rat γ.1) ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = index_map_2 ∧ adic_compatibility_condition c j ζ

end almost_complex_lattice_automorphic.matrix_degree_bounded
