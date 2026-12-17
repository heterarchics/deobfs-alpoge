import Proofs.nonarchimedean_matrix_bounds
import Proofs.lie_adjugation_padic_approx

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix NumberField
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (is_clearable_by_scaling)
open E (vector_field_and_frame_conditions valuation_det_bounds)
open lie_adjugation_intertwining (is_integer_matrix_integer_matrix_properties height_growth_structure circuit_element toroidal_decomposition_data paired_relation_structure orthogonal_idempotent_decomposition_spectral_decomposition_core closure_transfer_across_spans complex_analytic_bound)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open W (irreducibility_and_nonzero)

section
variable {n n' : ℕ} (L : structure_alt_jac n) (L' : structure_alt_jac n') {K : Type} [Field K]
structure weight_space_structure (T : Submodule K (vec_2 n K)) where
  m : ℕ
  z : Fin m → vec_2 n K
  π : Fin m → sq_matrix n K
  α : Fin m → vec_2 n K →ₗ[K] K
  star_pair_index : Fin m → Fin m
  A : Fin m → Fin m → ℤ
  dec : ∀ y, y - ∑ i, π i *ᵥ y ∈ T ∧ ∀ i, π i *ᵥ y ∈ Submodule.span K {z i}
  existence_of_commuting_projection : ∀ i, z i ≠ 0 ∧ π i *ᵥ z i = z i ∧ (∀ j, j ≠ i → π j *ᵥ z i = 0) ∧ ∀ s ∈ T, π i *ᵥ s = 0
  span_covers_top : ∀ s ∈ T, (∀ s' ∈ T, ad L K s *ᵥ s' = 0) ∧ ∀ i, ad L K s *ᵥ z i = α i s • z i ∧ α (star_pair_index i) s = -α i s
  inj : ∀ i j, (∀ s ∈ T, α i s = α j s) → i = j
  co : ∀ i, ad L K (z i) *ᵥ z (star_pair_index i) ∈ T ∧ A i i = 2 ∧ ∀ j, α j (ad L K (z i) *ᵥ z (star_pair_index i)) = A i j ∧ |A i j| ≤ n
def theta_function_properties_trace_identities_and_valuation_bounds (e : sq_matrix n K) : Prop := e * e = e ∧ eᵀ * transpose_relation L K = transpose_relation L K * e ∧ (∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) ∧
  (∃ a, ad L K (e *ᵥ a) * e ≠ 0) ∧ ∀ V ≤ LinearMap.range e.mulVecLin, (∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V) →
    V = ⊥ ∨ V = LinearMap.range e.mulVecLin
def analytic_path_structure (e : sq_matrix n K) (e' : sq_matrix n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop := theta_function_properties_trace_identities_and_valuation_bounds L e ∧ theta_function_properties_trace_identities_and_valuation_bounds L' e' ∧ ψ * e = ψ ∧
  LinearMap.range ψ.mulVecLin = LinearMap.range e'.mulVecLin ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
variable {L} {T T' : Submodule K (vec_2 n K)} (R : weight_space_structure L T) (v : Val K)
def weight_space_structure.c (i : Fin R.m) : vec_2 n K := ad L K (R.z i) *ᵥ R.z (R.star_pair_index i)
def weight_space_structure.bounded_by_s_class (e : sq_matrix n K) : Prop := (∀ s ∈ T, ad L K s * e = e * ad L K s) ∧ (∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.star_pair_index i →
  ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0) ∧ 2 ≤ Module.finrank K ↥(LinearMap.range e.mulVecLin ⊓ T)
def weight_space_structure.hypothesis_structure_nonzero_weights (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := ∀ i y s, 0 ≤ s → OpSubgroupStructure v s (φ *ᵥ y) → OpSubgroupStructure v (b * s) (φ *ᵥ R.π i *ᵥ y)
def weight_space_structure.TransferData (e : sq_matrix n K) (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := (∀ i, e *ᵥ R.z i = R.z i → ∀ j k,
  v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k) ≤ b) ∧
  ∀ s ∈ T, ∀ r, 0 ≤ r → (∀ i, e *ᵥ R.z i = R.z i → v.ν (R.α i s) ≤ r) → OpSubgroupStructure v (b * r) (φ *ᵥ e *ᵥ s)
variable (L)
def Is (e : sq_matrix n K) (ψ : Matrix (Fin n') (Fin n) K) (𝒜 : Subgroup (GL (Fin n) K)) : Prop := 𝒜 ≤ bounded_kernel_set L v 1 ⊓ monotone_sub {e} ∧
  ∀ g ∈ 𝒜, ∀ y s, OpSubgroupStructure v s (ψ *ᵥ y) → OpSubgroupStructure v s (ψ *ᵥ g.1 *ᵥ y)
def weight_data_structure_analytic_structural_axioms (c : ℕ) (e : sq_matrix n K) (ψ : Matrix (Fin n') (Fin n) K) (T : Submodule K (vec_2 n K)) (a : vec_2 n K) : Prop :=
  a ∈ T ∧ a ≠ 0 ∧ e *ᵥ a = a ∧ bounded_representation_data L c a ∧ ∀ σ : K ≃+* K, (∀ x, v.ν (σ x) = v.ν x) → e.map σ = e → ψ.map σ = ψ →
    (∀ s, σ ∘ s ∈ T ↔ s ∈ T) → σ ∘ a = a
variable {L} [CharZero K] (R' : weight_space_structure L T')
structure subspace_data_structure (c : ℕ) (b : ℝ) (e : sq_matrix n K) (e' : sq_matrix n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop where
  ok : base_change_data L v c b ∧ base_change_data L' v c b
  embed_to_r_vector : analytic_path_structure L L' e e' ψ ∧ R.bounded_by_s_class e ∧ R'.bounded_by_s_class e
  extract_witness_from_existential_bounded_field_degree_framework : lifting_condition_integrality_embedding_bounded v b e ∧ lifting_condition_integrality_embedding_bounded v b e' ∧ (∀ i, lifting_condition_integrality_embedding_bounded v b (R.π i)) ∧ (∀ i, lifting_condition_integrality_embedding_bounded v b (R'.π i)) ∧ R.hypothesis_structure_nonzero_weights v ψ b ∧ R'.hypothesis_structure_nonzero_weights v ψ b
structure auxiliary_element_data (T' : Submodule K (vec_2 n K)) (c : ℕ) (e : sq_matrix n K) (μ h x E F hw : vec_2 n K) (B : Prop) : Prop where
  ty : weight_decomposition_data L c e h x E F B
  mem : h ∈ T ∧ x ∈ T ∧ E ∈ Set.range R.z ∧ F ∈ Set.range R.z ∧ (x - e *ᵥ x = μ - e *ᵥ μ ∨ e *ᵥ x = x)
  w : hw ∈ T' ∧ e *ᵥ hw = hw ∧ hw ≠ 0 ∧ bounded_representation_data L c hw
variable (L) in
def shift_le_x (T : Submodule K (vec_2 n K)) (c : ℕ) (e : sq_matrix n K) (ψ : Matrix (Fin n') (Fin n) K) (h hw : vec_2 n K) (r : ℝ) : Prop :=
  (∀ i, witt_congruence_pair v r (lo L hw i) (lo L h i) ∧ witt_congruence_pair v r (lo L h i) (lo L hw i)) ∧ (∃ a, weight_data_structure_analytic_structural_axioms L v c e ψ T a) ∧
  ∀ 𝒜, Is L v e ψ 𝒜 → (peirce_condition L v h r).relIndex 𝒜 ≠ 0 ∧ (peirce_condition L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n
end

def main_theorem_statement_weight_decomposition_proximity : Prop := ∀ n n' (L : structure_alt_jac n) (L' : structure_alt_jac n') (K : Type) [Field K] [CharZero K] T (R : weight_space_structure L T) (e : sq_matrix n K) e' ψ,
  (transpose_relation L K).det ≠ 0 → (transpose_relation L' K).det ≠ 0 → analytic_path_structure L L' e e' ψ → R.bounded_by_s_class e → (∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0) ∧
  (∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ transpose_relation L' K *ᵥ ψ *ᵥ b =
    q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace) ∧ (∀ s ∈ T, e *ᵥ s ∈ T) ∧ ∀ i, (e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0) ∧
    ((∀ s ∈ T, R.α i (e *ᵥ s) = 0) → ad L K (R.z i) * e = 0) ∧ (e *ᵥ R.z i = R.z i → e *ᵥ R.z (R.star_pair_index i) = R.z (R.star_pair_index i) ∧
      bounded_representation_data L 2 (R.c i) ∧ ∀ j, j ≠ i → j ≠ R.star_pair_index i → |R.A i j| ≤ 1)
def property_holds_on_set (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : structure_alt_jac n} (_ : structure_alt_jac n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (vec_2 n K)},
    weight_space_structure L T → weight_space_structure L T' → Val K → ℝ → sq_matrix n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (L : structure_alt_jac n) (L' : structure_alt_jac n') (K : Type) [Field K] [CharZero K] T T' (R : weight_space_structure L T) (R' : weight_space_structure L T') (v : Val K) b e e' ψ,
    subspace_data_structure L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def growth_bound_def : Prop := property_holds_on_set fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.TransferData v e ψ (b ^ C) ∧ R.TransferData v e e (b ^ C) ∧
  ∀ a ∈ T, bounded_representation_data L c a → OpSubgroupStructure v (b ^ C) a
def step_4_factorization_property : Prop := property_holds_on_set fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, weight_data_structure_analytic_structural_axioms L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', submodule_extension_structure L v c V a r u ∧ submodule_extension_structure L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def weight_inclusion : Prop := ∀ n, ∃ c₀, ∀ c, c₀ ≤ c → ∀ (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K] T (R : weight_space_structure L T) (e : sq_matrix n K) μ a,
  (transpose_relation L K).det ≠ 0 → theta_function_properties_trace_identities_and_valuation_bounds L e → R.bounded_by_s_class e → μ ∈ T → bounded_representation_data L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → bounded_representation_data L c a →
  ∃ h x E F B, auxiliary_element_data R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def ranking_property : Prop := property_holds_on_set fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, bounded_representation_data L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, auxiliary_element_data R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ shift_le_x L v T c e ψ h hw r

structure transcendental_witness (l : ℕ) [Fact l.Prime] extends Val ℂ where
  κ : ℚ_[l] →+* ℂ
  nm : ∀ a, ν (κ a) = ‖a‖
  iso : ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → ∀ z, ν (σ z) = ν z
  fix : ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → σ z = z) → z ∈ κ.range
  matrix_conjugate : ∀ (σ : ℂ ≃+* ℂ) (F : vector_field_and_frame_conditions), FiniteDimensional ℚ F → (∀ z ∈ F, ν (σ z) < 1 ↔ ν z < 1) →
    ∃ ρ : ℂ ≃+* ℂ, (∀ a, ρ (κ a) = κ a) ∧ ∀ z ∈ F, ρ z = σ z
def transcendental_witness.direct_sum_decomposition {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) (σ : ℂ ≃+* ℂ) : Prop := ∀ a, σ (v.κ a) = v.κ a
def is_vanishing_on_set (F : vector_field_and_frame_conditions) (σ τ : ℂ ≃+* ℂ) : Prop := ∀ z ∈ F, σ z = τ z
def uniform_bounded_prime_existence : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (transcendental_witness l) ∧ (∀ (v : Val ℂ) z, IsIntegral ℤ z → v.ν z ≤ 1) ∧
  ∀ (d a : ℕ) (z : ℂ), (minpoly ℚ z).natDegree ≤ d → IsIntegral ℤ ((l : ℂ) ^ (a + 1) * z) → ¬ IsIntegral ℤ ((l : ℂ) ^ a * z) →
    ∃ v : transcendental_witness l, (l : ℝ) ^ (a + 1) ≤ v.ν z ^ (2 * d)
def product_formula_bound : Prop := ∀ (F : vector_field_and_frame_conditions) [NumberField F] (ξ : F) (s : ℚ) (R : ℝ), ξ ≠ 0 → s ≠ 0 → (∀ τ : F →+* ℂ, ‖τ ξ‖ ≤ R) →
  (∀ (l : ℕ) [Fact l.Prime], ∃ v : transcendental_witness l, ∏ τ : F →+* ℂ, v.ν (τ ξ) ≤ ‖(s : ℚ_[l])‖) → |(s : ℝ)| ≤ R ^ Module.finrank ℚ F
def torsion_point_count_bound : Prop := ∀ d, ∃ c : ℕ, ∀ (F : vector_field_and_frame_conditions) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def galois_finite_fiber_bound : Prop := ∃ c : ℕ, ∀ f, ∃ F : vector_field_and_frame_conditions, FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : transcendental_witness l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.direct_sum_decomposition σ → ∃ τ ∈ s, is_vanishing_on_set F σ τ
def subfield_integral_element : Prop := ∀ d, ∃ c : ℕ, ∀ (F K : vector_field_and_frame_conditions) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def list_extension_existence : Prop := ∀ d, ∃ c : ℕ, ∀ (F : vector_field_and_frame_conditions) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, transcendental_witness l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).direct_sum_decomposition ρ ∧ is_vanishing_on_set F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).direct_sum_decomposition ρ ∧ is_vanishing_on_set F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def divisor_function_power_bound : Prop := ∀ k : ℕ, ∃ c : ℕ, ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card

def is_integer_matrix_shimura_heights_and_zariski_topology {a b : Type} (q : ℕ) (A : Matrix a b ℂ) : Prop := ∀ i, is_integer_matrix_integer_matrix_properties (((q : ℂ) • A) i)
def matrix_entries_in_field_weight_decomposition_proximity {a b : Type} (F : vector_field_and_frame_conditions) (A : Matrix a b ℂ) : Prop := ∀ i j, A i j ∈ F
structure triangular_group_structure {D : data_bundle_almost_complex_lattice_automorphic} (x : vec_2 D.n ℝ) {𝔱 : nat_le_mul_class D.n} (δ : sq_matrix D.n ℚ) (R : weight_space_structure D.L (cons_bit 𝔱)) (F : vector_field_and_frame_conditions) (q : ℕ) : Prop where
  pt : D.good_sequence_properties 𝔱 x ∧ 0 < q ∧ Lie.matrix_entrywise_bounded_analytic F
  pr : ∀ i, R.π i ∈ Algebra.adjoin ℂ {map_ofReal_formula δ} ∧ is_integer_matrix_shimura_heights_and_zariski_topology q (R.π i) ∧ matrix_entries_in_field_weight_decomposition_proximity F (R.π i) ∧ (∀ j, R.z i j ∈ F) ∧
    (R.π i).map star = R.π (R.star_pair_index i) ∧ ∀ σ : ℂ ≃+* ℂ, ∃ j, (R.π i).map σ = R.π j
  to_onnf_abbrev : ∀ c, ∀ a ∈ cons_bit 𝔱, bounded_representation_data D.L c a → star a = -a ∧ ∀ j, a j ∈ F
def existence_of_reduction : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, irreducibility_and_nonzero D → ∃ c : ℕ, ∀ y U t (E : ℕ) x 𝔱 δ, toroidal_decomposition_data D y U t E x 𝔱 δ → ∃ (R : weight_space_structure D.L (cons_bit 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ triangular_group_structure x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
structure decomposition_data_weight_decomposition_proximity (D : data_bundle_almost_complex_lattice_automorphic) (U 𝔱 : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (e ε : sq_matrix D.n ℂ) (μ : vec_2 D.n ℂ) (w : GL (Fin D.n) ℂ) (q : ℕ) : Prop where
  fa : ε * ε = ε ∧ ε * e = e ∧ ε ∈ exists_commute D.L ℂ ∧ ∀ ω ∈ exists_commute D.L ℂ, ∃ z : ℂ, ε * ω = z • ε
  mu : μ ∈ cons_bit 𝔱 ∧ ε *ᵥ μ = μ ∧ bounded_representation_data D.L 1 μ ∧ e *ᵥ μ ≠ 0 ∧ μ - e *ᵥ μ ∈ cons_bit (complex_analytic_bound D U t) ∧ complex_analytic_bound D U t ≤ 𝔱
  ww : w ∈ G D.L ℂ ∧ w.1 * e = e ∧ (∀ a ∈ cons_bit 𝔱, w ∈ of_lb_and a) ∧ 0 < q ∧ is_integer_matrix_shimura_heights_and_zariski_topology q w.1 ∧ is_integer_matrix_shimura_heights_and_zariski_topology q w⁻¹.1 ∧
    (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧ ∀ k ∈ G D.L ℂ, (k ∈ monotone_sub {e} → (∀ a ∈ cons_bit (complex_analytic_bound D U t), k ∈ of_lb_and a) → k ∈ monotone_sub {w.1}) ∧
      ∀ a, a ≠ 0 → e *ᵥ a = a → k ∈ monotone_sub {w.1} ⊓ of_lb_and a → k ∈ monotone_sub {e}
def idempotent_decomposition_bound : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : weight_space_structure D.L (cons_bit 𝔱)) F, height_growth_structure D y U t B → circuit_element D U e →
  toroidal_decomposition_data D y U t E x 𝔱 δ → triangular_group_structure x δ R F q → R.bounded_by_s_class e ∧ matrix_entries_in_field_weight_decomposition_proximity F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ decomposition_data_weight_decomposition_proximity D U 𝔱 t e ε μ w q'
def extension_step_statement : Prop := ∀ D D' : data_bundle_almost_complex_lattice_automorphic, ∃ (c : ℕ) (F₀ : vector_field_and_frame_conditions), FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.stewart_theorem_identity U y → D'.stewart_theorem_identity U' y' → paired_relation_structure ψ U U' β e e' → D.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D U) N → D'.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D' U') N' →
    analytic_path_structure D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, is_vanishing_on_set F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : weight_space_structure D.L T), R.bounded_by_s_class e →
      0 < c ∧ is_integer_matrix_shimura_heights_and_zariski_topology (c * N ^ 2) e ∧ is_integer_matrix_shimura_heights_and_zariski_topology (c * N' ^ 2) e'
end almost_complex_lattice_automorphic.weight_decomposition_proximity
