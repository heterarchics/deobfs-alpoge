import Proofs.analytic_equiv_bounds
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def cocycle_like_condition {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def int_to_rat_coe {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def nonvanishing_eval_bound : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → cocycle_like_condition y → P.totalDegree ≤ m → (∃ γ, eval (int_to_rat_coe (y γ)) P ≠ 0) →
    ∃ γ, sub_module_closure_inductive A ((m + 1) ^ Fintype.card p) γ ∧ eval (int_to_rat_coe (y γ)) P ≠ 0
def simultaneous_nonvanishing_number_theoretic_transfer : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), cocycle_like_condition y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def antitone_cone_extension : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → cocycle_like_condition y → ∃ w : Fin K → G,
    (∀ j, sub_module_closure_inductive A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, int_to_rat_coe (y γ) ∈ Submodule.span ℚ ((fun j => int_to_rat_coe (y (w j))) '' s)
def main_implication_group : Prop := nonvanishing_eval_bound → simultaneous_nonvanishing_number_theoretic_transfer → antitone_cone_extension
def bounded_linear_independence_and_determinant : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, int_to_rat_coe z ∈ Submodule.span ℚ (int_to_rat_coe '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def existence_with_embedding : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → indexed_function g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → cocycle_like_condition y → 2 ≤ B → (∀ k γ, sub_module_closure_inductive A k γ → bounded_by_m (B ^ (k + 1)) (y γ)) →
  ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ φ : indexed_function g ℤ →+ indexed_function g ℤ,
    (∀ γ, derivation_structure_standard_etale_charts l (φ (y γ))) ∨ fraction_ring_embedding K c fun γ => derivation_structure_standard_etale_charts l (φ (y γ))
def main_implication_smooth_number_theoretic_transfer : Prop := antitone_cone_extension → bounded_linear_independence_and_determinant → existence_with_embedding
def ring_homomorphism_properties : Prop := ∀ g, (∀ γ δ : multiplicative_submultiplicative g, kronecker_conjugation_matrix (γ * δ) = kronecker_conjugation_matrix γ * kronecker_conjugation_matrix δ) ∧ kronecker_conjugation_matrix (1 : multiplicative_submultiplicative g) = 1 ∧
  (∀ γ : multiplicative_submultiplicative g, approx_mod_integer 4 γ.1 1 → derivation_structure_standard_etale_charts 4 (kronecker_conjugation_matrix γ - 1)) ∧ (∀ x : real_matrix g ℤ, int_to_real_matrix (commutator_kronecker x) = commutator_kronecker (toR (int_to_rat_matrix x))) ∧
  (∀ x : real_matrix g ℝ, (commutator_kronecker x).map ofReal = commutator_kronecker (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : indexed_function g R) A, primrec_fst_of_tuple (y * z) A = primrec_fst_of_tuple y (primrec_fst_of_tuple z A)) ∧
    (∀ y z : indexed_function g R, (∀ A, primrec_fst_of_tuple y A = primrec_fst_of_tuple z A) → y = z) ∧ (∀ x A : real_matrix g R, primrec_fst_of_tuple (commutator_kronecker x) A = x * A - A * x) ∧
    (∀ (γ : multiplicative_submultiplicative g) (A : real_matrix g R), primrec_fst_of_tuple ((kronecker_conjugation_matrix γ).map (Int.cast : ℤ → R)) A = conjugate_by_gamma_group_action_analytic_solution R γ A ∧
      (kronecker_conjugation_matrix γ).map (Int.cast : ℤ → R) * commutator_kronecker A = commutator_kronecker (conjugate_by_gamma_group_action_analytic_solution R γ A) * (kronecker_conjugation_matrix γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : real_matrix g R →ₗ[R] indexed_function g R, ∀ x, φ x = commutator_kronecker x) ∧
    (∀ x y : real_matrix g R, commutator_kronecker (x * y - y * x) = commutator_kronecker x * commutator_kronecker y - commutator_kronecker y * commutator_kronecker x) ∧
    ∀ a : real_matrix g R, a * a = -1 → left_minus_right_mul a a * (left_minus_right_mul a a ^ 2 + 4) * (left_minus_right_mul a a ^ 2 + 16) = 0
def finite_zero_set_witness : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* multiplicative_submultiplicative g) (A : Set G) (y : indexed_function g ℤ) (B : ℝ), 2 ≤ B →
  bounded_by_m B y → (∀ a ∈ A, bounded_by_m B (σ a).1 ∧ bounded_by_m B (σ a)⁻¹.1 ∧ bounded_by_m B (σ' a).1 ∧ bounded_by_m B (σ' a)⁻¹.1) →
  (∀ k γ, sub_module_closure_inductive A k γ → bounded_by_m ((B ^ c) ^ (k + 1)) (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹) ∧ bounded_by_m ((B ^ c) ^ (k + 1)) (kronecker_conjugation_matrix (σ γ)) ∧
    bounded_by_m ((B ^ c) ^ (k + 1)) (kronecker_conjugation_matrix (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, sub_module_closure_inductive A c (w i)) ∧
    LinearIndependent ℝ (fun i => int_to_real_matrix (kronecker_conjugation_matrix (σ (w i)) * y * kronecker_conjugation_matrix (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      int_to_real_matrix (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹) ∈ real_span_of_integer_set (Set.range fun i => kronecker_conjugation_matrix (σ (w i)) * y * kronecker_conjugation_matrix (σ' (w i))⁻¹)
def ring_homomorphism_properties_imply_lattice_extension : Prop := ring_homomorphism_properties → finite_zero_set_witness
def adjugate_trace_bound : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def flat_instance_indexed_norm_entropy_fiber (g : ℕ) (R : Type) [CommRing R] : indexed_function g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def block_count_from_fintype {R : Type} [CommRing R] (y z : indexed_function g R) : R := (y * flat_instance_indexed_norm_entropy_fiber g R * zᵀ * flat_instance_indexed_norm_entropy_fiber g R).trace
def positive_definite_endomorphism (a : real_matrix g ℝ) : Module.End ℝ (indexed_function g ℝ) := 1 + (1 / 24 : ℝ) • (left_minus_right_mul a a ^ 2 * (left_minus_right_mul a a ^ 2 + 16))
def positive_definite_trace_identity : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ symm_implies g, ∃ H : indexed_function g ℝ, H.PosDef ∧
  (∀ y z, block_count_from_fintype y (positive_definite_endomorphism (cast_to_complex τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, bounded_by_m B (cast_to_complex τ) → bounded_by_m (B ^ 2) H ∧ bounded_by_m (B ^ 2) H⁻¹) ∧
  ∀ A B : real_matrix g ℝ, (fun p : fin_g_coproduct g × fin_g_coproduct g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * cast_to_complex τ * B * cast_to_complex τ * J (Fin g) ℝ).trace
def main_implication_positive_definite_number_theoretic_transfer : Prop := inverse_sq_list → ring_homomorphism_properties → positive_definite_trace_identity
def bounded_communicator_existence : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, compatible_tau_lie 𝔩 τ → projection_structure_step_filtration_projection 𝔩 N v → left_minus_right_mul (cast_to_complex τ) (cast_to_complex τ) (int_to_real_matrix v) = 0 ∧
  (∀ y, block_count_from_fintype (y * int_to_real_matrix v - int_to_real_matrix v * y) (positive_definite_endomorphism (cast_to_complex τ) (y * int_to_real_matrix v - int_to_real_matrix v * y)) ≤ 4 * N ^ 2 * block_count_from_fintype y (positive_definite_endomorphism (cast_to_complex τ) y)) ∧
  (∀ B, 1 ≤ B → bounded_by_m B (cast_to_complex τ) → bounded_by_m (C * N * B ^ 4) v) ∧ (∀ x, left_minus_right_mul x x (int_to_real_matrix v) = 0 → x ∈ real_span_lie 𝔩.normalizer) ∧
  ∀ (α : multiplicative_submultiplicative g) coset_elem, galois_descent_data_galois_descent_framework (int_to_rat_matrix α.1) 𝔩 coset_elem → projection_structure_step_filtration_projection coset_elem N (kronecker_conjugation_matrix α * v * kronecker_conjugation_matrix α⁻¹)
def bounded_communicator_implication_number_theoretic_transfer : Prop := inverse_sq_list → pade_approximation_main → analytic_coordinate_subalgebra → gram_matrix_determinant → ring_homomorphism_properties → positive_definite_trace_identity → bounded_communicator_existence
def linear_independent_divisibility : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → indexed_function g ℤ) (B : ℝ), compatible_tau_lie 𝔩 τ → projection_structure_step_filtration_projection 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, bounded_by_m B (x i)) → LinearIndependent ℝ (fun i => int_to_real_matrix (x i)) →
  Stab (left_minus_right_mul (cast_to_complex τ) (cast_to_complex τ)) (Set.range x) → (∀ y ∈ real_span_of_integer_set (Set.range x), y * int_to_real_matrix v = int_to_real_matrix v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, derivation_structure_standard_etale_charts l (x i * v - v * x i)) → l ∣ m
def linear_independent_divisibility_implication : Prop := adjugate_trace_bound → positive_definite_trace_identity → bounded_communicator_existence → linear_independent_divisibility
def injective_indexing_and_centralizer_stability : Prop := ∀ g, (∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, cast_to_complex τ * cast_to_complex τ' = cast_to_complex τ' * cast_to_complex τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯, smooth_nonvanishing_theta_structure ρ 𝒯 → smooth_nonvanishing_theta_structure ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ symm_implies g}) ∧
    ∀ i j (Λ : Set (indexed_function g ℤ)), (∀ γ, ∀ y ∈ Λ, kronecker_conjugation_matrix (ρ j γ) * y * kronecker_conjugation_matrix (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      left_minus_right_mul (cast_to_complex (τ j)) (cast_to_complex (τ i)) (int_to_real_matrix y) ∈ real_span_of_integer_set Λ → ∀ γ, left_minus_right_mul (cast_to_complex (τ j)) (cast_to_complex (τ i)) (int_to_real_matrix (kronecker_conjugation_matrix (ρ j γ) * y * kronecker_conjugation_matrix (ρ i γ)⁻¹)) ∈ real_span_of_integer_set Λ
def injective_indexing_implication : Prop := inverse_sq_list → inductive_hypothesis → ring_homomorphism_properties → injective_indexing_and_centralizer_stability
def Core {G : Type} [Group G] (σ : G →* multiplicative_submultiplicative g) (𝔥 : Lie g) (τ : valuation_ring_structure g) : Prop :=
  ∃ x : real_matrix g ℝ, subring_second_projection_condition x ∧ (∀ γ, conjugate_by_gamma_group_action_analytic_solution ℝ (σ γ) x ∈ real_span_lie 𝔥.normalizer) ∧ x * cast_to_complex τ ≠ cast_to_complex τ * x
def approx_condition_A {G : Type} [Group G] (σ : G →* multiplicative_submultiplicative g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, bounded_by_m B (σ a).1 ∧ bounded_by_m B (σ a)⁻¹.1
def good_pair_condition_algebraic_independence_heights_3 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, smooth_nonvanishing_theta_structure ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, approx_condition_A (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, compatible_tau_lie 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : indexed_function g ℤ), (∀ γ, derivation_structure_standard_etale_charts l (kronecker_conjugation_matrix (ρ true γ * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def bounded_communicator_or_core_implication : Prop := inverse_sq_list → ring_homomorphism_properties → finite_zero_set_witness → bounded_communicator_existence → linear_independent_divisibility → injective_indexing_and_centralizer_stability → good_pair_condition_algebraic_independence_heights_3
def galois_root_adjoin : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  smooth_nonvanishing_theta_structure ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → approx_condition_A (ρ false) A B → bounded_by_m B (commutator_kronecker ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → subring_second_projection_condition ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, compatible_tau_lie 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, derivation_structure_standard_etale_charts l (commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def orthogonal_complement_implies_valuation_condition : Prop := inverse_sq_list → ring_homomorphism_properties → finite_zero_set_witness → bounded_communicator_existence → linear_independent_divisibility → galois_root_adjoin
def emptiness_of_extension : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 𝔥 witness_lie (N : ℕ), smooth_nonvanishing_theta_structure ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, lie_ideal_commutator_condition 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → lie_ideal_commutator_condition witness_lie (τ false) → is_dense_orbit_condition (witness_lie : Set (real_matrix g ℚ)) N →
  compatible_tau_lie witness_lie (s false) → choice_admissibility (s false) ((N + 2) ^ c)
def bounded_order_from_core_implication : Prop := inverse_sq_list → inductive_hypothesis → pade_approximation_main → analytic_coordinate_subalgebra → gram_matrix_determinant → galois_gl_finite_fiber → field_descent_valuation → axiom_dimension_formula → axiom_equivariance → lie_ideal_nerette_bound → emptiness_of_extension
end matrix_quadratic_form_bounds.number_theoretic_transfer
