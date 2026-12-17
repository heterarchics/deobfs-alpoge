module

public import Proofs.idempotent_decomposition
public import Proofs.weighted_finsupp_ideal

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

abbrev peirce_condition (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section iterative_sequence_structure
variable {B : Type} [Fintype B]
abbrev OpSubgroupStructure (B : Type) : Type := B → ℝ × ℝ
def shifted_finsupp_construction (j : B → ℕ) (κ : ℝ) : Measure (OpSubgroupStructure B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def linear_combination_of_evaluations (s t : B → ℝ≥0) (ω : OpSubgroupStructure B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def abs_ev (ω : OpSubgroupStructure B) (β : B) : ℝ := (ω β).1 + (ω β).2
def Z_F_family [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure valid_params_probabilistic_independence_bounds where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace valid_params_probabilistic_independence_bounds
variable (P : valid_params_probabilistic_independence_bounds)
def matrix_is_real : Set (OpSubgroupStructure B) := {ω | ∀ β, P.A ≤ abs_ev ω β ∧ 0 ≤ (ω β).2}
def escape_set : Set (OpSubgroupStructure B) := P.matrix_is_real ∩ ({ω | ∃ β, P.A + P.Δ ≤ abs_ev ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def band_set : Set (OpSubgroupStructure B) := {ω | ∀ β, P.A ≤ abs_ev ω β ∧ abs_ev ω β < P.A + P.Δ}
def PerfectoidData : Set (OpSubgroupStructure B) := P.band_set ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : OpSubgroupStructure B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def second_component_in_G (G : Set (B → ℝ)) : Set (OpSubgroupStructure B) := P.band_set ∩ {ω | (fun β => (ω β).2) ∈ G}
def y_in_G (G : Set (B → ℝ)) : Set (OpSubgroupStructure B) := P.band_set ∩ {ω | P.y ω ∈ G}
structure base_change_data (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  epsilon_at_most_one_over_hundred : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  equiv_preserves_discriminant : P.Δ = P.ε * P.N
  tower_one_lower_bound : 8 ≤ P.ε * P.Δ
  cartan_matrix_positive_definite : 0 < P.A
  h_five_n_le_r : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  h_meas_bound : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(shifted_finsupp_construction j κ).real (P.second_component_in_G G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  measurable_set_bound : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(shifted_finsupp_construction j κ).real (P.y_in_G G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (shifted_finsupp_construction j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  s_nonneg_2 : 0 ≤ P.s
  val_power_bound : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end valid_params_probabilistic_independence_bounds

def structure_morphism (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def simplex_x (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := structure_morphism 0 0 N
end iterative_sequence_structure

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure main_structure_unitary_approximation_setup (Ω : finite_strict_complete_distance.{0} (peirce_condition p)) (j : B → ℕ) (κ : ℝ) where
  C : measure_cell_structure (OpSubgroupStructure B) (Ω.Sub Unit)
  law : C.ν = shifted_finsupp_construction j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  transition_matrix_zero_u : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ linear_combination_of_evaluations s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, theta_log_map (g S) = theta_log_map S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  step_decomposition_by_measurable_set : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (abs_ev ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (abs_ev ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (OpSubgroupStructure B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    theta_log_map (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev shifted_j (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev predicate_from_base_condition {A : Type} [Ring A] [Algebra (peirce_condition p) A] (T : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ A) (ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) : A :=
  graded_ideal_witt_constructions.val T ε

namespace main_structure_unitary_approximation_setup
variable {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ} (X : main_structure_unitary_approximation_setup p Ω j κ)
def e : Set (OpSubgroupStructure B) → Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := (exists_multiplicative_additive_measure_from_cell X.C).choose
def compatible_structure_canonical_family (D : ℕ) (k : B → ℤ) : Set (OpSubgroupStructure B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : valid_params_probabilistic_independence_bounds) : Ω.Sub Unit := X.C.cell P.matrix_is_real
def main_hypotheses_bundle_automorphic_transfer_framework_2 (P : valid_params_probabilistic_independence_bounds) : Ω.Sub Unit := X.C.cell P.escape_set
def kernel_sub (P : valid_params_probabilistic_independence_bounds) : Ω.Sub Unit := X.C.cell (P.matrix_is_real \ P.PerfectoidData)
def p_adic_prime_nonzero (P : valid_params_probabilistic_independence_bounds) : ℝ := valued_lattice.rel (X.M P) (X.main_hypotheses_bundle_automorphic_transfer_framework_2 P)
def digit_factorization_property (D : ℕ) (F : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) → Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
    (∀ I ∈ co.support, ∀ β, (graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (compatible_structure_canonical_family (p := p) D k') * F ξ * X.e (compatible_structure_canonical_family (p := p) D k) = predicate_from_base_condition co ξ
end main_structure_unitary_approximation_setup

structure transfer_cocycle_data {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ} (X : main_structure_unitary_approximation_setup p Ω j κ) (D c : ℕ) where
  U : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) → Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ
  zero : U 0 = 1
  poly : X.digit_factorization_property D fun ξ => (U ξ).1
  digit_factorization : X.digit_factorization_property D fun ξ => (U ξ)⁻¹.1
  commute_u_x : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (abs_ev ⁻¹' F))
  cell_map_alg_endo : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).sub_map_by_endomorphism (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  cocycle_property : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).sub_map_by_endomorphism ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (Z_F_family T) 0 a).sub_map_by_endomorphism (U (graded_ideal_witt_constructions.int_to_witt_vector p (peirce_condition p) z)).1 ≤
    X.Y z (Z_F_family T) 0 (a - c / (p : ℝ) ^ D)

structure algebraic_cocycle_data (M : finite_strict_complete_distance.{0} (peirce_condition p)) (j : B → ℕ) (c : ℕ) where
  G : orthogonal_idempotent_decomposition_spectral_decomposition_core M (B → ℕ)
  U : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ
  zero : U 0 = 1
  co : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra
  weighted_homog_coeff_homogeneous : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra
  U_eq : ∀ ξ, (U ξ).1 = predicate_from_base_condition co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = predicate_from_base_condition weighted_homog_coeff_homogeneous ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * weighted_homog_coeff_homogeneous I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β
  cocycle_property : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure intertwining_operator_data (N : finite_strict_complete_distance.{0} (peirce_condition p)) (j : B → ℕ) where
  G : orthogonal_idempotent_decomposition_spectral_decomposition_core N (B → ℕ)
  T : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra
  rep : graded_ideal_witt_constructions.multiplicative_homomorphism_structure p (peirce_condition p) T
  commute_pi_shift : ∀ I d, T I * G.π d = G.π (d + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I) * T I

structure lifting_data_unitary_approximation_setup {M : finite_strict_complete_distance.{0} (peirce_condition p)} {c : ℕ} (w : algebraic_cocycle_data M j c) (s : ℕ) (η : ℝ) where
  N : finite_strict_complete_distance.{0} (peirce_condition p)
  a : intertwining_operator_data N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  lift_bound_2 : ∀ S, theta_log_map S ≤ theta_log_map (lift S)
  log_bound_by_cubic : ∀ S, theta_log_map (lift S) ≤ (1 + η) * theta_log_map S
  lift_lower_bound_lift_bound_transfer : ∀ d, a.G.sub_2 {d} ≤ lift (w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  lift_upper_bound_lift_bound_transfer : ∀ H : Set (B → ℕ),
    lift (w.G.sub_2 H) ≤ a.G.sub_2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.sub_2 {d}).sub_map_by_endomorphism (predicate_from_base_condition a.T ε) ≤
    lift ((w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).sub_map_by_endomorphism (w.U ε).1)

def height_data_distance (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure cell_lifting_data {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ} (X : main_structure_unitary_approximation_setup p Ω j κ) (P : valid_params_probabilistic_independence_bounds) (D : ℕ) where
  N : finite_strict_complete_distance.{0} (peirce_condition p)
  a : intertwining_operator_data N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.kernel_sub P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  lift_meet_join_eq : ∀ S, lift (S ⊓ X.M P ⊔ X.kernel_sub P) = lift S
  lift_top : lift ⊤ = ⊤
  lift_bound_2 : ∀ S, theta_log_map (S ⊓ X.M P) - theta_log_map (S ⊓ X.kernel_sub P) ≤ theta_log_map (lift S)
  log_bound_by_cubic : ∀ S, theta_log_map (lift S) ≤ theta_log_map (S ⊓ X.M P) - theta_log_map (S ⊓ X.kernel_sub P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, height_data_distance p j D d β ≤ P.R + P.Δ + 2
  lower_bound_single_approximation : ∀ d, a.G.sub_2 {d} ≤ lift (X.C.cell (P.PerfectoidData ∩ {ω | ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2}))
  upper_bound_measurable_set : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.sub_2 {d | ∃ ω ∈ E ∩ P.PerfectoidData, ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - height_data_distance p j D d β) →
    (a.G.sub_2 {d}).sub_map_by_endomorphism (predicate_from_base_condition a.T (graded_ideal_witt_constructions.int_to_witt_vector p (peirce_condition p) z)) ≤ lift (X.Y z (Z_F_family T) 0 c)
end Geometry

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
