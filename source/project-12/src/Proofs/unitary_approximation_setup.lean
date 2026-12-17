module

public import Proofs.orthogonal_idempotent_decomp
public import Proofs.weighted_finsupp_ideal

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

abbrev alg_closure_zmod_p_unitary_approximation_setup (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section step_finite_decomposition
variable {B : Type} [Fintype B]
abbrev Schanuel_constants (B : Type) : Type := B → ℝ × ℝ
def product_gaussian_measure (j : B → ℕ) (κ : ℝ) : Measure (Schanuel_constants B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def linear_2 (s t : B → ℝ≥0) (ω : Schanuel_constants B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def psi_beta (ω : Schanuel_constants B) (β : B) : ℝ := (ω β).1 + (ω β).2
def finset_sum_zf [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure sieve_parameter_conditions where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace sieve_parameter_conditions
variable (P : sieve_parameter_conditions)
def lower_bound_set : Set (Schanuel_constants B) := {ω | ∀ β, P.A ≤ psi_beta ω β ∧ 0 ≤ (ω β).2}
def escape_set : Set (Schanuel_constants B) := P.lower_bound_set ∩ ({ω | ∃ β, P.A + P.Δ ≤ psi_beta ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def band_set : Set (Schanuel_constants B) := {ω | ∀ β, P.A ≤ psi_beta ω β ∧ psi_beta ω β < P.A + P.Δ}
def band_bounded_set : Set (Schanuel_constants B) := P.band_set ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : Schanuel_constants B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def second_component_in_G (G : Set (B → ℝ)) : Set (Schanuel_constants B) := P.band_set ∩ {ω | (fun β => (ω β).2) ∈ G}
def y_in_G (G : Set (B → ℝ)) : Set (Schanuel_constants B) := P.band_set ∩ {ω | P.y ω ∈ G}
structure valid_encoding_structure_conditional_midpoint_protocol (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  epsilon_upper_bound_one_over_hundred : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  equiv_preserves_discriminant : P.Δ = P.ε * P.N
  sigma_tendsto_at_top : 8 ≤ P.ε * P.Δ
  A_pos : 0 < P.A
  h_five_n_le_r : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  h_meas_bound : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(product_gaussian_measure j κ).real (P.second_component_in_G G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  measurable_set_bound : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(product_gaussian_measure j κ).real (P.y_in_G G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (product_gaussian_measure j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  s_nonneg : 0 ≤ P.s
  distance_p1X_2L : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end sieve_parameter_conditions

def valuation_subring_closure_valuation_geometric_conditions (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def simplex_x (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := valuation_subring_closure_valuation_geometric_conditions 0 0 N
end step_finite_decomposition

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure main_structure_unitary_approximation_setup (Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (j : B → ℕ) (κ : ℝ) where
  C : measure_cell_structure (Schanuel_constants B) (Ω.Sub Unit)
  law : C.ν = product_gaussian_measure j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  transition_matrix_zero_u : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ linear_2 s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, log_cubed_bound (g S) = log_cubed_bound S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  step_function_cell_decomposition : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (psi_beta ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (psi_beta ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (Schanuel_constants B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    log_cubed_bound (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev shifted_j (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev triple_from_xy {A : Type} [Ring A] [Algebra (alg_closure_zmod_p_unitary_approximation_setup p) A] (T : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ A) (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) : A :=
  graded_ideal_witt_constructions.val T ε

namespace main_structure_unitary_approximation_setup
variable {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ} (X : main_structure_unitary_approximation_setup p Ω j κ)
def e : Set (Schanuel_constants B) → Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := (measure_extension_existence X.C).choose
def fin_prod_embedding (D : ℕ) (k : B → ℤ) : Set (Schanuel_constants B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : sieve_parameter_conditions) : Ω.Sub Unit := X.C.cell P.lower_bound_set
def computable_with_exp_bound (P : sieve_parameter_conditions) : Ω.Sub Unit := X.C.cell P.escape_set
def kernel_sub (P : sieve_parameter_conditions) : Ω.Sub Unit := X.C.cell (P.lower_bound_set \ P.band_bounded_set)
def relative_measure_of_cell_submodule (P : sieve_parameter_conditions) : ℝ := valued_lattice.rel (X.M P) (X.computable_with_exp_bound P)
def digit_factorization_property (D : ℕ) (F : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) → Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra,
    (∀ I ∈ co.support, ∀ β, (graded_ideal_witt_constructions.level_weight p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (fin_prod_embedding (p := p) D k') * F ξ * X.e (fin_prod_embedding (p := p) D k) = triple_from_xy co ξ
end main_structure_unitary_approximation_setup

structure transfer_cocycle_data {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ} (X : main_structure_unitary_approximation_setup p Ω j κ) (D c : ℕ) where
  U : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) → Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ
  zero : U 0 = 1
  poly : X.digit_factorization_property D fun ξ => (U ξ).1
  digit_factorization : X.digit_factorization_property D fun ξ => (U ξ)⁻¹.1
  commute_u_x : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (psi_beta ⁻¹' F))
  cell_map_alg_endo : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).map_algEndo (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  conjugation_element_witt_ring_over_predicate_3 : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).map_algEndo ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (finset_sum_zf T) 0 a).map_algEndo (U (graded_ideal_witt_constructions.int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z)).1 ≤
    X.Y z (finset_sum_zf T) 0 (a - c / (p : ℝ) ^ D)

structure algebraic_cocycle_data (M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (j : B → ℕ) (c : ℕ) where
  G : orthogonal_idempotent_decomposition_unitary_approximation_setup M (B → ℕ)
  U : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ
  zero : U 0 = 1
  co : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  weighted_homog_coeff_homogeneous : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  U_eq : ∀ ξ, (U ξ).1 = triple_from_xy co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = triple_from_xy weighted_homog_coeff_homogeneous ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * weighted_homog_coeff_homogeneous I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + graded_ideal_witt_constructions.level_weight p I β
  conjugation_element_witt_ring_over_predicate_3 : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure intertwining_operator_data (N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (j : B → ℕ) where
  G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)
  T : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  rep : graded_ideal_witt_constructions.multiplicative_homomorphism_structure p (alg_closure_zmod_p_unitary_approximation_setup p) T
  commute_pi_shift : ∀ I d, T I * G.π d = G.π (d + graded_ideal_witt_constructions.level_weight p I) * T I

structure lifting_data_unitary_approximation_setup {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {c : ℕ} (w : algebraic_cocycle_data M j c) (s : ℕ) (η : ℝ) where
  N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)
  a : intertwining_operator_data N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  lift_bound_2 : ∀ S, log_cubed_bound S ≤ log_cubed_bound (lift S)
  valuation_linear_upper_bound : ∀ S, log_cubed_bound (lift S) ≤ (1 + η) * log_cubed_bound S
  singleton_lift_bound : ∀ d, a.G.sub_2 {d} ≤ lift (w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  lift_of_set_bound : ∀ H : Set (B → ℕ),
    lift (w.G.sub_2 H) ≤ a.G.sub_2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.sub_2 {d}).map_algEndo (triple_from_xy a.T ε) ≤
    lift ((w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).map_algEndo (w.U ε).1)

def height_data_distance (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure cell_lifting_data {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ} (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (D : ℕ) where
  N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)
  a : intertwining_operator_data N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.kernel_sub P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  lift_meet_join_eq : ∀ S, lift (S ⊓ X.M P ⊔ X.kernel_sub P) = lift S
  lift_top : lift ⊤ = ⊤
  lift_bound_2 : ∀ S, log_cubed_bound (S ⊓ X.M P) - log_cubed_bound (S ⊓ X.kernel_sub P) ≤ log_cubed_bound (lift S)
  valuation_linear_upper_bound : ∀ S, log_cubed_bound (lift S) ≤ log_cubed_bound (S ⊓ X.M P) - log_cubed_bound (S ⊓ X.kernel_sub P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, height_data_distance p j D d β ≤ P.R + P.Δ + 2
  singleton_measure_lower_bound : ∀ d, a.G.sub_2 {d} ≤ lift (X.C.cell (P.band_bounded_set ∩ {ω | ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2}))
  cell_measure_upper_bound_unitary_approximation_setup : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.sub_2 {d | ∃ ω ∈ E ∩ P.band_bounded_set, ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - height_data_distance p j D d β) →
    (a.G.sub_2 {d}).map_algEndo (triple_from_xy a.T (graded_ideal_witt_constructions.int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z)) ≤ lift (X.Y z (finset_sum_zf T) 0 c)
end Geometry

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
