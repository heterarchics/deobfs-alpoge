import Proofs.error_bound_lifted
import Proofs.cell_measure_stabilizer
import Proofs.zeta_tower_measure_lift
import Proofs.bounded_monomial_setup
import Proofs.height_data_and_rules
import Proofs.zmod_lattice_rank
import Proofs.expression_tree_distance_bounds
import Proofs.frobenius_lift_filtration

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup growth_parameters finset_sum_zf orthogonal_idempotent_decomposition_unitary_approximation_setup algebraic_cocycle_data intertwining_operator_data main_structure_unitary_approximation_setup sieve_parameter_conditions option_elim_selector alg_hom_rename gen_set_at_j)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule computable_with_exp_bound int_to_witt_vector weighted_finsupp_weight_graded_ideal_witt_constructions lifting_structure_graded_ideal_witt_constructions weight_lt_submodule_graded_ideal_witt_constructions_2 comap_submodule_graded_ideal_witt_constructions indicator_function_graded_ideal_witt_constructions)

section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure extends_concentration_data (Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (j : B → ℕ) (κ : ℝ) extends main_structure_unitary_approximation_setup p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  step_bound_transfer : ∀ β c, C.is_orthogonal_at_level (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (growth_parameters B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    log_cubed_bound (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ}
structure approximate_lifting_structure {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {c : ℕ} (w : algebraic_cocycle_data M j c) (s : ℕ) (η : ℝ) where
  N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)
  a : intertwining_operator_data N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, log_cubed_bound S ≤ log_cubed_bound (lift S) ∧ log_cubed_bound (lift S) ≤ (1 + η) * log_cubed_bound S
  submodule_pi_construction : ∀ S, w.G.filtration_data_structure_module_map_teichmuller S → a.G.filtration_data_structure_module_map_teichmuller (lift S)
  le_lift : ∀ d, a.G.sub_2 {d} ≤ lift (w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.sub_2 H) ≤ a.G.sub_2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.sub_2 {d}).map_algEndo (option_elim_selector a.T ε) ≤ lift ((w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + s}).map_algEndo (w.U ε).1)

structure constrained_lifting_structure (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (η : ℝ) {N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.kernel_sub P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  lift_meet_join_eq : ∀ S, lift (S ⊓ X.M P ⊔ X.kernel_sub P) = lift S
  length : ∀ S, log_cubed_bound (lift S) - (log_cubed_bound (S ⊓ X.M P) - log_cubed_bound (S ⊓ X.kernel_sub P)) ∈ Set.Icc 0 η
  submodule_pi_construction : ∀ S, X.C.is_orthogonal_at_level S → G.filtration_data_structure_module_map_teichmuller (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.sub_2 {d} ≤ lift (X.C.cell (P.band_bounded_set ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.sub_2 {d | ∃ ω ∈ E ∩ P.band_bounded_set, ∀ β, |P.y ω β - τ d β| ≤ r}

structure move_compatibility_structure (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (D : ℕ) (η : ℝ) where
  N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)
  a : intertwining_operator_data N j
  L : constrained_lifting_structure X P η a.G (module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β) →
    (a.G.sub_2 {d}).map_algEndo (option_elim_selector a.T (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z)) ≤ L.lift (X.Y z (finset_sum_zf T) 0 c)
end Blocks

section entropy_method_data
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def normalized_monomial_degree (p : ℕ) (t : tree_node_tree_pullback_submodule dep → ℕ) (β : tree_node_tree_pullback_submodule dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def weighted_degree_sum_power_of_two_bounds (p : ℕ) (ω : ι → ℝ) (t : tree_node_tree_pullback_submodule dep → ℕ) : ℝ := ∑ β, ω β.1.1 * normalized_monomial_degree p t β

structure algebraic_framework (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)
  G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (tree_node_tree_pullback_submodule dep → ℕ)
  ϱ : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep →ₐ[alg_closure_zmod_p_unitary_approximation_setup p] N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  ν : tree_node_tree_pullback_submodule dep → N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  r : tree_node_tree_pullback_submodule dep → grid_index_type dep →₀ N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  sieve_swap_invariance : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  commute_pi_mul : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  support_coefficient : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace algebraic_framework
variable (Z : algebraic_framework p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.sub_2 {t | ∀ β, a ≤ normalized_monomial_degree p t β ∧ normalized_monomial_degree p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.comap_algEndo ((Finset.univ : Finset (tree_node_tree_pullback_submodule dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure short_element_data (h : ℕ) where
  π : grid_index_type dep →₀ Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) a = ∑ β ∈ gen_set_at_j dep {l}, normalized_monomial_degree p t β
  linear : ∀ β a, weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (tree_node_tree_pullback_submodule dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, normalized_monomial_degree p t β ≤ h) → S ≤ Z.G.sub_2 H →
    (∀ t ∈ H, S.map_algEndo (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → log_cubed_bound S ≤ log_cubed_bound (Z.G.sub_2 H ⊓ Z.kernel h)
end algebraic_framework

variable {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ}
structure full_lifting_data (X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ) (P : sieve_parameter_conditions) (η : ℝ) (e : (ι → ℤ) → computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep)
    extends algebraic_framework p dep where
  L : constrained_lifting_structure X P η G (normalized_monomial_degree p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (tree_node_tree_pullback_submodule dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - normalized_monomial_degree p t β) →
    (G.sub_2 {t}).map_algEndo (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (finset_sum_zf T) 0 c)
  last : ∀ β, ∃ f : Polynomial (alg_closure_zmod_p_unitary_approximation_setup p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - normalized_monomial_degree p t β →
    (G.sub_2 {t}).map_algEndo (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def extract_node_data (X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ) (P : sieve_parameter_conditions) : move_type ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (finset_sum_zf (gen_set_at_j dep T)) 0 ((gen_set_at_j dep T).card * P.A - θ * P.N) ⊔ X.computable_with_exp_bound P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.computable_with_exp_bound P
def full_lifting_data.phi_lattice_hom_def {X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ} {P : sieve_parameter_conditions} {η : ℝ} {e : (ι → ℤ) → computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep}
    (Z : full_lifting_data X P η e) : move_type ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.sub_2 {t | ∑ β ∈ gen_set_at_j dep T, (normalized_monomial_degree p t β - P.Δ + 6) ≤ θ * P.N}).map_algEndo (Z.ϱ (e z)) ⊔
      Z.L.lift (X.computable_with_exp_bound P)
  | .c ω γ => Z.L.lift (extract_node_data X P (.c ω γ))
def valid_params_structure : move_type ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
def shift_by_real (e : ℝ) : move_type ι (ι → ℤ) → move_type ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def map_to_submodule (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    boolean_formula (move_type ι (ι → ℤ)) → Submodule (alg_closure_zmod_p_unitary_approximation_setup p) (computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep)
  | .atom (.t z T θ) => comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) (indicator_function_graded_ideal_witt_constructions T) (θ * N) ⊓ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N'
  | .atom (.c ω γ) => weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (fun l => (ω l : ℝ)) (γ * N) ⊓ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N'
  | .sup x y => map_to_submodule p dep N N' x ⊓ map_to_submodule p dep N N' y
  | .inf x y => map_to_submodule p dep N N' x ⊔ map_to_submodule p dep N N' y
end entropy_method_data

def corner_pair (b n : ℕ) (a e σ : ℝ) : sieve_parameter_conditions :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def compute_bound_expression_power_of_two_bounds {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : tree_node_tree_pullback_submodule dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (tree_node_tree_pullback_submodule dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure approximation_condition_weighted_triple_approximation (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  distance_p1X_2L : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  cubic_growth_dominance : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure full_setup_data (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : approximation_condition_weighted_triple_approximation (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)
  X : extends_concentration_data p Ω (alg_hom_rename dep) (σ ^ 2)
  E : (ι → ℤ) → computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep
  dist : ∃ π, lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π E
  Z : full_lifting_data X.tomain_structure_unitary_approximation_setup (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ) (1 / (4 * σ)) E

def universal_property_statement_power_of_two_bounds (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), full_setup_data p dep n a e σ → ℝ → sieve_parameter_conditions → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : full_setup_data p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (tree_node_tree_pullback_submodule dep)) (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ)

end bounded_height_framework.power_of_two_bounds_2
