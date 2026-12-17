import Proofs.concentration_lifting_framework

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup growth_parameters product_gaussian_measure orthogonal_idempotent_decomposition_unitary_approximation_setup algebraic_cocycle_data main_structure_unitary_approximation_setup sieve_parameter_conditions filtered_measure_data transfer_cocycle_data alg_hom_rename gen_set_at_j expression_node_count)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule computable_with_exp_bound filtration_submodule_graded_ideal_witt_constructions int_to_witt_vector weighted_finsupp_weight_graded_ideal_witt_constructions lifting_structure_graded_ideal_witt_constructions weight_le_submodule_graded_ideal_witt_constructions_2 weight_lt_submodule_graded_ideal_witt_constructions_2 comap_submodule_graded_ideal_witt_constructions indicator_function_graded_ideal_witt_constructions ev)

def tower_surjectivity_conjecture : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ)
  (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) (d : filtered_measure_data ζ κ j E), ∃ X : extends_concentration_data p W.M j κ, X.tomain_structure_unitary_approximation_setup = d.is_isometric_embedding_convex_comb
def equidistribution_conjecture : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (w : algebraic_cocycle_data M j c), Nonempty (approximate_lifting_structure w s η)
def measure_consistency_conjecture_power_of_two_bounds_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (κ : ℝ) (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (D : ℕ) (G : orthogonal_idempotent_decomposition_unitary_approximation_setup (X.omega_construction P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.sub_2 H = X.alg_ev_map P (X.C.cell {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β})) →
  ∀ S, X.C.is_orthogonal_at_level S → G.filtration_data_structure_module_map_teichmuller (X.alg_ev_map P S)
def approximation_existence_conjecture : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (κ : ℝ) (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, transfer_cocycle_data X D c → Nonempty (move_compatibility_structure X P D η)
def spectral_gap_conjecture : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π e ∧ ∀ (Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (κ : ℝ) (X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ) (P : sieve_parameter_conditions) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (tree_node_tree_pullback_submodule dep) * (P.R + P.Δ + 2) < p → move_compatibility_structure X P D η → Nonempty (full_lifting_data X P η e)
def nonvanishing_conjecture : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : algebraic_framework p dep), (∀ (a : grid_index_type dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, weighted_degree_sum_power_of_two_bounds p ω u = weighted_degree_sum_power_of_two_bounds p ω t + weighted_finsupp_weight_graded_ideal_witt_constructions p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def level_rising_conjecture_power_of_two_bounds_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : algebraic_framework p dep) (h : ℕ), Nonempty (Z.short_element_data h)
def lift_continuity_conjecture : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)) (κ η r : ℝ) (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : constrained_lifting_structure X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.kernel_sub P ≤ S → X.kernel_sub P ≤ S' → S' ≤ X.M P → |valued_lattice.rel S S' - valued_lattice.rel (L.lift S) (L.lift S')| ≤ η ∧
    valued_lattice.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → log_cubed_bound (L.lift S) - log_cubed_bound (L.lift S') ≤ log_cubed_bound S - log_cubed_bound S' + η)
def parameter_inequality_conjecture_power_of_two_bounds_3 : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : sieve_parameter_conditions), approximation_condition_weighted_triple_approximation b n a e σ → P = corner_pair b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def measure_concentration_bound_power_of_two_bounds : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (product_gaussian_measure j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def main_measure_existence_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : sieve_parameter_conditions),
  (∀ l, dep l ≤ n) → approximation_condition_weighted_triple_approximation (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ → P = corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ →
  ∃ v : ℝ, 2 * compute_bound_expression_power_of_two_bounds dep n a e ≤ v ∧
    v ≤ (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real (P.band_bounded_set ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (tree_node_tree_pullback_submodule dep), (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real (P.band_bounded_set ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def siege_interval_condition : Prop := universal_property_statement_power_of_two_bounds fun p _ ι _ _ _ _ _ e _ S _ P => S.X.kernel_sub P ≤ S.X.computable_with_exp_bound P ∧ S.X.computable_with_exp_bound P ≤ S.X.M P ∧
  S.Z.G.sub_2 {t | (1 + e) * P.N ≤ weighted_degree_sum_power_of_two_bounds p 1 t} ≤ S.Z.L.lift (S.X.computable_with_exp_bound P) ∧
  S.Z.L.lift (S.X.computable_with_exp_bound P) ≤ S.Z.G.sub_2 {t | (1 - e) * P.N ≤ weighted_degree_sum_power_of_two_bounds p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.c ω γ)) ≤
    S.Z.G.sub_2 {t | (γ - e) * P.N ≤ weighted_degree_sum_power_of_two_bounds p (fun l => ω l) t ∨ (1 - e) * P.N ≤ weighted_degree_sum_power_of_two_bounds p 1 t}
def tower_lift_bound_condition : Prop := universal_property_statement_power_of_two_bounds fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.phi_lattice_hom_def (.t z T θ) ≤ S.Z.L.lift (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T θ)) ∧
    valued_lattice.rel (S.Z.L.lift (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T θ))) (S.Z.phi_lattice_hom_def (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def kernel_evaluation_bound_condition : Prop := universal_property_statement_power_of_two_bounds fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : boolean_formula (move_type ι (ι → ℤ)), K.holds_free_lattice_evaluation valid_params_structure →
  (S.X.computable_with_exp_bound P ≤ K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P) ∧ K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P) ≤ S.X.M P) ∧
  K.eval S.Z.phi_lattice_hom_def ≤ S.Z.L.lift (K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) ∧
    valued_lattice.rel (S.Z.L.lift (K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) (K.eval S.Z.phi_lattice_hom_def) ≤ expression_node_count K * (5 * b / σ)
def gaussian_tail_bound_condition_power_of_two_bounds : Prop := universal_property_statement_power_of_two_bounds fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (tree_node_tree_pullback_submodule dep)), ∀ β ∉ I,
  log_cubed_bound (S.Z.G.sub_2 {t | ∀ β', normalized_monomial_degree p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
                   Sub.comap_algEndo (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real (P.band_bounded_set ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def box_kernel_gap_bound_condition : Prop := universal_property_statement_power_of_two_bounds fun _ _ _ _ _ dep n a e σ S b P => compute_bound_expression_power_of_two_bounds dep n a e - 3 / 2 * b / σ ≤
  log_cubed_bound (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - log_cubed_bound (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def subvariety_annihilation_condition : Prop := universal_property_statement_power_of_two_bounds fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.short_element_data ⌈P.N⌉₊) z
  (K : boolean_formula (move_type ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.holds_free_lattice_evaluation valid_params_structure → weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 - e) * P.N) ≤
    map_to_submodule p dep P.N ((1 - e) * P.N) (K.map (shift_by_real e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.sub_2 {t | weighted_degree_sum_power_of_two_bounds p 1 t ≤ 2 * e * P.N} → U.map_algEndo (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.phi_lattice_hom_def →
  ∀ a : grid_index_type dep, weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < (1 - e) * P.N → U.map_algEndo (ρ.π a) = ⊥
def polynomial_vanishing_membership_power_of_two_bounds_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N, (∀ w ∈ ws, F ∈ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) w) (indicator_function_graded_ideal_witt_constructions T) x) →
    ev (alg_closure_zmod_p_unitary_approximation_setup p) dep (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (module_map_teichmuller.graded_ideal_witt_constructions.weight_le_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (indicator_function_graded_ideal_witt_constructions T) x).map (LinearMap.mulLeft (alg_closure_zmod_p_unitary_approximation_setup p) (E w))) ⊔
    module_map_teichmuller.graded_ideal_witt_constructions.weight_ge_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N
def tower_evaluation_approximation_condition : Prop := universal_property_statement_power_of_two_bounds fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) v) (indicator_function_graded_ideal_witt_constructions T) (x * P.N)) →
    ev (alg_closure_zmod_p_unitary_approximation_setup p) dep (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) F = 0) →
  valued_lattice.rel (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T' x')) ((update_at_point w ws T (x + x' + e)).eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) ≤ 5 * b / σ
def kernel_tower_lower_bound_condition : Prop := universal_property_statement_power_of_two_bounds fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : boolean_formula (move_type ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.holds_free_lattice_evaluation valid_params_structure → weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 - e) * P.N) ≤
    map_to_submodule p dep P.N ((1 - e) * P.N) (K.map (shift_by_real e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  compute_bound_expression_power_of_two_bounds dep n a e - (expression_node_count K + 1) * (5 * b / σ) ≤
    valued_lattice.rel (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T x)) (K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))
def polynomial_division_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep) (x : ℝ), ev (alg_closure_zmod_p_unitary_approximation_setup p) dep (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) F ≠ 0 →
  ∃ H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 x, G - F * H ∈ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) (indicator_function_graded_ideal_witt_constructions Finset.univ) x
def congruent_kernel_inclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : boolean_formula (move_type ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ hilbert_nullstellensatz_core.submodule_from_lattice p dep ((1 - e) * N) y K,
    F.1 ∈ map_to_submodule p dep N ((1 - e) * N) (((K.map (affine_interpolation_map e)).map (G.map_3 y')).map (shift_by_real e))
def parameter_inequality_system_power_of_two_bounds : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = auxiliary_bound_param (c * n) → b = Fintype.card (tree_node_tree_pullback_submodule dep) →
  F = error_bound_expression_power_of_two_bounds c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * compute_bound_expression_power_of_two_bounds dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

def main_implication_chain_power_of_two_bounds : Prop := equidistribution_conjecture → measure_consistency_conjecture_power_of_two_bounds_3 → approximation_existence_conjecture
def hypothesis_implies_measure_existence : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → main_measure_existence_condition
def hypothesis_implies_sieve_condition : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → siege_interval_condition
def parameter_inequality_conjecture_prop : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → nonvanishing_conjecture → lift_continuity_conjecture → measure_concentration_bound_power_of_two_bounds → siege_interval_condition → tower_lift_bound_condition
def prop_hypothesis_a : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → lift_continuity_conjecture → siege_interval_condition → tower_lift_bound_condition → kernel_evaluation_bound_condition
def prop_hypothesis_b : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → lift_continuity_conjecture → gaussian_tail_bound_condition_power_of_two_bounds
def valuation_subring_approximation_4 : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → main_measure_existence_condition → gaussian_tail_bound_condition_power_of_two_bounds → box_kernel_gap_bound_condition
def prop_hypothesis_d : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → siege_interval_condition → subvariety_annihilation_condition
def prop_p_power_of_two_bounds : Prop :=
  parameter_inequality_conjecture_power_of_two_bounds_3 → nonvanishing_conjecture → lift_continuity_conjecture → siege_interval_condition → tower_lift_bound_condition → kernel_evaluation_bound_condition → polynomial_vanishing_membership_power_of_two_bounds_3 → tower_evaluation_approximation_condition
def finite_place_valuation_bounds : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → nonvanishing_conjecture → lift_continuity_conjecture → siege_interval_condition → level_rising_conjecture_power_of_two_bounds_2 → tower_lift_bound_condition → kernel_evaluation_bound_condition →
  box_kernel_gap_bound_condition → subvariety_annihilation_condition → kernel_tower_lower_bound_condition
def final_conclusion_power_of_two_bounds : Prop := parameter_inequality_conjecture_power_of_two_bounds_3 → tower_surjectivity_conjecture → approximation_existence_conjecture → spectral_gap_conjecture → tower_evaluation_approximation_condition →
  kernel_tower_lower_bound_condition → polynomial_division_existence → congruent_kernel_inclusion → parameter_inequality_system_power_of_two_bounds → unitary_approximation_setup error_bound_expression_power_of_two_bounds

theorem main_combining_theorem_power_of_two_bounds (is_isometric_embedding_convex_comb : tower_surjectivity_conjecture) (shift_join : equidistribution_conjecture) (trace : measure_consistency_conjecture_power_of_two_bounds_3) (submodule_pi_construction : main_implication_chain_power_of_two_bounds)
    (cells : spectral_gap_conjecture) (shift : nonvanishing_conjecture) (res : level_rising_conjecture_power_of_two_bounds_2) (len : lift_continuity_conjecture) (scale : parameter_inequality_conjecture_power_of_two_bounds_3)
    (approximating_set : measure_concentration_bound_power_of_two_bounds) (box : hypothesis_implies_measure_existence) (tail_span : hypothesis_implies_sieve_condition) (of_target : parameter_inequality_conjecture_prop) (word : prop_hypothesis_a)
    (block : prop_hypothesis_b) (kernel : valuation_subring_approximation_4) (h_col_matrix_zero : prop_hypothesis_d) (point : polynomial_vanishing_membership_power_of_two_bounds_3)
    (upper : prop_p_power_of_two_bounds) (lower : finite_place_valuation_bounds) (unit : polynomial_division_existence) (affine_interpolation_map : congruent_kernel_inclusion) (bound : parameter_inequality_system_power_of_two_bounds)
    (glue : final_conclusion_power_of_two_bounds) : unitary_approximation_setup error_bound_expression_power_of_two_bounds :=
  have hf := tail_span scale
  have hn := of_target scale shift len approximating_set hf
  have hw := word scale len hf hn
  glue scale is_isometric_embedding_convex_comb (submodule_pi_construction shift_join trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (h_col_matrix_zero scale hf)) unit affine_interpolation_map bound

end bounded_height_framework.power_of_two_bounds_2
