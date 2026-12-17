import Proofs.partial_fraction_approximation

noncomputable section

open Polynomial Finset Function Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace bounded_height_framework.partial_fraction_and_approximation_framework

def holds_free_lattice_evaluation (P : ∀ (L : Type) [Field L] (e n : ℕ) [NeZero n], split_structure L e n → AbsoluteValue L ℝ → Prop) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e n : ℕ) [NeZero n] (Z : split_structure L e n) (v : AbsoluteValue L ℝ),
    chain_and_tails_property v → (∃ t : L, 1 < v t) → P L e n Z v

def holomorphic_polynomial_eval : Prop := ∀ (g : ℂ[X]) (h : ℂ → ℝ≥0∞) (W : Set ℂ), 1 ≤ g.natDegree → Measurable h → MeasurableSet W →
  ∫⁻ w in W, ((g - C w).roots.map fun z => h z / ‖(derivative g).eval z‖ₑ ^ 2).sum ≤
    ∫⁻ z in (fun z => g.eval z) ⁻¹' W, h z

def partial_fraction_vanishing (k : Type) [Field k] : Prop := ∀ (g : k[X]) (T bad_place_set : Finset k) (s r R : k → k), 2 ≤ g.natDegree →
  (∀ b ∈ T, g.eval b = b) → (∀ b ∈ T, r b ≠ 0 → (derivative g).eval b = 1) →
  (∀ z, R z = ∑ b ∈ T, (s b / (z - b) + r b / (z - b) ^ 2)) →
  (∀ w ∉ bad_place_set, ((g - C w).roots.map fun z => R z / (derivative g).eval z ^ 2).sum = R w) → ∀ b ∈ T, s b = 0 ∧ r b = 0
def partial_fraction_vanishing_complex : Prop := partial_fraction_vanishing ℂ
def boundedness_uniqueness : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], partial_fraction_vanishing k

def height_bound_system : Prop := holds_free_lattice_evaluation fun L _ _ _ _ Z v => ∀ (z : L) (s : ℝ), 0 < s →
  (∀ y y', v (y - z) ≤ s → v (y' - z) ≤ s → v (Z.f.eval y - Z.f.eval y') ≤ v (y - y') * Z.weighted_max_bound v z s) ∧
  (∀ w, v (w - Z.f.eval z) ≤ Z.scaled_weighted_bound v z s →
    ((Z.f - C w).roots.filter fun y => v (y - z) ≤ s).card = Z.count_close_points v z s + 1) ∧
  (∀ k, v ((taylor z Z.f).coeff (k + 1)) * s ^ k ≤ Z.weighted_max_bound v z s) ∧
  v ((taylor z Z.f).coeff (Z.count_close_points v z s + 1)) * s ^ Z.count_close_points v z s = Z.weighted_max_bound v z s ∧
  v ((derivative Z.f).eval z) = Z.weighted_max_bound v z 0

def polynomial_conditions_structure : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ Z v => (∀ i, 1 ≤ Z.weighted_max_bound v (Z.x i) (v (Z.x i - Z.x (i + 1)))) ∧
  (∀ i, Z.weighted_max_bound v (Z.x i) (v (Z.x i - Z.x (i + 1))) = 1 → ∀ a, v (Z.x a - Z.x i) ≤ v (Z.x i - Z.x (i + 1))) ∧
  1 ≤ ∏ t, Z.weighted_max_bound v (Z.x t) (Z.min_val_distance v t) ∧
  ∀ a, v (Z.x a - Z.x 0) ≤ v (Z.x 0 - Z.x 1) * ∏ i, Z.weighted_max_bound v (Z.x i) (v (Z.x i - Z.x (i + 1)))

def approximation_sequence_property : Prop := holds_free_lattice_evaluation fun _ _ _ n _ Z v => (1 < v Z.summand_weight ∨ ∃ max_distance, Z.chain_of_boxes v max_distance) ∧
  ∀ (b : ℕ → ZMod n) (s : ℕ → ℝ), (∀ k, 0 < s k ∧ Z.scaled_weighted_bound v (Z.x (b (k + 1))) (s (k + 1)) = s k ∧
    v (Z.x (b (k + 1) + 1) - Z.x (b k)) ≤ s k) → (1 < v Z.summand_weight → ∃ k, s k < Z.min_val_distance v (b k)) ∧
    ∀ max_distance, Z.chain_of_boxes v max_distance → max_distance (b 0) ≤ s 0 → ∀ ε > 0, ∃ k, |s k - max_distance (b k)| < ε

def monomial_evaluation_computation : Prop := holds_free_lattice_evaluation fun _ _ _ n _ Z v => ∀ max_distance, Z.chain_of_boxes v max_distance →
  (∀ a b, v (Z.x a - Z.x b) ≤ max_distance a → max_distance b = max_distance a ∧ v (Z.x (a - 1) - Z.x (b - 1)) ≤ max_distance (a - 1)) ∧
  ∀ a₀ b₀, a₀ ≠ b₀ → v (Z.x a₀ - Z.x b₀) < max_distance a₀ → (∀ a j, max_distance a ≤ v (Z.x a - Z.c j)) ∧ ∃ m : ℕ, m ∣ n ∧ m < n ∧
    (∀ a b, v (Z.x a - Z.x b) < max_distance a ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧
    (∀ a b, a ≠ b → v (Z.x a - Z.x b) < max_distance a → v (Z.x a - Z.x b) = Z.min_val_distance v a) ∧
    ∀ a, v (Z.summand_weight - 1) ≤ (Z.min_val_distance v a / max_distance a) ^ (n / m)

def Dual : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] (v : AbsoluteValue L ℝ)
  (B r : ι → L) (κ : ℝ), chain_and_tails_property v → Injective B → ∑ p, r p = 0 → 0 ≤ κ →
    (choice_admissibility v B r κ ↔ ∀ β, decreasing_sequence_condition v B β → v (∑ p, r p * β p) ≤ κ)

def top_existence_partial_fraction_and_approximation_framework : Prop := holds_free_lattice_evaluation fun L _ _ n _ Z v => ∀ r : ZMod n → L, ∑ a, r a = 0 → r ≠ 0 →
  ∃ M, 0 < M ∧ choice_admissibility v Z.x r M ∧ ∃ a s, Z.Top v r M a s

def implicit_function_data_witt_verschiebung_filtration : Prop := holds_free_lattice_evaluation fun L _ _ n _ Z v => ∀ (r : ZMod n → L) (M : ℝ) (a : ZMod n), 0 < M → choice_admissibility v Z.x r M →
  (∀ s < Z.min_val_distance v a, ¬ Z.Top v r M a s) ∧
  (∀ t : L, t ≠ 0 → ¬ Z.Top v r M a (v t) → ∀ᶠ s in 𝓝 (v t), ¬ Z.Top v r M a s) ∧
  ∀ s (T : Finset L), Z.Top v r M a s → ∃ z, v (z - Z.x a) = s ∧ adjoin_inverse_eval v Z.x z = s ∧
    v (valuation_log_sup Z.x r z) * s ^ 2 = M ∧ ∀ y ∈ T, s ≤ v (z - y)

def lattice_reduction_core : Prop := holds_free_lattice_evaluation fun L _ e n _ Z _ => ∀ r : ZMod n → L, ∑ p, Z.push r p = 0 ∧
  (∀ w, (∀ p, w ≠ Z.B p) → valuation_log_sup Z.B (Z.push r) w =
    ((Z.f - C w).roots.map fun z => valuation_log_sup Z.x r z / (derivative Z.f).eval z ^ 2).sum) ∧
  ∀ g β, Z.trivial_square_zero_spec g β → g.degree < e → ∑ p, Z.extend_r_to_sum r p * Z.ext g β p = 0

def Lift : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ Z v => ∀ z, (∀ p, Z.f.eval z ≠ Z.B p) →
  adjoin_inverse_eval v Z.B (Z.f.eval z) ≤ v ((derivative Z.f).eval z) * adjoin_inverse_eval v Z.x z ∧
  (adjoin_inverse_eval v Z.B (Z.f.eval z) = v ((derivative Z.f).eval z) * adjoin_inverse_eval v Z.x z →
    Z.scaled_weighted_bound v z (adjoin_inverse_eval v Z.x z) = adjoin_inverse_eval v Z.B (Z.f.eval z))

def top_shift_property : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ Z v => ∀ r M a s', Z.witt_congruence_pair v r M → Z.Top v r M a s' →
  ∃ b s, Z.Top v r M b s ∧ Z.scaled_weighted_bound v (Z.x b) s = s' ∧ v (Z.x (b + 1) - Z.x a) ≤ s'
def no_top_below_bound : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ Z v => ∀ r M max_distance, Z.witt_congruence_pair v r M → Z.chain_of_boxes v max_distance → ∀ a, ¬ Z.Top v r M a (max_distance a)
def equiv_structure : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ Z v => ∀ r M max_distance, Z.witt_congruence_pair v r M → Z.chain_of_boxes v max_distance →
  (∀ a, ¬ Z.Top v r M a (max_distance a)) → ∀ a s, s < max_distance a → ¬ Z.Top v r M a s
def bound_transfer_partial_fraction_and_approximation_framework : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ Z v => ∀ r κ, ∑ a, r a = 0 → 0 ≤ κ → choice_admissibility v Z.B (Z.extend_r_to_sum r) κ →
  choice_admissibility v Z.x r κ

def matrix_determinant_bound_partial_fraction_and_approximation_framework : Prop := ∀ (L μ ν : Type) [Field L] [Fintype μ] [Fintype ν] (v : AbsoluteValue L ℝ)
  (A : Matrix μ μ L) (A' : Matrix μ ν L) (Y : Matrix μ ν L) (Y' : Matrix ν ν L), IsNonarchimedean v →
  (∀ (y : μ → L) (κ : ℝ), 0 ≤ κ → (∀ j, v (Matrix.vecMul y A j) ≤ κ) → (∀ j, v (Matrix.vecMul y A' j) ≤ κ) →
    ∀ i, v (y i) ≤ κ) → A * Y + A' * Y' = 0 → (∀ i j, v (Y i j) ≤ 1) → (∀ i j, v (Y' i j) ≤ 1) →
  ∀ (P : Matrix ν μ L) (P' : Matrix ν ν L), v (P * Y + P' * Y').det ≤ v (Matrix.fromBlocks A A' P P').det

def determinant_product_bound : Prop := holds_free_lattice_evaluation fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.trivial_square_zero_spec (g i) (β i) ∧ (g i).degree < e ∧ decreasing_sequence_condition v Z.B (Z.ext (g i) (β i))) →
  v (Matrix.of fun i j => (g i).eval (Z.c j)).det * v Z.summand_weight ≤ v (Z.summand_weight - 1) * ∏ j, Z.of_target v j

def resultant_bound_partial_fraction_and_approximation_framework : Prop := holds_free_lattice_evaluation fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.trivial_square_zero_spec (g i) (β i) ∧ v ((g i).coeff (e + 1)) ≤ v Z.f.leadingCoeff ∧ decreasing_sequence_condition v Z.B (Z.ext (g i) (β i))) →
  v (resultant_like_determinant Z.f g) ≤ v (Z.summand_weight - 1) * Z.bound v

def smooth_lift_on_base : Prop := ∀ (L : Type) [Field L] [CharZero L] (e n : ℕ) [NeZero n] (Z : periodic_orbit_structure L e n) (v : AbsoluteValue L ℝ)
  (g : Fin e → L[X]) (β : Fin e → ZMod n → L), chain_and_tails_property v → Z.eventually_proj_converges v →
  (∀ i, Z.trivial_square_zero_spec (g i) (β i) ∧ (∀ k, v ((g i).coeff k) ≤ 1) ∧ ∀ a, v (β i a) ≤ 1) → v (resultant_like_determinant Z.f g) ≤ v (Z.summand_weight - 1)

def noetherian_fiberwise_analysis : Prop := ∀ u w : Multiset ℝ, u.card = w.card → (∀ y ∈ u, 0 < y) → (∀ y ∈ w, 0 < y) →
  (∀ τ, (w.filter (· ≤ τ)).card ≤ (u.filter (· ≤ τ)).card) → u.prod ≤ w.prod ∧ (u.prod = w.prod → u = w)

def bound_product_condition : Prop := holds_free_lattice_evaluation fun _ _ e n _ Z v => ∀ p ∈ valid_pairs e n,
  Z.bound v * v (Z.peeling_degree_n_element p.2) * Z.modified_energy_functional v p ≤ 1 ∧ (Z.bound v * v (Z.peeling_degree_n_element p.2) * Z.modified_energy_functional v p = 1 → Z.stewart_theorem_identity v p.2)

def size_or_gap_property : Prop := holds_free_lattice_evaluation fun _ _ e n _ Z v => ∀ q W, Z.surjective_valuation_structure v q W → ∀ p ∈ valid_pairs e n,
  Z.size v W p ≤ q ∨ ∃ m : ℕ, Z.divisor_condition_evaluation_maps_and_weighted_bounds v q m ∧ ∀ a ∈ p.2, a + m ∉ p.2

def V_sum : Prop := holds_free_lattice_evaluation fun _ _ e n _ Z v => ∀ q W S, Z.surjective_valuation_structure v q W → special_pair_condition e n S →
  W ^ n * v (Z.root_element S) ≤ q ^ n ∧ (∀ m, Z.divisor_condition_evaluation_maps_and_weighted_bounds v q m → W ^ n * v (Z.root_element S) ≤ q ^ (n + 1)) ∧
  ∀ k, W ^ n * v (Z.root_element S) * v (Z.x k) ≤ 1

def diophantine_approximation_bounds : Prop := holds_free_lattice_evaluation fun _ _ e n _ Z v => ∀ q W k, Z.surjective_valuation_structure v q W → 1 < v (Z.x k) →
  ∃ p ∈ valid_pairs e n, Z.size v W p ≤ q ^ 2

def integrality_condition_valuation_transcendence : Prop := holds_free_lattice_evaluation fun _ _ e n _ Z v => ∀ q W S k, Z.surjective_valuation_structure v q W → special_pair_condition e n S →
  (W ^ action_2 e n * v (Z.jac_times_prod S)) ^ (action_2 e n + 1) * max 1 (v (Z.x k)) ≤ q ^ (action_2 e n * (action_2 e n + 1))

def exists_partition_for_large_n : Prop := ∀ (e n : ℕ) [NeZero n], 2 ≤ e → e + 3 ≤ n → ∃ S, special_pair_condition e n S

end bounded_height_framework.partial_fraction_and_approximation_framework
