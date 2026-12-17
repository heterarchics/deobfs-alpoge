import Proofs.cone_separation_decomposition
import Proofs.bounded_dynamics_shrink
import Proofs.injective_encoding_instances
import Proofs.galois_orbit_weighted_combination
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability
open MvPolynomial Filter special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A galois_height_and_weighted_combinations
abbrev valuation_ring_structure (N : ℕ) := Fin (N + 1) → ℂ
abbrev extended_pair_structure (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
section feasible_set_def
variable {ι : Type} (b : ℕ)
def algebraic_element (U Z : Set (ι → ℂ)) : Prop := ∃ A : Fin b → place_type_measure_minkowski_constructions ι, (∀ i, (A i).totalDegree ≤ b) ∧ Z = {x ∈ U | ∀ i, eval x (A i) = 0}
def has_nonvanishing_composite (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∀ π : Fin r → place_type_measure_minkowski_constructions ι, (∀ i, (π i).totalDegree ≤ 1) →
  ∃ A : place_type_measure_minkowski_constructions (Fin r), A ≠ 0 ∧ A.totalDegree ≤ b ∧ ∀ x ∈ S, eval (ev π x) A = 0
def has_surjective_composite (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∃ (π : Fin r → place_type_measure_minkowski_constructions ι) (B : place_type_measure_minkowski_constructions (Fin r)), (∀ i, (π i).totalDegree ≤ 1) ∧ B ≠ 0 ∧ B.totalDegree ≤ b ∧
  ∀ t, eval t B ≠ 0 → ∃ x ∈ S, ev π x = t
def prime_set (Z : Set (ι → ℂ)) : Prop := ∃ r ≤ b, ∃ a ≤ b, has_surjective_composite b r Z ∧ has_nonvanishing_composite a (r + 1) Z ∧
  ∀ A : place_type_measure_minkowski_constructions ι, A.totalDegree ≤ a → (∀ x ∈ Z, eval x A = 0) ∨ has_nonvanishing_composite b r {x ∈ Z | eval x A = 0}
variable {N M d : ℕ}
def index_type_full_coefficient_valuation_bounds (Y : Set (valuation_ring_structure N)) : Prop := algebraic_element b {x | x ≠ 0} Y ∧ prime_set b Y ∧ ∀ x ∈ Y, ∀ c : ℂ, c ≠ 0 → c • x ∈ Y
def is_good_bilinear_set (Γ : Set (extended_pair_structure N M)) : Prop := algebraic_element b (rule_pair_list ℂ N M) Γ ∧ prime_set b Γ ∧
  ∀ p ∈ Γ, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (p ∘ .inl)) (t • (p ∘ .inr)) ∈ Γ
def W_x_T_l (θ : rigid_polynomial_system ℂ M d) (q : ℕ) (κ : ℂ) (R : Set (extended_pair_structure M M)) : Prop := κ ≠ 0 ∧ (∀ x : valuation_ring_structure M, Sum.elim x (0 : valuation_ring_structure M) ∈ R → x = 0) ∧
  ∀ x y, Sum.elim x y ∈ R → (∀ c : ℂ, Sum.elim (c • x) (c ^ q • y) ∈ R) ∧ Sum.elim (θ.primrec_fst_of_tuple x) (κ • θ.primrec_fst_of_tuple y) ∈ R
def has_good_relation (θ : rigid_polynomial_system ℂ M d) (S : Set (valuation_ring_structure M)) : Prop := ∃ q ≤ b, ∃ κ R, ∃ g : place_type_measure_minkowski_constructions (Fin (M + 1)), 2 ≤ q ∧ algebraic_element b Set.univ R ∧ W_x_T_l θ q κ R ∧ g.totalDegree ≤ b ∧
  (∃ x ∈ S, eval x g ≠ 0) ∧ ∀ x ∈ S, eval x g ≠ 0 → ∃ y ∈ S, Sum.elim x y ∈ R
def cost_structure (f : rigid_polynomial_system ℂ N d) (Y : Set (valuation_ring_structure N)) : Prop := index_type_full_coefficient_valuation_bounds b Y ∧ ∃ n ≤ b, ∃ j ≤ b, ∃ M ≤ b, ∃ (θ : rigid_polynomial_system ℂ M (d ^ j)) (S : Set (valuation_ring_structure M)) (Γ Z : Set (extended_pair_structure N M)) (g : place_type_measure_minkowski_constructions _),
  1 ≤ j ∧ index_type_full_coefficient_valuation_bounds b S ∧ has_good_relation b θ S ∧ is_good_bilinear_set b Γ ∧ is_good_bilinear_set b Z ∧ Z ⊆ Γ ∧ (∀ p ∈ Γ, Sum.elim (f.primrec_fst_of_tuple^[j] (p ∘ .inl)) (θ.primrec_fst_of_tuple (p ∘ .inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.primrec_fst_of_tuple^[n] '' Y ∧ g.totalDegree ≤ b ∧ (∃ p ∈ Z, eval p g ≠ 0) ∧
      ∀ p ∈ Γ, p ∘ .inr ∈ S → eval p g ≠ 0 → p ∈ Z
def good_data_structure_galois_lattice_torsion (f : rigid_polynomial_system ℂ N d) (Z : Set (valuation_ring_structure N)) : Prop := ∀ x ∈ Z, ∃ V, x ∈ V ∧ V ⊆ Z ∧ cost_structure b f V
def bounded_valuation_family [Fintype ι] (Λ : ℕ) (y : ι → ℂ) : Prop := ∃ e ≤ b, ∃ q ≤ b, ∃ a a' : (Fin e → ι) → ℤ, 0 < e ∧ edge_length a ≤ b ∧ 0 < q ∧ 3 ^ (Λ * e) * edge_length a' ≤ q ∧
  q * bounded_finite_sum a (fun u => ∏ i, y (u i)) = bounded_finite_sum a' (fun u => ∏ i, y (u i)) ∧ bounded_finite_sum a (fun u => ∏ i, y (u i)) ≠ 0
def uniform_intertwining_mod_n (f : rigid_polynomial_system ℂ N d) : Prop := N ≤ b ∧ ∃ m ≤ b, ∃ G : Fin (N + 1) → Fin (N + 1) → place_type_measure_minkowski_constructions (Fin (N + 1)),
  (∀ i j, all_coeffs_bounded_degree b (G i j) ∧ (G i j).IsHomogeneous m) ∧ ∀ x i, x i ^ (m + d) = ∑ j, eval x (G i j) * f.primrec_fst_of_tuple x j
def satisfies_degeneracy_condition (f : rigid_polynomial_system ℂ N d) (Y Z : Set (valuation_ring_structure N)) : Prop := conditions b Z ∧ Z ⊆ Y ∧ good_data_structure_galois_lattice_torsion b f Z ∧
  ∃ v ≤ b, uniform_intertwining_mod_n v f ∧ ∀ x ∈ Y, x ∈ Z ∨ ∃ l ≤ b, bounded_valuation_family b ((v + 2) ^ (v + 5) + 1) (f.primrec_fst_of_tuple^[l] x)
def is_rational_homogeneous (g : place_type_measure_minkowski_constructions ι) : Prop := (∀ m, IsAlgebraic ℚ (g.coeff m)) ∧ ∃ e, g.IsHomogeneous e
def implies_loc (x : ι → ℂ) : Set (ι → ℂ) := {y | y ≠ 0 ∧ ∀ g, is_rational_homogeneous g → eval x g = 0 → eval y g = 0}
def all_coordinates_algebraic (y : ι → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (y i)
end feasible_set_def
def uniform_predicate (k : ℕ) (P : ∀ {N d : ℕ}, rigid_polynomial_system ℂ N d → Set (valuation_ring_structure N) → Prop) : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) Y, bounded_dynamical_system k f → conditions k Y → P f Y
def fg_intersection_closed : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (place_type_measure_minkowski_constructions ι)) r, tree_node_tree_pullback_submodule p r → ∀ x ∉ zero_set_of_ideal p, ∃ (π : Fin (r + 1) → place_type_measure_minkowski_constructions ι) (A₀ : place_type_measure_minkowski_constructions (Fin (r + 1))), (∀ i, (π i).totalDegree ≤ 1) ∧
  eval (ev π x) A₀ ≠ 0 ∧ ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A
def prime_filter_property_arithmetical_definability : Prop := ∀ (ι : Type) [Fintype ι] b (Z : Set (ι → ℂ)), prime_set b Z → Z.Nonempty ∧ ∀ A B : place_type_measure_minkowski_constructions ι, (∀ x ∈ Z, eval x (A * B) = 0) →
  (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def generic_prime_ideal_condition_arithmetical_definability : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (place_type_measure_minkowski_constructions ι)) (Z : Set (ι → ℂ)), p.IsPrime → Z ⊆ zero_set_of_ideal p → Z ∈ gen p → ∀ᶠ b in atTop, prime_set b Z
def equivalence_of_conditions : Prop := ∀ N M, (∀ Y : Set (valuation_ring_structure N), (∀ b, index_type_full_coefficient_valuation_bounds b Y → smooth_proper_scheme_over_field Y) ∧ (smooth_proper_scheme_over_field Y → ∀ᶠ b in atTop, index_type_full_coefficient_valuation_bounds b Y)) ∧
  (∀ Γ : Set (extended_pair_structure N M), (∀ b, is_good_bilinear_set b Γ → admissible_scaling_closure Γ) ∧ (admissible_scaling_closure Γ → ∀ᶠ b in atTop, is_good_bilinear_set b Γ)) ∧ ∀ R : Set (extended_pair_structure N M), ring_like_structure_on_relation Set.univ R → ∀ᶠ b in atTop, algebraic_element b Set.univ R
def molin_kernel_matrix : Prop := ∀ M d (θ : rigid_polynomial_system ℂ M d) q κ R, 2 ≤ d → 0 < q → ring_like_structure_on_relation Set.univ R → W_x_T_l θ q κ R →
  (∀ A x y, x ≠ 0 → Sum.elim x y ∈ R → q * place_product_bound A (count_ones θ) x ≤ place_product_bound A (count_ones θ) y) ∧
    ∀ i, ∃ P : Polynomial (place_type_measure_minkowski_constructions (Fin (M + 1))), P.Monic ∧ ∀ x y, Sum.elim x y ∈ R → P.eval₂ (eval y) (x i) = 0
def vanishing_implies_condition : Prop := ∀ A M d (θ : rigid_polynomial_system ℂ M d) S b, 2 ≤ d → smooth_proper_scheme_over_field S → has_good_relation b θ S → approximation_on_set A θ S
def degree_ge_two_implication : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) Y b, 2 ≤ d → cost_structure b f Y → is_dense_in f.card_bound_diophantine_height_inequalities Y
section hom
variable {M D : ℕ} {θ : rigid_polynomial_system ℂ M D} {B : Set (valuation_ring_structure M)} (H : abelian_function_data θ B) (l : ℕ) (c : analytic_box_measure_dynamics.V.V H →ₗ[ℂ] ℂ)
def sigma_fst_U (p : analytic_box_measure_dynamics.V.V H × analytic_box_measure_dynamics.V.U H) : valuation_ring_structure M := Complex.exp (c p.1) • H.Φ ((l : ℂ) • p.1, (l : ℂ) ^ 2 • p.2)
def exp_half_product : Prop := ∀ z₀ ∈ lattice_span H, ∀ (a : analytic_box_measure_dynamics.V.V H →ᵃ[ℂ] analytic_box_measure_dynamics.V.U H) (b : analytic_box_measure_dynamics.V.V H →ᵃ[ℂ] ℂ), analytic_box_measure_dynamics.V.monomial_product_eval_multilinear_expansion_and_weighted_bounds H z₀ a b → ∃ χ : ℂ, ∀ z u,
  sigma_fst_U H l c (z + z₀, u + a z) = (χ * Complex.exp (l ^ 2 * b z)) • sigma_fst_U H l c (z, u)
def int_2x2_matrix (κ : ℂ) : Prop := κ ≠ 0 ∧ ∀ p (t : ℂ), θ.primrec_fst_of_tuple (H.Φ p) = t • H.Φ (analytic_box_measure_dynamics.V.ring_hom_approx H p) → κ • θ.primrec_fst_of_tuple (sigma_fst_U H l c p) = t ^ l ^ 2 • sigma_fst_U H l c (analytic_box_measure_dynamics.V.ring_hom_approx H p)
def limit_height_properties : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z₀ ∈ lattice_span H, ∀ (a : analytic_box_measure_dynamics.V.V H →ᵃ[ℂ] analytic_box_measure_dynamics.V.U H) (b : analytic_box_measure_dynamics.V.V H →ᵃ[ℂ] ℂ), analytic_box_measure_dynamics.V.monomial_product_eval_multilinear_expansion_and_weighted_bounds H (m • z₀) a b → ∀ z u,
  sigma_fst_U H l c (z + m • z₀, u + a z) = Complex.exp (l ^ 2 * b z) • sigma_fst_U H l c (z, u)
def eigenvalue_set_definition : Set (extended_pair_structure M M) := {w | ∃ p, ∃ t : ℂ, w = Sum.elim (t • H.Φ p) (t ^ l ^ 2 • sigma_fst_U H l c p)}
end hom
def seminorm_axioms : Prop := algebraic_relation_preserved fun H => ∃ n > 0, ∀ k c, exp_half_product H (1 + n * k) c
def symplectic_embedding_axioms : Prop := algebraic_relation_preserved fun H => ∀ l, ∃ c κ, int_2x2_matrix H l c κ
def orbit_decomposition_axioms : Prop := algebraic_relation_preserved fun H => ∀ l c κ, exp_half_product H l c → int_2x2_matrix H l c κ → limit_height_properties H l c
def complex_conjugation_axioms : Prop := algebraic_relation_preserved fun H => ∀ S p₀ L, analytic_box_measure_dynamics.V.complex_analytic_structure H S p₀ L → ∃ n > 0, ∀ k c, ∀ v ∈ L, sigma_fst_U H (1 + n * k) c (p₀ + v) ∈ S
def re_im_in_power_of_W : Prop := algebraic_relation_preserved fun {M _ _ _} H => Std H → ∀ l c, 0 < l → limit_height_properties H l c → ∀ x : valuation_ring_structure M, Sum.elim x (0 : valuation_ring_structure M) ∈ analytic_box_measure_dynamics.V.isometry_structure (eigenvalue_set_definition H l c) → x = 0
def eventual_density_property : Prop := algebraic_relation_preserved fun {_ _ θ _} H => Std H → ∀ S, H.computable_ideal_bound_exists_computable_ideal_enumeration S → ∀ᶠ b in atTop, has_good_relation b θ S
def comparison_of_heights : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) Y, 2 ≤ d → smooth_proper_scheme_over_field Y → is_dense_in f.card_bound_diophantine_height_inequalities Y → ∀ᶠ b in atTop, cost_structure b f Y
def height_bound_from_condition_arithmetical_definability : Prop := ∀ (A : admissible_data_complex_height_admissible_measure) (ι : Type) [Fintype ι] b Λ (y : ι → ℂ), bounded_valuation_family b Λ y → Λ ≤ A.h y
def height_nonneg_seminorm_bound : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d), 2 ≤ d → (∀ A b x, uniform_intertwining_mod_n b f → x ≠ 0 → A.h x ≤ place_product_bound A (count_ones f) x + ((b + 2) ^ (b + 5) : ℕ)) ∧ ((∀ i, is_rational_homogeneous (f.F i)) → ∃ b, uniform_intertwining_mod_n b f)
def restricted_product_properties : Prop := ∀ n, ∃ c : ℝ, ∀ A, galois_height_and_weighted_combinations.structure_involution_properties A → ∀ (x : Fin n → ℂ) (Λ : ℕ), x ≠ 0 → (∃ b, bounded_valuation_family b Λ x) ∨
  ∀ g, is_rational_homogeneous g → eval x g ≠ 0 → ∃ y ∈ implies_loc x, all_coordinates_algebraic y ∧ eval y g ≠ 0 ∧ A.h y ≤ c * (Λ + 1)
def cone_intersection_covering : Prop := ∀ N (x : valuation_ring_structure N), x ≠ 0 → smooth_proper_scheme_over_field (implies_loc x) ∧ ∀ P : Set (valuation_ring_structure N), (∀ y ∈ P, ∀ c : ℂ, c ≠ 0 → c • y ∈ P) →
  (∀ g, is_rational_homogeneous g → eval x g ≠ 0 → ∃ y ∈ P ∩ implies_loc x, all_coordinates_algebraic y ∧ eval y g ≠ 0) → is_dense_in P (implies_loc x)
def orbit_or_special_property : Prop := ∀ A N d (f : rigid_polynomial_system ℂ N d) (x : valuation_ring_structure N) Λ, galois_height_and_weighted_combinations.structure_involution_properties A → 2 ≤ d → (∀ i, is_rational_homogeneous (f.F i)) → x ≠ 0 → (∃ l b, bounded_valuation_family b Λ (f.primrec_fst_of_tuple^[l] x)) ∨ approximation_on_set A f (implies_loc x)
def eventual_universal_property : Prop := ∀ n (P : ℕ → (Fin n → ℂ) → Prop), (∀ x ≠ 0, ∃ g, is_rational_homogeneous g ∧ eval x g ≠ 0 ∧ ∀ᶠ b in atTop, ∀ y ∈ implies_loc x, eval y g ≠ 0 → P b y) →
  ∀ᶠ b in atTop, ∀ x ≠ 0, P b x
def scalar_closure_and_eventual_nonvanishing : Prop := (∀ N d (f : rigid_polynomial_system ℂ N d), 2 ≤ d → (∀ i, is_rational_homogeneous (f.F i)) → ∀ x ∈ f.card_bound_diophantine_height_inequalities, ∃ y, ∃ c : ℂ, all_coordinates_algebraic y ∧ x = c • y) ∧
  ∀ N (T : Set (valuation_ring_structure N)), (∀ x ∈ T, (∀ c : ℂ, c ≠ 0 → c • x ∈ T) ∧ ∃ y, ∃ c : ℂ, all_coordinates_algebraic y ∧ x = c • y) → ∀ᶠ b in atTop, conditions b (analytic_box_measure_dynamics.V.isometry_structure T \ {0})
def eventual_witness_existence : Prop := ∀ k, uniform_predicate k fun f Y => ∀ᶠ b in atTop, ∃ Z, satisfies_degeneracy_condition b f Y Z
def matrix_rank_condition : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) (Y Z : Set (valuation_ring_structure N)) b, 2 ≤ d → (good_data_structure_galois_lattice_torsion b f Z → is_dense_in f.card_bound_diophantine_height_inequalities Z) ∧ (0 ∉ Y → satisfies_degeneracy_condition b f Y Z → ∀ A, ∀ x ∈ Y, d ^ b * place_product_bound A (count_ones f) x < 1 → x ∈ Z)
def eventual_lift_and_subset : Prop := (∀ k (P : ℕ → ∀ {N d : ℕ}, rigid_polynomial_system ℂ N d → Set (valuation_ring_structure N) → Prop), (uniform_predicate k fun f Y => ∀ᶠ b in atTop, P b f Y) → ∀ᶠ b in atTop, uniform_predicate k (P b)) ∧
  ∀ N d (f : rigid_polynomial_system ℂ N d) (Z : Set (valuation_ring_structure N)) k, 0 ∉ Z → is_dense_in f.card_bound_diophantine_height_inequalities Z → ∀ᶠ b in atTop, Z ⊆ metric_extension_exists k (Z ∩ preperiodic_points_set f b)
def ideal_dimension_formula : Prop := ∀ L : construction_data_bounded_families_cusp_forms.godel_structure, L.G fun a _ => uniform_predicate a.unpair.1 fun f Y => ∃ Z, satisfies_degeneracy_condition a.unpair.2 f Y Z
def scaled_convexity_bound : Prop := ∀ L : construction_data_bounded_families_cusp_forms.godel_structure, L.G fun a _ => uniform_predicate a.unpair.1 fun f Z => (∃ b ≤ a.unpair.1, good_data_structure_galois_lattice_torsion b f Z) → Z ⊆ metric_extension_exists a.unpair.1 (Z ∩ preperiodic_points_set f a.unpair.2)
def global_computable_selection_property : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ ∀ σ, σ ≤ G σ ∧ uniform_predicate σ fun f Y => let Z := metric_extension_exists (G σ) (Y ∩ preperiodic_points_set f (T σ))
  conditions (G σ) Z ∧ Z ⊆ Y ∧ is_dense_in f.card_bound_diophantine_height_inequalities Z ∧ ∀ A, ∀ x ∈ Y, place_product_bound A (count_ones f) x < 1 / (G σ + 1) → x ∈ Z
def main_implication_chain_arithmetical_definability : Prop := theta_submodule → height_realization_exists → construction_data_bounded_families_cusp_forms.godel_class_exists → ideal_dimension_formula → scaled_convexity_bound → eventual_witness_existence → matrix_rank_condition → eventual_lift_and_subset → global_computable_selection_property
def strong_computable_selection_property : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ (∀ σ, σ ≤ G σ) ∧
  ∀ (σ N d : ℕ) (f : rigid_polynomial_system dual_algebraic_closure_Q N d) (Y : Set (Fin (N + 1) → dual_algebraic_closure_Q)), bounded_dynamical_system σ f → conditions σ Y →
    let Z := metric_extension_exists (G σ) (Y ∩ preperiodic_points_set f (T σ))
    conditions (G σ) Z ∧ Z ⊆ Y ∧ is_dense_in f.card_bound_diophantine_height_inequalities Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def strong_selection_implication : Prop := theta_submodule → height_realization_exists → scalar_closure_and_eventual_nonvanishing → global_computable_selection_property → strong_computable_selection_property
def strong_to_weak_selection : Prop := strong_computable_selection_property → good_configuration_one_point_action_gl_transform
theorem from_avg (h : strong_computable_selection_property) : field_galois_approximation := by
  obtain ⟨G, T, a, b, -, c⟩ := h
  exact ⟨G, T, a, b, c⟩
end arithmetical_definability
