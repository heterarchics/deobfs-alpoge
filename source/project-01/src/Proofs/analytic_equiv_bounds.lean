import Proofs.analytic_path_lifting
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def kigami_limit_function (τ : valuation_ring_structure g) (x : fin_g_coproduct g → ℝ) : ℝ := x ⬝ᵥ neg_j_times_tau τ *ᵥ x

def imaginary_part_inequality_2 : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) upper_half_plane_abc_analytic_foundation →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def equiv_ratio_beta : Prop := ∀ (g : ℕ) (a : analytic_chart_data_structure g), a.domain_membership → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def main_implication_1_number_theoretic_transfer : Prop := good_uniformization_hypotheses.galois_sum_bound → good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → imaginary_part_inequality_2 → equiv_ratio_beta
def group_action_bounds : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ symm_implies g, (∀ (γ : multiplicative_submultiplicative g) x, kigami_limit_function (H_det_one γ.1 τ) (gamma_matrix_over_ring ℝ γ *ᵥ x) = kigami_limit_function τ x) ∧
  (∀ B, 1 ≤ B → bounded_by_m B (cast_to_complex τ) → bounded_by_m (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ symm_implies g,
    (∀ (B μ : ℝ) (A : real_matrix g ℝ), 0 ≤ μ → bounded_by_m B (cast_to_complex τ) → bounded_by_m B (cast_to_complex τ') → (∀ x, kigami_limit_function τ' (A *ᵥ x) ≤ μ ^ 2 * kigami_limit_function τ x) →
      bounded_by_m (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : multiplicative_submultiplicative g, Eqv κ (H_det_one γ.1 τ) (H_det_one γ.1 τ')) ∧
      (∀ B, bounded_by_m B (cast_to_complex τ) → bounded_by_m (κ * B) (cast_to_complex τ')) ∧
      ∀ (B : ℝ) (γ : multiplicative_submultiplicative g), τ' = H_det_one γ.1 τ → bounded_by_m B (cast_to_complex τ) → bounded_by_m (C * B * κ) γ.1 ∧ bounded_by_m (C * B * κ) (γ⁻¹).1
def main_implication_2_number_theoretic_transfer : Prop := inverse_sq_list → inductive_hypothesis → group_action_bounds
def analytic_equiv_property : Prop := ∀ (g : ℕ) (β : ℂ → upper_triangle_function g), AnalyticOnNhd ℂ β upper_half_plane_abc_analytic_foundation → Set.MapsTo β upper_half_plane_abc_analytic_foundation (transcendence_flatness_framework g) → ∀ u₀ ∈ upper_half_plane_abc_analytic_foundation, ∀ u ∈ upper_half_plane_abc_analytic_foundation,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def main_implication_3_number_theoretic_transfer : Prop := equiv_ratio_beta → group_action_bounds → analytic_equiv_property
def arc_relation_property : Prop := ∀ (g k : ℕ) (a : analytic_chart_data_structure g), a.domain_membership → (∀ b, relation_path_of_length auxiliary_data_transcendence_bounded_freeness k a b → b.domain_membership ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : upper_triangle_function g → upper_triangle_function g'), AnalyticOnNhd ℂ f (transcendence_flatness_framework g) → Set.MapsTo f (transcendence_flatness_framework g) (transcendence_flatness_framework g') →
      (a.map f).domain_membership ∧ relation_path_of_length auxiliary_data_transcendence_bounded_freeness k (a.map f) (b.map f)) ∧
  (∀ b : analytic_chart_data_structure g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → auxiliary_data_transcendence_bounded_freeness a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* multiplicative_submultiplicative g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, relation_path_of_length auxiliary_data_transcendence_bounded_freeness k a (a.map (extend_action (ρ δ)))) → sub_module_closure_inductive A m γ → relation_path_of_length auxiliary_data_transcendence_bounded_freeness (m * (k + 1) + 1) a (a.map (extend_action (ρ γ)))
def main_implication_4_number_theoretic_transfer : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → additive_combinatorics_sieve → equiv_ratio_beta → group_action_bounds → arc_relation_property
def jet_uniqueness_up_to_twist : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), derivation_structure_standard_etale_charts 4 (T - 1) →
  (∀ n : ℕ, bounded_by_m (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def existence_of_Hodge_point : Prop := ∀ (g m : ℕ) (β : ℂ → upper_triangle_function g), AnalyticOnNhd ℂ β upper_half_plane_abc_analytic_foundation → Set.MapsTo β upper_half_plane_abc_analytic_foundation (transcendence_flatness_framework g) → 0 < m →
  (∀ u ∈ upper_half_plane_abc_analytic_foundation, β (u + m) = β u) → ∃ b, structure_good_function β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def analytic_periodic_implication : Prop := equiv_ratio_beta → group_action_bounds → existence_of_Hodge_point
def matrix_analytic_periodic_combined : Prop := ∀ (g m : ℕ) (β : ℂ → upper_triangle_function g) (T : multiplicative_submultiplicative g), AnalyticOnNhd ℂ β upper_half_plane_abc_analytic_foundation → Set.MapsTo β upper_half_plane_abc_analytic_foundation (transcendence_flatness_framework g) → 0 < m →
  approx_mod_integer 4 T.1 1 → (∀ u ∈ upper_half_plane_abc_analytic_foundation, β (u + m) = extend_action T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ subring_second_projection_condition (T.1 - 1) ∧
    (T = 1 → ∃ b, structure_good_function β b) ∧ (grid_or_option_type β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (H_det_one T.1 (sym (β I))) ∧
    ∀ b, structure_good_function β b → Eqv (4 * m) (sym (β I)) (sym b)
def combined_theorem_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → group_action_bounds → analytic_equiv_property → jet_uniqueness_up_to_twist → existence_of_Hodge_point → matrix_analytic_periodic_combined
def real_span_of_B : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (product_formula_admissible g (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative g)) (X r : ℝ) (y : d → ℂ), good_set_conditions h S Γ → all_second_components_in_set S → bounded_finite_cover_by_subgroup X S Γ →
  (∀ u ∈ upper_half_plane_abc_analytic_foundation, eval (upper_set r y u) h ≠ 0) → (∀ u ∈ upper_half_plane_abc_analytic_foundation, ∀ q, (upper_set r y u, q) ∈ S → ∃ β, analytic_section_into_set S r y β ∧ β u = q) ∧
    ∀ β, analytic_section_into_set S r y β → (∀ β', analytic_section_into_set S r y β' → ∀ γ ∈ Γ, β' I = fiber_action_on_point γ (β I) → ∀ u ∈ upper_half_plane_abc_analytic_foundation, β' u = fiber_action_on_point γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ upper_half_plane_abc_analytic_foundation, β (u + m) = fiber_action_on_point T (β u)
def covering_space_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → good_uniformization_hypotheses.analytic_lift_along_path → analytic_continuation_uniqueness_number_theoretic_transfer_3 → real_span_of_B
def fixed_field_is_algebraic : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)) (b : d → ℂ), good_set_conditions h S Γ → all_second_components_in_set S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def local_equivalence_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → equiv_ratio_beta → group_action_bounds → fixed_field_is_algebraic
def polynomial_root_separation_bound_number_theoretic_transfer : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def all_embeddings_extend : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), size_bound_class X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (int_to_complex_polynomial h)
def nonvanishing_near_point_number_theoretic_transfer : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → size_bound_class X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (int_to_complex_polynomial h) ≠ 0
def class_induction_statement : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def bounded_finite_fiber_structure : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → size_bound_class X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := upper_set r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ upper_half_plane_abc_analytic_foundation, eval (upper_set r y u) (int_to_complex_polynomial h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → almost_every_def (int_to_complex_polynomial h) b o') ∧ eval o D ≠ 0 ∧ (R_zero_function (int_to_complex_polynomial h) b o).Finite ∧
    (R_zero_function (int_to_complex_polynomial h) b o).Nonempty ∧ ((R_zero_function (int_to_complex_polynomial h) b o).ncard : ℝ) ≤ X ∧ well_separated_set (R_zero_function (int_to_complex_polynomial h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → bounded_rational_point (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def fiber_structure_implication_number_theoretic_transfer_2 : Prop := fixed_field_degree_bound → polynomial_root_separation_bound_number_theoretic_transfer → all_embeddings_extend → nonvanishing_near_point_number_theoretic_transfer → bounded_finite_fiber_structure

def group_double_covering_embedding : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → real_matrix g R) →ₐ[R] real_matrix (g + g) R, (∀ a, φ a = block_matrix_from_bool a) ∧
    (∀ a : Bool → real_matrix g R, (block_matrix_from_bool a)ᵀ = block_matrix_from_bool fun j => (a j)ᵀ) ∧ block_matrix_from_bool (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → real_matrix g R) i j p q, block_matrix_from_bool a (Sum.map (pair_shift i) (pair_shift i) p) (Sum.map (pair_shift j) (pair_shift j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : dimension_type (g + g), ∃ j p, x = Sum.map (pair_shift j) (pair_shift j) p) ∧
  ∃ φ : (Bool → multiplicative_submultiplicative g) →* multiplicative_submultiplicative (g + g), ∀ γ, (φ γ).1 = block_matrix_from_bool fun j => (γ j).1
def pairing_axiom : Prop := ∀ g, (∀ j, ∃ π : upper_triangle_function (g + g) →L[ℂ] upper_triangle_function g, ∀ v, π v = extract_bool_block j v) ∧
  (∃ ι : (Bool → upper_triangle_function g) →L[ℂ] upper_triangle_function (g + g), ∀ v, ι v = symmetric_block_matrix v) ∧ (∀ j, Set.MapsTo (extract_bool_block j) (transcendence_flatness_framework (g + g)) (transcendence_flatness_framework g)) ∧
  ∀ v : Bool → upper_triangle_function g, (∀ j, extract_bool_block j (symmetric_block_matrix v) = v j) ∧ ((∀ j, v j ∈ transcendence_flatness_framework g) → symmetric_block_matrix v ∈ transcendence_flatness_framework (g + g) ∧
    upper_to_real_block (symmetric_block_matrix v) = block_matrix_from_bool (fun j => upper_to_real_block (v j)) ∧
    (∀ (γ : multiplicative_submultiplicative (g + g)) (δ : Bool → multiplicative_submultiplicative g), γ.1 = block_matrix_from_bool (fun j => (δ j).1) →
      extend_action γ (symmetric_block_matrix v) = symmetric_block_matrix fun j => extend_action (δ j) (v j)) ∧
    ∀ κ (v' : Bool → upper_triangle_function g), (∀ j, v' j ∈ transcendence_flatness_framework g) → Eqv κ (sym (symmetric_block_matrix v)) (sym (symmetric_block_matrix v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def pairing_from_hypotheses : Prop := inverse_sq_list → good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → group_double_covering_embedding → pairing_axiom
def pairwise_comparison_property : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (product_formula_admissible g d e))
  (Γ : Bool → Subgroup (multiplicative_submultiplicative g)), (∀ j, good_set_conditions h (S j) (Γ j) ∧ all_second_components_in_set (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (multiplicative_submultiplicative (g + g))) (ρ : Bool → Γ' →* multiplicative_submultiplicative g),
    good_set_conditions h {p | ∃ v, p.2.1 = symmetric_block_matrix v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = block_matrix_from_bool fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → multiplicative_submultiplicative g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def pair_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → group_double_covering_embedding → pairing_axiom → pairwise_comparison_property
def projection_scalar_bound : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → fraction_ring_embedding K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def kronecker_product_existence : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : good_uniformization_hypotheses.positive_definite_rep_data g p), ∃ R' : good_uniformization_hypotheses.positive_definite_rep_data g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.to_matrix_map a = kroneckerMap (· * ·) (R.to_matrix_map a) 1 + kroneckerMap (· * ·) 1 (R.to_matrix_map a)
def kronecker_from_hypotheses : Prop := good_uniformization_hypotheses.subfield_containment_prop → good_uniformization_hypotheses.strip_domain_existence → kronecker_product_existence
def stabilizer_uniformity : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → all_second_components_in_set S → IsConnected S → ∀ Λ : Set (indexed_function g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, kronecker_conjugation_matrix γ * y * kronecker_conjugation_matrix γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (left_minus_right_mul (upper_to_real_block p.2.1 - upper_to_real_block q.2.1) (upper_to_real_block p.2.1 - upper_to_real_block q.2.1)) Λ
def stabilizer_uniformity_implication : Prop := good_uniformization_hypotheses.exists_representations_on_product → kronecker_product_existence → good_uniformization_hypotheses.residue_ring_homomorphism → stabilizer_uniformity
def eventual_degree_stabilization : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → all_second_components_in_set S → IsConnected S → ∃ Z : real_matrix g ℝ, (∀ γ ∈ Γ, conjugate_by_gamma_group_action_analytic_solution ℝ γ Z = Z) ∧
    ∀ p ∈ S, good_uniformization_hypotheses.inner_derivation_property Γ (upper_to_real_block p.2.1 - Z)
def fixed_point_implication : Prop := good_uniformization_hypotheses.strip_domain_existence → good_uniformization_hypotheses.height_bound_period → good_uniformization_hypotheses.lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3 → gram_matrix_determinant → eventual_degree_stabilization
def projected_sym_set {d e : Type} (S : Set (product_formula_admissible (g + g) d e)) : Set (Bool → valuation_ring_structure g) := (fun p j => sym (extract_bool_block j p.2.1)) '' S
def covering_condition_on_projected_set : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible (g + g) d e))
  (Γ : Subgroup (multiplicative_submultiplicative (g + g))) (ρ : Bool → Γ →* multiplicative_submultiplicative g), good_set_conditions h S Γ → all_second_components_in_set S → IsConnected S → partition_block S Γ ρ →
  (∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1) → smooth_nonvanishing_theta_structure ρ (projected_sym_set S)
def covering_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → group_double_covering_embedding → pairing_axiom → stabilizer_uniformity → eventual_degree_stabilization → covering_condition_on_projected_set

structure full_data_transcendence_bounded_freeness {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* multiplicative_submultiplicative g) (𝒯 : Set (Bool → valuation_ring_structure g)) (A : Set G) (a : analytic_chart_data_structure g)
    (τ₀ : Bool → valuation_ring_structure g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  fg_implies_finite_span : smooth_nonvanishing_theta_structure ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.domain_membership ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, relation_path_of_length auxiliary_data_transcendence_bounded_freeness k a (a.map (extend_action (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (H_det_one (ρ j γ).1 (τ₀ j))
  monoid_inequality_bound : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), lie_ideal_commutator_condition 𝔥 (τ false) ∧ is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def main_approximation_theorem_number_theoretic_transfer : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (product_formula_admissible (g + g) (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative (g + g)))
  (ρ : Bool → Γ →* multiplicative_submultiplicative g), 2 ≤ X → size_bound_class X h → MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → all_second_components_in_set S → IsConnected S →
  partition_block S Γ ρ → (∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1) → bounded_finite_cover_by_subgroup X S Γ → growth_and_diophantine_condition c₀ X S →
  ∃ r y n β affine_transform T A a τ₀, main_hypothesis_bundle_number_theoretic_transfer_3 (int_to_complex_polynomial h) S Γ ρ X r y n β affine_transform T ∧ full_data_transcendence_bounded_freeness c₀ ρ (projected_sym_set S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : multiplicative_submultiplicative g, bounded_by_m (Real.exp (X ^ c)) (cast_to_complex (H_det_one α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (H_det_one (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, structure_good_function (fun u => extract_bool_block j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def conjunction_of_fifteen_hypotheses : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → good_uniformization_hypotheses.galois_module_decomposition → additive_combinatorics_sieve → fiber_joining_via_polynomial → bounded_analytic_extension → group_action_bounds → arc_relation_property → matrix_analytic_periodic_combined → real_span_of_B → fixed_field_is_algebraic → class_induction_statement → bounded_finite_fiber_structure →
  pairing_axiom → covering_condition_on_projected_set → main_approximation_theorem_number_theoretic_transfer
end matrix_quadratic_form_bounds.number_theoretic_transfer
