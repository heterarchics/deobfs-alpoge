import Proofs.analytic_path_lifting
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def quadratic_form_prop_consequence (τ : triplet_structure g) (x : fin_g_coproduct g → ℝ) : ℝ := x ⬝ᵥ neg_j_times_tau τ *ᵥ x

def imaginary_part_inequality_2 : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) bounded_coefficient_condition_bounded_growth_radical →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def equiv_ratio_beta : Prop := ∀ (g : ℕ) (a : bounded_by_iterated g), a.integral_at_top → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def main_implication_1_number_theoretic_transfer : Prop := good_uniformization_hypotheses.galois_sum_bound → good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → imaginary_part_inequality_2 → equiv_ratio_beta
def group_action_bounds : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ symm_implies g, (∀ (γ : multiplicative_submultiplicative g) x, quadratic_form_prop_consequence (multiplicative_action_instance γ.1 τ) (coord_is_special ℝ γ *ᵥ x) = quadratic_form_prop_consequence τ x) ∧
  (∀ B, 1 ≤ B → shift_le_out B (cast_to_complex τ) → shift_le_out (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ symm_implies g,
    (∀ (B μ : ℝ) (A : matrix_over g ℝ), 0 ≤ μ → shift_le_out B (cast_to_complex τ) → shift_le_out B (cast_to_complex τ') → (∀ x, quadratic_form_prop_consequence τ' (A *ᵥ x) ≤ μ ^ 2 * quadratic_form_prop_consequence τ x) →
      shift_le_out (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : multiplicative_submultiplicative g, Eqv κ (multiplicative_action_instance γ.1 τ) (multiplicative_action_instance γ.1 τ')) ∧
      (∀ B, shift_le_out B (cast_to_complex τ) → shift_le_out (κ * B) (cast_to_complex τ')) ∧
      ∀ (B : ℝ) (γ : multiplicative_submultiplicative g), τ' = multiplicative_action_instance γ.1 τ → shift_le_out B (cast_to_complex τ) → shift_le_out (C * B * κ) γ.1 ∧ shift_le_out (C * B * κ) (γ⁻¹).1
def main_implication_2_number_theoretic_transfer : Prop := inverse_sq_list → symplectic_action_axiom → group_action_bounds
def analytic_equiv_property : Prop := ∀ (g : ℕ) (β : ℂ → upper_triangle_function g), AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g) → ∀ u₀ ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def main_implication_3_number_theoretic_transfer : Prop := equiv_ratio_beta → group_action_bounds → analytic_equiv_property
def arc_relation_property : Prop := ∀ (g k : ℕ) (a : bounded_by_iterated g), a.integral_at_top → (∀ b, relation_path_of_length weight_split_data k a b → b.integral_at_top ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : upper_triangle_function g → upper_triangle_function g'), AnalyticOnNhd ℂ f (transcendence_flatness_framework g) → Set.MapsTo f (transcendence_flatness_framework g) (transcendence_flatness_framework g') →
      (a.map f).integral_at_top ∧ relation_path_of_length weight_split_data k (a.map f) (b.map f)) ∧
  (∀ b : bounded_by_iterated g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → weight_split_data a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* multiplicative_submultiplicative g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, relation_path_of_length weight_split_data k a (a.map (extend_action (ρ δ)))) → sub_module_closure_inductive A m γ → relation_path_of_length weight_split_data (m * (k + 1) + 1) a (a.map (extend_action (ρ γ)))
def arc_relation_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → additive_combinatorics_sieve → equiv_ratio_beta → group_action_bounds → arc_relation_property
def jet_uniqueness_up_to_twist : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), p_adic_valuation_bound_spectral_decomposition_core 4 (T - 1) →
  (∀ n : ℕ, shift_le_out (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def klz_full_conditions : Prop := ∀ (g m : ℕ) (β : ℂ → upper_triangle_function g), AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g) → 0 < m →
  (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = β u) → ∃ b, structure_good_function β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def analytic_periodic_implication : Prop := equiv_ratio_beta → group_action_bounds → klz_full_conditions
def nilpotent_periodic_statement : Prop := ∀ (g m : ℕ) (β : ℂ → upper_triangle_function g) (T : multiplicative_submultiplicative g), AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g) → 0 < m →
  approx_mod_integer 4 T.1 1 → (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = extend_action T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ anti_commutes_with_J (T.1 - 1) ∧
    (T = 1 → ∃ b, structure_good_function β b) ∧ (strong_valuation_condition β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (multiplicative_action_instance T.1 (sym (β I))) ∧
    ∀ b, structure_good_function β b → Eqv (4 * m) (sym (β I)) (sym b)
def combined_theorem_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → group_action_bounds → analytic_equiv_property → jet_uniqueness_up_to_twist → klz_full_conditions → nilpotent_periodic_statement
def real_span_of_B : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (full_point g (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative g)) (X r : ℝ) (y : d → ℂ), good_set_conditions h S Γ → all_second_components_in_X S → finite_covering_number X S Γ →
  (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, eval (zero_t r y u) h ≠ 0) → (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (zero_t r y u, q) ∈ S → ∃ β, analytic_section_into_set S r y β ∧ β u = q) ∧
    ∀ β, analytic_section_into_set S r y β → (∀ β', analytic_section_into_set S r y β' → ∀ γ ∈ Γ, β' I = fiber_action_on_point γ (β I) → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β' u = fiber_action_on_point γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point T (β u)
def covering_space_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → good_uniformization_hypotheses.analytic_lift_along_path → analytic_continuation_uniqueness_number_theoretic_transfer_3 → real_span_of_B
def fixed_field_is_algebraic : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)) (b : d → ℂ), good_set_conditions h S Γ → all_second_components_in_X S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def local_equivalence_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → equiv_ratio_beta → group_action_bounds → fixed_field_is_algebraic
def uniqueness_via_bilinear_form : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def lift_property_through_extension : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), size_bound_class X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (int_to_complex_polynomial h)
def nonvanishing_near_point_number_theoretic_transfer : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → size_bound_class X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (int_to_complex_polynomial h) ≠ 0
def interpolation_property : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def bounded_finite_fiber_structure : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → size_bound_class X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := zero_t r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, eval (zero_t r y u) (int_to_complex_polynomial h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → weight_exception_sum_bound (int_to_complex_polynomial h) b o') ∧ eval o D ≠ 0 ∧ (weight_ker_subgroup (int_to_complex_polynomial h) b o).Finite ∧
    (weight_ker_subgroup (int_to_complex_polynomial h) b o).Nonempty ∧ ((weight_ker_subgroup (int_to_complex_polynomial h) b o).ncard : ℝ) ≤ X ∧ well_separated_set (weight_ker_subgroup (int_to_complex_polynomial h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → bounded_rational_point (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def fiber_structure_implication_number_theoretic_transfer_2 : Prop := extension_existence_property → uniqueness_via_bilinear_form → lift_property_through_extension → nonvanishing_near_point_number_theoretic_transfer → bounded_finite_fiber_structure

def group_double_covering_embedding : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → matrix_over g R) →ₐ[R] matrix_over (g + g) R, (∀ a, φ a = block_matrix_from_bool a) ∧
    (∀ a : Bool → matrix_over g R, (block_matrix_from_bool a)ᵀ = block_matrix_from_bool fun j => (a j)ᵀ) ∧ block_matrix_from_bool (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → matrix_over g R) i j p q, block_matrix_from_bool a (Sum.map (pair_shift i) (pair_shift i) p) (Sum.map (pair_shift j) (pair_shift j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : topologically_generates (g + g), ∃ j p, x = Sum.map (pair_shift j) (pair_shift j) p) ∧
  ∃ φ : (Bool → multiplicative_submultiplicative g) →* multiplicative_submultiplicative (g + g), ∀ γ, (φ γ).1 = block_matrix_from_bool fun j => (γ j).1
def pairing_axiom : Prop := ∀ g, (∀ j, ∃ π : upper_triangle_function (g + g) →L[ℂ] upper_triangle_function g, ∀ v, π v = extract_bool_block j v) ∧
  (∃ ι : (Bool → upper_triangle_function g) →L[ℂ] upper_triangle_function (g + g), ∀ v, ι v = symmetric_block_matrix v) ∧ (∀ j, Set.MapsTo (extract_bool_block j) (transcendence_flatness_framework (g + g)) (transcendence_flatness_framework g)) ∧
  ∀ v : Bool → upper_triangle_function g, (∀ j, extract_bool_block j (symmetric_block_matrix v) = v j) ∧ ((∀ j, v j ∈ transcendence_flatness_framework g) → symmetric_block_matrix v ∈ transcendence_flatness_framework (g + g) ∧
    upper_to_real_block (symmetric_block_matrix v) = block_matrix_from_bool (fun j => upper_to_real_block (v j)) ∧
    (∀ (γ : multiplicative_submultiplicative (g + g)) (δ : Bool → multiplicative_submultiplicative g), γ.1 = block_matrix_from_bool (fun j => (δ j).1) →
      extend_action γ (symmetric_block_matrix v) = symmetric_block_matrix fun j => extend_action (δ j) (v j)) ∧
    ∀ κ (v' : Bool → upper_triangle_function g), (∀ j, v' j ∈ transcendence_flatness_framework g) → Eqv κ (sym (symmetric_block_matrix v)) (sym (symmetric_block_matrix v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def pairing_from_hypotheses : Prop := inverse_sq_list → good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → group_double_covering_embedding → pairing_axiom
def subgroup_lift_for_polynomials : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (full_point g d e))
  (Γ : Bool → Subgroup (multiplicative_submultiplicative g)), (∀ j, good_set_conditions h (S j) (Γ j) ∧ all_second_components_in_X (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (multiplicative_submultiplicative (g + g))) (ρ : Bool → Γ' →* multiplicative_submultiplicative g),
    good_set_conditions h {p | ∃ v, p.2.1 = symmetric_block_matrix v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = block_matrix_from_bool fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → multiplicative_submultiplicative g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def subgroup_lift_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → group_double_covering_embedding → pairing_axiom → subgroup_lift_for_polynomials
def cardinality_bound_surjective : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → fraction_ring_embedding K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def kronecker_product_existence : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : good_uniformization_hypotheses.positive_definite_rep_data g p), ∃ R' : good_uniformization_hypotheses.positive_definite_rep_data g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.to_matrix_map a = kroneckerMap (· * ·) (R.to_matrix_map a) 1 + kroneckerMap (· * ·) 1 (R.to_matrix_map a)
def kronecker_from_hypotheses : Prop := good_uniformization_hypotheses.beta_representation_prop → good_uniformization_hypotheses.strip_domain_existence → kronecker_product_existence
def stabilizer_uniformity : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → all_second_components_in_X S → IsConnected S → ∀ Λ : Set (indexed_function g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, kronecker_conjugation_matrix γ * y * kronecker_conjugation_matrix γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (diophantine_approx_class (upper_to_real_block p.2.1 - upper_to_real_block q.2.1) (upper_to_real_block p.2.1 - upper_to_real_block q.2.1)) Λ
def stabilizer_uniformity_implication : Prop := good_uniformization_hypotheses.exists_representations_on_product → kronecker_product_existence → good_uniformization_hypotheses.residue_ring_homomorphism → stabilizer_uniformity
def step_2_commutator_property : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → all_second_components_in_X S → IsConnected S → ∃ Z : matrix_over g ℝ, (∀ γ ∈ Γ, conjugate_by_gamma_group_action_analytic_solution ℝ γ Z = Z) ∧
    ∀ p ∈ S, good_uniformization_hypotheses.inner_derivation_property Γ (upper_to_real_block p.2.1 - Z)
def fixed_point_implication : Prop := good_uniformization_hypotheses.strip_domain_existence → good_uniformization_hypotheses.analytic_selection_on_convex_set → good_uniformization_hypotheses.lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3 → gram_matrix_determinant → step_2_commutator_property
def projected_sym_set {d e : Type} (S : Set (full_point (g + g) d e)) : Set (Bool → triplet_structure g) := (fun p j => sym (extract_bool_block j p.2.1)) '' S
def main_statement : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point (g + g) d e))
  (Γ : Subgroup (multiplicative_submultiplicative (g + g))) (ρ : Bool → Γ →* multiplicative_submultiplicative g), good_set_conditions h S Γ → all_second_components_in_X S → IsConnected S → partition_block S Γ ρ →
  (∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1) → compatible_family_truncated_gauge_approximation ρ (projected_sym_set S)
def covering_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → group_double_covering_embedding → pairing_axiom → stabilizer_uniformity → step_2_commutator_property → main_statement

structure hypothesis_structure_nonzero_weights {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* multiplicative_submultiplicative g) (𝒯 : Set (Bool → triplet_structure g)) (A : Set G) (a : bounded_by_iterated g)
    (τ₀ : Bool → triplet_structure g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  height_bind_le : compatible_family_truncated_gauge_approximation ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.integral_at_top ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, relation_path_of_length weight_split_data k a (a.map (extend_action (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (multiplicative_action_instance (ρ j γ).1 (τ₀ j))
  modular_form_norm_estimates : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), unimodular_closure_property 𝔥 (τ false) ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def main_approximation_theorem_number_theoretic_transfer : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point (g + g) (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative (g + g)))
  (ρ : Bool → Γ →* multiplicative_submultiplicative g), 2 ≤ X → size_bound_class X h → MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → all_second_components_in_X S → IsConnected S →
  partition_block S Γ ρ → (∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1) → finite_covering_number X S Γ → growth_and_diophantine_condition c₀ X S →
  ∃ r y n β affine_transform T A a τ₀, hypothesis_data (int_to_complex_polynomial h) S Γ ρ X r y n β affine_transform T ∧ hypothesis_structure_nonzero_weights c₀ ρ (projected_sym_set S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : multiplicative_submultiplicative g, shift_le_out (Real.exp (X ^ c)) (cast_to_complex (multiplicative_action_instance α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (multiplicative_action_instance (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, structure_good_function (fun u => extract_bool_block j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def conjunction_of_fifteen_hypotheses : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → good_uniformization_hypotheses.galois_module_decomposition → additive_combinatorics_sieve → preserves_trivial_subring → bounded_analytic_extension → group_action_bounds → arc_relation_property → nilpotent_periodic_statement → real_span_of_B → fixed_field_is_algebraic → interpolation_property → bounded_finite_fiber_structure →
  pairing_axiom → main_statement → main_approximation_theorem_number_theoretic_transfer
end matrix_quadratic_form_bounds.number_theoretic_transfer
