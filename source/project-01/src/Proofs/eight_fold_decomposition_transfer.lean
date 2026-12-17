import Proofs.intermediate_field_valuation
import Proofs.coprime_decomposition_soundness
import Proofs.tower_degree_vanishing
import Proofs.discriminant_error_bound

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

structure eight_fold_decomposition {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {W : shimura_data_matrix_quadratic_forms G 1 Γ}
    (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : Fin 8) : Prop where
  embedding : ∀ i, (ψ i).isometry_reflects_lattice
  scalar : ∃ d : Fin 8 → ℤ, d i₀ = 1 ∧ ∀ i a, χ.real ((ψ i).real a) = d i • a
  bounded_degree_polynomial_representation_height_integrality_etal : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).bounded_degree_polynomial_representation_height_integrality_etal (a i)
  real : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).real (a i)

def admits_eight_fold_decomposition : Prop := forall_object_satisfies fun {g _ Γ} X =>
  ∃ (W : shimura_data_matrix_quadratic_forms (8 * g) 1 Γ) (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : _), eight_fold_decomposition ψ χ i₀

def torsion_fixed_by_galois {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : shimura_data_matrix_quadratic_forms g k Γ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 →
  ∃ Z : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ σ : Γ, (∀ z ∈ Z, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

def bilinear_form_lattice_transfer : Prop := forall_object_satisfies fun {_ _ Γ} X => ∀ G (W : shimura_data_matrix_quadratic_forms G 1 Γ) (ψ : Fin 8 → Hom X W) χ i₀, eight_fold_decomposition ψ χ i₀ →
  (∀ e, torsion_fixed_by_galois X e → torsion_fixed_by_galois W e) ∧ ∀ σ, (∀ b b', W.equivariant_ratio_condition σ b b' → X.equivariant_ratio_condition σ (χ.real b) (χ.real b')) ∧
    ∀ p, p.Prime → X.action_trivial_mod_p σ p → W.action_trivial_mod_p σ p

noncomputable abbrev evaluate_period_matrix {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (b : V (Fin G)) (i : extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4) : ℂ :=
  cone_eval_at_scaled_point 4 Ω i b

def relation_transfer_via_period : Prop := ∀ G Γ (W : shimura_data_matrix_quadratic_forms G 1 Γ) σ b b', W.good_matrix_predicate σ (cone_eval_at_scaled_point 4 W.Ω) →
  (W.equivariant_ratio_condition σ b b' ↔ bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.equivariant_ratio_condition (evaluate_period_matrix W.Ω) σ.1 b b')

def field_extension_realization : Prop := ∀ (K : field_structure_def) [NumberField K] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) G M (W : shimura_data_matrix_quadratic_forms G 1 (stabilizer_of_fixed_point (e '' K))), G ≠ 0 →
  M ≠ 0 → 4 ∣ M → torsion_fixed_by_galois W e → ∃ (L : field_structure_def) (_ : NumberField L) (z : theta_data_structure G M L), K ≤ L ∧
    finrank ℚ L ≤ finrank ℚ K * factorial_bound_gkn G 1 M ∧ z.Ω = W.Ω ∧ z.i = e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic) ∧
    ∀ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K),
      (σ.1 ∈ galois_stabilizer_spec.stabilizer_of_fixed_point (e '' L) → W.good_matrix_predicate σ (cone_eval_at_scaled_point 4 W.Ω)) ∧
        ((∀ y, (2 * M ^ 4) • y = 0 → W.action σ y = y) → σ.1 ∈ galois_stabilizer_spec.stabilizer_of_fixed_point (e '' L))

def torsion_action_triviality : Prop := uniform_over_number_field_data fun {K _ A e _} c u => ∀ k (Z : abelian_cover_data c u k) X, Z.quotient_structure_theta_galois_modular_2 X →
  torsion_fixed_by_galois X e ∧ ∀ (w : rule_entry K) (E : padic_data w) (γ : stabilizer_of_intermediate_field K) (σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)), ramification_condition_ramification_uniformization A w → p_adic_power_condition E.e 1 γ.1 →
    (∀ z, σ.1 (e z) = e (γ.1 z)) → X.action_trivial_mod_p σ E.p

def period_matrix_algebraicity_bound : Prop := ∀ [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] G (Ω : Matrix (Fin G) (Fin G) ℂ) (o : extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4 → algebraic_closure_Q_galois_stabilizer_arithmetic) (m : ℕ), symmetric_positive_definite_imaginary Ω →
  residue_pair_def (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) o (evaluation_2 4 Ω 0) → (∀ b, IsIntegral ℤ (o b) ∧ (o b ≠ 0 → is_integral_multiple (o b) m)) →
    multiplication_closure_property (evaluate_period_matrix Ω) (4 ^ G * m ^ 2)

def generic_point_condition_nash_blowing_up_tower : Prop := ∀ (L : field_structure_def) [NumberField L] (κ : Type) [Fintype κ] (y : κ → L),
  (y ≠ 0 → ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y)) ∧
  ∀ H : ℝ, 0 ≤ H → (∀ i, IsIntegral ℤ (y i) ∧ house (y i) ≤ Real.exp H) → ∃ m : ℕ, m ≠ 0 ∧
    Real.log m ≤ Fintype.card κ * (finrank ℚ L * H) ∧ ∀ i, y i ≠ 0 → is_integral_multiple (y i) m

noncomputable def constraint_vector {L : field_structure_def} {G δ : ℕ} (v : (Fin δ → Option (Option (Fin G))) → L) :
    (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic)[X] := ∑ m, .C (.C (v m : algebraic_closure_Q_galois_stabilizer_arithmetic)) * ∏ j, (m j).elim .X fun o => o.elim 1 fun i => .C (.X i)

def separable_nonconstant_poly {G : ℕ} (P : (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic)[X]) : Prop :=
  0 < P.natDegree ∧ (P.map (algebraMap _ (FractionRing (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic)))).Separable

def vertical_independent {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (f : Option (Fin G) → extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4) : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n → (∀ a, MvPolynomial.eval (evaluation_2 4 Ω a ∘ f) Q = 0) → Q = 0

def uniform_property_scheme_eight_fold_decomposition_main (P : ∀ [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] (G M : ℕ) (L : field_structure_def) [NumberField L], theta_data_structure G M L → Prop) : Prop :=
  ∀ [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] G M (L : field_structure_def) [NumberField L] (z : theta_data_structure G M L), z.i = lift_to_extended_index L → M ≠ 0 →
    4 * (tower_exponent_bound_matrix_quadratic_forms G 4).factorial ∣ M → P G M L z

def existence_of_independent_map_eight_fold_decomposition_main_2 : Prop := uniform_property_scheme_eight_fold_decomposition_main fun G _ _ _ z => (∃ f, vertical_independent z.Ω f) ∧ coordinate_dependence (evaluate_period_matrix z.Ω) G

def polynomial_construction_with_height_bound : Prop := uniform_property_scheme_eight_fold_decomposition_main fun G _ L _ z => ∀ f i, vertical_independent z.Ω f → let δ := tower_exponent_bound_matrix_quadratic_forms G 4
  ∃ v : (Fin δ → Option (Option (Fin G))) → L, separable_nonconstant_poly (constraint_vector v) ∧
    logHeight v ≤ (G + 2) ^ δ * ((G + 2) ^ δ * finrank ℚ L + δ * logHeight z.y) ∧ ∀ b, evaluate_period_matrix z.Ω b (f none) ≠ 0 →
      (constraint_vector v).eval₂ (MvPolynomial.aeval (image_of_e_as_finset (evaluate_period_matrix z.Ω) f b)).toRingHom (boltzmann_factor (evaluate_period_matrix z.Ω) f b i) = 0

def leading_coefficient_divisibility : Prop := ∀ (L : field_structure_def) [NumberField L] (ι : Type) [Fintype ι] (G δ t : ℕ) (H : ℝ)
  (v : ι → (Fin δ → Option (Option (Fin G))) → L), G + δ + Fintype.card ι + finrank ℚ L ≤ t → 0 ≤ H →
  (∀ i, separable_nonconstant_poly (constraint_vector (v i)) ∧ ∀ m, IsIntegral ℤ (v i m) ∧ house (v i m) ≤ Real.exp H) →
    ∃ (u₀ : Fin G → ℤ) (n : ℕ), n ≠ 0 ∧ Real.log n ≤ (t + 2) ^ 9 * (1 + H) ∧ ∀ i,
      good_polynomial_structure_valuation_extension_main_theorems L δ n u₀ (constraint_vector (v i)).leadingCoeff (constraint_vector (v i)).integralNormalization

def degree_bound_formula_eight_fold_decomposition_main (G D : ℕ) : ℕ := let t := G + tower_exponent_bound_matrix_quadratic_forms G 4 + 16 ^ G + D
  (t + 2) ^ (2 * t + 14)

def norm_degree_bound : Prop := uniform_property_scheme_eight_fold_decomposition_main fun G _ L _ z => ∀ f D, vertical_independent z.Ω f → finrank ℚ L ≤ D → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ degree_bound_formula_eight_fold_decomposition_main G D * (1 + logHeight z.y) ∧ multiplication_closure_property (evaluate_period_matrix z.Ω) n ∧
    ∃ u₀ l Φ, bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.spec_map_vanishing (evaluate_period_matrix z.Ω) f L (tower_exponent_bound_matrix_quadratic_forms G 4) n u₀ l Φ

def filtration_transfer_main : Prop := uniform_over_number_field_data fun {_ _ A e _} c u => ∀ k (Z : abelian_cover_data c u k) X G (W : shimura_data_matrix_quadratic_forms G 1 _)
  (χ : Hom W X) f, Z.quotient_structure_theta_galois_modular_2 X → Function.Surjective χ.real → vertical_independent W.Ω f → letI := e.toAlgebra
    ∃ b, evaluate_period_matrix W.Ω b (f none) ≠ 0 ∧ AlgebraicIndependent algebraic_closure_Q_galois_stabilizer_arithmetic (image_of_e_as_finset (evaluate_period_matrix W.Ω) f b) ∧
      ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (Z.cover (χ.real b)).additive_spec_hom_left_component ⁻¹ᵁ O

def modified_multiplicity (M₀ : ℕ → ℕ) (G : ℕ) : ℕ := M₀ G * (4 * (tower_exponent_bound_matrix_quadratic_forms G 4).factorial)

def composite_degree_bound_eight_fold_decomposition_main (M₀ C : ℕ → ℕ) (g d : ℕ) : ℕ :=
  let D := d * factorial_bound_gkn (8 * g) 1 (modified_multiplicity M₀ (8 * g))
  degree_bound_formula_eight_fold_decomposition_main (8 * g) D * ((C (8 * g + modified_multiplicity M₀ (8 * g) + D) + 1) *
    (1 + D * (1 + D.factorial + discriminant_bound_number_field.discriminant_error_bound D)))

def triviality_implies_triviality : Prop := bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.embedding_structure_sieve_bilinear_intersection_axioms → ∀ M₀ C : ℕ → ℕ, Monotone C → (∀ G, M₀ G ≠ 0) →
  (∀ G M, M ≠ 0 → M₀ G ∣ M → height_bound_property_matrix_quadratic_forms_2 G M fun d => C (G + M + d)) → covering_space_lift_exists (composite_degree_bound_eight_fold_decomposition_main M₀ C)

structure main_result_bundle : Prop where
  admits_eight_fold_decomposition_property : admits_eight_fold_decomposition
  main_result_83 : bilinear_form_lattice_transfer
  trivial_proposition_holds_eight_fold_decomposition_main : relation_transfer_via_period
  field_extension_realization_consequence : field_extension_realization
  holds_eight_fold_decomposition_main : torsion_action_triviality
  period_matrix_algebraicity_bound_instance : period_matrix_algebraicity_bound
  clear : generic_point_condition_nash_blowing_up_tower
  existence_of_independent_map_eight_fold_decomposition_main_3 : existence_of_independent_map_eight_fold_decomposition_main_2
  polynomial_construction_with_height_bound_instance : polynomial_construction_with_height_bound
  generic_point_implies_leading_coefficient_divisibility : generic_point_condition_nash_blowing_up_tower → leading_coefficient_divisibility
  denominator : period_matrix_algebraicity_bound → generic_point_condition_nash_blowing_up_tower → polynomial_construction_with_height_bound → leading_coefficient_divisibility → norm_degree_bound
  genericPoint : filtration_transfer_main
  choose_subfamily : admits_eight_fold_decomposition → bilinear_form_lattice_transfer → relation_transfer_via_period → field_extension_realization → torsion_action_triviality → existence_of_independent_map_eight_fold_decomposition_main_2 → norm_degree_bound →
    filtration_transfer_main → triviality_implies_triviality

theorem main_result_bundle.formal_system_implies (P : main_result_bundle) : triviality_implies_triviality :=
  P.choose_subfamily P.admits_eight_fold_decomposition_property P.main_result_83 P.trivial_proposition_holds_eight_fold_decomposition_main P.field_extension_realization_consequence P.holds_eight_fold_decomposition_main P.existence_of_independent_map_eight_fold_decomposition_main_3
    (P.denominator P.period_matrix_algebraicity_bound_instance P.clear P.polynomial_construction_with_height_bound_instance (P.generic_point_implies_leading_coefficient_divisibility P.clear)) P.genericPoint

end matrix_quadratic_forms_2.field_jacobian_criterion_main
