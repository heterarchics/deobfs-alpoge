import Proofs.computable_constraint_systems
import Proofs.tower_degree_vanishing
import Proofs.theta_galois_modular_compatibility

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec NumberField IntermediateField

def scaled_tower_exponent_bound (g k : ℕ) : ℕ := 16 * k * tower_exponent_bound_matrix_quadratic_forms g (16 * k)

def valuation_bound_def (n : ℕ) (u : algebraic_closure_Q_galois_stabilizer_arithmetic) (v : Set algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def period_lattice_shift_condition (n : ℕ) {g : ℕ} (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ a b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8, valuation_bound_def n (y a) (y '' {b' | ∃ t, approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up b + 2 • t})

def p_adic_galois_invariance (n : ℕ) (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic),
  n < p → p_adic_power_condition ι 1 γ → γ z = z

def has_complex_multiplication_realization {g N M s : ℕ} (w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := ∃ (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (Ω : _) (κ : ℂ),
  symmetric_positive_definite_imaginary Ω ∧ κ ≠ 0 ∧ ∀ l b, evaluation_2 N Ω (main_result_degree_four M (approximation_hypotheses_valuation_definitions.up l)) b = κ * e (w l b)

structure auxiliary_data_structure_matrix_quadratic_forms (g k m : ℕ) where
  classes : Set (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) k)
  table : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k) → algebraic_closure_Q_galois_stabilizer_arithmetic
  evaluate_quadratic_form : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic
  value : Fin m → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k) → algebraic_closure_Q_galois_stabilizer_arithmetic
  origin : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic
  triple_from_pair : List ((Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic)

namespace auxiliary_data_structure_matrix_quadratic_forms
variable {g k m : ℕ} (c : auxiliary_data_structure_matrix_quadratic_forms g k m)

def class_determinant_divisibility (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up a).2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up a).1

structure good_hypotheses (K : field_structure_def) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, approximation_hypotheses_valuation_definitions.up a = 0
  gauss_sum_injective_transfer : has_complex_multiplication_realization (M := scaled_tower_exponent_bound g k) c.table
  finite_rank_spanning_set : Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range c.value) = Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic ((fun b l => c.table l b) '' {b | c.class_determinant_divisibility b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔ v ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic {Q | Q ∈ c.triple_from_pair}
  bounded_degree_polynomial_representation_height_integrality_etal : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.triple_from_pair, ∀ μ, Q μ ∈ K
  zero : ∀ l, approximation_hypotheses_valuation_definitions.up l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', approximation_hypotheses_valuation_definitions.up b' = (2 * k) • approximation_hypotheses_valuation_definitions.up b → c.table l b' = c.evaluate_quadratic_form b
  distance_is_little_o : period_lattice_shift_condition n c.evaluate_quadratic_form
  exists_prime_set_bounding_discriminant : ∀ l, ∀ a ∈ c.classes, ∀ t, approximation_hypotheses_valuation_definitions.up l = (4 * scaled_tower_exponent_bound g k) • (approximation_hypotheses_valuation_definitions.up a + k • t) →
    ∀ i j, p_adic_galois_invariance n (c.value i l / c.value j l)

def choice_admissibility (H : ℕ) : Prop := k + m + c.triple_from_pair.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.triple_from_pair, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def chamber_condition {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop := ∃ ch : affine_cover_data_matrix_quadratic_forms A.X (Fin m), ch.lifts_to (0 : main_structure_unitary_approximation_setup A).additive_spec_hom_left_component c.origin ∧
  ∀ y : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic, (∃ P : main_structure_unitary_approximation_setup A, ch.lifts_to P.additive_spec_hom_left_component y) ↔ y ≠ 0 ∧ ∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end auxiliary_data_structure_matrix_quadratic_forms

def main_existence_statement_matrix_quadratic_forms : Prop := ∀ g k m (c : auxiliary_data_structure_matrix_quadratic_forms g k m) (K : field_structure_def) [NumberField K] n, 2 ≤ n → c.good_hypotheses K n →
  ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, bounded_rank_property g n A ∧ c.chamber_condition A

def computable_bound_existence_matrix_quadratic_forms_3 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : field_structure_def) [NumberField K] n (A : proper_integral_group_object_galois_stabilizer_arithmetic K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → bounded_rank_property (β n) n A →
    ∃ k m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms (dim A) k m, c.good_hypotheses K n ∧ c.choice_admissibility (H n) ∧ c.chamber_condition A

def computable_classification : Prop := ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure → ∃ R : (algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ) × ℕ × ℕ → List constraint_data_type,
  Computable R ∧ ∀ α n g H, (∀ x ∈ R ((α, n), g, H), ∃ k m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms g k m, c.good_hypotheses ℚ⟮α⟯ n ∧
    ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, c.chamber_condition A → cone_lift_structure x A) ∧ ∀ k m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses ℚ⟮α⟯ n → c.choice_admissibility H →
      ∃ x ∈ R ((α, n), g, H), ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, c.chamber_condition A → cone_lift_structure x A

def period_relation_characterization : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) g (F : abelian_variety_multiplicative_structure A e g) Ω k n
  (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic), 2 ≤ n → k ≠ 0 → lattice_matrix_approximation F.exp.ker Ω k → residue_pair_def e y (evaluate_quadratic_form 8 Ω) →
  (bounded_rank_property g n A ↔ period_lattice_shift_condition n y ∧ ∀ (w : rule_entry K) (E : padic_data w) (s : stabilizer_of_intermediate_field K) (P : main_structure_unitary_approximation_setup A), n < E.p →
    p_adic_power_condition E.e 1 s.1 → 4 • P = 0 → s • P = P)

def analytic_construction_matrix_quadratic_forms : Prop := ∀ (K : field_structure_def) [NumberField K] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (g m : ℕ) (f : (Fin g → ℂ) → Fin m → ℂ) Λ,
  theta_structure_matrix_quadratic_forms f Λ → (∀ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K), (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') →
  ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (F : abelian_variety_multiplicative_structure A e g) (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
    (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, residue_pair_def e y (f z) → ∃ P, valuation_ring_structure.map A e rfl P = F.exp (T z)) ∧
      (∀ (P : main_structure_unitary_approximation_setup A) y z, valuation_ring_structure.map A e rfl P = F.exp (T z) → (c.lifts_to P.additive_spec_hom_left_component y ↔ residue_pair_def e y (f z))) ∧
      ∀ (P : main_structure_unitary_approximation_setup A) (y : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic) (s : stabilizer_of_intermediate_field K), c.lifts_to P.additive_spec_hom_left_component y →
        (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j)

def span_membership_from_condition_matrix_quadratic_forms_3 : Prop := ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : abelian_variety_data g k C Γ) F, X.is_theta_compatible F →
  F ∈ Submodule.span ℂ (Set.range X.sigma_eval_def)

def p_adic_invariance_discriminant_criterion : Prop := ∀ (L : field_structure_def) [NumberField L] (n : ℕ),
  (∀ z ∈ L, p_adic_galois_invariance n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

def pair_to_fin_equiv {g r : ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

noncomputable def list_get_default (t : ℕ) (w : List algebraic_closure_Q_galois_stabilizer_arithmetic) (i : Fin t) : algebraic_closure_Q_galois_stabilizer_arithmetic := w.getD i 0

structure computability_structure [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] : Prop where
  table : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧ x.1.2.1 ∣ x.1.2.2 ∧
    has_complex_multiplication_realization (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (pair_to_fin_equiv l) []).getD (pair_to_fin_equiv b) 0
  valuation_subring_contains_local_ring : ComputablePred fun x : ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => valuation_bound_def x.1 x.2.1 {z | z ∈ x.2.2}
  exists_prime_set_bounding_discriminant : ComputablePred fun x : ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic => p_adic_galois_invariance x.1 x.2
  good_pair_to_element : ComputablePred fun x : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic => x.2 ∈ ℚ⟮x.1⟯
  span : ComputablePred fun x : ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) =>
    list_get_default x.1 x.2.1 ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default x.1 '' {r | r ∈ x.2.2})
  kernel : ComputablePred fun x : ℕ × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) => ∀ v : Fin x.1 → algebraic_closure_Q_galois_stabilizer_arithmetic,
    (∀ r ∈ x.2.1, v ⬝ᵥ list_get_default x.1 r = 0) ↔ v ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default x.1 '' {r | r ∈ x.2.2})

end matrix_quadratic_forms_2
