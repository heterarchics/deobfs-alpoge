import Proofs.computable_ideal_isomorphism
import Proofs.schmidt_subspace_torsion

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec NumberField MvPolynomial

def cm_field_embedding_condition (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) {g N M s : ℕ} (w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := ∃ (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = ex (1 / M ^ 2) ∧ symmetric_positive_definite_imaginary Ω ∧ κ ≠ 0 ∧ ∀ l b, evaluation_2 N Ω (main_result_degree_four M (approximation_hypotheses_valuation_definitions.up l)) b = κ * e (w l b)

abbrev genus_k_level_type (g k : ℕ) : Type := extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k)

def degree_bound_formula_matrix_quadratic_forms_3 (g q d : ℕ) : ℕ := tower_exponent_bound_matrix_quadratic_forms g (16 * q) * d + 8 * d + d * d + 1

namespace auxiliary_data_structure_matrix_quadratic_forms
variable {g k m m' : ℕ} (c : auxiliary_data_structure_matrix_quadratic_forms g k m) (c' : auxiliary_data_structure_matrix_quadratic_forms g k m')

structure approximation_conditions_one_point_action_gl_transform (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, approximation_hypotheses_valuation_definitions.up a = q • t) → a ∈ c.classes
  table : cm_field_embedding_condition ζ (M := scaled_tower_exponent_bound g k) c.table

def proportional_to_val (q d : ℕ) (S : Set (genus_k_level_type g k × genus_k_level_type g k)) : Prop :=
  (∀ l, (∃ t, approximation_hypotheses_valuation_definitions.up l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t, c.value (μ t) p.1) * c'.value i p.2

def perm_preserves_agreement_sets (s : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (l l' : genus_k_level_type g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure bidirectional_correspondence (K : field_structure_def) (q d : ℕ) (S : Set (genus_k_level_type g k × genus_k_level_type g k)) : Prop where
  zero : ∃ p ∈ S, approximation_hypotheses_valuation_definitions.up p.1 = 0 ∧ approximation_hypotheses_valuation_definitions.up p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S, (∃ t, approximation_hypotheses_valuation_definitions.up p'.1 = 2 • (approximation_hypotheses_valuation_definitions.up p.1 + (8 * k * scaled_tower_exponent_bound g k) • t)) ∧
    ∃ t, approximation_hypotheses_valuation_definitions.up p'.2 = 2 • (approximation_hypotheses_valuation_definitions.up p.2 + (8 * k * scaled_tower_exponent_bound g k) • t)
  E_element_sum_zero : ∀ s : stabilizer_of_intermediate_field K, ∀ p ∈ S, ∃ p' ∈ S, c.perm_preserves_agreement_sets s.1 p.1 p'.1 ∧ c'.perm_preserves_agreement_sets s.1 p.2 p'.2
  forward : c.proportional_to_val c' q d S
  backward : c'.proportional_to_val c q d (Prod.swap ⁻¹' S)

def auxiliary_prop_structure (K : field_structure_def) (q d : ℕ) : Prop := ∃ S, c.bidirectional_correspondence c' K q d S

end auxiliary_data_structure_matrix_quadratic_forms

def main_theorem_statement_matrix_quadratic_forms : Prop := ∀ (K : field_structure_def) [NumberField K] n n' g k m m' q d ζ (c : auxiliary_data_structure_matrix_quadratic_forms g k m)
  (c' : auxiliary_data_structure_matrix_quadratic_forms g k m') (A B : proper_integral_group_object_galois_stabilizer_arithmetic K), c.good_hypotheses K n → c'.good_hypotheses K n' → c.approximation_conditions_one_point_action_gl_transform ζ q (degree_bound_formula_matrix_quadratic_forms_3 g q d) →
    c'.approximation_conditions_one_point_action_gl_transform ζ q (degree_bound_formula_matrix_quadratic_forms_3 g q d) → c.chamber_condition A → c'.chamber_condition B → c.auxiliary_prop_structure c' K q d → isomorphic_divisor_classes A B

variable (β : ℕ → ℕ)

def period_matrix_condition (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, bounded_finrank_property_transfer (β n) n fun {K A e g} F =>
  ∀ (B : proper_integral_group_object_galois_stabilizer_arithmetic K) (F' : abelian_variety_multiplicative_structure B e g) χ E E', cyclotomic_character_action χ → polarization_condition_matrix_quadratic_forms_2 F.complex E k.factorial →
    polarization_condition_matrix_quadratic_forms_2 F'.complex E' k.factorial → (∀ s, modular_polarization_relation (F.law s) (χ s) E E) →
    (∀ s, modular_polarization_relation (F'.law s) (χ s) E' E') → isomorphic_divisor_classes A B → ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, IsUnit a ∧
      intertwining_matrix F.complex F'.complex a ∧ (∀ s, galois_theta_compatibility (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def bounded_degree_isogeny_statement (D : ℕ → ℕ → ℕ) : Prop := ∀ (K : field_structure_def) [NumberField K] n r r' g k m m' q R ζ (c : auxiliary_data_structure_matrix_quadratic_forms g k m)
  (c' : auxiliary_data_structure_matrix_quadratic_forms g k m') (A B : proper_integral_group_object_galois_stabilizer_arithmetic K), Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → g ≤ β n →
    bounded_rank_property (β n) n A → c.good_hypotheses K r → c'.good_hypotheses K r' → c.approximation_conditions_one_point_action_gl_transform ζ q R → c'.approximation_conditions_one_point_action_gl_transform ζ q R → c.chamber_condition A → c'.chamber_condition B →
      isomorphic_divisor_classes A B → c.auxiliary_prop_structure c' K q (D n q)

def curve_existence_statement (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop := ∀ (K : field_structure_def) [NumberField K] n (A : proper_integral_group_object_galois_stabilizer_arithmetic K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → bounded_rank_property (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * scaled_tower_exponent_bound (dim A) k ^ 2) →
      ∃ m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms (dim A) k m, c.good_hypotheses K n ∧ c.choice_admissibility (H n k) ∧ c.chamber_condition A ∧ c.approximation_conditions_one_point_action_gl_transform ζ (q n) R

structure analytic_cover_structure (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : abelian_variety_data g q C ⊥
  ψ : Fin m → V (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  spanning_property_scaled : cover.theta_span_condition_theta_galois_modular ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace analytic_cover_structure
variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  (Y : analytic_cover_structure g q m C Γ) (Y' : analytic_cover_structure g q m' C' Γ)

def variable_inclusion_map_substitution_polynomial_construction (a : V (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def ring_hom_compatibility_dense_set_cover_map (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (c : auxiliary_data_structure_matrix_quadratic_forms g k m) : Prop :=
  ∀ i l, Y.ψ i (main_result_degree_four (scaled_tower_exponent_bound g k) (approximation_hypotheses_valuation_definitions.up l)) = e (c.value i l)

structure linear_map_compatibility_dense_set_cover_map (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, affine_transform Y'.cover.Ω (U a) = T *ᵥ affine_transform Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 → Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def equivariant_ratio_condition (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.variable_inclusion_map_substitution_polynomial_construction 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i, eval (Y.variable_inclusion_map_substitution_polynomial_construction a) (G i) = c * Y'.variable_inclusion_map_substitution_polynomial_construction a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.variable_inclusion_map_substitution_polynomial_construction a) Q = 0) → ∀ a, eval (Y.variable_inclusion_map_substitution_polynomial_construction a) Q = 0

structure analytic_slice_structure (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  E_element_sum_zero : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (degree_bound_formula_matrix_quadratic_forms_3 g q d) (Prod.fst '' S)
  decomposition_mono : ∃ G, Y.equivariant_ratio_condition Y' d S G

def unit_graph_submodule (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (C × C') := Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end analytic_cover_structure

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g q m : ℕ} (F : abelian_variety_multiplicative_structure A e g)

def abelian_variety_multiplicative_structure.theta_span_condition_theta_galois_modular (Y : analytic_cover_structure g q m (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (stabilizer_of_fixed_point (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, Y.cover.map a = F.exp (N *ᵥ affine_transform Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).additive_spec_hom_left_component = CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ)) P.additive_spec_hom_left_component

structure abelian_variety_multiplicative_structure.periodicity_data (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (frobenius_energy_measure g → ℝ) ≃ₗ[ℝ] V (Fin g))
    (E : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ affine_transform Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : frobenius_energy_measure g → ℤ, ∃ l, T (fun i => x i) = lattice_span l
  form : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end matrix_quadratic_forms_2
