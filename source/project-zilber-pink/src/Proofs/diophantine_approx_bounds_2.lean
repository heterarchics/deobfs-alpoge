import Proofs.bounded_resolution
import Proofs.function_definability
import Proofs.matrix_determinant_diophantine

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.K
open almost_complex_lattice_automorphic Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [derivation_basis_structure K E] {T : section_retraction_structure K} {L : structure_alt_jac n} {D : data_bundle_almost_complex_lattice_automorphic}

class bounded_by_s_class (s : Sc) {n : ℕ} (L : structure_alt_jac n) (j : outParam ℕ) : Prop where h : choice_admissibility L (s.tower_10_pow_100 j)
class diophantine_approx_class (s : Sc) (D : data_bundle_almost_complex_lattice_automorphic) (j : outParam ℕ) : Prop where h : bounded_integral_element_bounded_integrality D (s.tower_10_pow_100 j)
theorem bounded_by_s_class.dim (h : bounded_by_s_class s L j) : sc_reaches_class s n j := ⟨h.h.1⟩
theorem sc_reaches_class.implies_X {c : ℤ} (h : |c| ≤ s.tower_10_pow_100 j) : sc_reaches_class s c.natAbs j := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs c).trans_le h)⟩
instance bounded_by_s_class.c [h : bounded_by_s_class s L j] {x y z} : sc_reaches_class s (L.c x y z).natAbs j := .implies_X (h.h.2 x y z)
instance diophantine_approx_class.fiber_set_bounded_dependence_structure [h : diophantine_approx_class s D j] : bounded_by_s_class s D.L j := ⟨h.h.2.1⟩
instance diophantine_approx_class.dim [h : bounded_by_s_class s D.L j] : sc_reaches_class s D.n j := h.dim
instance diophantine_approx_class.y [h : diophantine_approx_class s D j] : algebraic_element ℝ s D.y₀ j := ⟨h.h.2.2⟩
theorem algebraic_element.e_is_idempotent {A : Matrix (Fin m) (Fin n) ℚ} (h : neighborhood_structure (s.tower_10_pow_100 j) A) : algebraic_element ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
section
variable {A : Matrix (Fin m) (Fin n) ℚ} [algebraic_element ℚ s A j]
instance algebraic_element.map_to_real_x : algebraic_element ℝ s (map_to_real_x A) (j + 1) := .rat_matrix_cast
instance algebraic_element.map_ofReal_formula [derivation_basis_structure K ℂ] [PerfectoidData K ℂ] : algebraic_element K s (matrix_determinant_diophantine_approximation.map_ofReal_formula A) (j + 1) := .rat_matrix_cast
instance algebraic_element.over_morphism_component_properties {A : sq_matrix n ℚ} [algebraic_element ℚ s A j] : algebraic_element ℝ s (W.over_morphism_component_properties A) (j + 1) := .rat_matrix_cast
instance algebraic_element.int_to_rat_coe {x : vec_2 n ℚ} [algebraic_element ℚ s x j] : algebraic_element ℝ s (int_to_rat_coe x) (j + 1) := ⟨fun y => (algebraic_element.proportional_entries_from (q := x y.1)).al y.2⟩
instance algebraic_element.integer_cast_bound_at_level [derivation_basis_structure K ℂ] [PerfectoidData K ℂ] {γ : gl_int D.n} [∀ x y, sc_reaches_class s (γ.1 x y).natAbs j] : algebraic_element K s (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) (j + 1) := .int_matrix_cast_bounded_complex_field_properties
variable [derivation_basis_structure ℝ α] {f : α → vec_2 n ℝ} [h : strong_transcendental_witness ℝ s f i] [sc_reaches_class s n k]
instance transcendental_witness.integrality_conditions_main : transcendental_witness ℝ s (fun a => W.integrality_conditions_main A (f a)) (max i (max j k) + 3) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.p.c⟩
  (strong_transcendental_witness.map_submodule_by_linear (M := fun _ => almost_complex_lattice_automorphic.map_to_real_x A)).up
instance transcendental_witness.multiplicative_action_instance {γ : gl_int n} [∀ x y, sc_reaches_class s (γ.1 x y).natAbs l] : transcendental_witness ℝ s (fun a => multiplicative_action_instance γ (f a)) (max i (max l k) + 3) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.p.c⟩
  (strong_transcendental_witness.map_submodule_by_linear (M := fun _ => γ.1.map (Int.cast : ℤ → ℝ))).up
instance transcendental_witness.unit_conjugate : transcendental_witness ℝ s (fun a => unit_conjugate (f a)) i := ⟨h.p.c, fun y => (transcendental_witness.real_to_complex_h_lder_semi_continuity (h := .primrec_fst_of_tuple (h := h.p))).h y.2⟩
end
section
variable [CommRing E] [PerfectoidData K E] [u : bounded_by_s_class s L j]
instance transcendental_witness.ad [derivation_basis_structure K α] {f : α → Fin n → E} [h : strong_transcendental_witness K s f i] : transcendental_witness K s (fun a => ad L E (f a)) (max i j + 3) :=
  have := h.p; have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.p.c⟩; have := u.dim
  (inferInstance : transcendental_witness K s (fun a => ∑ x, f a x • (L.c x).map (Int.cast : ℤ → E)) _).up
instance algebraic_element.transpose_relation : algebraic_element K s (transpose_relation L E) (j + 4) :=
  have := u.dim
  ⟨(show Matrix.of (fun x y => ((L.c x).map (Int.cast : ℤ → E) * (L.c y).map (Int.cast : ℤ → E)).trace) = almost_complex_lattice_automorphic.transpose_relation L E from
    Matrix.ext fun x y => by simp [almost_complex_lattice_automorphic.transpose_relation, trace, mul_apply]) ▸ cons_bit s _⟩
end
variable [u : bounded_by_s_class s D.L j]
instance transcendental_witness.e2 [derivation_basis_structure K α] [derivation_basis_structure K ℂ] [PerfectoidData K ℂ] {f : α → vec_2 D.n ℂ} [h : strong_transcendental_witness K s f i] : transcendental_witness K s (fun a => D.e2 (f a)) (max i j + 7) :=
  have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.p.c⟩
  (inferInstance : transcendental_witness K s (fun a => 1 + almost_complex_lattice_automorphic.ad D.L ℂ (f a) + (2 : ℂ)⁻¹ • almost_complex_lattice_automorphic.ad D.L ℂ (f a) ^ 2) _).up
variable [derivation_basis_structure ℝ α] {f g : α → vec_2 D.n ℝ} [h : strong_transcendental_witness ℝ s f i]
instance transcendental_witness.coefficient_true_branch : transcendental_witness ℝ s (fun a => N.coefficient_true_branch D (f a)) (max i j + 7) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.p.c⟩
  (inferInstance : transcendental_witness ℝ s (fun a => 1 + (2 : ℝ) • almost_complex_lattice_automorphic.ad D.L ℝ (f a) ^ 2) _).up
instance transcendental_witness.real_quadratic_operator : transcendental_witness ℝ s (fun a => D.real_quadratic_operator (f a)) (max i j + 10) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.p.c⟩
  (inferInstance : transcendental_witness ℝ s (fun a => -(transpose_relation D.L ℝ * N.coefficient_true_branch D (f a))) _).up
instance transcendental_witness.evaluation_norm_bound [strong_transcendental_witness ℝ s g k] : transcendental_witness ℝ s (fun a => matrix_determinant_diophantine_approximation.evaluation_norm_bound D (f a) (g a)) (max i (max j k) + 14) :=
  (inferInstance : transcendental_witness ℝ s (fun a => g a ⬝ᵥ D.real_quadratic_operator (f a) *ᵥ g a) _).up
instance transcendental_witness.embed_right_real : transcendental_witness ℝ s (fun a => D.embed_right_real (f a)) (max i j + 3) := transcendental_witness.ad (f := fun a => almost_complex_lattice_automorphic.unit_conjugate (f a))
instance transcendental_witness.pm : transcendental_witness ℝ s (fun a => D.pm (f a)) (max i j + 8) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.p.c⟩
  (inferInstance : transcendental_witness ℝ s (fun a => (2 : ℂ)⁻¹ • (I • D.embed_right_real (f a) - D.embed_right_real (f a) ^ 2)) _).up
instance transcendental_witness.filter_add_step : transcendental_witness ℝ s (fun a => D.filter_add_step (f a)) (max i j + 8) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.p.c⟩
  (inferInstance : transcendental_witness ℝ s (fun a => -((2 : ℂ)⁻¹ • (I • D.embed_right_real (f a) + D.embed_right_real (f a) ^ 2))) _).up

end fast_growing_bounds_algebraic.K
