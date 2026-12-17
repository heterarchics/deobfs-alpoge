import Proofs.theta_matrix_quadratic_forms
import Proofs.mv_power_series_system

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def theta_determinant (Ω : Matrix ν ν ℂ) (A : Option ν → V ν) : ℂ := (of fun i j => cons_derivations Ω (A i) j).det

def congruent_mod_lattice_matrix_quadratic_forms_2 (n : ℕ) (a a' : V ν) : Prop := ∃ l, a - a' = main_result_degree_four n l

noncomputable def matrix_invert_step (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive matrix_reduction_relation : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : matrix_reduction_relation Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) : matrix_reduction_relation Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : matrix_reduction_relation Ω (matrix_invert_step i Ω)

structure equivalence_transform_data (ν : Type) where
  map : V ν ≃ V ν
  phase : V ν → ℂ
  congruence_iff_mapped : ∀ n a a', congruent_mod_lattice_matrix_quadratic_forms_2 n (map a) (map a') ↔ congruent_mod_lattice_matrix_quadratic_forms_2 n a a'
  map_zero : congruent_mod_lattice_matrix_quadratic_forms_2 2 (map 0) 0
  phase_norm_one : ∀ a, ‖phase a‖ = 1
  root_of_unity_inner_product : ∀ M l, Even M → phase (main_result_degree_four M l) ^ (4 * M) = 1

def equivalence_transform_data.perm_preserves_agreement_sets (γ : equivalence_transform_data ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, relation_data_fast_growing_bounds_algebraic Ω a = c * γ.phase a * relation_data_fast_growing_bounds_algebraic Ω' (γ.map a)) ∧ ∀ A, theta_determinant Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * theta_determinant Ω' fun i => γ.map (A i)) ^ 4

def equivalence_transform_data.twist_surjectivity (γ : equivalence_transform_data ν) : Prop :=
  (∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ Ω', symmetric_positive_definite_imaginary Ω' ∧ γ.perm_preserves_agreement_sets Ω Ω') ∧ ∀ Ω', symmetric_positive_definite_imaginary Ω' → ∃ Ω, symmetric_positive_definite_imaginary Ω ∧ γ.perm_preserves_agreement_sets Ω Ω'

def imaginary_part_lower_bound_matrix_quadratic_forms (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def periodic_on (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure reduction_set_properties_matrix_quadratic_forms_2 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  symm_implies : ∀ Ω ∈ F, symmetric_positive_definite_imaginary Ω
  reduce : ∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ Ω' ∈ F, Relation.ReflTransGen matrix_reduction_relation Ω Ω'
  imaginary_part_bound : ∀ Ω ∈ F, imaginary_part_lower_bound_matrix_quadratic_forms (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, symmetric_positive_definite_imaginary Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r → Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : extended_index_type_sieve_bilinear_intersection_axioms ν N, 1 / 2 ≤ ‖relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → extended_index_type_sieve_bilinear_intersection_axioms ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖theta_determinant Ω fun i => a + scaled_y0 (I i)‖) ∧
      ∃ q, congruent_mod_lattice_matrix_quadratic_forms_2 4 q 0 ∧ ∀ a, congruent_mod_lattice_matrix_quadratic_forms_2 2 a q → ‖relation_data_fast_growing_bounds_algebraic Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  fderiv_condition : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : extended_index_type_sieve_bilinear_intersection_axioms ν N, HasDerivAt (fun t : ℂ => relation_data_fast_growing_bounds_algebraic (Ω + t • Z) (scaled_y0 b)) (c * relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b)) 0) → Z = 0

end

def theta_quasi_periodicity_matrix_quadratic_forms_2 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_imaginary Ω → ∀ a, cons_derivations Ω a none = relation_data_fast_growing_bounds_algebraic Ω a ∧
  ∀ m j, cons_derivations Ω (a + lattice_span m) j = ex (sym a (lattice_span m) + (m.1 ⬝ᵥ m.2 : ℤ)) * cons_derivations Ω a j

def reduction_implies_equivalence : Prop := ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_imaginary Ω → Relation.ReflTransGen matrix_reduction_relation Ω Ω' →
  ∃ γ : equivalence_transform_data (Fin g), γ.twist_surjectivity ∧ γ.perm_preserves_agreement_sets Ω Ω'

def theta_nonvanishing_matrix_quadratic_forms_4 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_imaginary Ω → ∀ q, ∃ a, congruent_mod_lattice_matrix_quadratic_forms_2 2 a q ∧ relation_data_fast_growing_bounds_algebraic Ω a ≠ 0

def reduction_map_structure : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), reduction_set_properties_matrix_quadratic_forms_2 (N g) (R g) F

def theta_growth_bound : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → imaginary_part_lower_bound_matrix_quadratic_forms (1 / R) Ω →
  ∀ a j, ‖cons_derivations Ω a j‖ ≤ (10 * R) ^ (g + 1)

def theta_spanning_condition : Prop := ∀ (g M : ℕ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (j : Option (Fin g)),
  multivariable_power_series_bounds.bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (periodic_on M ξ)} (2 * g + 2) fun ξ => j.elim 1 (fun _ => (M : ℂ)) * cons_derivations (periodic_on M ξ) (scaled_y0 b) j

end matrix_quadratic_forms_2
