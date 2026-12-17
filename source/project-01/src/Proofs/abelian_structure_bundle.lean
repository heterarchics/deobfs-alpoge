import Proofs.eigenform_lattice_structure
import Proofs.standard_etale_chart
import Proofs.alg_closure_galois_stabilizer

open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure
open galois_stabilizer_arithmetic hiding algebraic_closure_Q_galois_stabilizer_arithmetic
open algebraic_closure_rationals (algebraic_closure_Q_galois_stabilizer_arithmetic)
open scoped InnerProductSpace
noncomputable section
namespace lattice_reindexing_linear_maps

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : field_structure_def} [NumberField M] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}

structure Ab (M : field_structure_def) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (n : Type) [Fintype n] [DecidableEq n] where
  θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic
  Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ growth_condition_transcendence_degree_bounds_6 n)
  Ω : Matrix n n ℂ
  c : ℂ
  to_algebra_object : galois_representation_structure_sigma_decomposition_and_lattice ε θ Φ
  ex_mem_degree_sum : noetherian_condition e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem map_smul_matrix_quadratic_forms_3 (t : ℚ) (a : pair_of_rational_vectors n) : replace_form (t • a) = (t : ℝ) • replace_form a := by ext <;> simp [replace_form]

structure dual_subgroup_condition (Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ growth_condition_transcendence_degree_bounds_6 n)) (l : ℕ) (L : AddSubgroup (pair_of_rational_vectors n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, cross_term_matrix a b = z
  le : ∀ a ∈ L, l • a ∈ growth_condition_transcendence_degree_bounds_6 n
  stab_u : ∀ g (a a' : pair_of_rational_vectors n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end lattice_reindexing_linear_maps

end
