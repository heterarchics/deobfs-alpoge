import Proofs.degree_bound_assembly

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def defect_of_submodule (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (matrix_map_int_to_ring A.F t)) +
    A.B.galois_action_hom t S

def height_map_properties : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.map_stab ℓ (⊤ : A.M.Sub ι) = (A.prime_subgroup ℓ).T.o.pow ι ∧ A.B.map_stab ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.map_stab ℓ (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) = A.B.map_stab ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ ∧
    (A.B.map_stab ℓ S).map t ≤ A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t))

def matrix_map_multiplicativity : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.local_relation_at_prime ℓ (s * t) S + A.B.local_relation_at_prime ℓ t (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.local_relation_at_prime ℓ s (S.map (matrix_map_int_to_ring A.F t)) + A.B.local_relation_at_prime ℓ t S

def height_scaling : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.local_relation_at_prime ℓ (q • t) S =
      A.B.local_relation_at_prime ℓ t S + ENNReal.ofReal (padicValInt ℓ q * finite_strict_complete_distance.log_cubed_bound (S.map (matrix_map_int_to_ring A.F t)))

def height_invertible_zero : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.local_relation_at_prime ℓ t S = 0

def height_congruence : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t - matrix_map_int_to_ring A.F t') (⊥ : A.M.Sub κ) → A.B.local_relation_at_prime ℓ t S =
        A.B.local_relation_at_prime ℓ t' S

def submodule_degree_invariance : Prop :=
  ∀ (A : masking_structure) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def height_additivity_general : Prop :=
  ∀ (A : masking_structure) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
    defect_of_submodule A S (s * t) + defect_of_submodule A (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      defect_of_submodule A S t + defect_of_submodule A (S.map (matrix_map_int_to_ring A.F t)) s

def integer_matrix_invertibility : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    defect_of_submodule A S g ≤ finite_strict_complete_distance.log_cubed_bound S * Real.log q + row_support_log_sum g

def block_diagonal_decomposition : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive X →
    defect_of_submodule A X (left_inclusion_matrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def height_diagonal_scaling : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive K → q ≠ 0 →
    defect_of_submodule A K (q • right_inclusion_matrix κ ι) = finite_strict_complete_distance.log_cubed_bound K * Real.log |(q : ℝ)|

def height_correction_congruence_invariance : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t - matrix_map_int_to_ring A.F t') (⊥ : A.M.Sub κ) → defect_of_submodule A S t = defect_of_submodule A S t'

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace matrix_map_multiplicativity
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem map_mul_multiplicative_matrix_product_submodule_identities (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem submodule_map_inf_compatibility (A : masking_structure) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)).map (matrix_map_int_to_ring A.F t) =
      S.map (matrix_map_int_to_ring A.F t) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F s) ⊥ := by
  rw [map_mul_multiplicative_matrix_product_submodule_identities, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap]

end matrix_map_multiplicativity

open matrix_map_multiplicativity in
theorem height_additivity_from_map_props (map_stab : height_map_properties) : matrix_map_multiplicativity := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (map_stab A ℓ t S).2.2.2
  have hK : A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t)) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T s ⊥ ⊓ (A.B.map_stab ℓ S).map t =
      (A.B.map_stab ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (s * t) ⊥).map t := by
    rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.local_relation_at_prime ℓ (s * t) S = A.B.local_relation_at_prime ℓ s (S.map (matrix_map_int_to_ring A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t))).map s) (((A.B.map_stab ℓ S).map t).map s) := by
    rw [witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, map_mul_multiplicative_matrix_product_submodule_identities, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]
    exact (A.B.pl ℓ).T.rel_add (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono s hXY) (map_stab A ℓ s (S.map (matrix_map_int_to_ring A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel_decomposition_submodule_relation_properties s hXY
  rw [← (A.B.pl ℓ).T.rel_inf_eq_rel (_ ⊓ _), hK] at h₂
  have h₃ : A.B.local_relation_at_prime ℓ t (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t)) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T s ⊥)
        ((A.B.map_stab ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (s * t) ⊥).map t) := by
    rw [witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, submodule_map_inf_compatibility, (map_stab A ℓ s (S.map (matrix_map_int_to_ring A.F t))).2.2.1,
        (map_stab A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

namespace height_scaling
variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_bound_with_matrix_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (existence_of_differentiable_determinant_function : A.B.map_stab ℓ (S ⊓ reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) = A.B.map_stab ℓ S ⊓ reindex_T t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.prime_subgroup ℓ).T.rel ((A.B.map_stab ℓ S).map t) ((A.prime_subgroup ℓ).T.power_2 ϑ ((A.B.map_stab ℓ S).map t)) =
      ENNReal.ofReal (ϑ * finite_strict_complete_distance.log_cubed_bound (S.map (matrix_map_int_to_ring A.F t))) := by
  have e := shifted_submodule_shift.matrix_map_submodular_identity t (A.B.approx_dual_basis ℓ S).1 (existence_of_differentiable_determinant_function ▸ (A.B.approx_dual_basis ℓ _).1) h
  rw [← existence_of_differentiable_determinant_function, (A.B.approx_dual_basis ℓ S).2, (A.B.approx_dual_basis ℓ _).2, finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end height_scaling

theorem submodular_transfer (map_stab : height_map_properties) : height_scaling := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : matrix_map_int_to_ring A.F (q • t) = (q : A.F) • matrix_map_int_to_ring A.F t := by
    ext
    simp [matrix_map_int_to_ring]
  have hC := (A.prime_subgroup ℓ).T.map_preserves t _ (A.B.approx_dual_basis ℓ S).1.1
  have e' : (A.B.map_stab ℓ S).map (q • t) = (A.prime_subgroup ℓ).T.power_2 (padicValInt ℓ q) ((A.B.map_stab ℓ S).map t) := by
    rw [← A.B.cross_rel ℓ _ hC q hq, Sub.sub_map_map, Matrix.smul_mul, Matrix.one_mul]
  rw [witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, e, submodule_map_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit,
    (A.prime_subgroup ℓ).T.rel_add (submodule_map_smul_monotone q t _) (map_stab A ℓ t S).2.2.2, e',
    height_scaling.rel_bound_with_matrix_map A ℓ t S (map_stab A ℓ t S).2.2.1 (Nat.cast_nonneg _), witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

theorem height_invertible_from_map_props (map_stab : height_map_properties) : height_invertible_zero := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matrix_map_int_to_ring A.F t * matrix_map_int_to_ring A.F s = matrix_map_int_to_ring A.F (1 - t * s) := by
    ext i j
    simp [matrix_map_int_to_ring, Matrix.mul_apply, Matrix.one_apply]
  have h_zero_locus_prop : S.map (matrix_map_int_to_ring A.F t) = (⊤ ⊓ S.reindex_T (matrix_map_int_to_ring A.F s)) ⊓ Sub.reindex_T
      (matrix_map_int_to_ring A.F (1 - t * s)) ⊥ := by
    rw [sub_map_decomposition hc, top_inf_eq, inf_comm, e]
  have scaled_eval_bound : A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t)) ≤ (A.B.map_stab ℓ S).map t := by
    rw [h_zero_locus_prop, (map_stab A ℓ (1 - t * s) _).2.2.1, A.B.index_map_matrix, sub_map_decomposition h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric scaled_eval_bound

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace height_congruence

theorem matrix_map_sub (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    matrix_map_int_to_ring R (t - t') = matrix_map_int_to_ring R t - matrix_map_int_to_ring R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem height_kernel_containment (map_stab : height_map_properties) (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t - matrix_map_int_to_ring A.F t') (⊥ : A.M.Sub κ)) :
    A.B.map_stab ℓ S ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (t - t') ⊥ := by
  rw [← matrix_map_sub] at h
  have existence_of_differentiable_determinant_function := (map_stab A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at existence_of_differentiable_determinant_function
  rw [existence_of_differentiable_determinant_function]
  exact inf_le_right

end height_congruence

theorem bilinear_form_congruence_invariance_result (map_stab : height_map_properties) : height_congruence := by
  intro A ℓ ι κ _ _ t t' S h
  rw [witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, integer_matrix_height_bounds.map_congr_on_submodule h,
    integer_matrix_height_bounds.map_congr_on_submodule (height_congruence.height_kernel_containment map_stab A ℓ h)]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace submodule_degree_invariance

variable (A : masking_structure)

private theorem dg_det_equiv_inverse {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    equivalence_permutation_matrix A.F e * equivalence_permutation_matrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [equivalence_permutation_matrix, Ne.symm hk])
    (by simp)]
  simp [equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem deg_bot_invariant {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3 (equivalence_permutation_matrix A.F e), A.dg.reindex e ⊥ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot ι)]

theorem deg_top_invariant {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_eq_top (dg_det_equiv_inverse A e), A.dg.reindex e ⊤ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top ι)]

theorem deg_bot_sum_unit_eq (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_bot, A.dg.Sub_sum _ _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot ι) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.annihilator_bot_is_zero
  rw [unit, add_zero]

theorem degree_top_sum_unit_invariant (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_top, A.dg.Sub_sum _ _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top ι) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degree_top_eq_zero_height_and_prime_bounds_2
  rw [unit, add_zero]

theorem deg_fin_bot_top_zero (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← deg_bot_sum_unit_eq, deg_bot_invariant A (Equiv.emptySum (Fin 0) Unit), ← degree_top_sum_unit_invariant,
      deg_top_invariant A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.annihilator_bot_is_zero, A.degree_top_eq_zero_height_and_prime_bounds_2⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← deg_bot_invariant A e, deg_bot_sum_unit_eq, ← deg_top_invariant A e, degree_top_sum_unit_invariant]
    exact ih

end submodule_degree_invariance

theorem degree_bot_top_vanishing_height_correction_bilinear_congruence_3 : submodule_degree_invariance := fun A ι _ => by
  rw [submodule_degree_invariance.deg_bot_invariant A (Fintype.equivFin ι),
      submodule_degree_invariance.deg_top_invariant A (Fintype.equivFin ι)]
  exact submodule_degree_invariance.deg_fin_bot_top_zero A _

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace height_additivity_general

variable {A : masking_structure} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem map_mul_multiplicative_matrix_product_submodule_identities (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring A.F (s * t) =
    matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem matrix_product_submodule_meet_simplification (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ) := by
  rw [map_mul_multiplicative_matrix_product_submodule_identities, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, inf_assoc, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, inf_bot_eq]

theorem sub_module_map_inf_matrix_product (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)).map (matrix_map_int_to_ring A.F t) =
      S.map (matrix_map_int_to_ring A.F t) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F s) (⊥ : A.M.Sub μ) := by
  rw [map_mul_multiplicative_matrix_product_submodule_identities, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap]

theorem sub_module_map_compose_matrix (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (matrix_map_int_to_ring A.F (s * t)) = (S.map (matrix_map_int_to_ring A.F t)).map (matrix_map_int_to_ring A.F s) := by
  rw [map_mul_multiplicative_matrix_product_submodule_identities, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]

theorem bounded_homomorphism_finite_value {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.log_weighted_sum_ennreal t S ≠ ∞) :
    A.B.galois_action_hom t S = (A.B.log_weighted_sum_ennreal t S).toReal := by
  rw [witt_vector_structure_algebraic_number_theory_minkowski.log_weighted_sum_ennreal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), witt_vector_structure_algebraic_number_theory_minkowski.galois_action_hom]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem height_additive_decomposition {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) (hS' : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.galois_action_hom t S + A.B.galois_action_hom t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.local_relation_at_prime ℓ t S + A.B.local_relation_at_prime ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [bounded_homomorphism_finite_value h, bounded_homomorphism_finite_value h', ← ENNReal.toReal_add h h', witt_vector_structure_algebraic_number_theory_minkowski.log_weighted_sum_ennreal, witt_vector_structure_algebraic_number_theory_minkowski.log_weighted_sum_ennreal,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem matrix_product_bilinear_form_identity (mul : matrix_map_multiplicativity) {S : A.M.Sub ι} (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.galois_action_hom (s * t) S + A.B.galois_action_hom t (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.galois_action_hom s (S.map (matrix_map_int_to_ring A.F t)) + A.B.galois_action_hom t S := by
  have hK : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.inf hS (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot μ))
  rw [height_additive_decomposition hS hK, height_additive_decomposition (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end height_additivity_general

theorem bilinear_form_additivity_implies_height_correction (mul : matrix_map_multiplicativity) : height_additivity_general := by
  intro A ι κ μ _ _ _ s t S hS
  have := height_additivity_general.matrix_product_bilinear_form_identity mul hS s t
  simp only [defect_of_submodule, height_additivity_general.matrix_product_submodule_meet_simplification, height_additivity_general.sub_module_map_inf_matrix_product, height_additivity_general.sub_module_map_compose_matrix]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem bilinear_form_implies_height_correction_congruence : height_congruence → height_correction_congruence_invariance := by
  intro congr A ι κ _ _ t t' S h
  have h_measure_bound_2 : A.B.galois_action_hom t S = A.B.galois_action_hom t' S := by
    unfold witt_vector_structure_algebraic_number_theory_minkowski.galois_action_hom
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold defect_of_submodule
  rw [integer_matrix_height_bounds.inf_kernel_eq_of_subspace_below_kernel_diff h, integer_matrix_height_bounds.map_congr_on_submodule h, h_measure_bound_2]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end
