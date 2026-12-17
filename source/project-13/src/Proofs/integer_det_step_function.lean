import Proofs.bilinear_form_bounds
import Proofs.diophantine_edge_count
import Proofs.degree_bound_assembly
import Proofs.matrix_ring_homomorphism
import Proofs.truncated_binomial_matrix

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace shear_matrix_determinant

theorem det_of_is_one (N : ℤ) : (shear_update_and_product_bounds.pair_index_to_nat N).det = 1 := by
  simp [shear_update_and_product_bounds.pair_index_to_nat, Matrix.det_fin_two_of]

theorem bounded_integer_map_bound {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    matrix_max_abs_entry (shear_update_and_product_bounds.pair_index_to_nat N) ≤ H := by
  unfold matrix_max_abs_entry
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [shear_update_and_product_bounds.pair_index_to_nat]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem injective_index_gives_nonzero_cross_determinant {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => matrix_map_int_to_ring F (shear_update_and_product_bounds.pair_index_to_nat (N v)) 0 0 * matrix_map_int_to_ring F
        (shear_update_and_product_bounds.pair_index_to_nat (N w)) 0 1 ≠
      matrix_map_int_to_ring F (shear_update_and_product_bounds.pair_index_to_nat (N v)) 0 1 * matrix_map_int_to_ring F (shear_update_and_product_bounds.pair_index_to_nat (N w)) 0 0 := by
  intro v w hvw h
  simp [shear_update_and_product_bounds.pair_index_to_nat, matrix_map_int_to_ring] at h
  exact hvw (hN h).symm

end shear_matrix_determinant

open shear_matrix_determinant in
theorem solution_existence_for_injective_vectors : shear_matrix_determinant := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => matrix_map_int_to_ring A.F (shear_update_and_product_bounds.pair_index_to_nat (N v))
                  det := fun v => by rw [← Int.cast_det, det_of_is_one, Int.cast_one]; exact one_ne_zero
                  reduced_matrix_construction := injective_index_gives_nonzero_cross_determinant hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  degree_shifted_map := fun v => shear_update_and_product_bounds.pair_index_to_nat (N v)
                  cast := fun _ => rfl
                  one := fun v => det_of_is_one (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => bounded_integer_map_bound (hle v) hH }
           degree_shifted_map := fun _ => rfl
           approximation_step_frobenius_approximation_convergence := fun _ => rfl
           range := fun _ => rfl
           H_eq_via_subtype := rfl
           inj := hN
           le := hle }⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace edge_count_sum_formula

theorem ceil_eq_iff_interval {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem step_function_decomposition_as_interval_indicators (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : A.F × A.F} (hp : E.twisted_all_steps_in_complement p) (a : ℝ) :
    A.degree_2 ((E.ef p).step a) = ∑ j ∈ Finset.range (2 * E.total_rank_sum),
      (Set.Ioc ((E.total_rank_sum : ℝ) - j - 1) (E.total_rank_sum - j)).indicator
        (fun _ => A.degree_2 ((E.atom_collection (j + 1)).map (pair_to_monomial_matrix p (j + 1)))) a := by
  rw [E.step_map_divisor_eval hp]
  simp only [Set.indicator_apply, ceil_eq_iff_interval]
  have hidx : E.top_index a = ((E.total_rank_sum : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.top_index a = e at hidx ⊢
  by_cases h1 : (E.total_rank_sum : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty (E.atom_collection 0) ⊥,
        matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3,
      A.annihilator_bot_is_zero]
  by_cases h2 : ⌈a⌉ ≤ -(E.total_rank_sum : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.map_divisor_eq_top_large_e hp (by omega), A.degree_top_eq_zero_height_and_prime_bounds_2]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]

end edge_count_sum_formula

open edge_count_sum_formula in
theorem edge_count_sum_formula_public : edge_count_sum_formula := by
  intro A k E p hp
  rw [masking_structure.D, funext (step_function_decomposition_as_interval_indicators A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem degree_of_empty_submodule_is_zero_degree_bound_main_assembly_3 : degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2 := by
  intro A S
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.Sub_sum ⊥ ⊥ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _), matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_bot]
  have dg_deg_bot_eq : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _), matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations Polynomial

namespace degree_increment_bound

variable {K : Type} [Field K]

def fin_succ_add_equiv_split (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem permutation_matrix_inverse_right_mul (e : ℕ) : equivalence_permutation_matrix K (fin_succ_add_equiv_split e).symm * equivalence_permutation_matrix K
    (fin_succ_add_equiv_split e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem permutation_matrix_inverse_left_mul (e : ℕ) : equivalence_permutation_matrix K (fin_succ_add_equiv_split e) * equivalence_permutation_matrix K
    (fin_succ_add_equiv_split e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem matrix_decomposition_right (e : ℕ) :
    matrix_map_int_to_ring K (left_inclusion_matrix Unit (Fin e)) * equivalence_permutation_matrix K (fin_succ_add_equiv_split e) = pair_to_monomial_matrix ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, left_inclusion_matrix, equivalence_permutation_matrix, fin_succ_add_equiv_split, pair_to_monomial_matrix, matrix_map_int_to_ring]

theorem matrix_decomposition_left (e : ℕ) :
    equivalence_permutation_matrix K (fin_succ_add_equiv_split e).symm * matrix_map_int_to_ring K (right_inclusion_matrix Unit (Fin e)) = bidiagonal_matrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, right_inclusion_matrix, equivalence_permutation_matrix, fin_succ_add_equiv_split, bidiagonal_matrix, matrix_map_int_to_ring, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem companion_matrix_coeff (a : K) (n : ℕ) (i j : Fin n) :
    matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [matrix_to_companion_matrix, matrix_row_to_poly, upper_triangular_unipotent_matrix_degree_bound_main_assembly]

theorem companion_matrix_inverse (a : K) (n : ℕ) :
    matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n * matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-a)) n = 1 := by
  rw [← charpoly_mul_reversal, ← charpoly_one_x n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]

theorem unit_mul_neg_unit_eq_one_companion_matrix_decomposition (a : K) (n : ℕ) :
    matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-a)) n * matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n = 1 := by
  simpa using companion_matrix_inverse (-a) n

theorem frobenius_pow_mul_identity (a : K) (e : ℕ) :
    matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) (e + 1) * bidiagonal_matrix (1 : K) 0 e = bidiagonal_matrix 1 a e * matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) e := by
  ext i j
  have total_coeff_degree : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) (e + 1) * bidiagonal_matrix (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [companion_matrix_coeff, bidiagonal_matrix]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [bidiagonal_matrix, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) total_coeff_degree, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [companion_matrix_coeff, binary_fn_equals_poly_fn, poly_shift_matrix, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end degree_increment_bound

open degree_increment_bound

theorem is_degree_bound_main_assembly_3 : degree_increment_bound := by
  intro A k E s hs e
  have hσ : ∀ n, matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) n) = matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (s : A.F)) n := by
    intro n
    rw [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, charpoly_map_commute]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]
  have h_submodule_closure : ∀ n, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection n) :=
      fun n => (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) n n).2
  have submodule_closure_map : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (mapped_subgroup_via_unipotent E s (e + 1)) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ (h_submodule_closure _)
  have h_submodule_closure_2 : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_add_equiv_split e))) :=
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ submodule_closure_map
  have h_k_g_snd := A.dg.cut _ h_submodule_closure_2
  have hasFDeriv_re_of_hasDerivAt := A.dg.reindex (fin_succ_add_equiv_split e) _ submodule_closure_map
  have h_measure_bound_2 : 0 ≤ A.B.galois_action_hom (left_inclusion_matrix Unit (Fin e))
      ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_add_equiv_split e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have frame_condition : ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_add_equiv_split e))).map
      (matrix_map_int_to_ring A.F (left_inclusion_matrix Unit (Fin e))) =
      (E.atom_collection (e + 1)).map (pair_to_monomial_matrix ((s : A.F), 1) (e + 1)) := by
    rw [mapped_subgroup_via_unipotent, hσ, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, matrix_decomposition_right, matrix_map_vec_mul]
    simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]
  have hoff : E.twisted_all_steps_in_complement (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_add_equiv_split e))).reindex_T
      (matrix_map_int_to_ring A.F (right_inclusion_matrix Unit (Fin e))) =
      mapped_subgroup_via_unipotent E s e := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (permutation_matrix_inverse_left_mul e) (permutation_matrix_inverse_right_mul e), matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap,
      matrix_decomposition_left, mapped_subgroup_via_unipotent, mapped_subgroup_via_unipotent, hσ, hσ,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (companion_matrix_inverse _ _) (unit_mul_neg_unit_eq_one_companion_matrix_decomposition _ _),
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (companion_matrix_inverse _ _) (unit_mul_neg_unit_eq_one_companion_matrix_decomposition _ _),
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, frobenius_pow_mul_identity, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matrix_step_filtration_foundations.matrix_step_function_data_structure.succ_valuation_identity _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hasFDeriv_re_of_hasDerivAt, frame_condition, homogeneous_lift_valuation_coefficient_matrix_encoding, hcard] at h_k_g_snd
  unfold masking_structure.degree_2
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace degree_map_lower_bound

variable {F : Type} [Field F] [NumberField F]

theorem unit_mul_neg_unit_eq_one_frobenius_height_bounds {R : Type} [CommRing R] (s : R) : upper_triangular_unipotent_matrix_degree_bound_main_assembly s * upper_triangular_unipotent_matrix_degree_bound_main_assembly (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly, Matrix.mul_apply, Fin.sum_univ_two]

theorem mulVec_injective_frobenius_height_bounds {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e).mulVec := by
  have h : matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-s)) e * matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e = 1 := by
    rw [← charpoly_mul_reversal, unit_mul_neg_unit_eq_one_frobenius_height_bounds, charpoly_one_x]
  intro v w hvw
  have := congrArg (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem house_bound_power_frobenius_height_bounds (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem height_of_frobenius_iterate_bound (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    log_house (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e k i) ≤ e * (Real.log 2 + log_house s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have h_p_divides : matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    eisenstein_lattice_construction.binomial_matrix_entry_formula s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have house_pow_le_pow_house : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [h_p_divides]
    refine (house_bound_power_frobenius_height_bounds s _ _ _).trans ?_
    exact mul_le_mul hch house_pow_le_pow_house (pow_nonneg (house_nonneg _) _) (by positivity)
  have nonvanishing_log_representation := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at nonvanishing_log_representation
  unfold log_house
  rw [← hm]
  linarith

end degree_map_lower_bound

theorem main_struct_instance_degree_bound_main_assembly : degree_map_lower_bound := by
  intro A s e S hS
  have h := A.dg.h_injective_mul_vec (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e) S (e * (Real.log 2 + log_house s)) hS
    (degree_map_lower_bound.mulVec_injective_frobenius_height_bounds s e) (degree_map_lower_bound.height_of_frobenius_iterate_bound s e)
  rwa [Fintype.card_fin] at h

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace degree_pullback_bound

theorem block_matrix_decomposition_block_matrix_and_log_bound (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    matrix_map_int_to_ring K (left_inclusion_matrix ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [left_inclusion_matrix, Matrix.one_apply, eq_comm]

theorem log_two_lower_bound_on_function (m : ℕ) : m * Real.log 2 ≤ entropy_bound_m m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [entropy_bound_m]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end degree_pullback_bound

open degree_pullback_bound in
theorem is_degree_bound_main_assembly_4 : degree_pullback_bound := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := matrix_submodule_construction.unit_graph_submodule (matrix_map_int_to_ring A.F t) Λ
  have hX : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive X :=
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.inf (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top ι) hΛ) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot κ))
  have cut := A.dg.cut X hX
  have is_unit_preserved_under_ring_map : X.map (matrix_map_int_to_ring A.F (left_inclusion_matrix ι κ)) = Λ.reindex_T (matrix_map_int_to_ring A.F t) := by
    rw [block_matrix_decomposition_block_matrix_and_log_bound]; exact matrix_submodule_construction.graph_map_eq_kernel _ _
  have hbot : A.dg.deg (X.reindex_T (matrix_map_int_to_ring A.F (right_inclusion_matrix ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ hX)
  have h_measure_bound_2 : 0 ≤ A.B.galois_action_hom (left_inclusion_matrix ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have filter_eval_clear_denominator := log_two_lower_bound_on_function (Fintype.card ι + Fintype.card κ)
  rw [is_unit_preserved_under_ring_map, Fintype.card_sum] at cut
  push_cast at filter_eval_clear_denominator cut
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end
