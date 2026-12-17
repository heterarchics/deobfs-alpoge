import Proofs.bilinear_form_bounds
import Proofs.height_prime_eventual_bound

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def sum_to_real (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.total_rank_sum), (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def d_equals_sum_over_steps : Prop :=
  ∀ (A : masking_structure) (y : A.M.F) (R : ℕ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.degree_2 (y.step i)

def log_two_hr_nonneg_lemma : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ), e ≤ 2 * E.total_rank_sum + 1 → 1 ≤ E.total_rank_sum →
    ∑ v, -A.D (E.z v) - 300 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ A.dg.deg (E.atom_collection e)

def degree_subadditivity_under_map : Prop :=
  ∀ (A : masking_structure) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
    A.dg.deg S + A.B.galois_action_hom (padic_matrix_height_bounds.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).reindex_T (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 e))) +
        A.dg.deg (S.map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 e))) + 2 * entropy_bound_m (e + 1)

def matrix_product_submodule_recovery : Prop :=
  ∀ (A : masking_structure) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
    A.dg.deg (S.map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.matrix_succ_pred_embedding e))) ≤ A.dg.deg S + 2 * entropy_bound_m (2 * e + 1)

def prime_sum_degree_bound : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k), E.twisted_all_steps_in_complement (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.atom_collection e) - A.dg.deg (E.atom_collection (e + 1)) + A.degree_2 ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e)) +
        4 * entropy_bound_m (2 * e + 2)

def elliptic_integral_height_bounds : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k), E.twisted_all_steps_in_complement (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, sum_to_real A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.ef (0, 1)) + 400 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace matrix_product_submodule_recovery
universe u

def fin_succ_equiv_sum_matrix_product_submodule_recovery (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem matrix_product_identity_matrix_product_submodule_recovery (F : Type) [Field F] (e : ℕ) :
    equivalence_permutation_matrix F (fin_succ_equiv_sum_matrix_product_submodule_recovery e) * matrix_map_int_to_ring F (right_inclusion_matrix (Fin 1) (Fin e)) = matrix_map_int_to_ring F (padic_matrix_height_bounds.matrix_succ_pred_embedding e) := by
  ext k j
  simp [Matrix.mul_apply, equivalence_permutation_matrix, right_inclusion_matrix, matrix_step_filtration_foundations.bidiagonal_matrix, fin_succ_equiv_sum_matrix_product_submodule_recovery]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem transpose_times_self_eq_one (F : Type) [Field F] (e : ℕ) :
    (matrix_map_int_to_ring F (right_inclusion_matrix (Fin 1) (Fin e))).transpose * matrix_map_int_to_ring F (right_inclusion_matrix (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, right_inclusion_matrix, Matrix.one_apply, eq_comm]

theorem submodule_map_of_left_inverse {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).reindex_T t = A := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).reindex_T t = (((⊥ : M.Sub κ).reindex_T t).map t).map s := by
        rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, h, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
    _ ≤ (⊥ : M.Sub κ).map s := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono s ((matroid_structure_entropy_decomposition_determinant_2.Sub.map_comap_galois_connection t).l_u_le ⊥)
    _ = ⊥ := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3 s

theorem card_sum_log_two_bound_matrix_product_submodule_recovery_3 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * entropy_bound_m (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, entropy_bound_m]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end matrix_product_submodule_recovery

open matrix_product_submodule_recovery in
theorem main_result_27 : matrix_product_submodule_recovery := by
  intro A e S hS
  have hY : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S.map (matrix_map_int_to_ring A.F (right_inclusion_matrix (Fin 1) (Fin e)))) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ hS
  have hX : S.map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.matrix_succ_pred_embedding e)) =
      (S.map (matrix_map_int_to_ring A.F (right_inclusion_matrix (Fin 1) (Fin e)))).map (equivalence_permutation_matrix A.F (fin_succ_equiv_sum_matrix_product_submodule_recovery e)) := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, matrix_product_identity_matrix_product_submodule_recovery]
  have cut := A.dg.cut _ hY
  rw [submodule_map_of_left_inverse (transpose_times_self_eq_one A.F e)] at cut
  have left := A.dg.nonpos _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map (matrix_map_int_to_ring A.F (left_inclusion_matrix (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.galois_action_hom (left_inclusion_matrix (Fin 1) (Fin e)) (S.map (matrix_map_int_to_ring A.F (right_inclusion_matrix (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := card_sum_log_two_bound_matrix_product_submodule_recovery_3 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace prime_sum_degree_bound

theorem tower_step_preserves_membership (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem ev_zero_eq (F : Type) [Field F] (e : ℕ) : matrix_map_int_to_ring F (padic_matrix_height_bounds.ev 0 e) =
    pair_to_monomial_matrix ((0 : F), 1) e := by
  ext k i
  simp [pair_to_monomial_matrix]

theorem ev_one_base_case (F : Type) [Field F] (e : ℕ) : matrix_map_int_to_ring F (padic_matrix_height_bounds.matrix_succ_pred_embedding e) = bidiagonal_matrix (1 : F) 0 e := by
  ext i j
  simp [bidiagonal_matrix]

theorem meet_map_identity (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (e : ℕ) :
    E.atom_collection (e + 1) ⊓ (⊥ : A.M.Sub Unit).reindex_T (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 (e + 1))) =
      (E.atom_collection e).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.matrix_succ_pred_embedding e)) := by
  have off : E.twisted_all_steps_in_complement (0, -1) := ⟨by simp, fun v => by simpa [matrix_step_function_data_structure.linear_2] using h₀.2 v⟩
  rw [ev_zero_eq, ev_one_base_case, pair_kernel_is_line (by simp), neg_zero, ← E.succ_valuation_identity off e,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_comap,
    inf_comm]

theorem step_map_eq_subtraction (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (e : ℕ) :
    (E.atom_collection (e + 1)).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 (e + 1))) =
        (E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e) := by
  have hidx : E.top_index ((E.total_rank_sum : ℝ) - e) = e + 1 := by
    show ((E.total_rank_sum : ℤ) - ⌈(E.total_rank_sum : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.total_rank_sum : ℝ) - e⌉ = (E.total_rank_sum : ℤ) - e := by
      rw [show (E.total_rank_sum : ℝ) - e = (((E.total_rank_sum : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_map_divisor_eval h₀, hidx, ev_zero_eq]

end prime_sum_degree_bound

open prime_sum_degree_bound in
theorem prime_sum_degree_bound_result : ∀ (_ : degree_subadditivity_under_map) (_ : matrix_product_submodule_recovery), prime_sum_degree_bound := by
  intro transfer_equiv hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal * Real.log ℓ ≤
      A.B.galois_action_hom (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (padic_matrix_height_bounds.ev 0 (e + 1)) _
        (tower_step_preserves_membership A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := transfer_equiv A _ (tower_step_preserves_membership A E (e + 1))
  have h₂ := hMul A _ (tower_step_preserves_membership A E e)
  rw [meet_map_identity A E h₀, step_map_eq_subtraction A E h₀] at h₁
  have h₄ : entropy_bound_m (e + 1 + 1) ≤ entropy_bound_m (2 * e + 2) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  have h₅ : entropy_bound_m (2 * e + 1) ≤ entropy_bound_m (2 * e + 2) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  unfold masking_structure.degree_2
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace elliptic_integral_height_bounds
variable {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem tower_step_preserves_membership (e : ℕ) : A.B.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem pair_satisfies_property (h₀ : E.twisted_all_steps_in_complement (0, 1)) : A.finite_step_range_condition (E.ef (0, 1)) := by
  rw [← E.step_identity_on_valid_points h₀]
  refine ⟨(E.range_of_bound_elements_finite.image (·.ef (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, E.bound_element_eval_nonzero_point _ h₀.1]
  exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) _ _).1

theorem ratio_bound_at_origin (h₀ : E.twisted_all_steps_in_complement (0, 1)) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.ef (0, 1)) E.total_rank_sum :=
  E.step_identity_on_valid_points h₀ ▸ E.ratio_bound_at_origin h₀.1

theorem height_at_least_one_height_and_prime_bounds (hR : 1 ≤ E.total_rank_sum) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.degree_shifted_map v = 0 := by
    ext i j
    have : (E.degree_shifted_map v i j).natAbs ≤ matrix_max_abs_entry (E.degree_shifted_map v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.degree_shifted_map v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem log_inequality_bound_padic_matrix_height_bounds_2 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * entropy_bound_m (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_apply_2 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_apply_2
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [entropy_bound_m]
  push_cast at this ⊢
  linarith

theorem degree_sum_range_reindexing (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.degree_2 (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.degree_2 (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end elliptic_integral_height_bounds

open elliptic_integral_height_bounds in
theorem global_height_sum_at_prime (matrix_reduction_2 : prime_sum_degree_bound) (h_witness_8 : log_two_hr_nonneg_lemma) (h_intro_4 : d_equals_sum_over_steps) :
    elliptic_integral_height_bounds := by
  intro A k E h₀ s
  have hD := h_intro_4 A _ E.total_rank_sum (pair_satisfies_property E h₀) (ratio_bound_at_origin E h₀)
  have lhs : ∑ ℓ ∈ s, sum_to_real A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.total_rank_sum),
      ∑ ℓ ∈ s, (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal * Real.log ℓ := by
    simp only [sum_to_real, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.depth_nonnegative (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.total_rank_sum with hR | hR
  · have last_component : A.D (E.ef (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [last_component, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.total_rank_sum),
        ∑ ℓ ∈ s, (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.atom_collection e) - A.dg.deg (E.atom_collection (e + 1))) + A.degree_2
              ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e)) +
            4 * entropy_bound_m (4 * E.total_rank_sum) := fun e he => by
      have step := matrix_reduction_2 A E h₀ s e
      have error_term_def : entropy_bound_m (2 * e + 2) ≤ entropy_bound_m (4 * E.total_rank_sum) :=
          scaled_c0_times_lambda_sq_is_monotone (by have := Finset.mem_range.1 he; omega)
      linarith
    have telescoping_valuation_bound : ∑ e ∈ Finset.range (2 * E.total_rank_sum), (A.dg.deg (E.atom_collection e) - A.dg.deg (E.atom_collection (e + 1))) =
        A.dg.deg (E.atom_collection 0) - A.dg.deg (E.atom_collection (2 * E.total_rank_sum)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.total_rank_sum), A.degree_2 ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e)) =
        -A.D (E.ef (0, 1)) := by
      rw [degree_sum_range_reindexing, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, telescoping_valuation_bound, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have indicator_nnreal_module_map_teichmuller := h_witness_8 A E (2 * E.total_rank_sum) (by omega) hR
    rw [Finset.sum_neg_distrib] at indicator_nnreal_module_map_teichmuller
    have top := A.dg.nonpos _ (tower_step_preserves_membership E 0)
    have hH := height_at_least_one_height_and_prime_bounds E hR
    have error_term_def := log_inequality_bound_padic_matrix_height_bounds_2 hR hH
    have nonvanishing_log_representation : 0 ≤ Real.log (2 * E.H * E.total_rank_sum) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.total_rank_sum := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := mul_nonneg (by positivity) nonvanishing_log_representation
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def matrix_submodule_truncation_bounds : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.twisted_all_steps_in_complement (0, 1) → u ≠ 0 →
    E.twisted_all_steps_in_complement ((u : A.F), 1) → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.make_bound_element e).local_energy_density 1 z R - z.step_mean * E.density_x e) -
        2 * R * (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 e) (E.atom_collection e)).toReal ≤
      A.B.prime_eval_at_point ℓ ((E.atom_collection e).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev u e)))
          ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • z))

def padic_val_inequality_variant : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.twisted_all_steps_in_complement (0, 1) → u ≠ 0 →
    E.twisted_all_steps_in_complement ((u : A.F), 1) → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    padicValInt ℓ u * ((E.h A.top_val).local_energy_density 1 z R - z.step_mean * ∑ v, (E.z v).step_mean) - 2 * R *
        sum_to_real A E ℓ ≤
      (A.prime_subgroup ℓ).b (E.ef ((u : A.F), 1)) ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • z))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def step_bound_property_degree_bound_main_theorems_2 : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (s : A.F) (j : ℕ), 2 ≤ k → E.twisted_all_steps_in_complement (s, 1) →
    E.atom_collection (j + 1) ≤ (matrix_step_filtration_foundations.singletons_iInf fun i : Fin (j + 1) =>
      (E.ef (s, 1)).step ((E.total_rank_sum : ℝ) - j - (i : ℕ) * k)).map (matrix_step_filtration_foundations.matrix_to_companion_matrix !![1, -s; 0, 1] (j + 1))

def relation_bound_statement : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) (s u : A.computable_with_exp_bound) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.twisted_all_steps_in_complement (0, 1) → E.twisted_all_steps_in_complement ((s : A.F), 1) →
    (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - j)))
      (A.B.map_stab ℓ ((E.ef ((s : A.F), 1)).step ((E.total_rank_sum : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.prime_subgroup ℓ).T.o) ≤
      A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end
