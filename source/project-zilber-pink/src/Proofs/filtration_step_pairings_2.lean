module
public import Proofs.step_infimum_distance_metric
import Proofs.bidiagonal_valuation_decomp
public import Proofs.matrix_polynomial_degree_bounds
import Proofs.submodule_rank_reindex

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace filtration_step_bounds_pairings
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_function_data_structure M k)

theorem d_function_shift_eq_succ (j : ℕ) : D.property_R_monotone_with_params (D.is_real_vector - j) = j + 1 := by
  simp [matrix_step_function_data_structure.property_R_monotone_with_params]

theorem g_pair_nonzero (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h =>
  D.det v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

private theorem coeff_linear_poly_power {α β : K} (h : (α, β) ≠ 0) (n : ℕ) :
    linear_product_factorization_valuations.poly_factorization_step_inductive ((C α * X + C β) ^ n) n := by
  induction n with
  | zero => exact linear_product_factorization_valuations.poly_factorization_step_inductive.one
  | succ n ih => exact pow_succ' (C α * X + C β) n ▸ linear_product_factorization_valuations.poly_factorization_step_inductive.cons h ih

private theorem recurrence_shift_identity {a : compatible_family_truncated_gauge_approximation M} (ha : a.truncation_cone_approximation) {q : K[X]} {m : ℕ} (hq : linear_product_factorization_valuations.poly_factorization_step_inductive q m)
    (n : ℕ) : (a (n + m)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations q n (n + m)) = a n := by
  induction hq with
  | one =>
    show (a n).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations 1 n n) = a n
    rw [growth_bound_structure.mul_left_matrix_eq_linear_map_matrix, LinearMap.mulLeft_one, growth_bound_structure.coeff_matrix_id_is_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  | @cons α β h q m hq ih =>
    have hmul : poly_coeff_matrix_matrix_step_filtration_foundations ((C α * X + C β) * q) n (n + m + 1) = bidiagonal_matrix α β (n + m) * poly_coeff_matrix_matrix_step_filtration_foundations q n (n + m) := by
      rw [linear_poly_trunc_eq, growth_bound_structure.mul_left_matrix_eq_linear_map_matrix, growth_bound_structure.mul_left_matrix_eq_linear_map_matrix, growth_bound_structure.mul_left_matrix_eq_linear_map_matrix,
        growth_bound_structure.coeff_matrix_mul_composition _ _ _ fun i hi => growth_bound_structure.product_degree_bound_polynomial_basis_filtration_scaling_3 hq.splits_as_degree_bound (growth_bound_structure.monomial_degree_lt_polynomial_basis_filtration_scaling hi) le_rfl, LinearMap.mulLeft_mul]
    show (a (n + m + 1)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations ((C α * X + C β) * q) n (n + m + 1)) = a n
    rw [hmul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, ha _ _ _ h, ih]

theorem product_in_filter (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    growth_bound_structure.fin_enum_to_poly_ring (1 + ∑ v, j v) (∏ v, matrix_row_to_poly (D.g v) 0 ^ j v) w ∈ (D.atom_collection (1 + ∑ v, j v)).1 := by
  unfold matrix_step_function_data_structure.atom_collection
  refine finite_strict_complete_distance.mem_iInf_submodule_iff_matroid_filtration_valuation.2 fun v => ?_
  have hS := Finset.add_sum_erase Finset.univ j (Finset.mem_univ v)
  rw [← Finset.mul_prod_erase Finset.univ (fun u => matrix_row_to_poly (D.g u) 0 ^ j u) (Finset.mem_univ v)]
  refine growth_bound_structure.shifted_eval_in_submodule (D.det v) (fun i : ℕ => (D.z v).step (D.R v - i)) (fun r hr => ?_) (growth_bound_structure.natDegree_lt_imp_degree_lt ?_)
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 ((D.z v).anti (by gcongr)) (hw v)
  · calc _ ≤ ∑ u ∈ Finset.univ.erase v, j u :=
          (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun u _ => growth_bound_structure.matrix_entry_polynomial_power_degree_bound _ _ _)
      _ < _ := by omega

variable [Infinite K]

theorem exists_nonvanishing_pair : ∃ p, D.bounded_prime_predicate p := by
  classical
  have kernel_nonzero : ∀ v, matrix_row_to_poly (D.g v) 0 ≠ 0 := fun v h => g_pair_nonzero D v <| by
    simpa [matrix_row_to_poly, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (∏ v, matrix_row_to_poly (D.g v) 0).roots.toFinset
  simp [matrix_row_to_poly, eval_prod, Finset.prod_eq_zero_iff] at hs kernel_nonzero
  exact ⟨(s, 1), by simp, fun v => by simpa [matrix_step_function_data_structure.linear_combination_of_evaluations] using hs kernel_nonzero v⟩

theorem at_zero_is_bot : D.make_bound_element 0 = integral_element_structure.const ⊥ :=
  integral_element_structure.ext <| funext fun e => (D.diag_zero_eq_bot e).trans (integral_element_structure.const_bot_eval_is_bot e).symm

theorem large_is_top {e : ℕ} (he : 2 * D.is_real_vector < e) : D.make_bound_element e = integral_element_structure.const ⊤ :=
  integral_element_structure.ext <| funext fun e' => (D.diag_eq_top_when_large he e').trans (integral_element_structure.const_top_eval e').symm

theorem monotone_filtration_step_bounds_pairings {e e' : ℕ} (h : e ≤ e') : D.make_bound_element e ≤ D.make_bound_element e' :=
  integral_element_structure.le_iff_forall_b_le.2 fun n => D.submodule_monotone h n

theorem filtration_meet_bound (𝔟 : integral_element_structure M) (e : ℕ) : finite_strict_complete_distance.theta_log_map (M := M) (𝔟.b (e + 1) ⊓ D.atom_collection (e + 1)) ≤
    finite_strict_complete_distance.theta_log_map (M := M) (𝔟.b e ⊓ D.atom_collection e) + (𝔟.good_map_inter (D.make_bound_element (e + 1))).rank_in_subset := by
  obtain ⟨p, hp⟩ := exists_nonvanishing_pair D
  have hq : ((-p.1, -p.2) : K × K) ≠ 0 := neg_ne_zero.2 hp.1
  have hoff : D.bounded_prime_predicate (-((-p.1, -p.2) : K × K).1, -((-p.1, -p.2) : K × K).2) := by simpa using hp
  have key := linear_product_factorization_valuations.decomposition_linear_product_factorization_valuations (M := M) hq (𝔟.b (e + 1) ⊓ D.atom_collection (e + 1))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, 𝔟.sat _ _ _ (linear_product_factorization_valuations.swap_neg_nonzero hq), D.distance_increment_step_pair hoff] at key
  have last_component_5 : _ ≤ (𝔟.good_map_inter (D.make_bound_element (e + 1))).box_sum_over_finite_set (-p.1, -p.2) :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (inf_le_inf_left _ (D.single_lower_le_upper_bound le_rfl))).trans (le_iSup_of_le (e + 1) le_rfl)
  linarith [(finite_strict_complete_distance.rank_monotone_in_naturals last_component_5).trans_eq (integral_element_structure.norm_of_eq_step_size _ hq)]

theorem filtration_meet_sum_bound (𝔟 : integral_element_structure M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : finite_strict_complete_distance.theta_log_map (M := M) (𝔟.b e ⊓ D.atom_collection e) ≤
    ∑ j ∈ Finset.range e, finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set p ⊓ (D.make_bound_element (j + 1)).box_sum_over_finite_set p) := by
  induction e with
  | zero => exact (linear_product_factorization_valuations.size_zero_submodule_is_zero _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [filtration_meet_bound D 𝔟 n, integral_element_structure.meet_val_bound 𝔟 (D.make_bound_element (n + 1)) hp]

theorem step_meet_le_directional_filtration (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.make_bound_element (1 + ∑ v, j v)).box_sum_over_finite_set p := by
  have hF (s : Finset (Fin k)) :
      linear_product_factorization_valuations.poly_factorization_step_inductive (∏ v ∈ s, matrix_row_to_poly (D.g v) 0 ^ j v) (∑ v ∈ s, j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using linear_product_factorization_valuations.poly_factorization_step_inductive.one
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight, add_comm]
      exact (coeff_linear_poly_power (g_pair_nonzero D v) (j v)).mul ih
  intro x hx
  have h1 : (fun _ : Fin 1 => x ()) ∈ ((D.make_bound_element (1 + ∑ v, j v)).b 1).1 := by
    rw [← recurrence_shift_identity (D.make_bound_element _).sat (hF Finset.univ) 1, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
    convert matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (D.single_lower_le_upper_bound le_rfl)
      (product_in_filter D j (w := x ()) fun v => finite_strict_complete_distance.mem_iInf_submodule_iff_matroid_filtration_valuation.1 hx v) using 1
    · rfl
    funext r
    simp [mulVec_apply_x, poly_coeff_matrix_matrix_step_filtration_foundations, growth_bound_structure.fin_enum_to_poly_ring]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (le_iSup (fun n => ((D.make_bound_element (1 + ∑ v, j v)).b n).map (row_vector_from_pair p n)) 1) ⟨_, h1, ?_⟩
  funext u
  simp [mulVec_apply_x, row_vector_from_pair]

theorem step_inf_le_sum_step (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.prime_power_vanishing.box_sum_over_finite_set p).step (∑ v, a v) := by
  by_cases h_det_norm_lower_bound : ∃ v, (D.R v : ℤ) < ⌈a v⌉
  · obtain ⟨v, boolean_component_weight⟩ := h_det_norm_lower_bound
    refine (iInf_le _ v).trans ((le_of_le_of_eq ?_ (D.int v).2.2).trans bot_le)
    rw [(D.int v).1]
    exact (D.z v).anti (by exact_mod_cast boolean_component_weight)
  push Not at h_det_norm_lower_bound
  set j : Fin k → ℕ := fun v => ((D.R v : ℤ) - ⌈a v⌉).toNat
  have eval2_eq_upper_half : ∀ v, ((j v : ℕ) : ℤ) = (D.R v : ℤ) - ⌈a v⌉ := fun v => Int.toNat_of_nonneg (sub_nonneg.2 (h_det_norm_lower_bound v))
  have reduce_polynomial_identity_to_S : ∀ v, (D.z v).step (a v) = (D.z v).step (D.R v - j v) := fun v => by
    rw [(D.int v).1, show ⌈a v⌉ = (D.R v : ℤ) - j v by have := eval2_eq_upper_half v; omega]
    norm_cast
  have hceil : ⌈∑ v, a v⌉ ≤ ∑ v, ⌈a v⌉ := Int.ceil_le.2 (by push_cast; gcongr; apply Int.le_ceil)
  have hsum : ((∑ v, j v : ℕ) : ℤ) = D.is_real_vector - ∑ v, ⌈a v⌉ := by simp [matrix_step_function_data_structure.is_real_vector, eval2_eq_upper_half, Finset.sum_sub_distrib]
  have hidx : 1 + ∑ v, j v ≤ D.property_R_monotone_with_params (∑ v, a v) := by rw [matrix_step_function_data_structure.property_R_monotone_with_params]; omega
  rw [iInf_congr reduce_polynomial_identity_to_S, step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq]
  exact (step_meet_le_directional_filtration D j p).trans (integral_element_structure.monotone_in_height_filtration_winding_number_lattice (monotone_filtration_step_bounds_pairings D hidx) p)

end filtration_step_bounds_pairings
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
