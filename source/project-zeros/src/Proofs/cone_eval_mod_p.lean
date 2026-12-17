module
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_inner_product_bound
public import Proofs.transvection_scaled_matrix
import Proofs.filtration_complement_evaluation
import Proofs.finset_sum_pairing_identities
import Proofs.independent_family_props
import Proofs.convex_cone_partial_sums
import Proofs.stochastic_independence
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix finsupp_weight_graded_submodule scaled_matrix_cone_invariance

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

theorem block_triangular_unit_preserves_cone_count {a : mono_data r} (ha : all_satisfy_predicate n a) (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular OrderDual.toDual)
    (h_mem_filter : ∀ i, IsUnit (T i i)) {F : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => T *ᵥ F ω) = additive_combinatorics_sieve.Cone.cone_module_from_family S n a F := by
  have key : ∀ d : ℕ, additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => matrix_truncate_above_k T (r + 1 - d) *ᵥ F ω) =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n a F := by
    intro d
    induction d with
    | zero =>
      congr 1
      funext ω
      ext i
      rw [matrix_truncate_vec_mul, if_neg (by have := i.isLt; omega)]
    | succ d ih =>
      by_cases hd : r + 1 ≤ d
      · rwa [show r + 1 - (d + 1) = r + 1 - d by omega]
      set m : Fin (r + 1) := ⟨r - d, by omega⟩ with hm
      have alg_hom_result : (m : ℕ) = r - d := rfl
      have hY : uniform_random_variable fun ω => matrix_truncate_above_k T (r + 1 - d) *ᵥ F ω := unit_matrix_preserves_nonvanishing hF (truncated_matrix_det_is_unit hT h_mem_filter _)
      set Y : product_finite_type → Fin (r + 1) → ZMod (p ^ n) := fun ω => matrix_truncate_above_k T (r + 1 - d) *ᵥ F ω with h_y_def_4
      have h_diag_nonneg_2 : ∀ ω j, Y ω j = if r + 1 - d ≤ (j : ℕ) then (T *ᵥ F ω) j else F ω j :=
        fun ω j => matrix_truncate_vec_mul T _ (F ω) j
      set c : Fin (r + 1) → ZMod (p ^ n) := fun j => if (j : ℕ) < m then T m j else 0 with hc
      have preservation : c m = 0 := show (if (m : ℕ) < m then T m m else 0) = 0 from if_neg (lt_irrefl _)
      have h_nilpotent_3 : ∀ γ, c γ ≠ 0 → ∀ k, ∀ μ ∈ open_interval_one_to_p p, a m k μ ≤ a γ k μ := by
        intro γ hγ k μ hμ
        have h_card_sum_2 : (γ : ℕ) < m := by
          by_contra h
          exact hγ (show (if (γ : ℕ) < m then T m γ else 0) = 0 from if_neg h)
        exact monotone_degree_bound_matrix_determinant_and_truncation bilinear_form_add_left_pointwise_product_bilinear_shift (Fin.le_def.2 h_card_sum_2.le) k μ hμ
      have step := cone_invariance_under_column_update S ha m (h_mem_filter m).unit c preservation h_nilpotent_3 Finset.univ Y hY
      rw [← ih, ← step]
      congr 1
      funext ω
      ext i
      by_cases hi : i = m
      · rw [hi, Function.update_self, matrix_truncate_vec_mul, if_pos (by omega), IsUnit.unit_spec,
          h_diag_nonneg_2 ω m, if_neg (by omega)]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          preservation, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have index_bound : (j : ℕ) ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        rw [h_diag_nonneg_2 ω j]
        simp only [hc]
        rcases Nat.lt_or_gt_of_ne index_bound with h | h
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg (by omega), zero_mul, hT (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 h)), zero_mul]
      · have hiv : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi, matrix_truncate_vec_mul, h_diag_nonneg_2]
        split_ifs <;> first | rfl | omega
  have h0 : matrix_truncate_above_k T (r + 1 - (r + 1)) = T := by
    ext i j
    simp [matrix_truncate_above_k]
  simpa only [h0] using key (r + 1)

theorem block_triangular_id_preserves_cone_count {a : mono_data r} (ha : all_satisfy_predicate n a) (hra : nonincreasing_in_index p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular id)
    (h_mem_filter : ∀ i, IsUnit (T i i)) {F : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => T *ᵥ F ω) = additive_combinatorics_sieve.Cone.cone_module_from_family S n a F := by
  have h_mem_t_2 : uniform_random_variable fun ω => T *ᵥ F ω := unit_matrix_preserves_nonvanishing hF (det_unit_block_triangular_id hT h_mem_filter)
  have hT' : (T.submatrix Fin.rev Fin.rev).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : Fin.rev j < Fin.rev i :=
      Fin.rev_lt_iff.2 (by rw [Fin.rev_rev]; exact OrderDual.toDual_lt_toDual.1 hij)
    exact hT this
  have h := block_triangular_unit_preserves_cone_count S (a := a ∘ Fin.rev) (fun i => ha _) (reverse_implies hra) hT' (fun i => h_mem_filter _)
    (reverse_preserves_nonvanishing hF)
  rw [cone_reindex_invariance S ha h_mem_t_2, cone_reindex_invariance S ha hF, ← h]
  congr 1
  funext ω
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Equiv.sum_comp Fin.revPerm fun j => T (Fin.rev i) j * F ω j).symm

variable {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

private theorem existence_of_unit_matrix_for_distinct_residues {y a : mono_data r} (hy : all_satisfy_predicate n y) (ha : all_satisfy_predicate n a) (hfy : modulus_growth_condition_sieve_constructions p y)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {u v : option_int_type} (huv : option_int_type.mk_word p u ≠ option_int_type.mk_word p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      cone_family_by_option_int S n y Z v = additive_combinatorics_sieve.Cone.cone_module_from_family S n y (fun ω => C *ᵥ Z ω) ∧
      cone_family_by_option_int S n a Z u = additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) (fun ω => C *ᵥ Z ω) := by
  rcases v with _ | v <;> rcases u with _ | u
  · exact absurd rfl huv
  · obtain ⟨T₂, h1, iterated_tower_bounds_2, t2_right_inverse⟩ := left_inverse_triangular r (u : ZMod (p ^ n))
    have h_det_is_unit_2 := elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds (u : ZMod (p ^ n))
    refine ⟨(binomial_lower_triangular_matrix r (u : ZMod (p ^ n))).submatrix Fin.rev id,
      reversed_matrix_det_is_unit _ (by rw [elementary_matrix_det_eq_one]; exact isUnit_one), ?_, ?_⟩
    · show additive_combinatorics_sieve.Cone.cone_module_from_family S n (y ∘ Fin.rev) Z = _
      have e1 : additive_combinatorics_sieve.Cone.cone_module_from_family S n (y ∘ Fin.rev) Z =
          additive_combinatorics_sieve.Cone.cone_module_from_family S n (y ∘ Fin.rev) (fun ω => binomial_power_matrix (u : ZMod (p ^ n)) (Z ω)) := by
        conv_lhs => rw [show Z = fun ω => T₂ *ᵥ binomial_power_matrix (u : ZMod (p ^ n)) (Z ω) from
          funext fun ω => by simp only [binomial_power_matrix, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
        exact block_triangular_id_preserves_cone_count S (a := y ∘ Fin.rev) (fun i => hy _) (reverse_preserves_property hfy) iterated_tower_bounds_2 t2_right_inverse h_det_is_unit_2
      have h_eval_pair : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun i => by simp
      rw [e1, cone_reindex_invariance S (a := y ∘ Fin.rev) (fun i => hy _) h_det_is_unit_2, h_eval_pair]
      rfl
    · show additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => binomial_power_matrix (u : ZMod (p ^ n)) (Z ω)) = _
      rw [cone_reindex_invariance S ha h_det_is_unit_2]
      rfl
  · obtain ⟨T₂, h1, iterated_tower_bounds_2, t2_right_inverse⟩ := left_inverse_triangular r (v : ZMod (p ^ n))
    refine ⟨binomial_lower_triangular_matrix r (v : ZMod (p ^ n)), by rw [elementary_matrix_det_eq_one]; exact isUnit_one, rfl, ?_⟩
    show additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) Z = _
    conv_lhs => rw [show Z = fun ω => T₂ *ᵥ (binomial_lower_triangular_matrix r (v : ZMod (p ^ n)) *ᵥ Z ω) from
      funext fun ω => by rw [Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
    exact block_triangular_id_preserves_cone_count S (a := a ∘ Fin.rev) (fun i => ha _) (reverse_preserves_property bilinear_form_add_left_pointwise_product_bilinear_shift) iterated_tower_bounds_2 t2_right_inverse (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)
  · have kernel_nonzero_2 : ((u : ℤ) : ZMod p) ≠ (v : ZMod p) := fun h => huv (by simp only [option_int_type.mk_word, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, analytic_approx, h_t2_bound, iterated_tower_bounds_2, t2_right_inverse⟩ :=
      lu_decomposition r (u : ZMod (p ^ n)) (v : ZMod (p ^ n)) (distinct_zmod_diff_is_unit kernel_nonzero_2)
    have h_param_14 : uniform_random_variable fun ω => C *ᵥ Z ω := unit_matrix_preserves_nonvanishing one_point_weighted_sum_probabilistic_independence_bounds hC
    refine ⟨C, hC, ?_, ?_⟩
    · show additive_combinatorics_sieve.Cone.cone_module_from_family S n y (fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω)) = _
      simp only [binomial_power_matrix, h1, ← Matrix.mulVec_mulVec]
      exact block_triangular_unit_preserves_cone_count S hy hfy analytic_approx h_t2_bound h_param_14
    · show additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => binomial_power_matrix (u : ZMod (p ^ n)) (Z ω)) = _
      rw [cone_reindex_invariance S ha (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)]
      have e : (fun ω => binomial_power_matrix (u : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
        funext ω
        rw [Matrix.mulVec_mulVec, ← h2]
        rfl
      rw [e]
      exact block_triangular_id_preserves_cone_count S (a := a ∘ Fin.rev) (fun i => ha _) (reverse_preserves_property bilinear_form_add_left_pointwise_product_bilinear_shift) iterated_tower_bounds_2 t2_right_inverse h_param_14

theorem cone_eval_mod_p_invariance {a : mono_data r} (ha : all_satisfy_predicate n a) (hia : nondecreasing_with_shifted_j p a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {v v' : ℤ}
    (boolean_component_weight : (v : ZMod p) = v') : cone_with_integer_shift S n a Z v = cone_with_integer_shift S n a Z v' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 boolean_component_weight
  have hQ := induction_principle_cone_evaluation_bounds_3 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ∀ G : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable G →
        additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => scaled_matrix_entry_map M *ᵥ G ω) = additive_combinatorics_sieve.Cone.cone_module_from_family S n a G)
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j,
      fun G _ => by simp only [scaled_map_of_identity, Matrix.one_mulVec]⟩
    (fun M i y hM => scale_step_eq_div S ha hia M i y hM) (k : ZMod (p ^ n))
  have h := hQ.2.2 _ (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds (v : ZMod (p ^ n)))
  rw [scaled_map_of_diagonal] at h
  have hx : (p : ZMod (p ^ n)) * k + v = v' := by
    have : (v' : ℤ) = p * k + v := by linarith
    rw [this]
    push_cast
    ring
  unfold cone_with_integer_shift
  rw [← h]
  congr 1
  funext ω
  simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, hx]

theorem cone_eval_constant_poly {a : mono_data r} (ha : all_satisfy_predicate n a) (hc : ∀ i, a i = a 0) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) :
    cone_family_by_option_int S n a Z v = additive_combinatorics_sieve.Cone.cone_module_from_family S n a Z := by
  cases v with
  | none =>
    show additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) Z = _
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [hc (Fin.rev i), hc i]
  | some v =>
    show additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => binomial_lower_triangular_matrix r (v : ZMod (p ^ n)) *ᵥ Z ω) = _
    exact block_triangular_id_preserves_cone_count S ha (fun i j μ _ => by rw [hc i.castSucc, hc i.succ]) (block_triangular_unit_diagonal r _).1
      (fun i => by rw [(block_triangular_unit_diagonal r _).2 i]; exact isUnit_one) one_point_weighted_sum_probabilistic_independence_bounds

theorem cross_eval_distinct_mod_p {y a : mono_data r} (hy : all_satisfy_predicate n y) (ha : all_satisfy_predicate n a) (hfy : modulus_growth_condition_sieve_constructions p y)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {u v : option_int_type} (huv : option_int_type.mk_word p u ≠ option_int_type.mk_word p v) :
    inner_product_form (cone_family_by_option_int S n y Z v) (cone_family_by_option_int S n a Z u) = cone_pairing_sum_reversed p n y a := by
  obtain ⟨C, hC, h1, h2⟩ := existence_of_unit_matrix_for_distinct_residues S hy ha hfy bilinear_form_add_left_pointwise_product_bilinear_shift one_point_weighted_sum_probabilistic_independence_bounds huv
  rw [h1, h2]
  exact additive_combinatorics_sieve.Cone.transform_inner_product_formula S (B := a ∘ Fin.rev) hy (fun i => ha _) (unit_matrix_preserves_nonvanishing one_point_weighted_sum_probabilistic_independence_bounds hC)

theorem sum_cone_evals_via_matrix {y a : mono_data r} (hy : all_satisfy_predicate n y) (ha : all_satisfy_predicate n a) (hfy : modulus_growth_condition_sieve_constructions p y)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {u v : option_int_type} (huv : option_int_type.mk_word p u ≠ option_int_type.mk_word p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      cone_family_by_option_int S n y Z v ⊞₂ cone_family_by_option_int S n a Z u = additive_combinatorics_sieve.Cone.cone_module_from_family S n (y + a ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
  obtain ⟨C, hC, h1, h2⟩ := existence_of_unit_matrix_for_distinct_residues S hy ha hfy bilinear_form_add_left_pointwise_product_bilinear_shift one_point_weighted_sum_probabilistic_independence_bounds huv
  refine ⟨C, hC, ?_⟩
  rw [h1, h2]
  exact (additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S (B := a ∘ Fin.rev) hy (fun i => ha _) (unit_matrix_preserves_nonvanishing one_point_weighted_sum_probabilistic_independence_bounds hC)).symm

theorem cone_eval_integer_shift_trivial {y : mono_data r} (hy : all_satisfy_predicate n y) (hhy : nonincreasing_in_index p y) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (s : ℤ) :
    cone_with_integer_shift S n y Z s = cone_with_integer_shift S n y Z 0 := by
  unfold cone_with_integer_shift
  have h0 : (fun ω => binomial_power_matrix ((0 : ℤ) : ZMod (p ^ n)) (Z ω)) = Z := by
    funext ω
    simp [binomial_power_matrix, at_zero_is_one]
  rw [h0]
  exact block_triangular_id_preserves_cone_count S hy hhy (block_triangular_unit_diagonal r _).1 (fun i => by rw [(block_triangular_unit_diagonal r _).2 i]; exact isUnit_one) one_point_weighted_sum_probabilistic_independence_bounds

theorem cross_eval_same_residue {y a : mono_data r} (hy : all_satisfy_predicate n y) (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) :
    inner_product_form (cone_family_by_option_int S n y Z v) (cone_family_by_option_int S n a Z v) = cone_pairing_sum p n y a := by
  cases v with
  | none =>
    show inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n (y ∘ Fin.rev) Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) Z) = _
    rw [additive_combinatorics_sieve.Cone.transform_inner_product_formula S (A := y ∘ Fin.rev) (B := a ∘ Fin.rev) (fun i => hy _) (fun i => ha _) one_point_weighted_sum_probabilistic_independence_bounds]
    exact Equiv.sum_comp Fin.revPerm fun i => additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (y i) (a i)
  | some v => exact additive_combinatorics_sieve.Cone.transform_inner_product_formula S hy ha (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)

theorem cone_eval_additive {a b : mono_data r} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) :
    cone_family_by_option_int S n (a + b) Z v = cone_family_by_option_int S n a Z v ⊞₂ cone_family_by_option_int S n b Z v := by
  cases v with
  | none => exact additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S (A := a ∘ Fin.rev) (B := b ∘ Fin.rev) (fun i => ha _) (fun i => hb _) one_point_weighted_sum_probabilistic_independence_bounds
  | some v => exact additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S ha hb (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)

theorem linear_in_first_arg {a : mono_data r} (ha : all_satisfy_predicate n a) (t : ℝ≥0) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) :
    cone_family_by_option_int S n (t • a) Z v = t • cone_family_by_option_int S n a Z v := by
  cases v with
  | none => exact additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S (A := a ∘ Fin.rev) (fun i => ha _) t one_point_weighted_sum_probabilistic_independence_bounds
  | some v => exact additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S ha t (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)

theorem cone_eval_is_nonneg {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) : stabilizer_of_coloring Z (cone_family_by_option_int S n a Z v) := by
  cases v with
  | none => exact additive_combinatorics_sieve.Cone.transform_output_property S (A := a ∘ Fin.rev) (fun i => ha _) one_point_weighted_sum_probabilistic_independence_bounds
  | some v =>
    exact (additive_combinatorics_sieve.Cone.transform_output_property S ha (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds (v : ZMod (p ^ n)))).mono
      (renaming_stabilizer_and_projections.loc_composed_measurable (binomial_power_matrix (v : ZMod (p ^ n))) Z)

theorem cone_eval_is_integral {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) : is_nonpositive_on_special_set (cone_family_by_option_int S n a Z v) := by
  cases v with
  | none => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S (A := a ∘ Fin.rev) fun i => ha _).apply_satisfies Z one_point_weighted_sum_probabilistic_independence_bounds
  | some v => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).apply_satisfies _ (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)

theorem cone_eval_pairing_nonneg {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) :
    0 ≤ inner_product_form (cone_family_by_option_int S n a Z v) u := by
  cases v with
  | none => exact cone_value_nonneg S (A := a ∘ Fin.rev) (fun i => ha _) one_point_weighted_sum_probabilistic_independence_bounds hu
  | some v => exact cone_value_nonneg S ha (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _) hu

theorem cone_eval_pairing_lower_bound {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) (B : partition_block) :
    -cone_self_pairing_sum p n a ≤ inner_product_form (cone_family_by_option_int S n a Z v) (B.tag_negate W) := by
  cases v with
  | none =>
    have h := additive_combinatorics_sieve.Cone.cone_lower_bound_cone_evaluation_decomposition_3 S (A := a ∘ Fin.rev) (fun i => ha _) one_point_weighted_sum_probabilistic_independence_bounds B
    have hm : ∑ α, additive_combinatorics_sieve.Cone.top_val p n ((a ∘ Fin.rev) α) = cone_self_pairing_sum p n a :=
      Equiv.sum_comp Fin.revPerm fun i => additive_combinatorics_sieve.Cone.top_val p n (a i)
    rw [hm] at h
    exact h
  | some v => exact additive_combinatorics_sieve.Cone.cone_lower_bound_cone_evaluation_decomposition_3 S ha (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _) B

theorem cone_eval_integer_action {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {g : equiv_relabeling_as_monodromy_matrix} {v : ℤ}
    (hg : loc_action g Z = fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω)) (s : ℤ) :
    g • cone_with_integer_shift S n a Z s = cone_with_integer_shift S n a Z (s + v) := by
  unfold cone_with_integer_shift
  rw [(additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).eqv g _ (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)]
  congr 1
  funext ω
  show binomial_power_matrix (s : ZMod (p ^ n)) (loc_action g Z ω) = _
  simp only [hg, binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, Int.cast_add]

end spectral_character_approximation.cone_evaluation_bounds
