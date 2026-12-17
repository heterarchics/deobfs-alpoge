module

public import Proofs.valuation_asymptotic_bounds
public import Proofs.weighted_cut_function

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

noncomputable def euclidean_single_signed (l : augmented_label) : grid_pair := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace approximation_error_bounds

variable {m : ℕ}

def signed_bool_map (m : ℕ) (e b : Bool) : Parameters m := corner_pair m (!b) (e != b)

def sup_of_scaled_elements (m : ℕ) (A : Type) [DecidableEq A] : (Parameters m → Bool → A) → ℚ :=
  edge_indicator (signed_bool_map m) fun _ => A

def evaluated_atom (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] :
    (Parameters m → (weighted_family (2 * m) → A) × (Bool → B)) → ℚ :=
  proj_second_component (push inverse_index_map (tensor_balance_indicator_extended (2 * m) A)) (sup_of_scaled_elements m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem single_type_metric_identity_embedding_value [Nonempty A] (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) :
    F.val (approx_of_leq_R (sup_of_scaled_elements m A) id) = corner_pair_distance_sum F.d * Real.log (Fintype.card A) := by
  simp [sup_of_scaled_elements, F.edge_indicator, Fintype.sum_bool, signed_bool_map, corner_pair_distance_sum, add_mul]

theorem two_type_metric_lower_bound [Nonempty A] {g : ℕ} (F : valuation_class_entropy_decomposition_determinant_3 P) (y : weighted_family g → P) :
    ∑ e : Fin 2 × Fin g,
        F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (approx_of_leq_R (tensor_balance_indicator_extended g A) y) := by
  have h :=
    F.edge_indicator (fun (e : Fin 2 × Fin g) (b : Bool) => ((e.1, b, e.2) : weighted_family g)) (fun _ => A) y
  exact h.symm.trans_le <| F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun (v : weighted_family g) x => x (v.1, v.2.2)) fun x =>
    if_congr ⟨fun h i j => (h (i, j)).symm, fun h (e : Fin 2 × Fin g) => (h e.1 e.2).symm⟩
      rfl rfl) y

theorem boolean_pair_distance_two (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (pair_to_l2_point (inverse_index_map (i, false, j))) (pair_to_l2_point (inverse_index_map (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, pair_to_l2_point, inverse_index_map, Real.dist_eq] <;> field_simp <;> norm_num

theorem diagonal_flip_distance (hm : 0 < m) (a b : Bool) :
    dist (pair_to_l2_point (corner_pair m a b)) (pair_to_l2_point (corner_pair m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases a <;> cases b <;> simp [Fin.sum_univ_two, pair_to_l2_point, corner_pair, Real.dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

theorem two_type_metric_lower_bound_combined [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.preimage_2 pair_to_l2_point).val (approx_of_leq_R (evaluated_atom m A B) id) := by
  have hl : tensor_balance_indicator_extended (2 * m) A ≠ 0 := fun h => by
    simpa [tensor_balance_indicator_extended] using congrFun h fun _ => Classical.arbitrary A
  have hd : sup_of_scaled_elements m B ≠ 0 := fun h => by
    simpa [sup_of_scaled_elements, edge_indicator] using congrFun h fun _ _ => Classical.arbitrary B
  rw [evaluated_atom, (F.preimage_2 pair_to_l2_point).mul _ _ _ (push_nonzero_2 hl inverse_index_map) hd, valuation_class_entropy_decomposition_determinant_3.push', single_type_metric_identity_embedding_value]
  refine add_le_add ((le_of_eq ?_).trans (two_type_metric_lower_bound _ _)) (le_of_eq ?_)
  · simp [F.dist_eq_3, boolean_pair_distance_two hm]
    ring
  · have h1 := diagonal_flip_distance hm true true
    have h2 := diagonal_flip_distance hm true false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    simp only [corner_pair_distance_sum, valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp, F.dist_eq_3, h1, h2]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem integral_diagonal_preservation [Nonempty Q] (D : (augmented_label → Q) → ℚ) :
    ∃ D' : (augmented_label → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : valuation_class_entropy_decomposition_determinant_3 P) (y : augmented_label → P), F.val (approx_of_leq_R D' y) = F.val (approx_of_leq_R D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩,
      fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q, fun P F y => ?_⟩
    rw [F.zero]
    refine le_antisymm ?_ (F.s_nonneg _)
    have := F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (S := (fun _ => 1 : (augmented_label → Q) → ℚ))
      (T := of_finset_x (A := Unit) (univ : Finset augmented_label)) (fun _ _ => ()) fun x => by simp [of_finset_x]) y
    rw [F.lift_mul_invariance] at this
    simpa using this
  · obtain ⟨q, hq, hi⟩ := exists_positive_scalar_integral D
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    exact ⟨_, hi, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def tensor_step_sup (m : ℕ) (D : (augmented_label → Q) → ℚ) : (Parameters m → Σ _ : dense_embedding_data (2 * m), augmented_label → Q) → ℚ :=
  singletons_iInf (X := fun (_ : dense_embedding_data (2 * m)) (_ : Parameters m) => augmented_label → Q) fun α => push (target α) D

theorem integral_preserved_under_scaling {D : (augmented_label → Q) → ℚ} (h : Integral D) : Integral (tensor_step_sup m D) := by
  exact Integral.singletons_iInf fun α => h.push (target α)

theorem integral_nonzero_under_scaling (hm : 0 < m) {D : (augmented_label → Q) → ℚ} (h : D ≠ 0) : tensor_step_sup m D ≠ 0 := by
  have α : dense_embedding_data (2 * m) := fun _ => ⟨0, by omega⟩
  exact (integer_factorizable.le_of_component_le _ α).lift_zmod_equidistribution_approximation.equiv_nonzero_T (push_nonzero_2 h _)

theorem metric_value_bound_under_scaling (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) (D : (augmented_label → Q) → ℚ) (α : dense_embedding_data (2 * m)) :
    F.val (approx_of_leq_R D (target α)) ≤ F.val (approx_of_leq_R (tensor_step_sup m D) id) := by
  exact (F.push' _ _ _).symm.trans_le (F.individual_le_combined_valuation (fun α : dense_embedding_data (2 * m) => push (target α) D) id α)

theorem target_embedding_formula (hm : 0 < m) (α : dense_embedding_data (2 * m)) (l : augmented_label) :
    pair_to_l2_point (target α l) = euclidean_single_signed l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  rcases l with ⟨j, _ | _⟩ <;> ext i <;> by_cases hi : i = j <;>
    simp [pair_to_l2_point, target, euclidean_single_signed, hi, EuclideanSpace.single_apply] <;> field_simp <;> ring

end

def valid_edge_pairs_finset (m : ℕ) : Finset (Parameters m × Parameters m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (corner_pair m a b, corner_pair m (!a) (!b))}

noncomputable def edge_pair_distance (e : Parameters m × Parameters m) : ℝ := dist (pair_to_l2_point e.1) (pair_to_l2_point e.2)

theorem edge_weights_positive (hm : 0 < m) : ∀ e ∈ valid_edge_pairs_finset m, 0 < edge_pair_distance e := by
  intro e he
  simp only [valid_edge_pairs_finset, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine dist_pos.2 fun h => he.1 (funext fun i => Fin.ext ?_)
  have := congrArg (fun v : grid_pair => v i) h
  simp [pair_to_l2_point, hm.ne'] at this
  exact_mod_cast this

theorem relation_nonempty (hm : 0 < m) : (valid_edge_pairs_finset m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩), ?_⟩
  simp only [valid_edge_pairs_finset, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => by simpa [Fin.ext_iff] using congrFun h 0, fun a b h => ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  cases a <;> simp [corner_pair, Fin.ext_iff] at this <;> omega

theorem scaled_difference_bound_approximation_error_bounds_3 (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ valid_edge_pairs_finset m, F.d e.1 e.2 ≤ s * edge_pair_distance e) :
    metric_lower_bound_property (F.scaling s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [valuation_class_entropy_decomposition_determinant_3.smul_d_apply, inv_mul_le_iff₀ hs]
  by_cases he : p = q
  · subst he
    simp [F.distance_self_zero_cone_color_count]
  · exact h (p, q) (by simpa [valid_edge_pairs_finset, he] using hpq)

theorem sublinear_uniform_shift (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (augmented_label → Q) → ℚ),
      (F.preimage_2 pair_to_l2_point).val (approx_of_leq_R (tensor_step_sup m D) id) ≤ F.val (approx_of_leq_R D euclidean_single_signed) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.preimage_2 pair_to_l2_point).val (approx_of_leq_R (lift_is_valuation (valid_edge_pairs_finset m) edge_pair_distance u) id) ≤ u + c := by
  set K := ∑ v : Parameters m, dist (pair_to_l2_point (corner_pair m false false)) (pair_to_l2_point v)
  set L := ∑ e ∈ valid_edge_pairs_finset m, edge_pair_distance e
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => dist_nonneg
  have l_pos : 0 ≤ L := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hS := Real.log_natCast_nonneg (Fintype.card (dense_embedding_data (2 * m)))
  have hO := Real.log_natCast_nonneg (valid_edge_pairs_finset m).card
  refine ⟨K * Real.log (Fintype.card (dense_embedding_data (2 * m))) + L + K * Real.log (valid_edge_pairs_finset m).card,
    fun F => ?_⟩
  have hg : (F.preimage_2 pair_to_l2_point).g id ≤ K :=
    ((F.preimage_2 pair_to_l2_point).g_bounded_by_sum_of_distances id (corner_pair m false false)).trans (le_of_eq (by simp [F.dist_eq_3, K]))
  have h_k_prop := mul_nonneg hK0 hO
  have k_subset_s := mul_nonneg hK0 hS
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · have hα : ∀ α : dense_embedding_data (2 * m),
        (F.preimage_2 pair_to_l2_point).val (approx_of_leq_R (push (target α) D) id) ≤ F.val (approx_of_leq_R D euclidean_single_signed) := fun α => by
      rw [valuation_class_entropy_decomposition_determinant_3.push', valuation_class_entropy_decomposition_determinant_3.map_val_valuation]
      simp only [Function.comp_def, id_eq, target_embedding_formula hm]
      exact (F.flat_val_translation_invariant (approx_of_leq_R D euclidean_single_signed) _).le
    have h1 := (F.preimage_2 pair_to_l2_point).unit_submodule_bound _ id (F.s_nonneg (approx_of_leq_R D euclidean_single_signed)) hα
    have := mul_le_mul_of_nonneg_right hg hS
    rw [tensor_step_sup]
    linarith
  · have h2 := (F.preimage_2 pair_to_l2_point).val_upper_bound_log hu l_pos (E := valid_edge_pairs_finset m) (len := edge_pair_distance) fun e he =>
      ⟨edge_weights_positive hm e he, Finset.single_le_sum (f := edge_pair_distance) (fun _ _ => dist_nonneg) he,
        by simp [F.dist_eq_3, edge_pair_distance]⟩
    have := mul_le_mul_of_nonneg_right hg hO
    linarith

end approximation_error_bounds

end entropy_decomposition_determinant
