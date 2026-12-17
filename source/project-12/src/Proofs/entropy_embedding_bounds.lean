module

public import Proofs.entropy_multilinear_bounds
public import Proofs.weighted_cut_and_ceil_exp

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

noncomputable def euclidean_single_signed (l : augmented_label) : euclidean_plane := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace approximation_error_bounds

variable {m : ℕ}

def signed_bool_map (m : ℕ) (e b : Bool) : data_structure_valuation_approximation_graph m := corner_pair m (!b) (e != b)

def u_idempotent (m : ℕ) (A : Type) [DecidableEq A] : (data_structure_valuation_approximation_graph m → Bool → A) → ℚ := edge_indicator (signed_bool_map m) fun _ => A

def entropy_two_type (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (data_structure_valuation_approximation_graph m → (weighted_family (2 * m) → A) × (Bool → B)) → ℚ :=
  add_params (push inverse_index_map (proportional_locus_family (2 * m) A)) (u_idempotent m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem entropy_evaluation_formula [Nonempty A] (F : valuation_class_entropy_decomposition_determinant_2 (data_structure_valuation_approximation_graph m)) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (u_idempotent m A) id) = corner_pair_distance_sum F.d * Real.log (Fintype.card A) := by
  rw [u_idempotent, F.edge_indicator]
  simp only [Fintype.sum_bool, signed_bool_map, corner_pair_distance_sum, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem entropy_bound_two_by_grid [Nonempty A] {g : ℕ} (F : valuation_class_entropy_decomposition_determinant_2 P) (y : weighted_family g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (proportional_locus_family g A) y) := by
  rw [← F.edge_indicator (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : weighted_family g)) (fun _ => A) y]
  refine F.project_x (approximation_data_structure_inner_product_convergence.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [edge_indicator, proportional_locus_family, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem adjacent_pair_distance_two (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (pair_to_l2_point (inverse_index_map (i, false, j))) (pair_to_l2_point (inverse_index_map (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [pair_to_l2_point, inverse_index_map, Real.dist_eq] <;> field_simp <;> ring

theorem diagonal_pair_distance_four_sqrt2 (hm : 0 < m) (a b : Bool) :
    dist (pair_to_l2_point (corner_pair m a b)) (pair_to_l2_point (corner_pair m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [pair_to_l2_point, corner_pair, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem combined_entropy_lower_bound [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.reindex_T pair_to_l2_point).val (mk_valuation_data_entropy_decomposition_determinant (entropy_two_type m A B) id) := by
  have h1 : proportional_locus_family (2 * m) A ≠ 0 := fun h => by
    simpa [proportional_locus_family] using congrFun h fun _ => Classical.arbitrary A
  have h2 : u_idempotent m B ≠ 0 := fun h => by
    simpa [u_idempotent, edge_indicator] using congrFun h fun _ _ => Classical.arbitrary B
  rw [entropy_two_type, valuation_class_entropy_decomposition_determinant_2.mul _ _ _ _ (push_nonzero h1 _) h2, entropy_evaluation_formula, valuation_class_entropy_decomposition_determinant_2.push']
  refine add_le_add (le_trans (le_of_eq ?_) (entropy_bound_two_by_grid _ _)) (le_of_eq ?_)
  · simp only [valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2, Function.comp, id, adjacent_pair_distance_two hm]
    simp
    ring
  · have h3 := diagonal_pair_distance_four_sqrt2 hm true true
    have h4 := diagonal_pair_distance_four_sqrt2 hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [corner_pair_distance_sum, valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem stochastic_process_integral_existence [Nonempty Q] (D : (augmented_label → Q) → ℚ) : ∃ D' : (augmented_label → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : valuation_class_entropy_decomposition_determinant_2 P) (y : augmented_label → P), F.val (mk_valuation_data_entropy_decomposition_determinant D' y) = F.val (mk_valuation_data_entropy_decomposition_determinant D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.nonneg_s _)
    have h := F.project_x (S := fun _ : augmented_label → Q => 1) (T := constant_on_finset_indicator (A := Unit) univ)
      (approximation_data_structure_inner_product_convergence.sub' (fun _ _ => ()) fun _ => by simp [constant_on_finset_indicator]) y
    simpa [F.stdBasis_x] using h
  · obtain ⟨q, hq, hint⟩ := exists_positive_scalar_integral D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def canonical_chain (m : ℕ) (D : (augmented_label → Q) → ℚ) : (data_structure_valuation_approximation_graph m → Σ _ : dense_embedding_data (2 * m), augmented_label → Q) → ℚ :=
  singletons_iInf (X := fun (_ : dense_embedding_data (2 * m)) (_ : data_structure_valuation_approximation_graph m) => augmented_label → Q) fun α => push (target α) D

theorem lift_preserves_integrality {D : (augmented_label → Q) → ℚ} (h : Integral D) : Integral (canonical_chain m D) :=
  Integral.singletons_iInf fun _ => h.push _

theorem lift_preserves_nonzero (hm : 0 < m) {D : (augmented_label → Q) → ℚ} (h : D ≠ 0) : canonical_chain m D ≠ 0 :=
  (integer_representable.le_of_component_le _ fun _ => ⟨0, by omega⟩).project_x.ne_zero_of_equiv (push_nonzero h _)

theorem lift_val_dominates_target_val (F : valuation_class_entropy_decomposition_determinant_2 (data_structure_valuation_approximation_graph m)) (D : (augmented_label → Q) → ℚ) (α : dense_embedding_data (2 * m)) :
    F.val (mk_valuation_data_entropy_decomposition_determinant D (target α)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (canonical_chain m D) id) := by
  refine le_trans (le_of_eq ?_) (F.val_le_val_product_component _ id α)
  rw [F.push']
  rfl

theorem target_formula (hm : 0 < m) (α : dense_embedding_data (2 * m)) (l : augmented_label) :
    pair_to_l2_point (target α l) = euclidean_single_signed l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [pair_to_l2_point, target, euclidean_single_signed] <;> field_simp <;> ring
  · simp [pair_to_l2_point, target, euclidean_single_signed, h]
    field_simp
    ring

end

def valid_edge_pairs_finset (m : ℕ) : Finset (data_structure_valuation_approximation_graph m × data_structure_valuation_approximation_graph m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (corner_pair m a b, corner_pair m (!a) (!b))}

noncomputable def edge_pair_distance (e : data_structure_valuation_approximation_graph m × data_structure_valuation_approximation_graph m) : ℝ := dist (pair_to_l2_point e.1) (pair_to_l2_point e.2)

theorem edge_distances_positive (hm : 0 < m) : ∀ e ∈ valid_edge_pairs_finset m, 0 < edge_pair_distance e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : euclidean_plane => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem edge_pairs_nonempty (hm : 0 < m) : (valid_edge_pairs_finset m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [corner_pair] at this
    omega

theorem lipschitz_scaling_gives_valid_function (F : valuation_class_entropy_decomposition_determinant_2 (data_structure_valuation_approximation_graph m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ valid_edge_pairs_finset m, F.d e.1 e.2 ≤ s * edge_pair_distance e) :
    metric_lower_bound_property (F.loc_scale s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [valuation_class_entropy_decomposition_determinant_2.scaling_d, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.d_self_eq_zero, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem main_bound_with_constant_c (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (augmented_label → Q) → ℚ),
      (F.reindex_T pair_to_l2_point).val (mk_valuation_data_entropy_decomposition_determinant (canonical_chain m D) id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant D euclidean_single_signed) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.reindex_T pair_to_l2_point).val (mk_valuation_data_entropy_decomposition_determinant (lift_monotone_x (valid_edge_pairs_finset m) edge_pair_distance u) id) ≤ u + c := by
  set G : ℝ := ∑ v : data_structure_valuation_approximation_graph m, dist (pair_to_l2_point (0 : data_structure_valuation_approximation_graph m)) (pair_to_l2_point v)
  set L : ℝ := ∑ e : data_structure_valuation_approximation_graph m × data_structure_valuation_approximation_graph m, edge_pair_distance e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (dense_embedding_data (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(valid_edge_pairs_finset m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (dense_embedding_data (2 * m))) + (L + G * Real.log #(valid_edge_pairs_finset m)), fun F => ?_⟩
  have hg : (F.reindex_T pair_to_l2_point).g (id : data_structure_valuation_approximation_graph m → data_structure_valuation_approximation_graph m) ≤ G := by
    simpa [F.dist_eq_2] using (F.reindex_T pair_to_l2_point).g_le_sum_d (id : data_structure_valuation_approximation_graph m → data_structure_valuation_approximation_graph m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.reindex_T pair_to_l2_point).sub_elimination_bound _ id (F.nonneg_s (mk_valuation_data_entropy_decomposition_determinant D euclidean_single_signed)) fun α => le_of_eq ?_).trans ?_
    · rw [valuation_class_entropy_decomposition_determinant_2.push', valuation_class_entropy_decomposition_determinant_2.map_val_valuation,
        ← F.flat_val_invariant_under_constant_shift (mk_valuation_data_entropy_decomposition_determinant D euclidean_single_signed) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => target_formula hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.reindex_T pair_to_l2_point).flow_upper_bound_via_weighted_cut hu hL fun e he => ⟨edge_distances_positive hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := edge_pair_distance) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end approximation_error_bounds

end entropy_decomposition_determinant
