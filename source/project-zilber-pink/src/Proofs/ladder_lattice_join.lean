module

public import Proofs.matrix_approx_reindex

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data}

theorem card_sum_cubic_bound (l l' : lattice_data A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ l.m J + l'.m J)
    (sq_nonneg ((l.m J : ℝ) - l'.m J))]
theorem from_cols_exp_bound (l l' : lattice_data A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrix_bounded_by_entropy_decomposition_determinant (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.n_eventually_positive] with J h h' pos
  rintro k (i | i) <;> [refine (h k i).trans ?_; refine (h' k i).trans ?_] <;>
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp) pos.le)
theorem zero_from_cols_exp_bound (l l' : lattice_data A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrix_bounded_by_entropy_decomposition_determinant (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l'.norm
  refine ⟨c, hc.mono fun J h => ?_⟩
  rintro k (i | i)
  · simpa using (Real.exp_pos _).le
  · exact h k i
def pair_compat (l l' : lattice_data A σ) : lattice_data A σ :=
  of_exists_and_bound (fun J => finsum_is_O_of_each_is_O (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => good_closed_under_sum_type (l.word J) (l'.word J)) (card_sum_cubic_bound l l') (from_cols_exp_bound l l')

def fiber_submodule_join (l l' : lattice_data A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  finsum_is_O_of_each_is_O (l.S J) (l'.S J) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem sum_sub_mem_iff {l l' : lattice_data A σ} {J : ℕ} {x} : x ∈ (fiber_submodule_join l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      entropy_decomposition_determinant.multiplicative_action_instance A.M.W (l.t J) (x ∘ .inl) + entropy_decomposition_determinant.multiplicative_action_instance A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [fiber_submodule_join, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x, matrix_vec_mul_fromCols]
  exact Iff.rfl
theorem sum_sub_is_finite (l l' : lattice_data A σ) (J : ℕ) : A.sub_module_closure_inductive (fiber_submodule_join l l' J) := by
  exact good_closed_under_meet (good_closed_under_sum_type (l.word J) (l'.word J)) (good_closed_under_matrix_preimage _ bottom_submodule_is_good)
def meet_ladder (l l' : lattice_data A σ) : lattice_data A σ :=
  of_exists_and_bound (fiber_submodule_join l l') (fun J => Matrix.fromCols 0 (l'.t J)) (sum_sub_is_finite l l') (card_sum_cubic_bound l l')
    (zero_from_cols_exp_bound l l')

theorem left_le_meet (l l' : lattice_data A σ) : l ≤ pair_compat l l' := by
  refine le_iff_relation_upper_bound.2 ⟨fun _ => Matrix.fromRows (ite_choice ℚ id) 0, (bounded_of_permutation_matrix _).bounded_from_rows_lattice_data_construction bounded_zero_matrix,
    .of_forall fun J x hx => ?_⟩
  rw [matrix_toLin_fromRows, reindex_map_apply_eq_comp, graded_map_preserves_zero]
  exact ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨hx, zero_mem _⟩, by simp [matrix_vec_mul_fromCols]; exact map_zero _⟩
theorem right_le_meet (l l' : lattice_data A σ) : l' ≤ pair_compat l l' := by
  refine le_iff_relation_upper_bound.2 ⟨fun _ => Matrix.fromRows 0 (ite_choice ℚ id), bounded_zero_matrix.bounded_from_rows_lattice_data_construction (bounded_of_permutation_matrix _),
    .of_forall fun J x hx => ?_⟩
  rw [matrix_toLin_fromRows, reindex_map_apply_eq_comp, graded_map_preserves_zero]
  exact ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨zero_mem _, hx⟩, by simp [matrix_vec_mul_fromCols]; exact map_zero _⟩
theorem meet_le_left_lattice_data_construction (l l' : lattice_data A σ) : meet_ladder l l' ≤ l := by
  refine le_iff_relation_lower_bound.2 ⟨fun _ => -ite_choice ℚ Sum.inl, (bounded_of_permutation_matrix _).neg_2, .of_forall fun J x hx => ?_⟩
  obtain ⟨⟨h₁, -⟩, h₃⟩ := sum_sub_mem_iff.1 hx
  rw [action_neg_invariant, reindex_map_apply_eq_comp, matrix_vec_mul_fromCols, graded_map_preserves_zero, zero_add, map_neg]
  exact ⟨neg_mem h₁, eq_neg_of_add_eq_zero_right h₃⟩
theorem meet_le_right_lattice_data_construction (l l' : lattice_data A σ) : meet_ladder l l' ≤ l' := by
  refine le_iff_relation_lower_bound.2 ⟨fun _ => ite_choice ℚ Sum.inr, bounded_of_permutation_matrix _, .of_forall fun J x hx => ?_⟩
  rw [reindex_map_apply_eq_comp, matrix_vec_mul_fromCols, graded_map_preserves_zero, zero_add]
  exact ⟨(sum_sub_mem_iff.1 hx).1.2, rfl⟩

theorem is_below_scaled_zero.mono {l l' : lattice_data A σ} (h : l.is_below_scaled_zero) (le : l ≤ l') : l'.is_below_scaled_zero := by
  exact h.imp fun _ hφ => hφ.trans le
theorem top_satisfies_property_lattice_data_construction : (o : lattice_data A σ).is_below_scaled_zero := by
  exact ⟨0, by simpa using projection_zero_index o⟩
theorem monotone_in_param (l : lattice_data A σ) {ϑ threshold_val : ℝ} (h : ϑ ≤ threshold_val) : coprimality_of_Z_up ϑ l ≤ coprimality_of_Z_up threshold_val l := by
  simpa using (nonneg_shift_ge_identity _ (sub_nonneg.2 h) _).trans (shift_subadditive_bounds ϑ (threshold_val - ϑ) l).1
theorem is_below_scaled_zero.meet_ladder {l l' : lattice_data A σ} (h : l.is_below_scaled_zero) (h' : l'.is_below_scaled_zero) : (meet_ladder l l').is_below_scaled_zero := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, ev⟩ := neg_phi_bound_iff_relation.1 ((monotone_in_param o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', eval2_vanishing_specialized⟩ :=
    neg_phi_bound_iff_relation.1 ((monotone_in_param o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', neg_phi_bound_canonical_iff_relation.2
    ⟨fun J => Matrix.fromRows (-g J) (g' J), hg.neg_2.bounded_from_rows_lattice_data_construction hg', ?_⟩⟩
  filter_upwards [ev, eval2_vanishing_specialized] with J e e' x hx
  obtain ⟨m, v⟩ := e x hx
  obtain ⟨m', v'⟩ := e' x hx
  rw [matrix_toLin_fromRows, action_neg_invariant]
  refine ⟨sum_sub_mem_iff.2 ⟨⟨neg_mem m, m'⟩, ?_⟩, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_neg, ← v, ← v', neg_add_cancel]
  · rw [matrix_vec_mul_fromCols, graded_map_preserves_zero, zero_add]
    exact v'

theorem inclusion_exclusion_rank (d : entropy_structure A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.entropy_adjusted_by_matrix S t + d.entropy_adjusted_by_matrix S' t' - d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S') (Matrix.fromCols t t') := by
  classical
  have p₁ := d.column_concatenation_height_formula hS hS' t t' (ht ▸ le_top)
  set K := finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols t t') ⊥
  have p₂ := d.matrix_product_height_identity (S := K) (good_closed_under_meet (good_closed_under_sum_type hS hS') (good_closed_under_matrix_preimage _ bottom_submodule_is_good)) t'
    (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1)
  have e₂ : (K.map (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1) : A.M.Sub ι') = S' := by
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩
      rw [matrix_vec_mul_fromCols, graded_map_preserves_zero, zero_add, gl_rep_one]
      exact hx
    · obtain ⟨z, hz, hz'⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 (ht ▸ matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 (-entropy_decomposition_determinant.multiplicative_action_instance A.M.W t' y))
      refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2
        ⟨Sum.elim z y, ⟨⟨hz, hy⟩, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 ?_)⟩, by simp [matrix_vec_mul_fromCols]⟩
      rw [matrix_vec_mul_fromCols]
      simp [hz']
  have e₃ : K ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols 0 t') ⊥ =
      finsum_is_O_of_each_is_O (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) (S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t' ⊥) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => by
      simp only [K, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x,
        matrix_vec_mul_fromCols, graded_map_preserves_zero, zero_add]
      aesop
  have weight_le_of_val_zero_le : ∀ {μ : Type} [Fintype μ] (X : A.M.Sub μ),
      (X.map (0 : Matrix Unit μ ℚ) : A.M.Sub Unit) ≤ ⊥ :=
    fun _ => matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.2 (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]; exact le_top)
  have k₁ := good_closed_under_meet hS (good_closed_under_matrix_preimage t bottom_submodule_is_good)
  have k₂ := good_closed_under_meet hS' (good_closed_under_matrix_preimage t' bottom_submodule_is_good)
  have p₃ := d.column_concatenation_height_formula k₁ k₂ (0 : Matrix Unit ι ℚ) 0 ((weight_le_of_val_zero_le _).trans bot_le)
  rw [Matrix.fromCols_zero, d.height_trivial_submodule_zero (good_closed_under_sum_type k₁ k₂) (le_bot_iff.1 (weight_le_of_val_zero_le _)),
    d.height_trivial_submodule_zero k₁ (le_bot_iff.1 (weight_le_of_val_zero_le _)), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top, inf_top_eq] at p₃
  rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, e₂, e₃] at p₂
  linarith
private theorem sub_unit_antisymm {T : ring_like_structure_on_relation} {S S' : T.Sub Unit} (hS : S ∈ T.L Unit) (hS' : S' ∈ T.L Unit)
    (le : S ≤ S') (e : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S') : S = S' := by
  by_contra ne
  exact (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.height_strictMono_x Unit (a := ⟨S, hS⟩) (b := ⟨S', hS'⟩)
    (lt_of_le_of_ne le fun h => ne (congrArg Subtype.val h))).ne e

variable {d : entropy_structure A} (R : (filtration_matroid d σ).Real)

theorem join_preserves_upper_bound (l l' : lattice_data A σ) : R.U (pair_compat l l') = R.U l ⊔ R.U l' := by
  have hX := (R.C.C Unit).sup_mem (R.mem l) (R.mem l')
  have le := sup_le (R.mono (left_le_meet l l')) (R.mono (right_le_meet l l'))
  refine le_antisymm (ring_like_structure_on_relation.le_of_shift_le (R.mem _) hX fun φ => le_sup_left.trans
    (sub_unit_antisymm (R.C.sup_power_mem φ _ hX) (R.C.sup_power_mem φ _ (R.mem _)) (sup_le_sup_right le _)
      (tendsto_nhds_unique (tendsto_of_join_two_elements R φ l l') (tendsto_of_canonical_element R φ))).ge) le
theorem meet_preserves_lower_bound {l l' : lattice_data A σ} (h : l.is_below_scaled_zero) (h' : l'.is_below_scaled_zero) :
    R.U (meet_ladder l l') = R.U l ⊓ R.U l' := by
  obtain ⟨L₁, -, v₁⟩ := h.U R
  obtain ⟨L₂, -, v₂⟩ := h'.U R
  obtain ⟨L₃, -, v₃⟩ := (h.meet_ladder h').U R
  obtain ⟨-, -, h_v1_v2_v3⟩ := (h.mono (left_le_meet l l')).U R
  rw [join_preserves_upper_bound R] at h_v1_v2_v3
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds := tendsto_nhds_unique (v₃.congr fun J => congrArg (· / σ.u J) (derivative_invariant_under_canonical d J))
    (((v₁.add v₂).sub (h_v1_v2_v3.congr fun J => congrArg (· / σ.u J) (derivative_invariant_under_canonical d J))).congr' (by
      filter_upwards [h.eventually_map_eq_top] with J left_kernel_of_one_minus_eps
      rw [fiber_submodule_join, inclusion_exclusion_rank d (l.word J) (l'.word J) (l'.t J) left_kernel_of_one_minus_eps]
      ring))
  have hI := (R.C.L Unit).inf_mem L₁ L₂
  have m := admissible_lattice_structure_entropy_decomposition_determinant_3.height_modular_law (N := R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3) ⟨_, L₁⟩ ⟨_, L₂⟩
  rw [Sublattice.coe_sup, Sublattice.coe_inf] at m
  exact sub_unit_antisymm L₃ hI (le_inf (R.mono (meet_le_left_lattice_data_construction l l')) (R.mono (meet_le_right_lattice_data_construction l l')))
    (by linarith)

theorem map_monotone_in_order (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {l l' : lattice_data A σ} (h : l ≤ l') : map_submodule_by_linear g l ≤ map_submodule_by_linear g l' := by
  obtain ⟨G, hG, ev⟩ := h
  refine (⟨G, hG, ev.mono fun J left_kernel_of_one_minus_eps => ⟨?_, ?_⟩⟩ : Le (map_submodule_by_linear g l) (map_submodule_by_linear g l'))
  · exact ((A.act.hom (g J)).eval_map_commutes_group_action_estimates _ _).symm.le.trans ((A.act.hom (g J)).mono left_kernel_of_one_minus_eps.1)
  · exact ((A.act.hom (g J)).mono left_kernel_of_one_minus_eps.2).trans_eq
      (((A.act.hom (g J)).reindex_t_app _ _).trans (congrArg _ (A.act.hom (g J)).hom_map_bot_hom_submodule_lattice_action_3))
theorem map_commutes_with_sup (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) :
    (map_submodule_by_linear g (sub_2 S h) : lattice_data A σ) =
      sub_2 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => is_unit_submodule_map _ (h J) := by
  simp only [map_submodule_by_linear, sub_2, of_exists_and_bound]
  congr
  exact funext fun J => (A.act.hom (g J)).eval_map_commutes_group_action_estimates _ _
theorem map_preserves_bottom (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : (map_submodule_by_linear g o : lattice_data A σ) = o := by
  exact (map_commutes_with_sup g _).trans (by simp only [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3]; rfl)
end lattice_data
end entropy_decomposition_determinant
