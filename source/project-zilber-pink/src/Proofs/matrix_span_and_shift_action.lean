module
public import Proofs.matroid_realization_tau
public import Proofs.shift_action_sublattice

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub FullRankSubmoduleExpression

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem span_from_cols_join (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    matrix_image (Matrix.fromCols v v') (Sum.elim U U') = matrix_image v U ⊔ matrix_image v' U' := by
  simp only [matrix_image, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_pointwise_join_submodule_lattice_operations_3 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    matrix_image v (fun i => U i ⊔ U' i) = matrix_image v U ⊔ matrix_image v U' := by
  simp only [matrix_image, vec_single_of_vanishing, l_modular_identity]
  rw [← Finset.sup_sup]
  rfl

theorem span_constant_eq_pow {v : Matrix ρ κ R} (h : surjective_pair_condition v) (V : M.Sub Unit) : matrix_image v (fun _ => V) =
    V.pow ρ := by
  have e : Sub.iInf_mem_x (fun _ : κ => V) = V.pow (Unit × κ) := sub_ext_submodule_lattice_operations fun x => by
    rw [mem_sub_iSup, mem_sub_pow, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [sub_as_map_composition, e]
  refine sub_pow_map_eq_pow ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

private theorem span_constant_le_pow (v : Matrix ρ κ R) (V : M.Sub Unit) : matrix_image v (fun _ => V) ≤ V.pow ρ :=
  Finset.sup_le fun i _ => by
    have h := pow_map_le_pow_interval_module_maps (M := M) (Matrix.of fun j (_ : Unit) => v j i) V
    rwa [sub_pow_unit_eq_id] at h

private theorem comp_sum_elim_distributes {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  funext i
  cases i <;> rfl

private theorem identity_matrix_full_rank [DecidableEq ρ] : surjective_pair_condition (1 : Matrix ρ ρ R) :=
  ⟨1, fun j j' => by by_cases h : j = j' <;> simp [h]⟩
end matroid_structure_entropy_decomposition_determinant_4.Sub

namespace rank_function_structure_entropy_decomposition_determinant_2
variable {T : Type} [Preorder T] {τ : rank_function_structure_entropy_decomposition_determinant_2 T}

def shift_pair_action (τ : rank_function_structure_entropy_decomposition_determinant_2 T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace integer_matroid_realization
variable (R : τ.integer_matroid_realization) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def main_hypotheses_bundle_automorphic_transfer_framework_2 (φ : ℝ) : R.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit := R.U (τ.sh (-φ) τ.o)
def le_of_le_R (p : T × ℝ) : R.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit := R.U p.1 ⊔ R.main_hypotheses_bundle_automorphic_transfer_framework_2 p.2

theorem shift_composition_additive_vertical_submodule_shift_measure (ϑ threshold_val : ℝ) (l : T) : R.U (τ.sh threshold_val (τ.sh ϑ l)) = R.U (τ.sh (ϑ + threshold_val) l) :=
  le_antisymm (R.mono (τ.shift_subadditive_bounds ϑ threshold_val l).1) (R.mono (τ.shift_subadditive_bounds ϑ threshold_val l).2)

theorem shift_zero_identity_vertical_submodule_shift_measure (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.projection_zero_index l)) (R.mono (τ.nonneg_shift_ge_identity 0 le_rfl l))

theorem difference_identity_vertical_submodule_shift_measure (φ ϑ : ℝ) : R.main_hypotheses_bundle_automorphic_transfer_framework_2 (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [R.shift_composition_additive_vertical_submodule_shift_measure, neg_add_eq_sub, ← neg_sub φ ϑ]; rfl

theorem antitone_vertical_submodule_shift_measure_3 : Antitone R.main_hypotheses_bundle_automorphic_transfer_framework_2 := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.difference_identity_vertical_submodule_shift_measure]
  exact R.mono (τ.nonneg_shift_ge_identity _ (sub_nonneg.2 h) _)

theorem shift_decomposition_vertical_submodule_shift_measure_3 (ϑ : ℝ) (p : T × ℝ) : R.le_of_le_R (τ.shift_pair_action ϑ p) =
    R.U (τ.sh ϑ p.1) ⊔ R.main_hypotheses_bundle_automorphic_transfer_framework_2 (p.2 - ϑ) := rfl

theorem origin_shift (ϑ : ℝ) : R.le_of_le_R (τ.shift_pair_action ϑ (τ.o, 0)) = R.main_hypotheses_bundle_automorphic_transfer_framework_2 (-ϑ) := by
  simp [le_of_le_R, shift_pair_action, main_hypotheses_bundle_automorphic_transfer_framework_2]

theorem origin_2 : R.le_of_le_R (τ.o, 0) = R.main_hypotheses_bundle_automorphic_transfer_framework_2 0 := by
  simp [le_of_le_R, main_hypotheses_bundle_automorphic_transfer_framework_2, shift_zero_identity_vertical_submodule_shift_measure]

theorem rel_pow_join_formula {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (matrix_image v (fun i => R.U (l i)) ⊔ (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ).pow ρ) ((R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have boolean_component_weight := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.rank_additive_in_parameter φ φ' h v l, comp_sum_elim_distributes, span_from_cols_join, span_constant_eq_pow identity_matrix_full_rank] at boolean_component_weight

theorem rel_pow_pure_formula {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ).pow ρ) ((R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  have h' := R.rel_pow_join_formula h (0 : Matrix ρ Empty ℤ) Empty.elim
  rwa [τ.eval_empty_index_matrix, zero_add, matrix_image, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq] at h'

theorem rel_eq_diff {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [sub_pow_unit_eq_id] using R.rel_pow_pure_formula (ρ := Unit) h

theorem rel_ne_infinity_vertical_submodule_shift_measure_3 (φ φ' : ℝ) : R.N.rel (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.rel_eq_diff h]
  · simp [R.N.rel_zero_of_le (R.antitone_vertical_submodule_shift_measure_3 h)]

theorem rel_toReal_shifted (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : surjective_pair_condition (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    simp [HMul.hMul, dotProduct]
    rfl⟩
  rwa [span_constant_eq_pow ho, sub_pow_unit_eq_id, sub_pow_unit_eq_id] at h

theorem rel_matrix_pow_eq_tau_r_vertical_submodule_shift_measure_3 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (matrix_image v fun i => R.le_of_le_R (τ.shift_pair_action ϑ (a i))) ((R.main_hypotheses_bundle_automorphic_transfer_framework_2 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have boolean_component_weight := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.eval_label_shift_invariance, comp_sum_elim_distributes (fun x => R.U (τ.sh ϑ x)), span_from_cols_join, ← span_pointwise_join_submodule_lattice_operations_3] at boolean_component_weight
  simp only [← R.difference_identity_vertical_submodule_shift_measure] at boolean_component_weight
  exact boolean_component_weight

theorem eventually_le_x (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.main_hypotheses_bundle_automorphic_transfer_framework_2 (φ - ϑ) ≤ R.le_of_le_R (τ.shift_pair_action ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.antitone_vertical_submodule_shift_measure_3 (sub_le_sub_right h ϑ))

private theorem rel_map_matrix_pow_eq_tau_r (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    (t : Matrix μ (Unit × ν) ℤ)
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.iInf_mem_x fun j => R.le_of_le_R (τ.shift_pair_action ϑ (a j))).map t) ((R.main_hypotheses_bundle_automorphic_transfer_framework_2 (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  sub_as_map_composition (M := R.N.tomatroid_structure_entropy_decomposition_determinant_4) (fun j i => t j ((), i)) _ ▸ R.rel_matrix_pow_eq_tau_r_vertical_submodule_shift_measure_3 ϑ φ _ a

theorem eval_rel_exists_finite_function (e : FullRankSubmoduleExpression ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.le_of_le_R ∘ τ.shift_pair_action ϑ)) ((R.main_hypotheses_bundle_automorphic_transfer_framework_2 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.normal_form_exists
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.eventually_le_x ϑ (a j)] with φ hφ
  have hV : (R.main_hypotheses_bundle_automorphic_transfer_framework_2 (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.iInf_mem_x fun j => R.le_of_le_R (τ.shift_pair_action ϑ (a j)) :=
    fun x hx => mem_sub_iSup.2 fun j => hφ j (mem_sub_pow.1 hx ((), j))
  have h := R.N.rel_map_from_rows_decompose hkp hV
  rw [rel_map_matrix_pow_eq_tau_r R, rel_map_matrix_pow_eq_tau_r R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem eval_rel_shift_independent (ϑ threshold_val : ℝ) (e e' : FullRankSubmoduleExpression ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.le_of_le_R ∘ τ.shift_pair_action ϑ)) (e'.eval (R.le_of_le_R ∘ τ.shift_pair_action ϑ)) =
      R.N.rel (e.eval (R.le_of_le_R ∘ τ.shift_pair_action threshold_val)) (e'.eval (R.le_of_le_R ∘ τ.shift_pair_action threshold_val)) := by
  classical
  obtain ⟨c, hc⟩ := R.eval_rel_exists_finite_function e
  obtain ⟨d, hd⟩ := R.eval_rel_exists_finite_function (.mixed_transform 1 e e')
  have key : ∀ s, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.le_of_le_R ∘ τ.shift_pair_action s)) (e'.eval (R.le_of_le_R ∘ τ.shift_pair_action s)) = c φ - d φ :=
          fun s => by
    filter_upwards [hc s, hd s, FullRankSubmoduleExpression.eval_lower_bound_filter (V := fun φ => R.main_hypotheses_bundle_automorphic_transfer_framework_2 (φ - s))
      (U := fun _ => R.le_of_le_R ∘ τ.shift_pair_action s) (fun p => R.eventually_le_x s p) (.mixed_transform 1 e e')]
      with φ hc' hd' hle
    simp only [FullRankSubmoduleExpression.eval, sub_comap_one_eq_self_matrix_split_and_selection] at hd' hle
    have h := R.N.rel_add hle inf_le_left
    rw [hc'.2, hd'.2] at h
    rw [← R.N.rel_inf_eq_rel, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key threshold_val)).exists
  rw [h, h']

theorem shift_zero_eq_id_vertical_submodule_shift_measure (p : T × ℝ) : R.le_of_le_R (τ.shift_pair_action 0 p) = R.le_of_le_R p := by
  rw [R.shift_decomposition_vertical_submodule_shift_measure_3, R.shift_zero_identity_vertical_submodule_shift_measure, sub_zero]
  rfl

def flatten_syntax_tree : flow_structure R.N (T × ℝ) where
  U := R.le_of_le_R
  o := (τ.o, 0)
  σ := τ.shift_pair_action
  isom s _ _ e e' := by
    simpa only [Function.comp_def, R.shift_zero_eq_id_vertical_submodule_shift_measure] using R.eval_rel_shift_independent s 0 e e'
  flow_composition s t p := by
    simp only [le_of_le_R, shift_pair_action, R.shift_composition_additive_vertical_submodule_shift_measure, sub_sub, add_comm t s]
  flow_inv_invariant := R.shift_zero_eq_id_vertical_submodule_shift_measure
  fin p := by
    rw [R.origin_2, le_of_le_R]
    refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, R.rel_ne_infinity_vertical_submodule_shift_measure_3 p.2 0⟩)
      (by simpa only [sup_idem] using R.N.rel_sup_add_le (R.U p.1) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 0) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 p.2) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 0)),
      ne_top_of_le_ne_top (R.rel_ne_infinity_vertical_submodule_shift_measure_3 0 p.2) (R.N.rel_antitone_right_submodule_relation_properties _ le_sup_right)⟩
    rw [R.rel_toReal_shifted]; exact ENNReal.ofReal_ne_top
  chain s hs p := sup_le_sup (R.mono (τ.nonneg_shift_ge_identity s hs p.1)) (R.antitone_vertical_submodule_shift_measure_3 (sub_le_self _ hs))
  rel_eq_of_real s hs := by
    rw [R.origin_shift, R.origin_2, R.rel_eq_diff (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem dominated_by_neg (p : T × ℝ) : R.N.witt_congruence_pair atTop (fun _ => R.le_of_le_R p) fun φ : ℝ => R.main_hypotheses_bundle_automorphic_transfer_framework_2 (-φ) := by
  refine distance_structure_entropy_decomposition_determinant.witt_congruence_pair.rel_tendsto_zero_imp_converges
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.tendsto_at_bot_zero p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.rel_sup_add_le (R.U p.1) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 (-φ)) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 p.2) (R.main_hypotheses_bundle_automorphic_transfer_framework_2 (-φ))
    rwa [sup_idem, R.N.rel_zero_of_le (R.antitone_vertical_submodule_shift_measure_3 (show -φ ≤ p.2 by linarith)), add_zero, R.rel_toReal_shifted] at h'

theorem to_witness : R.flatten_syntax_tree.structured_instance.chain_and_tails_property := by
  refine R.flatten_syntax_tree.to_witness (fun p => (R.dominated_by_neg p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.origin_shift φ).ge)) fun p => distance_structure_entropy_decomposition_determinant.witt_congruence_pair.Le_antitone ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.origin_shift _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.antitone_vertical_submodule_shift_measure_3 h))

theorem eq_pow_x (φ : ℝ) (ρ : Type) [Fintype ρ] : R.flatten_syntax_tree.structured_instance.shifted_tail φ ρ = (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ).pow ρ := by
  rw [flow_structure.eq_pow_x]
  exact congrArg _ ((R.origin_shift _).trans (by rw [neg_neg]))

theorem eq_tau_r_minus_card (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.flatten_syntax_tree.structured_instance.atom_2 (matrix_image v (fun i => R.U (l i)) ⊔ (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ).pow ρ) =
        τ.r φ v l - Fintype.card ρ * φ := by
  classical
  have hO : R.le_of_le_R (τ.sh (-φ) τ.o, φ) = R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ := sup_idem _
  have hA : matrix_image v (fun i => R.U (l i)) ⊔ (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ).pow ρ ∈ R.flatten_syntax_tree.structured_instance.L ρ := by
    have e := span_from_cols_join (M := R.N.tomatroid_structure_entropy_decomposition_determinant_4) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ)
        fun _ => R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ
    rw [span_constant_eq_pow identity_matrix_full_rank, span_pointwise_join_submodule_lattice_operations_3, sup_assoc, sup_eq_right.2 (span_constant_le_pow v _)]
        at e
    rw [← e]
    exact R.flatten_syntax_tree.structured_instance.span_second_in_B (is_unit_from_cols_identity v)
      (Sum.rec (fun i => R.flatten_syntax_tree.gen.1 (l i, φ)) fun _ => hO ▸ R.flatten_syntax_tree.gen.1 _)
  have hB : (R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ).pow ρ ∈ R.flatten_syntax_tree.structured_instance.L ρ := by
    rw [← R.eq_pow_x]; exact (R.flatten_syntax_tree.structured_instance.shift (-φ) ρ ⟨_, R.flatten_syntax_tree.structured_instance.o_in_C_unit ρ⟩).2
  have h_mu_prop_2 : R.flatten_syntax_tree.structured_instance.atom_2 ((R.main_hypotheses_bundle_automorphic_transfer_framework_2 φ).pow ρ) = -φ * Fintype.card ρ := by
    rw [← R.eq_pow_x, admissible_lattice_structure_entropy_decomposition_determinant_3.shifted_tail, admissible_lattice_structure_entropy_decomposition_determinant_3.height_shift_all_s, admissible_lattice_structure_entropy_decomposition_determinant_3.rank_zero_eq_zero, zero_add]
  have h := admissible_lattice_structure_entropy_decomposition_determinant_3.height_diff_eq_rel_diff_unfolded ⟨_, hA⟩ ⟨_, hB⟩
  dsimp only at h
  erw [R.rel_pow_join_formula le_rfl, R.N.rel_zero_of_le le_sup_right, sub_self, mul_zero, add_zero,
    ENNReal.toReal_ofReal (τ.tau_nonnegativity φ v l), ENNReal.toReal_zero, h_mu_prop_2] at h
  linear_combination (norm := ring1!) h
end integer_matroid_realization
end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
