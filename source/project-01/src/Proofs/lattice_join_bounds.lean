module

public import Proofs.matrix_reindex_compat

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open adelic_structure
variable {A : adelic_structure} {σ : divergence_data}

theorem card_cubed_bounded_by_u (l l' : lattice_data A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem combined_matrix_exponential_bound (l l' : lattice_data A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrix_bounded_by_entropy_decomposition_determinant (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.n_eventually_positive] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem zero_matrix_exponential_bound (l l' : lattice_data A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrix_bounded_by_entropy_decomposition_determinant (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def binary_sum (l l' : lattice_data A σ) : lattice_data A σ :=
  of_le_pow_two (fun J => sub_equiv_congr (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => vanishing_product (l.word J) (l'.word J)) (card_cubed_bounded_by_u l l') (combined_matrix_exponential_bound l l')

def fiber_submodule_join (l l' : lattice_data A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  sub_equiv_congr (l.S J) (l'.S J) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem fiber_submodule_join_membership {l l' : lattice_data A σ} {J : ℕ} {x} : x ∈ (fiber_submodule_join l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      entropy_decomposition_determinant.H_det_one A.M.W (l.t J) (x ∘ .inl) + entropy_decomposition_determinant.H_det_one A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [fiber_submodule_join, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_inf_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff, matrix_toLin_fromCols]
  rfl

theorem fiber_submodule_join_satisfies_condition (l l' : lattice_data A σ) (J : ℕ) : A.sub_module_closure_inductive (fiber_submodule_join l l' J) :=
  vanishing_inter (vanishing_product (l.word J) (l'.word J)) (vanishing_map_backward _ bot_vanishing)

def closed_under (l l' : lattice_data A σ) : lattice_data A σ :=
  of_le_pow_two (fiber_submodule_join l l') (fun J => Matrix.fromCols 0 (l'.t J)) (fiber_submodule_join_satisfies_condition l l') (card_cubed_bounded_by_u l l') (zero_matrix_exponential_bound l l')

theorem l_le_join_left (l l' : lattice_data A σ) : l ≤ binary_sum l l' :=
  limsup_le_canonical.2 ⟨_, (permutation_matrix_exponentially_small fun _ => id).stack_exponentially_small zero_matrix_exponentially_small, .of_forall fun J x hx => by
    rw [matrix_toLin_fromRows, reindex_map_apply_eq_comp, mulVec_zero_2, matrix_toLin_fromCols]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem l_le_join_right (l l' : lattice_data A σ) : l' ≤ binary_sum l l' :=
  limsup_le_canonical.2 ⟨_, zero_matrix_exponentially_small.stack_exponentially_small (permutation_matrix_exponentially_small fun _ => id), .of_forall fun J x hx => by
    rw [matrix_toLin_fromRows, reindex_map_apply_eq_comp, mulVec_zero_2, matrix_toLin_fromCols]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem meet_le_l_left (l l' : lattice_data A σ) : closed_under l l' ≤ l :=
  canonical_le_limsup.2 ⟨_, (permutation_matrix_exponentially_small fun _ => .inl).int_neg_primrec, .of_forall fun J x hx => by
    rw [action_neg_invariant, reindex_map_apply_eq_comp, matrix_toLin_fromCols, mulVec_zero_2, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (fiber_submodule_join_membership.1 hx).1.1, eq_neg_of_add_eq_zero_right (fiber_submodule_join_membership.1 hx).2⟩⟩

theorem meet_le_l_right (l l' : lattice_data A σ) : closed_under l l' ≤ l' :=
  canonical_le_limsup.2 ⟨_, permutation_matrix_exponentially_small fun _ => .inr, .of_forall fun J x hx => by
    rw [reindex_map_apply_eq_comp, matrix_toLin_fromCols, mulVec_zero_2, zero_add]
    exact ⟨(fiber_submodule_join_membership.1 hx).1.2, rfl⟩⟩

theorem is_below_scaled_zero.mono {l l' : lattice_data A σ} (h : l.is_below_scaled_zero) (le : l ≤ l') : l'.is_below_scaled_zero :=
  h.imp fun _ hφ => hφ.trans le

theorem all_satisfy_property : (o : lattice_data A σ).is_below_scaled_zero := ⟨0, by rw [neg_zero]; exact zero_shift_leq_id o⟩

theorem monotone_of_in_threshold (l : lattice_data A σ) {ϑ threshold_val : ℝ} (h : ϑ ≤ threshold_val) : poly_aeval ϑ l ≤ poly_aeval threshold_val l :=
  (nonneg_shift_geq_id (threshold_val - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (shift_additive_bounds ϑ (threshold_val - ϑ) l).1)

theorem is_below_scaled_zero.closed_under {l l' : lattice_data A σ} (h : l.is_below_scaled_zero) (h' : l'.is_below_scaled_zero) : (closed_under l l').is_below_scaled_zero := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := neg_phase_le_limsup.1 ((monotone_of_in_threshold o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := neg_phase_le_limsup.1 ((monotone_of_in_threshold o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', neg_phi_bound_iff_subunit_condition.2 ⟨_, hg.int_neg_primrec.stack_exponentially_small hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [matrix_toLin_fromRows, action_neg_invariant, fiber_submodule_join_membership, matrix_toLin_fromCols, mulVec_zero_2, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem inclusion_exclusion_submodular (d : entropy_structure A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.entropy_adjusted_by_matrix S t + d.entropy_adjusted_by_matrix S' t' - d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have gamma_eval_pair_compat : ∀ x, entropy_decomposition_determinant.H_det_one A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [matrix_toLin_fromCols, mulVec_zero_2, mulVec_one_x, zero_add]
  have wK : A.sub_module_closure_inductive K := vanishing_inter (vanishing_product hS hS') (vanishing_map_backward _ bot_vanishing)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have mvpoly_eq_sum_monomials_from_support : (K.map pr : A.M.Sub ι') = S' := by
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, gamma_eval_pair_compat]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -entropy_decomposition_determinant.H_det_one A.M.W t' y ∈ (S.map t).1 := ht ▸ matroid_structure_entropy_decomposition_determinant_2.Sub.top_sub_contains_all _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.2 ?_)⟩, gamma_eval_pair_compat _⟩
      rw [matrix_toLin_fromCols]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (t' * pr) ⊥ = sub_equiv_congr (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) (S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t' ⊥) := by
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => ?_
    simp only [hK, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_inf_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff, matrix_toLin_fromCols, action_mul, gamma_eval_pair_compat]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.sub_module_closure_inductive X → A.sub_module_closure_inductive X' → d.entropy_adjusted_by_matrix (sub_equiv_congr X X') pr = 0 := by
    intro X X' hX hX'
    have := d.d_column_concatenation_formula hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.d_of_trivial_map_eq_zero hX (by simp), d.d_of_trivial_map_eq_zero (vanishing_product hX hX') (by simp),
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_zero, inf_top_eq] at this
    linarith
  have h₁ := d.d_column_concatenation_formula hS hS' t t' (ht ▸ le_top)
  have h₂ := d.d_product_formula wK t' pr
  rw [ker, zero (vanishing_inter hS (vanishing_map_backward _ bot_vanishing)) (vanishing_inter hS' (vanishing_map_backward _ bot_vanishing)), mvpoly_eq_sum_monomials_from_support, mul] at h₂
  linarith

variable {d : entropy_structure A} (R : (main_result d σ).Real)

theorem upper_closure_of_join_eq_sup (l l' : lattice_data A σ) : R.U (binary_sum l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (binary_sum l l') := sup_le (R.mono (l_le_join_left l l')) (R.mono (l_le_join_right l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (ring_like_structure_on_relation.le_of_forall_shift_le (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.shift_join φ (R.U (binary_sum l l'))) ?_)
  have atom_2 : _ = R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.C.shift_join φ (R.U (binary_sum l l'))) :=
    tendsto_nhds_unique (tendsto_of_pair_sup R φ l l') (tendsto_of_constructed_object R φ)
  exact congrArg Subtype.val (valued_lattice.val_antisymm (L := R.C.L Unit)
    (a := ⟨_, R.C.sup_power_mem φ _ mem⟩) (b := ⟨_, R.C.sup_power_mem φ _ (R.mem _)⟩) (sup_le_sup_right le _) atom_2.ge)

theorem upper_closure_of_meet_eq_inf {l l' : lattice_data A σ} (h : l.is_below_scaled_zero) (h' : l'.is_below_scaled_zero) : R.U (closed_under l l') = R.U l ⊓ R.U l' := by
  have le : R.U (closed_under l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (meet_le_l_left l l')) (R.mono (meet_le_l_right l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, h_mono_result⟩ := (h.mono (l_le_join_left l l')).U R
  obtain ⟨h_composite_bound, -, composite_prop_bundle_main_asymptotic_result⟩ := (h.closed_under h').U R
  have atom_2 := tendsto_nhds_unique composite_prop_bundle_main_asymptotic_result (((lim.add lim').sub h_mono_result).congr' ?_)
  · have val_add_lattice := norm_structure_entropy_decomposition_determinant.rank_modular_eq (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [upper_closure_of_join_eq_sup] at atom_2
    refine congrArg Subtype.val (valued_lattice.val_antisymm (L := R.C.L Unit)
      (a := ⟨_, h_composite_bound⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' val_add_lattice).le.trans atom_2.ge
  · filter_upwards [h.eventually_full_submodule] with J left_kernel_of_one_minus_eps
    rw [closed_under, binary_sum, evaluation_preserved_under_construction, evaluation_preserved_under_construction, fiber_submodule_join, inclusion_exclusion_submodular d (l.word J) (l'.word J) _ left_kernel_of_one_minus_eps, sub_div, add_div]

theorem monotone_in_lattice (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {l l' : lattice_data A σ} (h : l ≤ l') : sigma_fst_is_type_fn g l ≤ sigma_fst_is_type_fn g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J left_kernel_of_one_minus_eps => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).graded_component_homomorphism_compat _ _).ge.trans ((A.act.hom (g J)).mono left_kernel_of_one_minus_eps.1)
  · refine ((A.act.hom (g J)).mono left_kernel_of_one_minus_eps.2).trans_eq ?_
    rw [matroid_structure_entropy_decomposition_determinant_2.Hom.reindex_t_app, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_bot_hom_submodule_lattice_action_2]
    rfl

theorem of_sup_eq_mapped_sup (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) :
    (sigma_fst_is_type_fn g (sub_2 S h) : lattice_data A σ) = sub_2 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => act_preserves _ (h J) := by
  simp only [sigma_fst_is_type_fn, sub_2, of_le_pow_two]
  congr
  exact funext fun J => (A.act.hom (g J)).graded_component_homomorphism_compat _ _

theorem of_identity_is_identity (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : (sigma_fst_is_type_fn g o : lattice_data A σ) = o := by
  rw [o, of_sup_eq_mapped_sup]
  simp only [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_top_hom_submodule_lattice_action_2]

end lattice_data
end entropy_decomposition_determinant
