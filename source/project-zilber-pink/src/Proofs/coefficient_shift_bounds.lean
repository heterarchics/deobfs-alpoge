module
public import Proofs.matroid_realization_struct
import Proofs.submodule_correspondence_equiv
import Proofs.bounded_antitone_sequences

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem admissible_lattice_structure_entropy_decomposition_determinant_3.exists_nonempty_module (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{0} ℤ) (h : N.chain_and_tails_property) :
    ∃ T : ring_like_structure_on_relation, Nonempty (N.matroid_isomorphism T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) := by
  obtain ⟨r⟩ := coeff_ratio_eq.tov_nonempty (M := N.todistance_structure_entropy_decomposition_determinant) (coeff_ratio_eq.antitone_filtration_submodule_transfer_3 (N := N))
  exact ⟨coeff_ratio_eq.root_map_closed_map r h, ⟨coeff_ratio_eq.lift_map_ring_equiv_compat r h⟩⟩

namespace ring_like_structure_on_relation
variable {C : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem smul_pow_decomposition (φ : ℝ) : C.nat_poly_bound_growth_bound_predicates φ (C.o.pow ι) = C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.shifted_tail φ ι := C.h_power_shift φ ⟨_, C.o_in_C_unit ι⟩
private theorem eq_of_shift_eq (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.holds_for_small_eta φ S = C.holds_for_small_eta φ S') : S = S' :=
  le_antisymm (le_of_shift_le hS hS' fun φ => h φ ▸ le_sup_left) (le_of_shift_le hS' hS fun φ => h φ ▸ le_sup_left)
private theorem dilation_shift_commutation (t φ : ℝ) (hS : S ∈ C.C ι) : C.holds_for_small_eta φ (C.nat_poly_bound_growth_bound_predicates t S) = C.nat_poly_bound_growth_bound_predicates t (C.holds_for_small_eta (φ - t) S) :=
  C.join_shift t φ S hS
private theorem one_mem_C : C.o ∈ C.C Unit := sub_pow_unit_eq_id C.o ▸ pow_in_class (T := C) (ι := Unit)
private theorem coeff_nonneg_one {φ : ℝ} (h : 0 ≤ φ) : C.holds_for_small_eta φ C.o = C.o :=
  sup_eq_left.2 ((C.infl_bound_via φ h _ (pow_in_class (ι := Unit))).trans (sub_pow_unit_eq_id C.o).le)
end ring_like_structure_on_relation

private theorem submodule_sup_distrib {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (W : M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => U i ⊔ W) ⊔ W.pow ρ = matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v U ⊔ W.pow ρ := by
  have : (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun _ => W) ≤ W.pow ρ := Finset.sup_le fun i _ => coeff_ratio_eq.sub_vector_le_pow _ _
  rw [coeff_ratio_eq.equiv_preserves_matrix_sup_join, sup_assoc, sup_eq_right.2 this]

namespace rank_function_structure_entropy_decomposition_determinant_2
variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T)

private theorem chain_matroid_realization.limit_exists_in_imC {τ : rank_function_structure_entropy_decomposition_determinant_2 T} (P : τ.chain_matroid_realization) {C : ring_like_structure_on_relation} (e : P.N.matroid_isomorphism C.toadmissible_lattice_structure_entropy_decomposition_determinant_3)
    (l : T) : ∃ V ∈ C.C Unit, ∀ φ, e.relation_structure (P.U l ⊔ P.N.shifted_tail φ Unit) (C.holds_for_small_eta φ V) := by
  have hc : ∀ n : ℕ, e.relation_structure (P.U l ⊔ P.N.shifted_tail n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := fun n => ⟨_, rfl⟩
  have hp : ∀ φ, e.relation_structure (P.N.shifted_tail φ Unit) (C.nat_poly_bound_growth_bound_predicates φ (C.o.pow Unit)) := fun φ => by rw [ring_like_structure_on_relation.smul_pow_decomposition]; exact e.equiv_maps_normalized_element φ
  obtain ⟨V, hV, h_moment_condition⟩ := C.limit _ (fun n => (hc n).lift_zero_mem) fun n => (hc n).lift_ae_eq_implies_eq (by
    have := (hc (n + 1)).height_sup_le_bounded_arithmetic_instances_3 (hp n)
    rwa [sup_assoc, sup_eq_right.2 (coeff_ratio_eq.shift_antitone_filtration_submodule_transfer (ι := Unit) (by simp))] at this)
  refine ⟨V, hV, fun φ => ?_⟩
  have hn := Nat.le_ceil φ
  have := (hc ⌈φ⌉₊).height_sup_le_bounded_arithmetic_instances_3 (hp φ)
  rwa [sup_assoc, sup_eq_right.2 (coeff_ratio_eq.shift_antitone_filtration_submodule_transfer hn), ← h_moment_condition, sup_assoc,
    sup_eq_right.2 (ring_like_structure_on_relation.antitone_in_time hn ring_like_structure_on_relation.pow_in_class)] at this

theorem chain_matroid_realization.nonempty_realization {τ : rank_function_structure_entropy_decomposition_determinant_2 T} (P : τ.chain_matroid_realization) {C : ring_like_structure_on_relation} (e : P.N.matroid_isomorphism C.toadmissible_lattice_structure_entropy_decomposition_determinant_3) :
    Nonempty τ.Real := by
  choose V hV place_val_bound using P.limit_exists_in_imC e
  have h_ball_bound_2 : ∀ {l : T} {S : C.Sub Unit}, S ∈ C.C Unit → (∀ n : ℕ, e.relation_structure (P.U l ⊔ P.N.shifted_tail n Unit) (C.holds_for_small_eta n S)) → V l = S :=
    fun hS h => ring_like_structure_on_relation.eq_of_shift_eq (hV _) hS fun n => (place_val_bound _ n).lift_ae_eq_implies_eq (h n)
  refine ⟨{
    C := C
    U := V
    mem := hV
    mono := fun l l' hl => ring_like_structure_on_relation.le_of_shift_le (hV l) (hV l') fun n =>
      le_sup_left.trans ((place_val_bound l n).mono (place_val_bound l' n) (sup_le_sup_right (P.mono hl) _))
    h_shift_eq := h_ball_bound_2 ring_like_structure_on_relation.one_mem_C fun n => ?_
    shift_power_identity := fun ϑ l => h_ball_bound_2 (C.power_in_span _ _ (hV l)) fun n => ?_
    gen := e.gen (fun p => place_val_bound p.1 p.2) P.gen
    value := fun φ ρ κ _ _ v l => ?_ }⟩
  · have ho : P.U τ.o = P.N.shifted_tail 0 Unit := by
      rw [← P.h_shift_eq 0, neg_zero]
      exact le_antisymm (P.mono (τ.nonneg_shift_ge_identity 0 le_rfl _)) (P.mono (τ.projection_zero_index _))
    rw [ring_like_structure_on_relation.coeff_nonneg_one n.cast_nonneg, ho, sup_eq_left.2 (coeff_ratio_eq.shift_antitone_filtration_submodule_transfer n.cast_nonneg), ← ring_like_structure_on_relation.sub_pow_unit_eq_id C.o,
      ← ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ring_like_structure_on_relation.pow_in_class, ring_like_structure_on_relation.smul_pow_decomposition]
    exact e.equiv_maps_normalized_element 0
  · have h1 : (P.N.shift ϑ Unit ⟨_, (place_val_bound l (n + ϑ)).1⟩).1 = P.U (τ.sh ϑ l) ⊔ P.N.shifted_tail (n + ϑ - ϑ) Unit :=
      P.shift ϑ (n + ϑ) l
    have h2 := C.h_power_shift (-ϑ) ⟨_, (place_val_bound l (n + ϑ)).lift_zero_mem⟩
    rw [neg_neg] at h2
    have := (place_val_bound l (n + ϑ)).shift ϑ
    rwa [h1, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← ring_like_structure_on_relation.dilation_shift_commutation _ _ (hV l)] at this
  · rw [← P.value φ v l]
    have key := admissible_lattice_structure_entropy_decomposition_determinant_3.matroid_isomorphism.relation_structure.equiv_preserves_matrix_sup_join v (fun i => place_val_bound (l i) φ) (e.equiv_maps_normalized_element (ι := ρ) φ)
    simp only [ring_like_structure_on_relation.holds_for_small_eta] at key
    rw [← coeff_ratio_eq.shift_pow_unit_eq (N := P.N) (ι := ρ) φ, submodule_sup_distrib, ← coeff_ratio_eq.shift_pow_unit_eq (N := C.toadmissible_lattice_structure_entropy_decomposition_determinant_3) (ι := ρ) φ,
      ← ring_like_structure_on_relation.smul_pow_decomposition (ι := Unit), ring_like_structure_on_relation.sub_pow_unit_eq_id C.o, submodule_sup_distrib] at key
    rw [ring_like_structure_on_relation.holds_for_small_eta, ring_like_structure_on_relation.power_le_exp_ge_two φ ring_like_structure_on_relation.one_mem_C, ← coeff_ratio_eq.shift_pow_unit_eq (N := P.N) (ι := ρ) φ]
    exact key.atom_2

namespace Real
variable {τ} (R : τ.Real)

private theorem antisymm_labels_equal {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem sub_matrix_col_duplication {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.nat_poly_bound_growth_bound_predicates (φ i) R.C.o) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.C.holds_for_small_eta (φ i) (R.U (l i))) = matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image (Matrix.fromCols v v) fun i => R.U (l' i) := by
  rw [coeff_ratio_eq.from_cols_span_eq_sup]
  simp only [ring_like_structure_on_relation.holds_for_small_eta, ring_like_structure_on_relation.sub_pow_unit_eq_id, h₁, h₂]
  exact coeff_ratio_eq.equiv_preserves_matrix_sup_join v _ _

private theorem strong_word_scaling_relation {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.U (l i)) = R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (ring_like_structure_on_relation.degree_tendsto_at_top hl)
    ((ring_like_structure_on_relation.degree_tendsto_at_top hl').congr fun φ => by rw [R.value, R.value, h])

end Real

theorem Real.pi_group_action_lift {τ : rank_function_structure_entropy_decomposition_determinant_2 T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.group_action_on_matroid Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have h_submodule_pow_le : ∀ φ, R.U (τ.sh (-φ) τ.o) = R.C.nat_poly_bound_growth_bound_predicates φ R.C.o := fun φ => by rw [R.shift_power_identity, R.h_shift_eq, neg_neg]
  have h_mmf_bound : ∀ g φ, R.U (ψ g (τ.sh (-φ) τ.o)) = R.C.nat_poly_bound_growth_bound_predicates φ R.C.o := fun g φ => by
    rw [R.antisymm_labels_equal (shift g _ _), R.shift_power_identity, R.antisymm_labels_equal (base g), R.h_shift_eq, neg_neg]
  obtain ⟨a, ha⟩ := R.C.pi_group_action_lift (fun p : T × ℝ => R.C.holds_for_small_eta p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.antisymm_labels_equal (one p.1)])
    (fun g h p => by simp only [R.antisymm_labels_equal (mul g h p.1)])
    (fun g ρ κ _ _ v α boolean_component_weight => by
      let l' : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.sub_matrix_col_duplication v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun j => ψ g (l' j))
        (fun _ => rfl) fun i => h_mmf_bound g _
      have e₂ := R.sub_matrix_col_duplication v (fun i => (α i).1) (fun i => (α i).2) l' (fun _ => rfl) fun i => h_submodule_pow_le _
      have hw : ∀ (l : κ → T) (φ : κ → ℝ), (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.C.holds_for_small_eta (φ i) (R.U (l i))) ∈ R.C.L ρ :=
        fun l φ => R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_second_in_B boolean_component_weight fun i => R.C.sup_power_mem _ _ (R.mem _)
      show R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.C.holds_for_small_eta (α i).2 (R.U (ψ g (α i).1))) = _
      rw [e₁, e₂]
      exact R.strong_word_scaling_relation _ (e₁ ▸ hw _ _) (e₂ ▸ hw _ _) fun φ => val g φ _ l')
    ⟨(τ.o, 0), by simp only [R.h_shift_eq, ring_like_structure_on_relation.coeff_nonneg_one le_rfl], fun g => by
      simp only [R.antisymm_labels_equal (base g), R.h_shift_eq, ring_like_structure_on_relation.coeff_nonneg_one le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by
      simp only [R.shift_power_identity, neg_neg, ring_like_structure_on_relation.dilation_shift_commutation _ _ (R.mem _), add_sub_cancel_right], fun g => by
      simp only [R.antisymm_labels_equal (shift g _ _), R.shift_power_identity, neg_neg, ring_like_structure_on_relation.dilation_shift_commutation _ _ (R.mem _), add_sub_cancel_right]⟩
  refine ⟨a, fun g l => ring_like_structure_on_relation.eq_of_shift_eq (a.mem g _ (R.mem l)) (R.mem _) fun n => ?_⟩
  rw [← ha g (l, n)]
  show _ = a.app g (R.U l ⊔ _)
  rw [a.sup g _ (R.mem l) _ (R.C.power_in_span _ _ ring_like_structure_on_relation.pow_in_class), a.smul_pow_decomposition]
  rfl
end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
