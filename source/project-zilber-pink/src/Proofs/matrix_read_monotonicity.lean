module

public import Proofs.matrix_norm_submodule
public import Proofs.bounded_lattice_norm_limit

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_4.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem row_entries_in_ideal {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {X : M.Sub Unit} {x : μ → M.W} (hx : x ∈ (pow μ X).1)
    (p : Matrix κ μ ℚ) (k : κ) : (fun _ => multiplicative_action_instance _ p x k) ∈ X.1 :=
  le_iff_forall_b_le.1 ((pow_map_le_pow_interval_module_maps (Matrix.of fun (_ : Unit) m => p k m) X).trans (sub_pow_unit_eq_id X).le)
    (mem_map_iff_exists.2 ⟨x, hx, funext fun _ => by simp [mulVec_apply_x]⟩)

private theorem pow_le_join_sup {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit)
    (X : M.Sub Unit) : pow μ X ≤ row_at_label p fun k => K k ⊔ X :=
  le_iff_forall_b_le.2 fun _ hx => mem_kernel_matrix_iff.2 fun k => le_iff_forall_b_le.1 le_sup_right (row_entries_in_ideal hx p k)

section weight_formula_mid_range
variable {M : strict_complete_distance.{0} ℚ} {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (W : algebraic_cocycle_data M A B) (hBA : B ≤ A)
include hBA

theorem read_rel_toReal {S : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    finite_strict_complete_distance.theta_log_map (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [finite_strict_complete_distance.theta_log_map, ← W.read_pow_eq_bot μ, W.read_rel_eq_M_rel μ _ _ hB hA le_rfl (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hBA)]

theorem read_distributes_over_join (q : Matrix μ ι ℚ) {U : ι → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (growth_from_cols q U ⊔ pow μ B) = growth_from_cols q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hV i : U i ⊔ B ≤ A := sup_le (hU i) hBA
  have hc (i : ι) : vec_single_of_vanishing (fun m => q m i) (U i ⊔ B) ⊔ pow μ B ≤ pow μ A :=
    sup_le ((sub_vector_le_pow _ _).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (hV i))) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hBA)
  have key (s : Finset ι) :
      W.read μ ((s.sup fun i => vec_single_of_vanishing (fun m => q m i) (U i ⊔ B)) ⊔ pow μ B) =
      s.sup fun i => vec_single_of_vanishing (fun m => q m i) (W.read Unit (U i ⊔ B)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, bot_sup_eq]; exact W.read_pow_eq_bot μ
    | insert j s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.h_pow_squeeze μ _ _ le_sup_right
        (hc j) le_sup_right (sup_le (Finset.sup_le fun i _ => le_sup_left.trans (hc i))
        (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hBA)), ih]
      exact congrArg (· ⊔ _) (W.pow_le_bound_2 _ (U j ⊔ B) ((sub_pow_unit_eq_id B).trans_le le_sup_right)
        ((hV j).trans_eq (sub_pow_unit_eq_id A).symm))
  refine Eq.trans (congrArg _ (le_antisymm (sup_le_sup_right (sup_norm_le_if_columns_bounded fun i => ?_) _)
    (sup_le (sup_norm_le_if_columns_bounded fun i => ?_) le_sup_right))) (key univ)
  · exact (image_monotone_subset _ le_sup_left).trans (column_valuation_bounded_by_matrix_norm q (fun i => U i ⊔ B) i)
  · rw [valuation_preserves_sup]
    exact sup_le ((column_valuation_bounded_by_matrix_norm q U i).trans le_sup_left) ((sub_vector_le_pow _ _).trans le_sup_right)

theorem read_inf_matrix_join (p : Matrix κ μ ℚ) {K : κ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hB : ∀ k, B ≤ K k)
    (hA : ∀ k, K k ≤ A) : W.read μ (pow μ A ⊓ row_at_label p K) = row_at_label p fun k => W.read Unit (K k) := by
  classical
  have b_close_to_one := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (ι := μ) hBA
  have hr k : pow μ B ≤ (K k).preimage_2 fun _ m => p k m :=
    map_le_comap_iff.1 ((pow_map_le_pow_interval_module_maps _ B).trans ((sub_pow_unit_eq_id B).trans_le (hB k)))
  suffices ∀ s : Finset κ, W.read μ (pow μ A ⊓ s.inf fun k => (K k).preimage_2 fun _ m => p k m) =
      s.inf fun k => (W.read Unit (K k)).preimage_2 fun _ m => p k m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq]; exact W.read_pow_is_top μ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_inf_distributes μ _ _
      (le_inf b_close_to_one (hr j)) inf_le_left (le_inf b_close_to_one (Finset.le_inf fun k _ => hr k)) inf_le_left,
      ih, W.bound_condition (fun _ m => p j m) (K j) ((sub_pow_unit_eq_id B).trans_le (hB j))
        ((hA j).trans_eq (sub_pow_unit_eq_id A).symm)]
end weight_formula_mid_range

def tag_of {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section section_name_98
variable {C R : Type} {r : finite_generation_bound C R} (ρ : relation_data_indexed_norm_entropy_fiber r) {c₀ : C} {r₀ : R}

theorem r_reflexive_submodule_rank_relation_2 (u : C) : r.column_monotone_in_tag u u := fun _ _ _ _ => le_rfl
theorem r_reflexive_submodule_rank_relation_3 (τ : R) : r.row_monotone_in_tag τ τ := fun _ _ _ _ => le_rfl

theorem rel_equals_N_submodule_rank_relation_3 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (growth_from_cols q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rw [Matrix.one_mul] at h
  rw [← identity_matrix_pow_eq]
  exact h

theorem U_le_high_of_finite_family (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem low_bound_le_K_component (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem U_pair_le_sup_K {u : C} (h : r.column_monotone_in_tag u c₀) (c : ℝ) (k₀ : Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.U_bound_via_relation h c fun _ : Unit => k₀).trans (sup_le_sup_left (low_bound_le_K_component ρ _ ()) _)

theorem matrix_column_in_high (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (growth_from_cols q (ρ.U ∘ a)).1) : (fun _ => multiplicative_action_instance _ p x k) ∈ (ρ.high a).1 :=
  row_entries_in_ideal (le_iff_forall_b_le.1 (matrix_norm_bounded_by_pow q (U_le_high_of_finite_family ρ a)) hx) p k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.column_monotone_in_tag (a i) c₀) (hb : ∀ k, r.row_monotone_in_tag (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem inf_le_matrix_join :
    growth_from_cols q (ρ.U ∘ tag_of 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ row_at_label p (ρ.K ∘ tag_of 0 b) :=
  le_iff_forall_b_le.2 fun _ hx => mem_kernel_matrix_iff.2 fun k => le_iff_forall_b_le.1 (ρ.K_bound_via_relation (hb k) 0 (tag_of 0 a))
    ⟨row_entries_in_ideal hx.2 p k, matrix_column_in_high ρ _ q p k hx.1⟩

include hb in
theorem N_plus_rel_decomposition [DecidableEq μ] :
    r.N (tag_of 0 b) (tag_of 0 a) (p * q) +
      ρ.M.rel (growth_from_cols q (ρ.U ∘ tag_of 0 a) ⊓ row_at_label p (ρ.K ∘ tag_of 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (tag_of 0 fun _ => r₀) (tag_of 0 a) q := by
  have h := ρ.M.rel_add (le_inf inf_le_left (inf_le_matrix_join ρ (a := a) hb q p)) inf_le_left
  rw [ρ.M.rel_inf_eq_rel, ρ.M.rel_inf_eq_rel, rel_equals_N_submodule_rank_relation_3 ρ, ρ.rel_eq,
    ρ.M.rel_meet_congr (B' := pow μ (ρ.K ⟨r₀, 0⟩)) (inf_congr_left
    (inf_le_inf_right _ inf_le_left) (inf_le_right.trans inf_le_right))] at h
  exact h.symm

include ha hb in
theorem lattice_distributive_identity :
    (growth_from_cols q (ρ.U ∘ tag_of 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓
        row_at_label p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      growth_from_cols q (ρ.U ∘ tag_of 0 a) ⊓ row_at_label p (ρ.K ∘ tag_of 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (pow_le_join_sup p _ _), sup_comm]
  congr 1
  refine le_antisymm (le_inf inf_le_left (le_iff_forall_b_le.2 fun x hx => mem_kernel_matrix_iff.2 fun k => ?_))
    (le_inf inf_le_left (le_iff_forall_b_le.2 fun x hx => mem_kernel_matrix_iff.2 fun k => ?_))
  · let a' : Option ι → Tag C := fun o => o.elim ⟨c₀, 0⟩ (tag_of 0 a)
    have hk := mem_kernel_matrix_iff.1 hx.2 k
    rw [submodule_sup_carrier] at hk
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hk
    have hz' : z ∈ (ρ.high a').1 := by
      rw [← add_sub_cancel_left u z, e]
      exact sub_mem (le_iff_forall_b_le.1 (Finset.sup_le fun i _ => U_le_high_of_finite_family ρ a' (some i) :
        ρ.high (tag_of 0 a) ≤ _) (matrix_column_in_high ρ _ q p k hx.1)) (le_iff_forall_b_le.1 (U_le_high_of_finite_family ρ a' none) hu.1)
    rw [← e]
    exact add_mem hu.2 (le_iff_forall_b_le.1 (ρ.K_bound_via_relation (hb k) 0 a') ⟨hz, hz'⟩)
  · let b' : Bool → Tag R := fun t => cond t ⟨b k, 0⟩ ⟨r₀, 0⟩
    have hy := le_iff_forall_b_le.1 (Finset.sup_le fun i _ => ρ.U_bound_via_relation (ha i) 0 b' :
      ρ.high (tag_of 0 a) ≤ _) (matrix_column_in_high ρ _ q p k hx.1)
    rw [submodule_sup_carrier] at hy
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hy
    rw [submodule_sup_carrier, ← e]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ (le_iff_forall_b_le.1 (low_bound_le_K_component ρ b' false) hz)
    rw [← add_sub_cancel_right u z, e]
    exact sub_mem (mem_kernel_matrix_iff.1 hx.2 k) (le_iff_forall_b_le.1 (low_bound_le_K_component ρ b' true) hz)

abbrev parameter_conditions (c₀ : C) (r₀ : R) := algebraic_cocycle_data ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : parameter_conditions ρ c₀ r₀)

def g_S_bound (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def equiv_extension_pointwise_iff (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem sub_u_at_c0_is_top : g_S_bound W c₀ = ⊤ := by rw [g_S_bound, ← W.read_pow_is_top Unit, sub_pow_unit_eq_id]

theorem at_r0_is_bot : equiv_extension_pointwise_iff W r₀ = ⊥ := by
  rw [equiv_extension_pointwise_iff, sup_eq_right.2 (inf_le_right (a := ρ.U ⟨c₀, 0⟩)), ← W.read_pow_eq_bot Unit, sub_pow_unit_eq_id]

include ha hb in
theorem meets_inf_eq_diff :
    finite_strict_complete_distance.theta_log_map (M := W.N) (growth_from_cols q (fun i => g_S_bound W (a i)) ⊓ row_at_label p fun k => equiv_extension_pointwise_iff W (b k)) =
      r.N (tag_of 0 fun _ => r₀) (tag_of 0 a) q - r.N (tag_of 0 b) (tag_of 0 a) (p * q) := by
  classical
  have hU i : (ρ.U ∘ tag_of 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := U_pair_le_sup_K ρ (ha i) 0 _
  have hP := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (ι := μ) (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ ρ.U ⟨c₀, 0⟩ ⊔ _)
  have hC := sup_le (matrix_norm_bounded_by_pow q hU) hP
  have e := N_plus_rel_decomposition ρ (a := a) hb q p
  have kernel_nonzero := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans_eq e)
  rw [show (growth_from_cols q fun i => g_S_bound W (a i)) = _ from (read_distributes_over_join W le_sup_right q hU).symm,
    show (row_at_label p fun k => equiv_extension_pointwise_iff W (b k)) = _ from (read_inf_matrix_join W le_sup_right p (K := fun k =>
      ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (fun _ => le_sup_right)
      fun _ => sup_le_sup_right inf_le_left _).symm,
    ← W.read_inf_distributes μ _ _ le_sup_right hC (le_inf hP (pow_le_join_sup p _ _)) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hC, lattice_distributive_identity ρ ha hb q p,
    read_rel_toReal W le_sup_right le_sup_right (sup_le (inf_le_left.trans (matrix_norm_bounded_by_pow q hU)) hP),
    ρ.M.rel_sup_right_eq_submodule_relation_properties]
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top kernel_nonzero, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  linarith

include ha in
theorem sup_only_eq_rN :
    finite_strict_complete_distance.theta_log_map (M := W.N) (growth_from_cols q fun i => g_S_bound W (a i)) = r.N (tag_of 0 fun _ => r₀) (tag_of 0 a) q := by
  have h := meets_inf_eq_diff (b := Empty.elim) (hb := fun k => k.elim) (p := 0) (W := W) ha q
  rwa [kernel_empty_index_eq_top, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem row_sub_norm_eq [DecidableEq μ] : finite_strict_complete_distance.theta_log_map (M := W.N) (row_at_label p fun k => equiv_extension_pointwise_iff W (b k)) =
    r.N (tag_of 0 fun _ => r₀) (tag_of 0 fun _ => c₀) (1 : Matrix μ μ ℚ) -
      r.N (tag_of 0 b) (tag_of 0 fun _ => c₀) p := by
  have h := meets_inf_eq_diff (a := fun _ : μ => c₀) (ha := fun _ => r_reflexive_submodule_rank_relation_2 c₀) (hb := hb)
    (q := 1) (p := p) (W := W)
  rwa [sub_u_at_c0_is_top, identity_span_eq, identity_matrix_pow_eq, submodule_rank_relation.pow_top_eq_top_submodule_rank_relation_3, top_inf_eq, Matrix.mul_one] at h
end section_name_98

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
