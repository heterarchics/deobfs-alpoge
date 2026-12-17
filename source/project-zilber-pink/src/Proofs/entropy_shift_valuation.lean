module
public import Proofs.valuation_sub_level_sets
import Proofs.lattice_homomorphism_construction
import Proofs.submodule_scalar_action

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}

theorem nonempty_entropy_decomposition_determinant_6 (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) : Nonempty (valuation_data_entropy_decomposition_determinant_2 Q f) :=
  ⟨is_upper_bound_valuation.construct_lattice_hom (hf.matrix_function_struct_instance hQ h).nonempty_realization.some⟩

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f) (hQ : closed_property Q)
theorem u_maps_to_tangent_line {x : path_x N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem to_single_shift {x : path_x N} (hx : Q x) (hf : entropy_admissibility Q f) (ϑ : ℝ) :
    R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.T.nat_poly_bound_growth_bound_predicates (-ϑ) (R.U x)) = ϑ := by
  simpa [zeta_measure_structure.sup_of_scaled_elements, matroid_structure_entropy_decomposition_determinant_4.Sub.one_matrix_is_id] using (R.value (zeta_measure_structure.sup_of_scaled_elements (fun _ : Unit => x) fun _ => ϑ)
    (zeta_measure_structure.indexed_family_preserves_Q (fun _ => hx) _)).trans (hf.diag _ _ fun _ => hx)
private theorem to_join_shifts {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.T.nat_poly_bound_growth_bound_predicates (-β) (R.U x) ⊔ R.T.nat_poly_bound_growth_bound_predicates (-β') (R.U x')) = f (zeta_measure_structure.iterate_R_ge_two x β x' β') := by
  rw [← R.value _ (zeta_measure_structure.pair_construction_preserves_Q hx hx' β β'), matroid_structure_entropy_decomposition_determinant_4.Sub.bool_indexed_sup_decomposition]
  simp [zeta_measure_structure.iterate_R_ge_two, matroid_structure_entropy_decomposition_determinant_4.Sub.one_is_id]
theorem rel_toReal_shifted {x x' : path_x N} (hx : Q x) (hx' : Q x') (hf : entropy_admissibility Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.nat_poly_bound_growth_bound_predicates (-ϑ) (R.U x'))).toReal = f (zeta_measure_structure.pair_height_add x x' ϑ) - ϑ := by
  have e := R.to_join_shifts hx hx' 0 ϑ
  rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem x hx), hf.pair_f_value_decomposition hx hx', sub_zero, add_zero] at e
  rw [ring_like_structure_on_relation.rel_toReal_eq_rel (R.u_maps_to_tangent_line hx) (ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.u_maps_to_tangent_line hx')), e, R.to_single_shift hx' hf]
private theorem shift_component_equals {x : path_x N} (hx : Q x) (s : ℝ) :
    (shifted_valued_lattice.shift s (⟨_, R.u_maps_to_tangent_line hx⟩ : R.T.L Unit)).1 = R.T.nat_poly_bound_growth_bound_predicates (-s) (R.U x) := by
  have e := R.T.h_power_shift (-s) ⟨_, R.u_maps_to_tangent_line hx⟩
  rw [neg_neg] at e
  exact e.symm
private theorem shift_increases_element {x : path_x N} (hx : Q x) {s : ℝ} (hs : 0 ≤ s) :
    (⟨_, R.u_maps_to_tangent_line hx⟩ : R.T.L Unit) ≤ shifted_valued_lattice.shift s ⟨_, R.u_maps_to_tangent_line hx⟩ := by
  exact ((ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem x hx)).symm.le.trans (ring_like_structure_on_relation.antitone_in_time (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.shift_component_equals hx s).ge
private theorem rel_shift_formula_tangent_valuation_rate_functionals {x x' : path_x N} (hx : Q x) (hx' : Q x') (hf : entropy_admissibility Q f) (r : ℝ) :
    valued_lattice.rel (⟨_, R.u_maps_to_tangent_line hx⟩ : R.T.L Unit) (shifted_valued_lattice.shift r ⟨_, R.u_maps_to_tangent_line hx'⟩) = f (zeta_measure_structure.pair_height_add x x' r) - r := by
  have m := admissible_lattice_structure_entropy_decomposition_determinant_3.height_modular_law (⟨_, R.u_maps_to_tangent_line hx⟩ : R.T.L Unit) (shifted_valued_lattice.shift r ⟨_, R.u_maps_to_tangent_line hx'⟩)
  have e := R.rel_toReal_shifted hx hx' hf r
  rw [ring_like_structure_on_relation.rel_toReal_eq_rel (R.u_maps_to_tangent_line hx) (ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.u_maps_to_tangent_line hx'))] at e
  simp only [Sublattice.coe_sup, Sublattice.coe_inf, R.shift_component_equals hx'] at m
  change R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U x) - R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U x ⊓ (shifted_valued_lattice.shift r _ : R.T.L Unit).1) = _
  rw [R.shift_component_equals hx']
  linarith
private theorem integrable_on_shifted_relation {x x' : path_x N} (hx : Q x) (hx' : Q x') (hf : entropy_admissibility Q f) {d : ℝ}
    (h : ∀ r, f (zeta_measure_structure.pair_height_add x x' r) - r ≤ gaussian_truncated_expectation d r) : IntegrableOn (fun r =>
      valued_lattice.rel (⟨_, R.u_maps_to_tangent_line hx⟩ : R.T.L Unit) (shifted_valued_lattice.shift r ⟨_, R.u_maps_to_tangent_line hx'⟩)) (Set.Ioi 0) := by
  refine antitone_nonneg_dominated_is_integrable (fun r r' hr => ?_) (fun r => ?_) (d := d) fun r => ?_
  · refine sub_le_sub_left (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf_left _ ?_)) _
    rw [show r' = r + (r' - r) by ring, shifted_valued_lattice.shift_add]
    exact (shifted_valued_lattice.shift r).monotone (R.shift_increases_element hx' (sub_nonneg.2 hr))
  · exact sub_nonneg.2 (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 inf_le_left)
  · exact (R.rel_shift_formula_tangent_valuation_rate_functionals hx hx' hf r).trans_le (h r)
include hQ in
theorem existence_zero_point (hf : entropy_admissibility Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' →
      f (zeta_measure_structure.pair_height_add x x' ϑ) ≤ ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ) {x : path_x N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U x) = 0 := by
  have hb : (shifted_valued_lattice.base : R.T.L Unit) = ⟨_, R.u_maps_to_tangent_line hQ.zero⟩ :=
    Subtype.ext ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id R.T.o).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.u_maps_to_tangent_line hx⟩, fun s hs => R.shift_increases_element hx hs, ?_, ?_⟩, rfl, ?_⟩
  · exact hb ▸ R.integrable_on_shifted_relation hx hQ.zero hf fun r => (hQ.J_at_zero_le_dist hp hx r).1
  · exact hb ▸ R.integrable_on_shifted_relation hQ.zero hx hf fun r => (hQ.J_at_zero_le_dist hp hx r).2
  · simpa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem x hx)] using R.to_single_shift hx hf 0
include hQ in
theorem exists_zero_coordinate (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) {x : path_x N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U x) = 0 :=
  R.existence_zero_point hQ hf.f_prime_additive (fun I x x' ϑ => is_upper_bound_valuation.second_component_le_Q h hf I x x' ϑ) hx
include hQ in
private theorem evaluation_of_scaled_configuration {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.T.holds_for_small_eta φ (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image s.v fun i => R.T.nat_poly_bound_growth_bound_predicates (-s.β i) (R.U (s.x i)))) = f (s.holds_for_small_eta φ) := by
  rw [← R.value _ (zeta_measure_structure.solution_satisfies_property hQ.zero hx φ)]
  have e : (fun i => R.T.nat_poly_bound_growth_bound_predicates (-(s.holds_for_small_eta φ).β i) (R.U ((s.holds_for_small_eta φ).x i))) =
      Sum.elim (fun i => R.T.nat_poly_bound_growth_bound_predicates (-s.β i) (R.U (s.x i))) fun _ => R.T.nat_poly_bound_growth_bound_predicates φ R.T.o := by
    funext i; rcases i with i | i <;> simp [zeta_measure_structure.holds_for_small_eta, R.U_zero]
  rw [e, show (s.holds_for_small_eta φ).v = Matrix.fromCols s.v 1 from rfl, matroid_structure_entropy_decomposition_determinant_4.Sub.from_cols_span_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.span_identity_matrix, ring_like_structure_on_relation.holds_for_small_eta,
    ring_like_structure_on_relation.power_le_exp_ge_two _ (R.U_zero ▸ R.mem _ hQ.zero)]
include hQ in
theorem evaluation_scaling_property {infinite_place_coefficient_data : Type} (x x' : infinite_place_coefficient_data → path_x N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = path_x.integrable_zero_2 ∧ x' a = path_x.integrable_zero_2) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (β : κ → ℝ),
      has_standard_column_property v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (boolean_component_weight : surjective_pair_condition v) (a : κ → infinite_place_coefficient_data) (β : κ → ℝ) :
    R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.T.nat_poly_bound_growth_bound_predicates (c * β i) (R.U (x' (a i)))) =
      c * R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.T.nat_poly_bound_growth_bound_predicates (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  have mem : ∀ (y : infinite_place_coefficient_data → path_x N), (∀ a, Q (y a)) → ∀ γ : κ → ℝ,
      matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun i => R.T.nat_poly_bound_growth_bound_predicates (γ i) (R.U (y (a i)))) ∈ R.T.L ρ := fun y hy γ =>
    R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_second_in_B boolean_component_weight fun i => ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.u_maps_to_tangent_line (hy _))
  have key : ∀ φ, R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.T.holds_for_small_eta (c * φ) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.T.nat_poly_bound_growth_bound_predicates (c * β i) (R.U (x' (a i))))) =
      c * R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.T.holds_for_small_eta φ (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.T.nat_poly_bound_growth_bound_predicates (β i) (R.U (x (a i))))) := fun φ => by
    have h₁ := R.evaluation_of_scaled_configuration hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
    have h₂ := R.evaluation_of_scaled_configuration hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
    simp only [neg_neg] at h₁ h₂
    rw [h₁, h₂]
    have u : has_standard_column_property (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j => ⟨Sum.inr j, fun j' => by
      simp [Matrix.one_apply]⟩
    simp only [zeta_measure_structure.holds_for_small_eta]
    convert e _ (Sum.elim a fun _ => z) (Sum.elim (fun i => -β i) fun _ => -φ) u using 3 <;>
      (try simp only [zeta_measure_structure.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
  refine tendsto_nhds_unique (((ring_like_structure_on_relation.degree_tendsto_at_top (mem x' hx' _)).comp
    (tendsto_id.const_mul_atTop hc)).congr key) ((ring_like_structure_on_relation.degree_tendsto_at_top (mem x hx _)).const_mul c)
include hQ in
theorem pi_group_action_lift (hf : entropy_admissibility Q f) :
    ∃ a : R.T.group_action_on_matroid (exists_renaming_subgroup N), ∀ (g : exists_renaming_subgroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim path_x.integrable_zero_2 Subtype.val) := fun o => by
    cases o <;> simp [hQ.zero, Subtype.prop]
  obtain ⟨a, ha⟩ := R.T.pi_group_action_lift _ R.gen (Γ := exists_renaming_subgroup N)
    (fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p => by simp [path_x.move_identity])
    (fun g h p => by simp [path_x.move_mul]) (fun g ρ κ _ _ v p boolean_component_weight => by
      simpa using R.evaluation_scaling_property hQ (fun o : Option {x // Q x} => o.elim path_x.integrable_zero_2 Subtype.val)
        (fun o => (o.elim path_x.integrable_zero_2 Subtype.val).move g.1) hq (fun o => hQ.move (hq o) g.2)
        ⟨none, rfl, path_x.move_zero_fixed _⟩ 1 (fun w b γ hw => by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i => hq (b i), hw⟩ g.2)
        one_pos v boolean_component_weight (fun i => some (p i).1) fun i => (p i).2)
    ⟨(⟨path_x.integrable_zero_2, hQ.zero⟩, 0), by simp [R.U_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ho], fun g => by
      simp [path_x.move_zero_fixed, R.U_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ho]⟩
    (fun t p => ⟨(p.1, t + p.2), ring_like_structure_on_relation.add_apply_2 _ _ (R.mem _ p.1.2),
      fun g => ring_like_structure_on_relation.add_apply_2 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx => by
    simpa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem _ hx), ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : zeta_measure_structure N Unit Bool, s.is_basis_x Q → (s.column_update true q t).is_basis_x Q → f (s.column_update true q t) = f s)
include H
include hQ
private theorem evaluation_shift_invariance {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.T.nat_poly_bound_growth_bound_predicates (-β) (R.U x) ⊔ (R.T.nat_poly_bound_growth_bound_predicates (-(β' + t)) (R.U x')).smul q) =
      R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.T.nat_poly_bound_growth_bound_predicates (-β) (R.U x) ⊔ R.T.nat_poly_bound_growth_bound_predicates (-β') (R.U x')) := by
  have boolean_component_weight : ((zeta_measure_structure.iterate_R_ge_two x β x' β').column_update true q t).is_basis_x Q :=
    ⟨fun b => by cases b <;> simpa [zeta_measure_structure.column_update, zeta_measure_structure.iterate_R_ge_two], fun _ => ⟨false, fun _ => by simp [zeta_measure_structure.column_update, zeta_measure_structure.iterate_R_ge_two]⟩⟩
  rw [R.to_join_shifts hx hx', ← H _ (zeta_measure_structure.pair_construction_preserves_Q hx hx' β β') boolean_component_weight, ← R.value _ boolean_component_weight, matroid_structure_entropy_decomposition_determinant_4.Sub.bool_indexed_sup_decomposition]
  simp [zeta_measure_structure.column_update, zeta_measure_structure.iterate_R_ge_two, matroid_structure_entropy_decomposition_determinant_4.Sub.one_is_id, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_module_scalar_map, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_smul_eq_map_diag]
private theorem evaluation_shift_property {x : path_x N} (hx : Q x) : R.T.good_shift_structure q t (R.U x) := by
  have hU := R.mem x hx
  have hA : (R.T.nat_poly_bound_growth_bound_predicates (-t) (R.U x)).smul q ∈ R.T.C Unit := ring_like_structure_on_relation.sub_smul_mem_closure q (R.T.power_in_span _ _ hU)
  have le : (R.T.nat_poly_bound_growth_bound_predicates (-t) (R.U x)).smul q ≤ R.U x := by
    have v := R.evaluation_shift_invariance hQ H hx hx 0 0
    simp only [neg_zero, zero_add, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hU, sup_idem] at v
    have hAB : R.U x ⊔ (R.T.nat_poly_bound_growth_bound_predicates (-t) (R.U x)).smul q ∈ R.T.L Unit := by
      rw [sup_comm, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_smul_eq_map_diag]
      exact R.T.map_sup_mem_2 _ _ (ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.u_maps_to_tangent_line hx)) _ (R.u_maps_to_tangent_line hx)
    exact le_sup_right.trans (ring_like_structure_on_relation.weight_antisymm_on_levels (R.u_maps_to_tangent_line hx) hAB le_sup_left v.le).ge
  have e : (R.T.nat_poly_bound_growth_bound_predicates (-t) (R.U x)).smul q = R.U x := le_antisymm le (ring_like_structure_on_relation.le_of_shift_le hU hA fun φ => by
    refine (ring_like_structure_on_relation.shift_zero_le_id _ _).trans (ring_like_structure_on_relation.weight_antisymm_on_levels (ring_like_structure_on_relation.shift_maps_into_level_set _ hA) (ring_like_structure_on_relation.shift_maps_into_level_set _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.evaluation_shift_invariance hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hU, R.U_zero] at v
    simp only [ring_like_structure_on_relation.holds_for_small_eta, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id, sup_comm _ (R.T.nat_poly_bound_growth_bound_predicates (φ : ℝ) R.T.o), v, le_refl])
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.nat_poly_bound_growth_bound_predicates t) e, ring_like_structure_on_relation.map_smul_commute t q (R.T.power_in_span _ _ hU), ← ring_like_structure_on_relation.add_apply_2 _ _ hU, add_neg_cancel,
    ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hU]
private theorem subset_smul_equals_shift {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.nat_poly_bound_growth_bound_predicates t S :=
  (ring_like_structure_on_relation.good_shift_structure.of_C (R.U_zero ▸ R.evaluation_shift_property hQ H hQ.zero) R.gen
    (fun p => (R.evaluation_shift_property hQ H p.1.2).nat_poly_bound_growth_bound_predicates p.2) hS).eq
end Scalar
end valuation_data_entropy_decomposition_determinant_2
theorem valuation_data_entropy_decomposition_determinant_2.val_is_valuation {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 Q (Δ ℓ)) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) :
    R.T.scalar_map_padic_val_property ℓ :=
  ring_like_structure_on_relation.prime_implies_shift_lift_convexity_3 (fun _ hS => R.subset_smul_equals_shift hQ (q := ℓ) (t := 1)
    (fun s hs hs' => h.limit_of_primewise_limit.prime ℓ hℓ s true hs hs') hS) hℓ
theorem valuation_data_entropy_decomposition_determinant_2.zero_map_to_module (R : valuation_data_entropy_decomposition_determinant_2 Q J) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) : R.T.scalar_map_trivial_property := by
  intro ι _ _ S hS q hq
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_smul_eq_map_diag, R.subset_smul_equals_shift hQ (t := 0) (fun s hs hs' => h.unit s true q hq hs hs') hS, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hS]
set_option linter.unusedVariables false in
theorem is_upper_bound_valuation.tag_submodule_bounded_by_filtration (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ) (x' : κ → path_x N) (hs : s.is_basis_x Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (zeta_measure_structure.pair_height_add (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.f_prime_additive.f_full_update_bound (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.f_prime_additive.val_swap_inequality (hx' i) (hs.1 i), hf.f_prime_additive.pair_f_value_decomposition (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (zeta_measure_structure.pair_construction_preserves_Q (hs.1 i) (hx' i) 0 0)

end entropy_decomposition_determinant
