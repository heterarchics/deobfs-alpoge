module
public import Proofs.basis_evaluation_hom
public import Proofs.extension_error_bounds
public import Proofs.basis_unit_mod_powers

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem independence_preservation_field_valuation_galois {Γ Δ Θ : Type} [Fintype Γ] {X : saturation_set → Γ} (hX : proper_analytic_action_data X) {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep X Z) {E : saturation_set → Θ} (hE : Loc E) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z ∧ Indep X (pair_height_add Z (loc_action g E)) := by
  classical
  obtain ⟨I, h_depends_on_7, hXI⟩ := independent_family_measure.two_loc_share_finite_set one_point_weighted_sum_probabilistic_independence_bounds hX.1
  have hci : conditionally_independent Z E Z := by
    refine ⟨one_point_weighted_sum_probabilistic_independence_bounds, hE, one_point_weighted_sum_probabilistic_independence_bounds, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : probability_x (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = c) = probability_x (fun ω => E ω = z ∧ Z ω = c) :=
        independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : probability_x (fun ω => Z ω = c ∧ Z ω = c) = probability_x (fun ω => Z ω = c) :=
        independent_family_measure.probability_congr fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : probability_x (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = e) = 0 :=
        independent_family_measure.probability_of_false_event fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : probability_x (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        independent_family_measure.probability_of_false_event fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_u_mem_2, h_witt_in_filter⟩ := hci.equiv_basis_exists (fun _ _ h => h) h_depends_on_7
  have hT : Indep (coordinate_projection_probabilistic_independence_bounds I₁) (pair_height_add X Z) :=
    indep_of_disjoint_index_sets (independent_family_measure.depends_on_projection I₁)
      (by simpa using independent_family_measure.span_depends_on hXI h_depends_on_7) hd.symm
  have h_norm_le_t : Indep X (pair_height_add (coordinate_projection_probabilistic_independence_bounds I₁) Z) := (Indep.shift_associativity hT hXZ).2
  refine ⟨g, h_u_mem_2, h_norm_le_t.mono (independent_family_measure.Z_independent_of_itself X) fun ω ω' h => ?_⟩
  simp only [pair_height_add, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, h_witt_in_filter ω ω' (by simp only [pair_height_add, Prod.mk.injEq]; exact ⟨h.2, h.1⟩)⟩

theorem extended_independence_construction {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : saturation_set → Γ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (height_bound_bilinear : Function.Bijective (basis_evaluation_map b ρ)) {X : saturation_set → uniform_ball D N} (hX : proper_analytic_action_data X)
    (hXZ : Indep X Z) {t : σ → saturation_set → ZMod m} (ht : ∀ β, measurable_wrt (t β) Z) {E : σ → saturation_set → ZMod m}
    (hE : proper_analytic_action_data (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → saturation_set → ZMod m, proper_analytic_action_data (fun ω α => E' α ω) ∧
      (∀ β, probability_x (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ probability_x (fun ω => E β ω ≠ t β ω)) ∧
      probability_x (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (inv_apply_2 b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  set frame_structure_pade_approximation_main : saturation_set → (σ → ZMod m) := fun ω β => E β ω with jacobian_nondegenerate
  obtain ⟨g, h_u_mem_2, indep_transfer_2⟩ := independence_preservation_field_valuation_galois hX one_point_weighted_sum_probabilistic_independence_bounds hXZ hE.1
  set E₁ : saturation_set → (σ → ZMod m) := loc_action g frame_structure_pade_approximation_main with h_approx_condition
  have proper_analytic_data_2 : proper_analytic_action_data E₁ := hE.loc_action g
  have finite_reindex_prop : Loc (pair_height_add Z E₁) := Loc.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds proper_analytic_data_2.1
  have h_x_le_u : proper_analytic_action_data fun o (_ : Unit) => X o := by
    exact independent_family_measure.equiv_preserves_valid_config hX
      { toFun := fun x (_ : Unit) => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
  have h_indep_20 : Indep (fun o (_ : Unit) => X o) (pair_height_add Z E₁) :=
    indep_transfer_2.mono (fun ω ω' h => by simp only [h]) (independent_family_measure.Z_independent_of_itself _)
  obtain ⟨F, Q, affine_theta_formula, hind, h_sum_bound_4⟩ :=
    multi_basis_approximation_mod_m (σ := Unit) (q := fun _ => N) (fun _ => b) h_x_le_u finite_reindex_prop h_indep_20 (fun _ => hm)
  have h_proper_analytic_15 : proper_analytic_action_data (pair_height_add (F ()) (Q ())) := by
    exact independent_family_measure.equiv_preserves_valid_config affine_theta_formula
      { toFun := fun f => f (), invFun := fun x (_ : Unit) => x, left_inv := fun f => funext fun u => by cases u; rfl,
        right_inv := fun _ => rfl }
  have h_im_pos_2 : proper_analytic_action_data (F ()) := independent_family_measure.joint_valid_implies_component_valid h_proper_analytic_15
  have h_proper_analytic_action_4 : proper_analytic_action_data fun ω => basis_evaluation_map b ρ (F () ω) :=
    independent_family_measure.equiv_preserves_valid_config h_im_pos_2 (Equiv.ofBijective _ height_bound_bilinear)
  have h_indep_29 : Indep (fun ω => basis_evaluation_map b ρ (F () ω)) E₁ :=
    hind.mono (fun ω ω' h => by
      have h' : F () ω = F () ω' := congrFun (congrArg (fun p => p.2.1) h) ()
      simp only [h']) fun ω ω' h => by
        simp only [pair_height_add, Prod.mk.injEq] at h
        exact h.2
  have h_lift_preserves_pair : proper_analytic_action_data (pair_height_add E₁ fun ω => basis_evaluation_map b ρ (F () ω)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨proper_analytic_data_2, h_proper_analytic_action_4, h_indep_29.symm⟩
  have hgt : ∀ β, loc_action g (t β) = t β := fun β => funext fun ω => ht β _ _ (congrFun h_u_mem_2 ω)
  refine ⟨fun α ω => Sum.elim (fun β => E₁ ω β) (fun τ => basis_evaluation_map b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · have h := independent_family_measure.equiv_preserves_valid_config h_lift_preserves_pair (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.pair_height_add (hE.1.comp fun s => s β) (one_point_weighted_sum_probabilistic_independence_bounds.pair_relation_base (ht β))).comp fun p : ZMod m × ZMod m => p.1 ≠ p.2
    have : (fun ω => (Sum.elim (fun β => E₁ ω β) (fun τ => basis_evaluation_map b ρ (F () ω) τ) (Sum.inl β)) ≠ t β ω) =
        loc_action g (fun ω => E β ω ≠ t β ω) := by
      funext ω
      simp only [Sum.elim_inl, h_approx_condition, loc_action, Function.comp_apply, jacobian_nondegenerate]
      rw [show t β (g.1.symm ω) = t β ω from congrFun (hgt β) ω]
    rw [this, prob_action_invariant g hloc]
  · refine le_trans (MeasureTheory.measureReal_mono fun ω
      (hω : ∃ τ, basis_evaluation_map b ρ (F () ω) τ ≠ ρ τ (inv_apply_2 b (X ω))) => ?_) (h_sum_bound_4 ())
    show inv_apply_2 b (X ω) ≠ inv_apply_2 b (F () ω) + (m : ℤ) • ∑ j, ((Q () ω j : ℕ) : ℤ) • b j
    intro h
    obtain ⟨τ, hτ⟩ := hω
    apply hτ
    rw [h, map_add, map_zsmul, zsmul_eq_mul, ring_hom_map_basis_expansion]
    simp [basis_evaluation_map, ZMod.natCast_zmod_val]

end additive_combinatorics_sieve.Field
