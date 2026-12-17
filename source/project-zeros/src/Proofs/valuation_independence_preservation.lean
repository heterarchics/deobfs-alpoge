module
public import Proofs.basis_evaluation_hom
public import Proofs.extension_error_bounds
public import Proofs.basis_unit_mod_prime_power

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem independence_preservation_field_valuation_galois {Γ Δ Θ : Type} [Fintype Γ] {X : product_finite_type → Γ} (hX : uniform_random_variable X) {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep X Z) {E : product_finite_type → Θ} (hE : Loc E) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z ∧ Indep X (shifted_pair Z (loc_action g E)) := by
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
  have hT : Indep (coordinate_projection_probabilistic_independence_bounds I₁) (shifted_pair X Z) :=
    indep_of_disjoint_index_sets (independent_family_measure.depends_on_projection I₁)
      (by simpa using independent_family_measure.span_depends_on hXI h_depends_on_7) hd.symm
  have h_norm_le_t : Indep X (shifted_pair (coordinate_projection_probabilistic_independence_bounds I₁) Z) := (Indep.associativity_x hT hXZ).2
  refine ⟨g, h_u_mem_2, h_norm_le_t.mono (independent_family_measure.indep_self X) fun ω ω' h => ?_⟩
  simp only [shifted_pair, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, h_witt_in_filter ω ω' (by simp only [shifted_pair, Prod.mk.injEq]; exact ⟨h.2, h.1⟩)⟩

theorem extended_independence_construction {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : product_finite_type → Γ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (height_bound_bilinear : Function.Bijective (basis_evaluation_map b ρ)) {X : product_finite_type → vec_mod_q D N} (hX : uniform_random_variable X)
    (hXZ : Indep X Z) {t : σ → product_finite_type → ZMod m} (ht : ∀ β, measurable_wrt (t β) Z) {E : σ → product_finite_type → ZMod m}
    (hE : uniform_random_variable (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → product_finite_type → ZMod m, uniform_random_variable (fun ω α => E' α ω) ∧
      (∀ β, probability_x (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ probability_x (fun ω => E β ω ≠ t β ω)) ∧
      probability_x (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (lift_vec_to_O b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  set etale_coordinate_sections : product_finite_type → (σ → ZMod m) := fun ω β => E β ω with jacobian_nondegenerate
  obtain ⟨g, h_u_mem_2, indep_transfer⟩ := independence_preservation_field_valuation_galois hX one_point_weighted_sum_probabilistic_independence_bounds hXZ hE.1
  set E₁ : product_finite_type → (σ → ZMod m) := loc_action g etale_coordinate_sections with h_approx_condition
  have proper_analytic_data_12 : uniform_random_variable E₁ := hE.loc_action g
  have finite_reindex_prop : Loc (shifted_pair Z E₁) := Loc.shifted_pair one_point_weighted_sum_probabilistic_independence_bounds proper_analytic_data_12.1
  have h_x_le_u : uniform_random_variable fun o (_ : Unit) => X o := by
    exact independent_family_measure.indep_equiv_map hX
      { toFun := fun x (_ : Unit) => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
  have h_indep_33 : Indep (fun o (_ : Unit) => X o) (shifted_pair Z E₁) :=
    indep_transfer.mono (fun ω ω' h => by simp only [h]) (independent_family_measure.indep_self _)
  obtain ⟨F, Q, affine_theta_formula, hind, h_sum_bound_3⟩ :=
    multi_basis_approximation_mod_m (σ := Unit) (q := fun _ => N) (fun _ => b) h_x_le_u finite_reindex_prop h_indep_33 (fun _ => hm)
  have h_proper_analytic_29 : uniform_random_variable (shifted_pair (F ()) (Q ())) := by
    exact independent_family_measure.indep_equiv_map affine_theta_formula
      { toFun := fun f => f (), invFun := fun x (_ : Unit) => x, left_inv := fun f => funext fun u => by cases u; rfl,
        right_inv := fun _ => rfl }
  have h_im_pos : uniform_random_variable (F ()) := independent_family_measure.indep_fst h_proper_analytic_29
  have h_proper_analytic_action_6 : uniform_random_variable fun ω => basis_evaluation_map b ρ (F () ω) :=
    independent_family_measure.indep_equiv_map h_im_pos (Equiv.ofBijective _ height_bound_bilinear)
  have h_indep_50 : Indep (fun ω => basis_evaluation_map b ρ (F () ω)) E₁ :=
    hind.mono (fun ω ω' h => by
      have h' : F () ω = F () ω' := congrFun (congrArg (fun p => p.2.1) h) ()
      simp only [h']) fun ω ω' h => by
        simp only [shifted_pair, Prod.mk.injEq] at h
        exact h.2
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair E₁ fun ω => basis_evaluation_map b ρ (F () ω)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨proper_analytic_data_12, h_proper_analytic_action_6, h_indep_50.symm⟩
  have hgt : ∀ β, loc_action g (t β) = t β := fun β => funext fun ω => ht β _ _ (congrFun h_u_mem_2 ω)
  refine ⟨fun α ω => Sum.elim (fun β => E₁ ω β) (fun τ => basis_evaluation_map b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · have h := independent_family_measure.indep_equiv_map h_lift_preserves_pair (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.shifted_pair (hE.1.comp fun s => s β) (one_point_weighted_sum_probabilistic_independence_bounds.pair_relation_base (ht β))).comp fun p : ZMod m × ZMod m => p.1 ≠ p.2
    have : (fun ω => (Sum.elim (fun β => E₁ ω β) (fun τ => basis_evaluation_map b ρ (F () ω) τ) (Sum.inl β)) ≠ t β ω) =
        loc_action g (fun ω => E β ω ≠ t β ω) := by
      funext ω
      simp only [Sum.elim_inl, h_approx_condition, loc_action, Function.comp_apply, jacobian_nondegenerate]
      rw [show t β (g.1.symm ω) = t β ω from congrFun (hgt β) ω]
    rw [this, prob_action_invariant g hloc]
  · refine le_trans (MeasureTheory.measureReal_mono fun ω
      (hω : ∃ τ, basis_evaluation_map b ρ (F () ω) τ ≠ ρ τ (lift_vec_to_O b (X ω))) => ?_) (h_sum_bound_3 ())
    show lift_vec_to_O b (X ω) ≠ lift_vec_to_O b (F () ω) + (m : ℤ) • ∑ j, ((Q () ω j : ℕ) : ℤ) • b j
    intro h
    obtain ⟨τ, hτ⟩ := hω
    apply hτ
    rw [h, map_add, map_zsmul, zsmul_eq_mul, ring_hom_map_basis_expansion]
    simp [basis_evaluation_map, ZMod.natCast_zmod_val]

end additive_combinatorics_sieve.Field
