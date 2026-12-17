module
public import Proofs.modular_assignment_setup
public import Proofs.ne_zero_sum_elim
public import Proofs.entropy_distance_bounds
public import Proofs.crt_decomposition_fibers

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace matrix_split_data

def sum_elim_zmod_pair {q q' : σ → ℕ} (Z : saturation_set → (α : σ) → ZMod (q α)) (X' : saturation_set → (α : σ) → ZMod (q' α)) :
    (β : σ ⊕ σ) → saturation_set → ZMod (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem same_kernel_implies_equivalence_zmod_density_equidistribution {Γ Δ : Type} {A : saturation_set → Γ} {B : saturation_set → Δ} (h : Setoid.ker A = Setoid.ker B) :
    measurable_wrt B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem density_monotone_equidistribution_zeta_properties_3 {A B : saturation_set → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

private theorem outer_measure_subadditive_zmod_encode_decode (A B : saturation_set → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem outer_measure_subadditivity_2 {ι : Type} [Fintype ι] (A : ι → saturation_set → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold probability_x
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem zmod_val_congruence_reduction {n m : ℕ} [NeZero m] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : f = ((z.val : ℕ) : ZMod m) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [h']
  push_cast
  simp

private theorem zmod_lift_recovery {n m : ℕ} [NeZero n] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : z = ((f.val + m * k : ℕ) : ZMod n) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [← h', ZMod.natCast_zmod_val]

private theorem zmod_offset_bounded {n m : ℕ} [NeZero m] (f : ZMod m) (k : Fin (n / m)) : f.val + m * (k : ℕ) < n := by
  have h1 := ZMod.val_lt f
  have h2 : (k : ℕ) + 1 ≤ n / m := k.isLt
  calc f.val + m * (k : ℕ) < m * ((k : ℕ) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

private theorem zmod_offset_injective {n m : ℕ} [NeZero m] {f f' : ZMod m} {k k' : Fin (n / m)}
    (h : ((f.val + m * (k : ℕ) : ℕ) : ZMod n) = ((f'.val + m * (k' : ℕ) : ℕ) : ZMod n)) : f = f' ∧ k = k' := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (zmod_offset_bounded f k),
    Nat.mod_eq_of_lt (zmod_offset_bounded f' k')] at h
  have hm : 0 < m := Nat.pos_of_neZero m
  have e1 : f.val = f'.val := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt f), Nat.mod_eq_of_lt (ZMod.val_lt f')] using this
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  rw [e1] at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

private def subset_insert_equiv (q q' : σ → ℕ) (m : ℕ) :
    ((β : σ ⊕ σ) → ZMod m × Fin (Sum.elim q q' β / m)) ≃
      ((σ → ZMod m) × ((α : σ) → Fin (q α / m))) × ((σ → ZMod m) × ((α : σ) → Fin (q' α / m))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem exists_disjoint_pair (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : saturation_set → (α : σ) → ZMod (q α)) (X' : saturation_set → (α : σ) → ZMod (q' α)) (I I' : Finset pair_index_type_entropy_decomposition_determinant),
      Disjoint I I' ∧ proper_analytic_action_data (pair_height_add Z X') ∧ measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) ∧ measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) Z ∧ measurable_wrt X' (coordinate_projection_probabilistic_independence_bounds I') ∧ measurable_wrt (coordinate_projection_probabilistic_independence_bounds I') X' := by
  obtain ⟨Z, I, -, h_mem_z_2, w_closure_le⟩ := setup_instance_with_nezero_nat ((α : σ) → ZMod (q α)) ∅
  obtain ⟨X', I', hd, h_det_unit, h_n_plus_one_x_lt_one⟩ := setup_instance_with_nezero_nat ((α : σ) → ZMod (q' α)) I
  have h_ker_eq : Setoid.ker Z = Setoid.ker (coordinate_projection_probabilistic_independence_bounds I) := by rw [ker_indicator_eq_partition]; exact independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 w_closure_le
  have kX : Setoid.ker X' = Setoid.ker (coordinate_projection_probabilistic_independence_bounds I') := by rw [ker_indicator_eq_partition]; exact independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h_n_plus_one_x_lt_one
  exact ⟨Z, X', I, I', hd, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_mem_z_2, h_det_unit, indep_of_disjoint_index_sets (independent_family_measure.is_implies_depends_on_independent_family_measure_3 w_closure_le)
    (independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_n_plus_one_x_lt_one) hd⟩, same_kernel_implies_equivalence_zmod_density_equidistribution h_ker_eq.symm, same_kernel_implies_equivalence_zmod_density_equidistribution h_ker_eq, same_kernel_implies_equivalence_zmod_density_equidistribution kX.symm,
    same_kernel_implies_equivalence_zmod_density_equidistribution kX⟩

theorem sum_elim_preserves_equidistribution {Z : saturation_set → (α : σ) → ZMod (q α)} {X' : saturation_set → (α : σ) → ZMod (q' α)} (h : proper_analytic_action_data (pair_height_add Z X')) :
    proper_analytic_action_data fun o β => sum_elim_zmod_pair Z X' β o := by
  convert independent_family_measure.equiv_preserves_valid_config h (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem independence_add_right {Z : saturation_set → (α : σ) → ZMod (q α)} {X' : saturation_set → (α : σ) → ZMod (q' α)} (h : proper_analytic_action_data (pair_height_add Z X')) :
    proper_analytic_action_data fun o α => coprimality_of_Z_up (fun o => Z o α) (inv_apply_2 fun o => X' o α) o := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, -, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  convert (Indep.apply_equiv_x one_point_weighted_sum_probabilistic_independence_bounds hI fun x : (α : σ) → ZMod (q' α) =>
    Equiv.addRight fun α => (((x α).val : ℤ) : ZMod (q α))).1 using 1
  funext o α
  rfl

theorem exists_approximate_decomposition_mod_m {Z : saturation_set → (α : σ) → ZMod (q α)} {X' : saturation_set → (α : σ) → ZMod (q' α)}
    (hU : proper_analytic_action_data (pair_height_add Z X')) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (F F' : saturation_set → σ → ZMod m) (Q : saturation_set → (α : σ) → Fin (q α / m)) (Q' : saturation_set → (α : σ) → Fin (q' α / m)),
      proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q')) ∧
        (∀ α, probability_x (fun o => inv_apply_2 (fun o => Z o α) o ≠ inv_apply_2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q α) ∧
        ∀ α, probability_x (fun o => inv_apply_2 (fun o => X' o α) o ≠ inv_apply_2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q' α := by
  have left_kernel_of_one_minus_eps := sum_elim_preserves_equidistribution hU
  obtain ⟨I, hI⟩ := left_kernel_of_one_minus_eps.1
  have hind : Indep (fun o β => sum_elim_zmod_pair Z X' β o) (fun _ : saturation_set => ()) :=
    indep_of_disjoint_index_sets (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨E, Q, h_adjoin_le_q, -, hb⟩ := field_ext_pigeonhole_decoding (q := Sum.elim q q') (X := fun β => sum_elim_zmod_pair Z X' β) left_kernel_of_one_minus_eps
    (Z := fun _ : saturation_set => ()) ⟨∅, fun _ _ _ => rfl⟩ hind (m := m) (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun o α => (E (Sum.inl α) o), fun o α => (E (Sum.inr α) o), fun o α => Q (Sum.inl α) o,
    fun o α => Q (Sum.inr α) o, independent_family_measure.equiv_preserves_valid_config h_adjoin_le_q (subset_insert_equiv q q' m), fun α => hb (Sum.inl α),
    fun α => hb (Sum.inr α)⟩

theorem approximate_decomposition_implies_distance_bound {Z : saturation_set → (α : σ) → ZMod (q α)} {X' : saturation_set → (α : σ) → ZMod (q' α)} {m : ℕ} [NeZero m]
    {F F' : saturation_set → σ → ZMod m} {Q : saturation_set → (α : σ) → Fin (q α / m)} {Q' : saturation_set → (α : σ) → Fin (q' α / m)}
    (hU : proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q')))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => inv_apply_2 (fun o => Z o α) o ≠ inv_apply_2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, probability_x (fun o => inv_apply_2 (fun o => X' o α) o ≠ inv_apply_2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    valid_modular_assignment t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) (fun β => inv_apply_2 (sum_elim_zmod_pair Z X' β)) := by
  obtain ⟨affine_theta_formula, h_proper_action_4, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have hP : proper_analytic_action_data (pair_height_add F F') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨independent_family_measure.joint_valid_implies_component_valid affine_theta_formula, independent_family_measure.joint_valid_implies_component_valid h_proper_action_4,
    hI.mono (independent_family_measure.array_satisfies_property_with_shift F Q) (independent_family_measure.array_satisfies_property_with_shift F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert independent_family_measure.equiv_preserves_valid_config hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · refine (density_monotone_equidistribution_zeta_properties_3 ?_).trans ((one_point_weighted_sum_probabilistic_independence_bounds α).trans (ht α))
      intro o ho he
      apply ho
      show F o α = ((((Z o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact zmod_val_congruence_reduction he
    · refine (density_monotone_equidistribution_zeta_properties_3 ?_).trans ((hX α).trans (ht' α))
      intro o ho he
      apply ho
      show F' o α = ((((X' o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact zmod_val_congruence_reduction he

theorem single_family_approximation_error_bound {Z : saturation_set → (α : σ) → ZMod (q α)} {m : ℕ} [NeZero m] {F : saturation_set → σ → ZMod m}
    {Q : saturation_set → (α : σ) → Fin (q α / m)}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => inv_apply_2 (fun o => Z o α) o ≠ inv_apply_2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (α : σ) :
    probability_x (fun o => F o α ≠ (fun (β : σ) (z : (α : σ) → ZMod (q α)) => (((z β).val : ℕ) : ZMod m)) α (Z o)) ≤
      (m : ℝ) / q α := by
  refine (density_monotone_equidistribution_zeta_properties_3 ?_).trans (one_point_weighted_sum_probabilistic_independence_bounds α)
  intro o ho he
  exact ho (zmod_val_congruence_reduction he)

theorem decomposition_distance_bound_via_entropy {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Z : saturation_set → (α : σ) → ZMod (q α)} (h_mem_z_2 : proper_analytic_action_data Z)
    {m : ℕ} [NeZero m] {F : saturation_set → σ → ZMod m} {Q : saturation_set → (α : σ) → Fin (q α / m)} (affine_theta_formula : proper_analytic_action_data (pair_height_add F Q))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => inv_apply_2 (fun o => Z o α) o ≠ inv_apply_2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (gamma_condition W Z) (gamma_condition W (pair_height_add F Q)) ≤
      2 * sqrt_three_tau_power_plus_tau_h (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → ZMod (q α)))) := by
  set G : saturation_set → (α : σ) → ZMod (q α) := fun o α => (((F o α).val + m * (Q o α : ℕ) : ℕ) : ZMod (q α)) with hG
  have existence_of_differentiable_determinant_function : Setoid.ker (pair_height_add F Q) = Setoid.ker G := by
    ext a b
    show (F a, Q a) = (F b, Q b) ↔ G a = G b
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' := fun α => zmod_offset_injective (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (e' α).1, funext fun α => (e' α).2⟩
  have h_kernel_bound_4 : gamma_condition W (pair_height_add F Q) = gamma_condition W G := by unfold gamma_condition; rw [existence_of_differentiable_determinant_function]
  rw [h_kernel_bound_4]
  have gamma_reduced_eq : Loc G := affine_theta_formula.1.comp fun x : (σ → ZMod m) × ((α : σ) → Fin (q α / m)) =>
    fun α => (((x.1 α).val + m * (x.2 α : ℕ) : ℕ) : ZMod (q α))
  have hr : ∀ Y : saturation_set → (α : σ) → ZMod (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ZMod (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine dist_bound_by_agreement_fraction W h_mem_z_2.1 gamma_reduced_eq (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (density_monotone_equidistribution_zeta_properties_3 (B := fun o => ∃ α, inv_apply_2 (fun o => Z o α) o ≠
    inv_apply_2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) fun o ho => ?_)
    ((outer_measure_subadditivity_2 _).trans (Finset.sum_le_sum fun α _ => one_point_weighted_sum_probabilistic_independence_bounds α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => zmod_lift_recovery (hc α))

theorem sum_of_approximate_decompositions {Z : saturation_set → (α : σ) → ZMod (q α)} {X' : saturation_set → (α : σ) → ZMod (q' α)} (h_subset_5 : proper_analytic_action_data (pair_height_add Z X'))
    {m : ℕ} [NeZero m] {F F' : saturation_set → σ → ZMod m} {Q : saturation_set → (α : σ) → Fin (q α / m)}
    {Q' : saturation_set → (α : σ) → Fin (q' α / m)} (hU : proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q')))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => inv_apply_2 (fun o => Z o α) o ≠ inv_apply_2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, probability_x (fun o => inv_apply_2 (fun o => X' o α) o ≠ inv_apply_2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α) :
    (proper_analytic_action_data fun o α => F o α + F' o α) ∧
      ∀ α, probability_x (fun o => F o α + F' o α ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up (fun o => Z o α) (inv_apply_2 fun o => X' o α))) o) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (q' α : ℝ) / q α := by
  obtain ⟨affine_theta_formula, h_proper_action_4, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have h_finite_int_field : Indep F' F :=
    (hI.mono (independent_family_measure.array_satisfies_property_with_shift F Q) (independent_family_measure.array_satisfies_property_with_shift F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.apply_equiv_x (independent_family_measure.joint_valid_implies_component_valid h_proper_action_4) h_finite_int_field fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨h_z_nonneg, -, h_indep_pair_3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_5
  have h_nonneg_product_26 : proper_analytic_action_data fun o => Z o α := ((indep_pi_iff (E := fun α o => Z o α)).1 h_z_nonneg).1 α
  have h_ae_linear : Indep (fun o => Z o α) (inv_apply_2 fun o => X' o α) :=
    h_indep_pair_3.mono (fun o o' e => congrFun e α) fun o o' e => by
      show (((X' o α).val : ℕ) : ℤ) = (((X' o' α).val : ℕ) : ℤ)
      rw [e]
  have hw := exceptional_set_degree_bound h_nonneg_product_26 h_ae_linear (m := (q' α : ℝ)) fun o => by
    show |(((((X' o α).val : ℕ) : ℤ) : ℝ))| ≤ (q' α : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (X' o α)).le
  have key : ∀ o, inv_apply_2 (fun o => Z o α) o = inv_apply_2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) →
      inv_apply_2 (fun o => X' o α) o = inv_apply_2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ) →
      inv_apply_2 (coprimality_of_Z_up (fun o => Z o α) (inv_apply_2 fun o => X' o α)) o = inv_apply_2 (fun o => Z o α) o + inv_apply_2 (fun o => X' o α) o →
      F o α + F' o α = real_span_lie m (inv_apply_2 (coprimality_of_Z_up (fun o => Z o α) (inv_apply_2 fun o => X' o α))) o := by
    intro o h1 h2 h3
    simp only [real_span_lie]
    rw [h3, h1, h2]
    simp only [inv_apply_2]
    push_cast
    simp
  calc probability_x (fun o => F o α + F' o α ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up (fun o => Z o α) (inv_apply_2 fun o => X' o α))) o)
      ≤ probability_x (fun o => (inv_apply_2 (fun o => Z o α) o ≠ inv_apply_2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) ∨
          inv_apply_2 (fun o => X' o α) o ≠ inv_apply_2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ∨
          inv_apply_2 (coprimality_of_Z_up (fun o => Z o α) (inv_apply_2 fun o => X' o α)) o ≠ inv_apply_2 (fun o => Z o α) o + inv_apply_2 (fun o => X' o α) o) :=
        density_monotone_equidistribution_zeta_properties_3 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := outer_measure_subadditive_zmod_encode_decode _ _
    _ ≤ _ := add_le_add (outer_measure_subadditive_zmod_encode_decode _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (one_point_weighted_sum_probabilistic_independence_bounds α) (hX α)) hw

theorem triangle_inequality_discrepancy {Γ : Type} (A B C : saturation_set → Γ) :
    probability_x (fun o => A o ≠ C o) ≤ probability_x (fun o => A o ≠ B o) + probability_x (fun o => C o ≠ B o) := by
  refine le_trans (density_monotone_equidistribution_zeta_properties_3 (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (outer_measure_subadditive_zmod_encode_decode _ _)
  by_contra hc
  push Not at hc
  exact ho (hc.1.trans hc.2.symm)

theorem entropy_bound_by_log_and_card {Z : saturation_set → (α : σ) → ZMod (q α)} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
  have nonvanishing_log_representation : Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => by simp [ZMod.card, NeZero.ne]]
    calc ∑ α, Real.log ((Fintype.card (ZMod (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by rw [ZMod.card]; exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨one_point_weighted_sum_probabilistic_independence_bounds.H ▸ nonvanishing_log_representation, nonvanishing_log_representation⟩

end matrix_split_data
end additive_combinatorics_sieve
