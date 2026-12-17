module
public import Proofs.punctured_function_reconstruction
public import Proofs.measure_lift_carry_bounds
public import Proofs.zmod_density_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace matrix_split_data

def sum_couple {q q' : σ → ℕ} (Z : saturation_set → (α : σ) → uniform_ball D (q α)) (X' : saturation_set → (α : σ) → uniform_ball D (q' α)) :
    (β : σ ⊕ σ) → saturation_set → uniform_ball D (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem same_kernel_implies_equivalence_field_decoding_density {Γ Δ : Type} {A : saturation_set → Γ} {B : saturation_set → Δ} (h : Setoid.ker A = Setoid.ker B) :
    measurable_wrt B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem density_monotone_field_decoding_density {A B : saturation_set → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

private theorem density_union_subadditive_field_decoding_density (A B : saturation_set → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem density_finite_union_bound {ι : Type} [Fintype ι] (A : ι → saturation_set → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold probability_x
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem basis_repr_coefficient_field_decoding_density (b : Module.Basis D ℤ O) {n : ℕ} (x : uniform_ball D n) (j : D) :
    b.repr (inv_apply_2 b x) j = ((x j).val : ℤ) := by
  unfold inv_apply_2
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem basis_support_bound (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n] (x : uniform_ball D n) :
    basis_repr_max_nat_abs b (inv_apply_2 b x) ≤ n := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun j _ => ?_
  rw [basis_repr_coefficient_field_decoding_density, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem existence_independent_local_processes (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : saturation_set → (α : σ) → uniform_ball D (q α)) (X' : saturation_set → (α : σ) → uniform_ball D (q' α)) (I I' : Finset pair_index_type_entropy_decomposition_determinant),
      Disjoint I I' ∧ proper_analytic_action_data (pair_height_add Z X') ∧ measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) ∧ measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) Z ∧ measurable_wrt X' (coordinate_projection_probabilistic_independence_bounds I') ∧
        measurable_wrt (coordinate_projection_probabilistic_independence_bounds I') X' := by
  obtain ⟨Z, I, -, h_mem_z_2, w_closure_le⟩ := setup_instance_with_nezero_nat ((α : σ) → uniform_ball D (q α)) ∅
  obtain ⟨X', I', hd, h_det_unit, h_n_plus_one_x_lt_one⟩ := setup_instance_with_nezero_nat ((α : σ) → uniform_ball D (q' α)) I
  have h_ker_eq : Setoid.ker Z = Setoid.ker (coordinate_projection_probabilistic_independence_bounds I) := by rw [ker_indicator_eq_partition]; exact independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 w_closure_le
  have kX : Setoid.ker X' = Setoid.ker (coordinate_projection_probabilistic_independence_bounds I') := by rw [ker_indicator_eq_partition]; exact independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h_n_plus_one_x_lt_one
  exact ⟨Z, X', I, I', hd, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_mem_z_2, h_det_unit, indep_of_disjoint_index_sets (independent_family_measure.is_implies_depends_on_independent_family_measure_3 w_closure_le)
    (independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_n_plus_one_x_lt_one) hd⟩, same_kernel_implies_equivalence_field_decoding_density h_ker_eq.symm, same_kernel_implies_equivalence_field_decoding_density h_ker_eq,
    same_kernel_implies_equivalence_field_decoding_density kX.symm, same_kernel_implies_equivalence_field_decoding_density kX⟩

theorem sum_couple_preserves_independence {Z : saturation_set → (α : σ) → uniform_ball D (q α)} {X' : saturation_set → (α : σ) → uniform_ball D (q' α)}
    (h : proper_analytic_action_data (pair_height_add Z X')) : proper_analytic_action_data fun o β => sum_couple Z X' β o := by
  convert independent_family_measure.equiv_preserves_valid_config h (Equiv.sumPiEquivProdPi fun β => uniform_ball D (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem basis_transfer_preserves_independence (b : Module.Basis D ℤ O) {Z : saturation_set → (α : σ) → uniform_ball D (q α)}
    {X' : saturation_set → (α : σ) → uniform_ball D (q' α)} (h : proper_analytic_action_data (pair_height_add Z X')) :
    proper_analytic_action_data fun o α => add_basis_repr_to_zmod b (Z o α) (inv_apply_2 b (X' o α)) := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, -, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  convert (Indep.apply_equiv_x one_point_weighted_sum_probabilistic_independence_bounds hI fun x : (α : σ) → uniform_ball D (q' α) =>
    Equiv.addRight fun α => basis_repr_to_zmod b (q α) (inv_apply_2 b (x α))).1 using 1
  funext o α
  rfl

private def sum_split_equiv (m : ℕ) (Θ : σ ⊕ σ → Type) :
    ((β : σ ⊕ σ) → ZMod m × Θ β) ≃
      ((σ → ZMod m) × ((α : σ) → Θ (Sum.inl α))) × ((σ → ZMod m) × ((α : σ) → Θ (Sum.inr α))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem existence_of_decoding_maps_with_error_bounds (b : Module.Basis D ℤ O) {m : ℕ} [NeZero m] (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {Z : saturation_set → (α : σ) → uniform_ball D (q α)} {X' : saturation_set → (α : σ) → uniform_ball D (q' α)}
    (hU : proper_analytic_action_data (pair_height_add Z X')) (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ tiling_type : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (tiling_type α)) (_ : ∀ α, DecidableEq (tiling_type α)) (_ : ∀ α, Nonempty (tiling_type α))
      (dec : (α : σ) → ZMod m × Θ α → uniform_ball D (q α)) (eigenvalue_2_decomposition_partial : (α : σ) → ZMod m × tiling_type α → uniform_ball D (q' α))
      (F F' : saturation_set → σ → ZMod m) (Q : saturation_set → (α : σ) → Θ α) (Q' : saturation_set → (α : σ) → tiling_type α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (eigenvalue_2_decomposition_partial α)) ∧
        (∀ α e θ, ρ (inv_apply_2 b (dec α (e, θ))) = e) ∧ (∀ α e θ, ρ (inv_apply_2 b (eigenvalue_2_decomposition_partial α (e, θ))) = e) ∧
        proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q')) ∧
        (∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) ∧
        ∀ α, probability_x (fun o => X' o α ≠ eigenvalue_2_decomposition_partial α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α := by
  have left_kernel_of_one_minus_eps := sum_couple_preserves_independence hU
  obtain ⟨I, hI⟩ := left_kernel_of_one_minus_eps.1
  have hind : Indep (fun o β => sum_couple Z X' β o) (fun _ : saturation_set => ()) :=
    indep_of_disjoint_index_sets (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨main_construction_result, _, _, _, E, Q, dec, hinj, h_frobenius_defect_eq, h_adjoin_le_q, -, hb⟩ := main_construction_field_valuation_galois b ρ hρ (q := Sum.elim q q')
    (X := fun β => sum_couple Z X' β) left_kernel_of_one_minus_eps (Z := fun _ : saturation_set => ()) ⟨∅, fun _ _ _ => rfl⟩ hind
    (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun α => main_construction_result (Sum.inl α), fun α => main_construction_result (Sum.inr α), fun α => inferInstance, fun α => inferInstance,
    fun α => inferInstance, fun α => inferInstance, fun α => inferInstance, fun α => inferInstance,
    fun α => dec (Sum.inl α), fun α => dec (Sum.inr α), fun o α => E (Sum.inl α) o, fun o α => E (Sum.inr α) o,
    fun o α => Q (Sum.inl α) o, fun o α => Q (Sum.inr α) o, fun α => hinj _, fun α => hinj _,
    fun α => h_frobenius_defect_eq _, fun α => h_frobenius_defect_eq _, independent_family_measure.equiv_preserves_valid_config h_adjoin_le_q (sum_split_equiv m main_construction_result),
    fun α => hb (Sum.inl α), fun α => hb (Sum.inr α)⟩

private theorem single_decoder_error_transfer (b : Module.Basis D ℤ O) {m : ℕ} (ρ : O →+* ZMod m) {n : σ → ℕ} {Θ : σ → Type}
    {dec : (α : σ) → ZMod m × Θ α → uniform_ball D (n α)} (h_frobenius_defect_eq : ∀ α e θ, ρ (inv_apply_2 b (dec α (e, θ))) = e)
    {Z : saturation_set → (α : σ) → uniform_ball D (n α)} {F : saturation_set → σ → ZMod m} {Q : saturation_set → (α : σ) → Θ α}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / n α) (α : σ) :
    probability_x (fun o => F o α ≠ ρ (inv_apply_2 b (Z o α))) ≤ (m : ℝ) / n α := by
  refine (density_monotone_field_decoding_density ?_).trans (one_point_weighted_sum_probabilistic_independence_bounds α)
  intro o ho he
  apply ho
  rw [he, h_frobenius_defect_eq]

section structure_block_decomposition

variable {m : ℕ} [NeZero m] {Θ tiling_type : σ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
  [∀ α, Fintype (tiling_type α)] [∀ α, DecidableEq (tiling_type α)]

theorem combined_decoder_house_bound (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → uniform_ball D (q α)}
    {eigenvalue_2_decomposition_partial : (α : σ) → ZMod m × tiling_type α → uniform_ball D (q' α)} (h_frobenius_defect_eq : ∀ α e θ, ρ (inv_apply_2 b (dec α (e, θ))) = e)
    (residue_map_decomp : ∀ α e θ, ρ (inv_apply_2 b (eigenvalue_2_decomposition_partial α (e, θ))) = e) {Z : saturation_set → (α : σ) → uniform_ball D (q α)}
    {X' : saturation_set → (α : σ) → uniform_ball D (q' α)} {F F' : saturation_set → σ → ZMod m} {Q : saturation_set → (α : σ) → Θ α}
    {Q' : saturation_set → (α : σ) → tiling_type α} (hU : proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q')))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, probability_x (fun o => X' o α ≠ eigenvalue_2_decomposition_partial α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    field_approximation_property ρ t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β)
      (fun β o => inv_apply_2 b (sum_couple Z X' β o)) := by
  obtain ⟨affine_theta_formula, h_proper_action_4, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have hP : proper_analytic_action_data (pair_height_add F F') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨independent_family_measure.joint_valid_implies_component_valid affine_theta_formula, independent_family_measure.joint_valid_implies_component_valid h_proper_action_4,
    hI.mono (independent_family_measure.array_satisfies_property_with_shift F Q) (independent_family_measure.array_satisfies_property_with_shift F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert independent_family_measure.equiv_preserves_valid_config hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · exact (single_decoder_error_transfer b ρ h_frobenius_defect_eq one_point_weighted_sum_probabilistic_independence_bounds α).trans (ht α)
    · exact (single_decoder_error_transfer b ρ residue_map_decomp hX α).trans (ht' α)

theorem single_decoder_error_transfer_q (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    {dec : (α : σ) → ZMod m × Θ α → uniform_ball D (q α)} (h_frobenius_defect_eq : ∀ α e θ, ρ (inv_apply_2 b (dec α (e, θ))) = e)
    {Z : saturation_set → (α : σ) → uniform_ball D (q α)} {F : saturation_set → σ → ZMod m} {Q : saturation_set → (α : σ) → Θ α}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (α : σ) :
    probability_x (fun o => F o α ≠ ρ (inv_apply_2 b (Z o α))) ≤ (m : ℝ) / q α :=
  single_decoder_error_transfer b ρ h_frobenius_defect_eq one_point_weighted_sum_probabilistic_independence_bounds α

theorem distance_bound_via_decoding {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Z : saturation_set → (α : σ) → uniform_ball D (q α)}
    (h_mem_z_2 : proper_analytic_action_data Z) {dec : (α : σ) → ZMod m × Θ α → uniform_ball D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : saturation_set → σ → ZMod m} {Q : saturation_set → (α : σ) → Θ α} (affine_theta_formula : proper_analytic_action_data (pair_height_add F Q))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (gamma_condition W Z) (gamma_condition W (pair_height_add F Q)) ≤
      2 * sqrt_three_tau_power_plus_tau_h (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → uniform_ball D (q α)))) := by
  set G : saturation_set → (α : σ) → uniform_ball D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have existence_of_differentiable_determinant_function : Setoid.ker (pair_height_add F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have h_kernel_bound_4 : gamma_condition W (pair_height_add F Q) = gamma_condition W G := by unfold gamma_condition; rw [existence_of_differentiable_determinant_function]
  rw [h_kernel_bound_4]
  have gamma_reduced_eq : Loc G := affine_theta_formula.1.comp fun x : (σ → ZMod m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : saturation_set → (α : σ) → uniform_ball D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → uniform_ball D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine dist_bound_by_agreement_fraction W h_mem_z_2.1 gamma_reduced_eq (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (density_monotone_field_decoding_density (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((density_finite_union_bound _).trans (Finset.sum_le_sum fun α _ => one_point_weighted_sum_probabilistic_independence_bounds α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => hc α)

theorem sum_decoder_error_bound (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → uniform_ball D (q α)}
    {eigenvalue_2_decomposition_partial : (α : σ) → ZMod m × tiling_type α → uniform_ball D (q' α)} (h_frobenius_defect_eq : ∀ α e θ, ρ (inv_apply_2 b (dec α (e, θ))) = e)
    (residue_map_decomp : ∀ α e θ, ρ (inv_apply_2 b (eigenvalue_2_decomposition_partial α (e, θ))) = e) {Z : saturation_set → (α : σ) → uniform_ball D (q α)}
    {X' : saturation_set → (α : σ) → uniform_ball D (q' α)} (h_subset_5 : proper_analytic_action_data (pair_height_add Z X')) {F F' : saturation_set → σ → ZMod m}
    {Q : saturation_set → (α : σ) → Θ α} {Q' : saturation_set → (α : σ) → tiling_type α} (hU : proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q')))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, probability_x (fun o => X' o α ≠ eigenvalue_2_decomposition_partial α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α) :
    (proper_analytic_action_data fun o α => F o α + F' o α) ∧
      ∀ α, probability_x (fun o => F o α + F' o α ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (Z o α) (inv_apply_2 b (X' o α))))) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (Fintype.card D : ℝ) * q' α / q α := by
  obtain ⟨affine_theta_formula, h_proper_action_4, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have h_finite_int_field : Indep F' F :=
    (hI.mono (independent_family_measure.array_satisfies_property_with_shift F Q) (independent_family_measure.array_satisfies_property_with_shift F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.apply_equiv_x (independent_family_measure.joint_valid_implies_component_valid h_proper_action_4) h_finite_int_field fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨h_z_nonneg, -, h_indep_pair_3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_5
  have h_nonneg_product_26 : proper_analytic_action_data fun o => Z o α := ((indep_pi_iff (E := fun α o => Z o α)).1 h_z_nonneg).1 α
  have h_ae_linear : Indep (fun o => Z o α) (fun o => inv_apply_2 b (X' o α)) :=
    h_indep_pair_3.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := lift_carry_failure_bound b h_nonneg_product_26 h_ae_linear (B := q' α) fun o => basis_support_bound b (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = eigenvalue_2_decomposition_partial α (F' o α, Q' o α) →
      inv_apply_2 b (add_basis_repr_to_zmod b (Z o α) (inv_apply_2 b (X' o α))) = inv_apply_2 b (Z o α) + inv_apply_2 b (X' o α) →
      F o α + F' o α = ρ (inv_apply_2 b (add_basis_repr_to_zmod b (Z o α) (inv_apply_2 b (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, map_add, h1, h2, h_frobenius_defect_eq, residue_map_decomp]
  calc probability_x (fun o => F o α + F' o α ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (Z o α) (inv_apply_2 b (X' o α)))))
      ≤ probability_x (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ eigenvalue_2_decomposition_partial α (F' o α, Q' o α)) ∨
          inv_apply_2 b (add_basis_repr_to_zmod b (Z o α) (inv_apply_2 b (X' o α))) ≠ inv_apply_2 b (Z o α) + inv_apply_2 b (X' o α)) :=
        density_monotone_field_decoding_density fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := density_union_subadditive_field_decoding_density _ _
    _ ≤ _ := add_le_add (density_union_subadditive_field_decoding_density _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (one_point_weighted_sum_probabilistic_independence_bounds α) (hX α)) hw

end structure_block_decomposition

theorem entropy_and_log_card_bound {Z : saturation_set → (α : σ) → uniform_ball D (q α)} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, (Fintype.card D : ℝ) * Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → uniform_ball D (q α))) ≤ S ^ 2 := by
  have nonvanishing_log_representation : Real.log (Fintype.card ((α : σ) → uniform_ball D (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero]
    calc ∑ α, Real.log ((Fintype.card (uniform_ball D (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by
            rw [show Fintype.card (uniform_ball D (q α)) = q α ^ Fintype.card D by
              simp [uniform_ball, Fintype.card_fun, ZMod.card], Nat.cast_pow, Real.log_pow]
            exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨one_point_weighted_sum_probabilistic_independence_bounds.H ▸ nonvanishing_log_representation, nonvanishing_log_representation⟩

end matrix_split_data
end additive_combinatorics_sieve.Field
