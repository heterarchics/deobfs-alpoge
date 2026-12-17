module
public import Proofs.local_weight_approximation
public import Proofs.foldr_filter_sum_bounds
public import Proofs.arithmetic_geometric_inequality
public import Proofs.evaluation_subadditivity
public import Proofs.log_sum_error_bounds
public import Proofs.pairwise_independence_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace approximation_error_and_lift
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem vanishes_outside_finset {sc' : sieve_parameter_context} {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc' i.1.2 (algebraic_closure_Q_in_C i.1.1) (a i.1)) {γ : ν} (hγ : ∀ τ', (γ, τ') ∉ restrict_theta_to_j) :
    w.truncated_sum_operator restrict_theta_to_j J γ = 0 := by
  funext X
  rw [Pi.zero_apply]
  unfold main_construction_data_additive_combinatorics_sieve.truncated_sum_operator
  simp only [hγ, dif_neg, not_false_eq_true]
  exact additive_combinatorics_sieve.sum_of_zero_is_zero_additive_combinatorics_sieve _

def transport_approximation_error_and_lift {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.field_sieve_data sc β q b) : w.field_sieve_data sc β q b' :=
  h ▸ J

theorem transport_preserves_Y {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.field_sieve_data sc β q b) : (transport_approximation_error_and_lift w h J).Y = J.Y := by
  subst h
  rfl

end approximation_error_and_lift

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem compatible_family_truncated_gauge_approximation.existence_of_lattice_part {sc sc' : sieve_parameter_context} {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc' i.1.2 (algebraic_closure_Q_in_C i.1.1) (a i.1)) (hω : w.monotone_predicate_le sc.ω) (hc : w.supported_by_K_only ≤ sc'.T)
    (log_deriv_eq_one : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (hs : ∀ i, decreasing_truncated_sequence_prop sc.n (a i)) (hε : restrict_theta_to_j.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * restrict_theta_to_j.card * sc'.e ≤ sc.e) (const_fn_bound : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (restrict_theta_to_j.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.supported_by_K_only * (restrict_theta_to_j.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G) {o : ℝ} (h_eq_image : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc'.e * sc'.T ^ 2 ≤ o) :
    ∃ Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a o, (∀ γ X, Λ.part γ X = w.truncated_sum_operator restrict_theta_to_j J γ X) ∧
      ∀ γ, (∀ τ', (γ, τ') ∉ restrict_theta_to_j) → Λ.part γ = 0 := by
  classical
  have hfm : ∀ γ, sum_local_weights sc a γ = sum_local_weights sc' a γ := fun γ => by simp only [sum_local_weights, hn]
  have hfg : ∀ γ, sum_local_weights_squared sc a γ = sum_local_weights_squared sc' a γ := fun γ => by simp only [sum_local_weights_squared, hn]
  have valuation_subring_integral : 0 ≤ sc.T := by have := sc.sc_T_lower_bound; linarith
  refine ⟨{ part := fun γ => w.truncated_sum_operator restrict_theta_to_j J γ
            eqv := fun γ => ?_
            valid_implies_well_formed := fun γ X hX => approximation_error_and_lift.main_inequality_field w restrict_theta_to_j ha0 J hc ho γ hX
            fix := fun γ X hX => ?_
            h_main_bound_6 := fun X hX => w.truncation_approximation_bound_field_sieve_construction hω restrict_theta_to_j ha0 hs J log_deriv_eq_one hn hτ hY hε he const_fn_bound hN hG X hX
            approximation_error_bound_4 := fun γ X hX => by rw [hfm]; exact approximation_error_and_lift.evaluation_close_to_target_within_error w restrict_theta_to_j ha0 J hc ho γ hX
            neg_le := fun γ X hX B hB => by
              rw [hfm]
              exact approximation_error_and_lift.evaluation_lower_bound_via_bilinear_form w restrict_theta_to_j ha0 J hc ho γ hX B
                (hB.trans (pow_le_pow_left₀ valuation_subring_integral hT 2))
            gram := fun γ X hX => by rw [hfg]; exact approximation_error_and_lift.approximation_error_bound_approximation_error_and_lift w restrict_theta_to_j ha0 J hc ho γ hX
            norm_sq_of_G_eq_j_times_v := fun γ X hX => by
              rw [← hn, ← hY]
              exact approximation_error_and_lift.squared_sum_upper_bound w restrict_theta_to_j ha0 J hc ho γ hX h_eq_image }, fun γ X => rfl,
    fun γ hγ => approximation_error_and_lift.vanishes_outside_finset w restrict_theta_to_j J hγ⟩
  · intro g E hE
    unfold main_construction_data_additive_combinatorics_sieve.truncated_sum_operator
    rw [smul_finite_sum]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact smul_zero_eq_zero_indexed_family_kernel_3 g
  · intro g hg
    unfold main_construction_data_additive_combinatorics_sieve.truncated_sum_operator
    rw [smul_finite_sum]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).fix X hX g hg
    · exact smul_zero_eq_zero_indexed_family_kernel_3 g

open Classical in
def extend_pos_to_finset {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (ad_invariant_set : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = σ then Function.extend pos ad_invariant_set 0 i.1 else 0

end main_construction_data_additive_combinatorics_sieve

namespace approximation_error_and_lift
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

open Classical in
def image_finset_of_pos {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) : Finset (ν × (L ≃ₐ[ℚ] L)) :=
  Finset.univ.image fun α => (pos α, σ)

theorem mem_image_pair_iff_exists {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (i : ν × (L ≃ₐ[ℚ] L)) :
    i ∈ image_finset_of_pos pos σ ↔ ∃ α, (pos α, σ) = i := by
  classical
  unfold image_finset_of_pos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem card_image_pair_eq_card_kappa {κ ν : Type} [Fintype κ] {pos : κ → ν} (hpos : Function.Injective pos)
    (σ : L ≃ₐ[ℚ] L) : (image_finset_of_pos pos σ).card = Fintype.card κ := by
  classical
  unfold image_finset_of_pos
  rw [Finset.card_image_of_injective _ fun α α' h => hpos (congrArg Prod.fst h), Finset.card_univ]

theorem eval_at_image_pair {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (ad_invariant_set : κ → ℕ → ℝ → ℝ≥0) (α : κ) : main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ ad_invariant_set (pos α, σ) = ad_invariant_set α := by
  unfold main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset
  rw [if_pos rfl]
  exact hpos.extend_apply ad_invariant_set 0 α

theorem eval_zero_outside_image {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (ad_invariant_set : κ → ℕ → ℝ → ℝ≥0) :
    ∀ i ∉ image_finset_of_pos pos σ, main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ ad_invariant_set i = 0 := by
  intro i hi
  unfold main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset
  split_ifs with h
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    rintro ⟨α, hα⟩
    exact hi ((mem_image_pair_iff_exists pos σ i).2 ⟨α, Prod.ext hα h.symm⟩)
  · rfl

def lift_to_indexed_element {scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.good_sequence_properties fun α => algebraic_closure_Q_in_C (pos α)) (α : κ) (p : ν × (L ≃ₐ[ℚ] L))
    (hp : (pos α, σ) = p) : w.field_sieve_data scale_params_3 p.2 (algebraic_closure_Q_in_C p.1) (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ ad_invariant_set p) := by
  subst hp
  exact transport_approximation_error_and_lift w (eval_at_image_pair hpos σ ad_invariant_set α).symm (U.truncated_polynomial_derivative_eval α (algebraic_closure_Q_in_C (pos α)) (hN α).2.1 (hN α).2.2)

def forall_image_elements_satisfy {scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.good_sequence_properties fun α => algebraic_closure_Q_in_C (pos α)) :
    ∀ i : image_finset_of_pos pos σ, w.field_sieve_data scale_params_3 i.1.2 (algebraic_closure_Q_in_C i.1.1) (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ ad_invariant_set i.1) := fun i =>
  lift_to_indexed_element w U hpos hN ((mem_image_pair_iff_exists pos σ i.1).1 i.2).choose i.1 ((mem_image_pair_iff_exists pos σ i.1).1 i.2).choose_spec

theorem lift_preserves_Y_component {scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.good_sequence_properties fun α => algebraic_closure_Q_in_C (pos α)) (α : κ) (h : (pos α, σ) ∈ image_finset_of_pos pos σ) :
    (forall_image_elements_satisfy w U hpos hN ⟨(pos α, σ), h⟩).Y = (U.truncated_polynomial_derivative_eval α (algebraic_closure_Q_in_C (pos α)) (hN α).2.1 (hN α).2.2).Y := by
  have key : ∀ (α' : κ) (hp : (pos α', σ) = (pos α, σ)),
      (lift_to_indexed_element w U hpos hN α' (pos α, σ) hp).Y = (U.truncated_polynomial_derivative_eval α (algebraic_closure_Q_in_C (pos α)) (hN α).2.1 (hN α).2.2).Y := by
    intro α' hp
    obtain rfl : α' = α := hpos (congrArg Prod.fst hp)
    exact transport_preserves_Y w _ _
  exact key _ _

end approximation_error_and_lift

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem uniform_bound_data.height_bind_le {sc scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) {ν : Type} [Fintype ν] [DecidableEq ν]
    {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (hN : U.good_sequence_properties fun α => algebraic_closure_Q_in_C (pos α)) (hω : w.monotone_predicate_le sc.ω) (hc : w.supported_by_K_only ≤ scale_params_3.T)
    (log_deriv_eq_one : scale_params_3.ω = sc.ω) (hn : scale_params_3.n = sc.n) (hτ : scale_params_3.τ = sc.τ) (hY : scale_params_3.Y = sc.Y) (hT : sc.T ≤ scale_params_3.T)
    (hs : ∀ α, decreasing_truncated_sequence_prop sc.n (ad_invariant_set α)) (hε : Fintype.card κ * scale_params_3.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * scale_params_3.e ≤ sc.e) (const_fn_bound : Real.log (scale_params_3.G / scale_params_3.e) ≤ sc.T)
    (h_meet_step : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.supported_by_K_only * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * scale_params_3.G ≤ sc.G) {o : ℝ} (h_eq_image : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * scale_params_3.e * scale_params_3.T ^ 2 ≤ o) :
    ∃ Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C (extend_pos_to_finset pos σ ad_invariant_set) o,
      (∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun t α => X (pos α) t) →
        Λ.scaled_y0 X = U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0 := by
  classical
  have hcard := approximation_error_and_lift.card_image_pair_eq_card_kappa (L := L) hpos σ
  have hs' : ∀ i, decreasing_truncated_sequence_prop sc.n (extend_pos_to_finset pos σ ad_invariant_set i) := by
    intro i
    by_cases hi : i ∈ approximation_error_and_lift.image_finset_of_pos pos σ
    · obtain ⟨α, rfl⟩ := (approximation_error_and_lift.mem_image_pair_iff_exists pos σ i).1 hi
      rw [approximation_error_and_lift.eval_at_image_pair hpos σ ad_invariant_set α]
      exact hs α
    · rw [approximation_error_and_lift.eval_zero_outside_image pos σ ad_invariant_set i hi]
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have not_in_image : ∀ γ, γ ∉ Set.range pos → ∀ τ', (γ, τ') ∉ approximation_error_and_lift.image_finset_of_pos pos σ := by
    intro γ hγ τ' hm
    obtain ⟨α, hα⟩ := (approximation_error_and_lift.mem_image_pair_iff_exists pos σ _).1 hm
    exact hγ ⟨α, congrArg Prod.fst hα⟩
  obtain ⟨Λ, valuation_bound_estimate_discriminant_solution_decomposition, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := compatible_family_truncated_gauge_approximation.existence_of_lattice_part w (approximation_error_and_lift.image_finset_of_pos pos σ) (approximation_error_and_lift.eval_zero_outside_image pos σ ad_invariant_set)
    (approximation_error_and_lift.forall_image_elements_satisfy w U hpos hN) hω hc log_deriv_eq_one hn hτ hY hT hs' (by rw [hcard]; exact hε)
    (by rw [hcard]; exact he) const_fn_bound (by rw [hcard]; exact h_meet_step) (by rw [hcard]; exact hG) h_eq_image ho
  refine ⟨Λ, fun X hX => ?_, fun γ hγ => house_zero_eq_zero_house_function_and_theta_polynomials γ (not_in_image γ hγ)⟩
  set y : κ → w.W.M.F := fun α => (U.truncated_polynomial_derivative_eval α (algebraic_closure_Q_in_C (pos α)) (hN α).2.1 (hN α).2.2).Y (X (pos α)) with hy
  haveI : w.W.IsDense := Ext.is_dense_field_ext w.tomasking_structure.toExt
  have h_det_unit := (indep_pi_iff (E := fun α => X (pos α))).1 hX
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family h_det_unit.2 (x := y) fun α =>
    ⟨(U.truncated_polynomial_derivative_eval α (algebraic_closure_Q_in_C (pos α)) (hN α).2.1 (hN α).2.2).valid_implies_well_formed _ (h_det_unit.1 α),
      (U.truncated_polynomial_derivative_eval α (algebraic_closure_Q_in_C (pos α)) (hN α).2.1 (hN α).2.2).fix _ (h_det_unit.1 α)⟩
  set f : ν → w.W.M.F := fun γ => w.truncated_sum_operator (approximation_error_and_lift.image_finset_of_pos pos σ) (approximation_error_and_lift.forall_image_elements_satisfy w U hpos hN) γ (X γ)
    with hf
  have h_finrank_nonneg : ∀ α, f (pos α) = y α := by
    intro α
    have almost_every : ∀ τ', ((pos α, τ') ∈ approximation_error_and_lift.image_finset_of_pos pos σ ↔ τ' = σ) := by
      intro τ'
      rw [approximation_error_and_lift.mem_image_pair_iff_exists]
      constructor
      · rintro ⟨α', h'⟩
        exact (congrArg Prod.snd h').symm
      · rintro rfl
        exact ⟨α, rfl⟩
    show span_of_finset_pairwise Finset.univ _ = y α
    refine (congrArg (span_of_finset_pairwise Finset.univ) (funext fun τ' => ?_)).trans (?_ : span_of_finset_pairwise Finset.univ
      (fun τ' : L ≃ₐ[ℚ] L => if τ' = σ then y α else 0) = y α)
    · by_cases h : τ' = σ
      · subst h
        rw [dif_pos ((almost_every _).2 rfl), if_pos rfl, approximation_error_and_lift.lift_preserves_Y_component]
      · rw [dif_neg (fun h' => h ((almost_every _).1 h')), if_neg h]
    have hK : ∀ τ' : L ≃ₐ[ℚ] L, (if τ' = σ then y α else 0) ∈ 𝒦 := by
      intro τ'
      split_ifs
      · exact hmem α
      · exact cone_indep_bounds.zero
    rw [additive_combinatorics_sieve.finset_sum_invariant_on_zero_complement cone_indep_bounds _ hK _ Finset.univ {σ} rfl (Finset.subset_univ _)
      (fun i _ hi => if_neg (by simpa using hi))]
    simp [span_of_finset_pairwise]
  have hfK : ∀ γ, f γ ∈ 𝒦 := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      rw [h_finrank_nonneg]
      exact hmem α
    · rw [hf]
      simp only
      rw [approximation_error_and_lift.vanishes_outside_finset w _ _ (not_in_image γ hγ)]
      exact cone_indep_bounds.zero
  have existence_special_eigenvector : Λ.scaled_y0 X = span_of_finset_pairwise Finset.univ f := by
    unfold compatible_family_truncated_gauge_approximation.scaled_y0
    simp only [valuation_bound_estimate_discriminant_solution_decomposition, hf]
  rw [existence_special_eigenvector, additive_combinatorics_sieve.finset_sum_invariant_on_zero_complement cone_indep_bounds f hfK _ Finset.univ (Finset.univ.image pos) rfl (Finset.subset_univ _)
    (fun γ _ hγ => ?_), ← additive_combinatorics_sieve.injective_reindex_sum cone_indep_bounds f hfK pos Finset.univ (fun i _ j _ h => hpos h)]
  · unfold uniform_bound_data.combine_2
    exact congrArg _ (funext h_finrank_nonneg)
  · rw [hf]
    simp only
    have hr : γ ∉ Set.range pos := by
      rintro ⟨α, rfl⟩
      exact hγ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
    rw [approximation_error_and_lift.vanishes_outside_finset w _ _ (not_in_image γ hr)]
    rfl

variable {w} in
def uniform_bound_data.good_function_structure_probabilistic_independence_bounds {scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) (sc : sieve_parameter_context) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.good_sequence_properties fun α => algebraic_closure_Q_in_C (pos α),
    ∃ Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C (extend_pos_to_finset pos σ ad_invariant_set) o,
      (∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun t α => X (pos α) t) →
        Λ.scaled_y0 X = U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

theorem uniform_bound_data.lift_preserves_property_probabilistic_independence_bounds {sc scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) (hω : w.monotone_predicate_le sc.ω) (hc : w.supported_by_K_only ≤ scale_params_3.T)
    (log_deriv_eq_one : scale_params_3.ω = sc.ω) (hn : scale_params_3.n = sc.n) (hτ : scale_params_3.τ = sc.τ) (hY : scale_params_3.Y = sc.Y) (hT : sc.T ≤ scale_params_3.T)
    (hs : ∀ α, decreasing_truncated_sequence_prop sc.n (ad_invariant_set α)) (hε : Fintype.card κ * scale_params_3.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * scale_params_3.e ≤ sc.e) (const_fn_bound : Real.log (scale_params_3.G / scale_params_3.e) ≤ sc.T)
    (h_meet_step : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.supported_by_K_only * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * scale_params_3.G ≤ sc.G) {o : ℝ} (h_eq_image : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * scale_params_3.e * scale_params_3.T ^ 2 ≤ o) :
    U.good_function_structure_probabilistic_independence_bounds sc o := by
  intro ν _ _ algebraic_closure_Q_in_C _ pos hpos hN
  exact uniform_bound_data.height_bind_le w U pos hpos hN hω hc log_deriv_eq_one hn hτ hY hT hs hε he const_fn_bound h_meet_step hG h_eq_image ho

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
