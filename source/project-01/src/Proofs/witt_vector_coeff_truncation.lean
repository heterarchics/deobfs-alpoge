import Proofs.witt_vector_truncation_ideal

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

namespace witt_vector_coeff_truncation_eval

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem coeff_zero_below_index_bound {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : computable_with_exp_bound S fun _ : κ => m + 1} (hP : P ∈ ideal_of_index_lt p m Γ T κ S) {I : spanning_communicator_condition fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem index_monotone_witt_vector_coeff_truncation_eval {Γ : ℕ} {κ : Type} {I J : spanning_communicator_condition fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem mono_right_2 {κ : Type} [DecidableEq κ] {I J : spanning_communicator_condition fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : iterated_power_tower_bounded_height_finiteness p I l ≤ iterated_power_tower_bounded_height_finiteness p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold iterated_power_tower_bounded_height_finiteness; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem norm_ball_product_coeff {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : computable_with_exp_bound S fun _ : κ => m + 1) (J : spanning_communicator_condition fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem eval2_coeff_agreement {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : valuation_ring_structure p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem ev_witt_map_coeff_commute {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : valuation_ring_structure p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) f).coeff j) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K x f).coeff j := by
  set φ := entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (computable_with_exp_bound K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((witt_eval_hom_witt_vector_polynomial_idioms p K (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (witt_eval_hom_witt_vector_polynomial_idioms p K (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [bounded_height_framework_2.height_bound_implications.ratio_in_submodule.witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom]
  rw [eval₂_comp_left, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  refine eval2_coeff_agreement _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift,
    WittVector.coeff_mk]
  split
  · rw [hφ, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem ev_nested_composition {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : valuation_ring_structure p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : local_chart_data_theta_series_lie_algebra K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact ev_witt_map_coeff_commute x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end witt_vector_coeff_truncation_eval

open witt_vector_coeff_truncation_eval in
theorem main_result_assembly_witt_vector_valuation_filtration_3 : witt_vector_bounded_coefficients → coefficient_membership_from_multiplicity →
    witt_valuation_submodule → growth_submodule_polynomial_bounds → witt_vector_coeff_truncation_eval := by
  intro auxiliary_inequality_main_result poly_eval_hypothesis h_product_bound_4 hJI sl_condition hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ hQ h_homogeneous_in_set hx hu hg
    hI h_const_apply
  obtain ⟨E, hE, hmem⟩ := h_homogeneous_in_set
  set z := lift_witt_vector_element p m x g with hz
  set U := (witt_eval_hom_witt_vector_polynomial_idioms p K z (det_ratio_def ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI sl_condition hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : evaluated_polynomial_coefficient p m x g Q = ev K _ z Q := rfl
  set 𝔐 := eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) *
    witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with witt_filter_bound
  let W' : Submodule K (computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, iterated_power_tower_bounded_height_finiteness p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have h_pow_bound_10 : ∀ P ∈ ideal_of_index_lt p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coeff_zero_below_index_bound hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, h_degree_bound_35, -⟩ := sl_condition p K (m + 1) η S w
  have j_eq_j_prime : witt_filter_submodule p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤ witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => h_degree_bound_35 _ _ a b ha hb
  have house_one_le_one_house_function_and_theta_polynomials : eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) ≤
      eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have log_height_bound_2 : ∀ M ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, ev_nested_composition]
    set A := ev K _ (fun i => WittVector.map C (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) +
      teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := auxiliary_inequality_main_result hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (h_pow_bound_10 _ (Ideal.mul_mem_right _ _ hH))
    intro J left_kernel_of_one_minus_eps hJt
    have h1 := norm_ball_product_coeff (m := m) A (V * ev K _ z B) J
      (eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)))
      (witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => poly_eval_hypothesis p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => mono_right_2 hI' _) _) hJt))
      (fun I' hI' => j_eq_j_prime (norm_ball_product_coeff (m := m) V (ev K _ z B) I' _ _
        (fun I'' h_index_monotone => hV I'' ((index_monotone_witt_vector_coeff_truncation_eval h_index_monotone).trans ((index_monotone_witt_vector_coeff_truncation_eval hI').trans left_kernel_of_one_minus_eps)))
        (fun I'' h_index_monotone => h_product_bound_4 sl_condition hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((index_monotone_witt_vector_coeff_truncation_eval h_index_monotone).trans ((index_monotone_witt_vector_coeff_truncation_eval hI').trans left_kernel_of_one_minus_eps)))))
    exact h1
  have cubic_diophantine_bound_for_helper_fn : ∀ P ∈ perturbed_point p K (m + 1) (t : ℝ) k
      (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact log_height_bound_2 M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have j_squared_eq_neg_one : ev K _ z ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (det_ratio_def ρ)).coeff 0) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K z (det_ratio_def ρ)).coeff 0 := ev_witt_map_coeff_commute z _ (Nat.zero_le _)
  have hfin : V * U * evaluated_polynomial_coefficient p m x g Q ∈ W' := by
    have := cubic_diophantine_bound_for_helper_fn _ hmem
    rwa [map_mul, map_pow, j_squared_eq_neg_one, ← hU, ← hN, ← mul_assoc] at this
  have h_prod_bound : (V * U - 1) * evaluated_polynomial_coefficient p m x g Q ∈ W' :=
    h_pow_bound_10 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin h_prod_bound
  rw [show V * U * evaluated_polynomial_coefficient p m x g Q - (V * U - 1) * evaluated_polynomial_coefficient p m x g Q =
    evaluated_polynomial_coefficient p m x g Q by ring] at this
  exact this I hI h_const_apply

end bounded_height_framework_2.witt_vector_valuation_filtration
