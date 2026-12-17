import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace geometric_data

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem frame_degree_nonneg (k : main_prop_structure) (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) {t : Ω} (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t)
    {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {P : Finset S.dependent_pair_type} (hP : good_model_structure_scheme_height_bounds X b.1 M P) (i : S.ι) : 0 ≤ S.d i := by
  have hpre := hP.model.pre
  obtain ⟨⟨h_min_spec, hK0, hds⟩, -⟩ := valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := valuation_extension_property_via_adjoin.mul L Ω F t hB X b S M hpre
  obtain ⟨field_descent_to_valuation, h_mul_component, h_projection_2⟩ := (hmul _ h_min_spec).1 3
  obtain ⟨-, house_one_le_one_house_function_and_theta_polynomials, kernel_nonzero, cone_witt_cond, -⟩ := valuation_extension_property_via_adjoin.one L Ω F t hB X b S M hpre _ field_descent_to_valuation
  obtain ⟨-, -, total_coeff_degree⟩ := valuation_extension_property_via_adjoin.deg L Ω F t hB X b S M hpre _ field_descent_to_valuation
  obtain ⟨P₀⟩ := (@k.def_X.infinitely_many_valuations_2 L (S.K i) _ _ _ _).nonempty
  set β : S.dependent_pair_type := ⟨i, P₀⟩ with hβ
  obtain ⟨s, hs, derivation_valuation_transfer_from_hypotheses, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hP.gen β
  have h_c_n_le_pow := (k.form.frame_sup_norm_reduced_basis_valuation L Ω F t hB X b S M hpre 3 (by norm_num) s hs).2
  have h_one_le_pow : gauss_valuation_on_polynomials M ((M.gen X)⁻¹ ^ (3 : ℤ)) = (3 : ℤ) • X.K := by
    rw [h_mul_component, hK0]
  have hmem : s ∈ phi_set_membership M ((M.gen X)⁻¹ ^ (3 : ℤ)) := by
    refine (cone_witt_cond s).2 ⟨?_, ?_⟩
    · rw [h_one_le_pow]
      simpa [Frame.R] using hs
    · refine Finset.sup_le fun j _ => ?_
      have hj : M.minimal_bound_implies_main X 3 j s ≤ 1 := by
        rw [h_c_n_le_pow] at derivation_valuation_transfer_from_hypotheses
        exact (Finset.le_sup (f := fun i => M.minimal_bound_implies_main X 3 i s) (Finset.mem_univ j)).trans derivation_valuation_transfer_from_hypotheses
      rw [(h_projection_2 j).2.2, (hds j).2]
      simpa [reduction_problem_data.minimal_bound_implies_main, map_div₀, map_zpow₀] using hj
  have ha : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β ∈ M.computable_with_exp_bound β := hmem β
  have heq : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β = s * M.gen X β ^ 3 := by
    simp [div_eq_mul_inv]
  have hR := ((valuation_extension_property_via_adjoin.rings L Ω F t hB X b S M hpre).2 β).2.2.2 _ ha
  have eval_diophantine_fn : M.ev β (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
    rw [heq]
    exact homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨ha0, h_val_inv_bound⟩ := hR.2.2.2.mp eval_diophantine_fn
  have hv1 : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) = 1 := by
    have h1 := ha.2.1
    have h2 := h_val_inv_bound.2.1
    rw [map_inv₀] at h2
    have hpos : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
      simpa using ha0
    exact le_antisymm h1 (by rwa [inv_le_one₀ (pos_iff_ne_zero.mpr hpos)] at h2)
  have inverse_power_ne_zero : ((M.gen X)⁻¹ ^ (3 : ℤ)) β ≠ 0 := field_descent_to_valuation.ne β
  have hvs : M.v β.1 s = gauss_valuation_supremum M ((M.gen X)⁻¹ ^ (3 : ℤ)) β.1 := by
    rw [(house_one_le_one_house_function_and_theta_polynomials β).2.2.1]
    rw [map_div₀] at hv1
    exact (div_eq_one_iff_eq ((M.v β.1).ne_zero_iff.mpr inverse_power_ne_zero)).mp hv1
  have h0 := total_coeff_degree s hmem β.1 hvs
  rw [(h_projection_2 β.1).2.1, (hds β.1).1] at h0
  simpa [hβ] using h0

end geometric_data

theorem prop_chain_to_ac_theorem : prop_chain_to_ac := by
  intro k valuation_extension_property_via_adjoin L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP
  have hpre := hM.pre
  have hd : ∀ i, 0 ≤ S.d i := geometric_data.frame_degree_nonneg k valuation_extension_property_via_adjoin hB X b hP
  have hsum := k.model.degree L Ω F t hB X b S M hpre
  obtain ⟨⟨h_min_spec, hK0, hds⟩, -⟩ := valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := valuation_extension_property_via_adjoin.mul L Ω F t hB X b S M hpre
  have house_pow_le_pow_house : ∀ n : ℕ, gauss_valuation_nondegeneracy M ((M.gen X)⁻¹ ^ (n : ℤ)) ∧ gauss_valuation_on_polynomials M ((M.gen X)⁻¹ ^ (n : ℤ)) = n • X.K ∧
      ∀ i, gauss_valuation_exponent M ((M.gen X)⁻¹ ^ (n : ℤ)) i = n * S.d i := by
    intro n
    obtain ⟨h1, h2, h3⟩ := (hmul _ h_min_spec).1 n
    exact ⟨h1, by rw [h2, hK0, natCast_zsmul], fun i => by rw [(h3 i).2.1, (hds i).1]⟩
  refine ⟨hd, ?_, ?_⟩
  · have kernel_nonzero : (fun i => S.d i) ≠ 0 := by
      intro h
      have h0 : ∑ i, S.d i = 0 := Finset.sum_eq_zero fun i _ => by simpa using congrFun h i
      omega
    obtain ⟨n₀, dominates_via, h_group, h_forall_k_j, hle⟩ := (valuation_extension_property_via_adjoin.laplace_transform_laplace_transform_analyticity L Ω F t hB X b S M hpre).2 (fun i => S.d i)
      (∑ j, (S.d j + S.val j) + 3) (Pi.le_def.mpr fun i => hd i) kernel_nonzero
    refine ⟨n₀, fun n hn => ⟨(M.gen X)⁻¹ ^ (n : ℤ) * dominates_via, ?_⟩⟩
    obtain ⟨h_gap_strict, is_min_on_point, hdn⟩ := house_pow_le_pow_house n
    obtain ⟨hG, hK, frame_derivative_formula⟩ := (hmul _ h_gap_strict).2.1 dominates_via h_group
    refine ⟨hG, by rw [hK, is_min_on_point, h_forall_k_j, add_zero], fun i => ?_⟩
    rw [(frame_derivative_formula i).2.1, hdn i]
    have h1 := hle n hn i
    have h2 : S.d i + S.val i ≤ ∑ j, (S.d j + S.val j) :=
      Finset.single_le_sum (f := fun j => S.d j + (S.val j : ℤ))
        (fun j _ => add_nonneg (hd j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    omega
  · intro prime_avoid_divisibility n hn3
    have complex_sign_to_zmod2 : ∀ i, S.val i = 0 := fun i => by simp [galois_frame_structure.val, prime_avoid_divisibility]
    have h_le_two_s_minus_t : ∀ β : S.dependent_pair_type, S.H_dominates_image β = β := fun β => by
      by_contra h
      have hmem : β ∈ S.count_in_N := by simpa [galois_frame_structure.count_in_N] using h
      simp [prime_avoid_divisibility] at hmem
    have hconn := k.conn L Ω F t hB hg X b S M hM
    have house_one_le_one_house_function_and_theta_polynomials : ∀ i j : S.ι, i = j := fun i j => by
      have hu := hconn {i} (Set.singleton_nonempty i) (fun β hβ => by rw [h_le_two_s_minus_t]; exact hβ)
      have hj : j ∈ ({i} : Set S.ι) := hu ▸ Set.mem_univ j
      exact (Set.mem_singleton_iff.mp hj).symm
    refine ⟨(M.gen X)⁻¹ ^ (n : ℤ), (house_pow_le_pow_house n).1, (house_pow_le_pow_house n).2.1, fun i => ?_⟩
    rw [(house_pow_le_pow_house n).2.2 i, complex_sign_to_zmod2 i]
    have hdi : ∑ j, S.d j = S.d i :=
      Finset.sum_eq_single i (fun j _ hj => absurd (house_one_le_one_house_function_and_theta_polynomials j i) hj) (by simp)
    have h2 : 2 ≤ S.d i := by omega
    have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn3
    push_cast
    nlinarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
