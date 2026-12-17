import Proofs.valuation_approximation_4
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem nonneg_if_then_else {p : Prop} {n : ℤ} (h : p → 0 ≤ n) : 0 ≤ if p then n else 0 := by
  split_ifs with hp
  exacts [h hp, le_rfl]

theorem main_result_167 : prop_implication_chain_8 := by
  intro G K W hSt hBD L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hg kernel_nonzero
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  obtain ⟨f1, f2, -, pair_four_eq_and⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)
  obtain ⟨s, H, s0, s1, s2, H0, H1, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := hBD L Ω F t hB X b S M hM β hβ h2 kernel_nonzero
  have st := hSt L Ω F t hB X b S M hM β hβ h2.le
  unfold reduction_problem_data.has_rational_expansion
  generalize S.tail_span β = φ at *
  have fin2_to_int_embedding : ∀ δ ∈ S.count_in_N, M.map_stab s H δ ≠ 0 := fun δ hδ => by
    have : M.v δ.1 ((s δ.1)⁻¹ • H δ) = 1 := by
      rw [hV.val_smul_valuation_order_reduction, (H0 δ hδ).2, map_inv₀, inv_mul_cancel₀ ((map_ne_zero _).mpr (s0 _))]
    exact (hV.red_ne_zero_iff_val_eq_one this.le).mp this
  have n1 := S.action_membership_equiv.mpr hβ
  have shift_two_2 := S.action_membership_equiv.mpr f1
  have ne : S.H_dominates_image φ ≠ S.H_dominates_image β := fun h => f2 (S.conjugation_injective h)
  obtain ⟨u, u0, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ : ∃ u : ∀ i, S.K i, (∀ i, i ≠ (S.H_dominates_image β).1 → u i = 0) ∧
      (S.H_dominates_image β).2.to_fin_conversion (u (S.H_dominates_image β).1) = -1 ∧ (S.H_dominates_image φ).2.to_fin_conversion (u (S.H_dominates_image φ).1) = 1 ∧
      ∀ δ ∉ S.count_in_N, δ.1 = (S.H_dominates_image β).1 → δ.2.to_fin_conversion (u δ.1) = 0 := by
    clear product_le_exponential card_le_two_pow_threshold st pair_four_eq_and h2
    generalize S.H_dominates_image β = ψ at *
    generalize S.H_dominates_image φ = χ at *
    obtain ⟨i, Q⟩ := ψ
    obtain ⟨_, P⟩ := χ
    obtain rfl := tt
    obtain ⟨T, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, -⟩ := hC.separating_element_exists L _ P Q hg fun h => ne (h ▸ rfl)
    refine ⟨Pi.single _ T, fun j hj => Pi.single_eq_of_ne hj _, by simpa using t2, by simpa using t1, ?_⟩
    rintro ⟨_, R⟩ hR rfl
    simpa using bound_on_bind_one_pow_lie_lattice_entry_bounds R (fun h => hR (h ▸ shift_two_2)) fun h => hR (h ▸ n1)
  have unit : ∀ δ ∈ S.count_in_N, δ.1 = (S.H_dominates_image β).1 → u δ.1 * M.map_stab s H δ ≠ 0 ∧ δ.2.to_fin_conversion (u δ.1 * M.map_stab s H δ) = 0 := by
    intro δ hδ h
    have nz : ∀ {γ : S.dependent_pair_type}, γ.2.to_fin_conversion (u γ.1) ≠ 0 → u γ.1 ≠ 0 := fun h e => h (by rw [e, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero])
    rcases (pair_four_eq_and δ hδ).mp h with rfl | rfl <;>
      exact ⟨mul_ne_zero (nz (by omega)) (fin2_to_int_embedding _ hδ), by rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (nz (by omega)) (fin2_to_int_embedding _ hδ)]; omega⟩
  let c : S.dependent_pair_type → L := fun δ => δ.2.val (u δ.1 * M.map_stab s H δ)
  obtain ⟨y₁, hy⟩ := approx hC S S.count_in_N (fun δ => algebraMap L _ (c (S.H_dominates_image δ)) / M.map_stab s H δ)
    fun δ => 1 - δ.2.to_fin_conversion (M.map_stab s H δ)
  let y : ∀ i, S.K i := fun i => if i = (S.H_dominates_image β).1 then u i else y₁ i
  have off : ∀ δ ∈ S.count_in_N, δ.1 ≠ (S.H_dominates_image β).1 →
      (δ.2.upper_tail_sup 0 (y δ.1 * M.map_stab s H δ) ∧ δ.2.val (y δ.1 * M.map_stab s H δ) = c (S.H_dominates_image δ)) ∧ c δ = 0 := fun δ hδ h => by
    refine ⟨valuation_one_implies_value_eq hC _ ?_, (valuation_one_implies_value_eq hC δ.2 (.inl (by rw [u0 _ h]; simp))).2⟩
    have := δ.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (hy δ hδ) (.inr (le_refl (δ.2.to_fin_conversion (M.map_stab s H δ))))
    rwa [sub_add_cancel, sub_mul, div_mul_cancel₀ _ (fin2_to_int_embedding δ hδ), ← show y δ.1 = y₁ δ.1 from if_neg h] at this
  have on : ∀ δ : S.dependent_pair_type, δ.1 = (S.H_dominates_image β).1 → y δ.1 = u δ.1 := fun δ h => if_pos h
  have ap : S.eventually_proj_converges {(S.H_dominates_image β).1} := fun γ hγ h1 h2 => S.other γ (S.mem_onepoint_image_iff.mp hγ) (h2.trans h1.symm)
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM s H {(S.H_dominates_image β).1} ∅ y s0 H0 ap
    (by
      rintro _ rfl
      rw [hg, show S.count_in_N.filter (·.1 = (S.H_dominates_image β).1) = {S.H_dominates_image φ, S.H_dominates_image β} from ?_, Finset.sum_pair ne, product_le_exponential, card_le_two_pow_threshold]
      · norm_num
      ext γ
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ((pair_four_eq_and γ h.1).mp h.2).symm, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨shift_two_2, tt⟩, ⟨n1, rfl⟩])
    (fun δ hδ => by
      have h_delta_prime_bound := S.action_membership_equiv.mpr hδ
      by_cases h1 : δ.1 = (S.H_dominates_image β).1
      · rw [(off _ h_delta_prime_bound (ap δ hδ h1)).1.2, S.involution_is_identity, on δ h1]
        exact ⟨.inr (unit δ hδ h1).2.ge, rfl⟩
      refine ⟨(off δ hδ h1).1.1, (off δ hδ h1).1.2.trans ?_⟩
      by_cases h3 : (S.H_dominates_image δ).1 = (S.H_dominates_image β).1
      · rw [on _ h3]
      · rw [(off _ h_delta_prime_bound h3).1.2, S.involution_is_identity, (off _ h_delta_prime_bound h3).2, (off δ hδ h1).2])
    fun δ hδ h => have h := h.resolve_right (Finset.notMem_empty δ)
      .inr (on δ h ▸ (witt_vector_generator_root_height_bounds_3_2 δ hδ h).ge)
  have two_element_finset : ∀ δ ∈ S.count_in_N, (S.H_dominates_image δ).1 = (S.H_dominates_image β).1 → M.v δ.1 (s δ.1 • a) = 1 ∧
      δ.2.to_fin_conversion (M.red δ.1 (s δ.1 • a)) = -δ.2.to_fin_conversion (M.map_stab s H δ) := fun δ hδ h => by
    obtain ⟨⟨h1, h3⟩, -⟩ := off δ hδ fun e => ap δ hδ e h
    obtain ⟨h4, h5⟩ := unit _ (S.action_membership_equiv.mpr hδ) h
    have reduction_coordinate_height_dichotomy := h3.trans_ne (((S.H_dominates_image δ).2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h4 (.inr h5.ge)).mpr h5)
    have h7 : y δ.1 * M.map_stab s H δ ≠ 0 := fun e => reduction_coordinate_height_dichotomy ((δ.2.val_eq_zero_iff_nonunit hC h1).mpr (.inl e))
    have z_sub_x_ne_zero := (δ.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h7 h1).mp reduction_coordinate_height_dichotomy
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (left_ne_zero_of_mul h7) (fin2_to_int_embedding δ hδ), ← (a1 _).2] at z_sub_x_ne_zero
    exact ⟨(hV.red_ne_zero_iff_val_eq_one (a1 _).1).mpr ((a1 _).2 ▸ left_ne_zero_of_mul h7), by omega⟩
  obtain ⟨p1, p2⟩ := two_element_finset β hβ rfl
  obtain ⟨q_bracket_bound, pm_identity⟩ := two_element_finset φ f1 tt
  have z : root_set_of_polynomial (M.involution_group (S.H_dominates_image β).1) a = 0 := (st a _ _ p1 q_bracket_bound).trans (by rw [if_pos f2]; omega)
  rw [s1, one_smul] at p1 p2
  have a0 : a ≠ 0 := fun h => by simp [h] at p1
  have reg : ∀ x, M.involution_group (S.H_dominates_image β).1 x → 0 ≤ x.to_fin_conversion a := by
    rintro x ⟨γ, h1, h3⟩
    by_cases hγ : γ ∈ S.count_in_N
    swap
    · exact (a3 γ hγ (.inl h1) x h3).resolve_left a0
    have A : ∀ δ ∈ S.count_in_N, M.Over x δ → x.to_fin_conversion (H δ) = 0 → 0 ≤ x.to_fin_conversion a := fun δ hδ h4 h5 => by
      have h0 : H δ ≠ 0 := fun e => s0 δ.1 (by simpa [e] using (H0 δ hδ).2.symm)
      have := (a2 δ hδ x h4).resolve_left (mul_ne_zero a0 h0)
      rwa [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ a0 h0, h5, add_zero] at this
    rcases (pair_four_eq_and γ hγ).mp h1 with rfl | rfl <;> rw [M.over_iff_conjugation_over] at h3
    exacts [A β hβ h3 ((H1 x).1 h3), A φ f1 h3 ((H1 x).2 h3)]
  have none : ∀ x, M.involution_group (S.H_dominates_image β).1 x → x.to_fin_conversion a = 0 := fun x hx => by
    by_contra h
    rw [finitely_supported_sum_as_finset_sum _ a (hC.valuation_finite_support_3 Ω F a a0).toFinset fun x _ h => by simpa using h,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => nonneg_if_then_else (reg x)] at z
    exact h (by simpa [hx] using z x (by simpa using h))
  refine ⟨a, (s φ.1 • a)⁻¹, (s φ.1)⁻¹, ⟨fun x hx => .inr (reg x hx), p1, by omega⟩, ⟨fun x hx => ?_, ?_, ?_⟩,
    inv_ne_zero (s0 _), by rw [map_inv₀, valuation_inv_reduced_basis_valuation, s2, neg_neg], ?_⟩
  · refine x.integral_inv_of_unit_residue hC (smul_ne_zero (s0 _) a0) ?_
    rw [Algebra.smul_def, x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base (s0 _), none x (tt ▸ hx)]
  · rw [map_inv₀, q_bracket_bound, inv_one]
  · rw [hV.red_inv_val_eq_one q_bracket_bound, φ.2.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hV.red_ne_zero_iff_val_eq_one q_bracket_bound.le).mp q_bracket_bound)]
    omega
  · rw [smul_inv₀, mul_smul_comm, mul_inv_cancel₀ a0, Algebra.algebraMap_eq_smul_one]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
