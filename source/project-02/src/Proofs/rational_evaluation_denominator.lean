import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace rational_evaluation_properties

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem nonvanishing_evaluation_rational_evaluation_properties (b : ring_hom_data L t) : ∃ u : Ω, u ≠ 0 ∧ neg_log (b.1 u) = 1 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · have ht : b.1 t ≠ 0 := by
      intro h1
      rw [h1] at h
      simp [neg_log] at h
    refine ⟨t⁻¹, inv_ne_zero ((Valuation.ne_zero_iff _).mp ht), ?_⟩
    · have e := valuation_mul_pow (b.1 t) (-1)
      rw [← map_zpow₀, zpow_neg_one, h] at e
      rw [e]
      norm_num
  · refine ⟨t - algebraMap L Ω c, fun h0 => ?_, hc⟩
    rw [h0, map_zero] at hc
    simp [neg_log] at hc

theorem rational_evaluation (hm : integral_valuation_structure L t) (b : ring_hom_data L t) (c : Ω) : ∃ q : ℚ, neg_log (b.1 c) = q := by
  obtain ⟨u, -, hu1⟩ := nonvanishing_evaluation_rational_evaluation_properties b
  obtain ⟨N, -, hN, -⟩ := hm.level ⟨⊥, inferInstance⟩ {c, u}
  obtain ⟨-, -, hint⟩ := hm.pair_AD_satisfies N b
  obtain ⟨m, hm'⟩ := hint u (hN u (by simp))
  obtain ⟨n, hn⟩ := hint c (hN c (by simp))
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm'
    rw [hu1] at hm'
    norm_num at hm'
  refine ⟨n / m, ?_⟩
  push_cast
  rw [hn, eq_div_iff hm0]
  calc (n : ℝ) * b.stdBasis_x N * m = n * (m * b.stdBasis_x N) := by ring
    _ = n := by rw [← hm', hu1, mul_one]

theorem kernel_is_integral_lattice (q : ℚ) {n : ℕ} (h : q.den ∣ n) : ∃ z : ℤ, (z : ℚ) = n * q := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

end rational_evaluation_properties

theorem rational_evaluation_properties : integer_approximation_implication := by
  intro k hMul hV hG L Ω F _ _ _ _ _ _ t h X b S M hM
  have h_covering_connected : S.group_action_transitive := k.connect L Ω F b.1 (k.implies_scheme_height_bounds_3 h b) X S M (k.int_valuation h X hM)
  have co_intertwining := k.loc.coord L Ω F t h X b S M hM
  have hlen : ∀ β ∈ S.count_in_N, ∃ q : ℚ, 0 < q ∧ M.edge_length β = q := by
    intro β hβ
    obtain ⟨c, hc⟩ := ((k.to_fiber_data h hM).h_derivation_prop (S.H_dominates_image β).1).2 (M.par β)
    obtain ⟨q, hq⟩ := rational_evaluation_properties.rational_evaluation (k.local_existence_main h) b c
    have hl : M.edge_length β = q := by rw [← hq, ← hc]; rfl
    refine ⟨q, ?_, hl⟩
    have := ((co_intertwining β).2.2.2 hβ).1
    rw [hl] at this
    exact_mod_cast this
  choose! lq hlq using hlen
  set w : S.dependent_pair_type → ℚ := fun β => 1 / lq β with hw
  have hw' : ∀ β ∈ S.count_in_N, 0 < w β ∧ w (S.H_dominates_image β) = w β := by
    intro β hβ
    have hβ' : S.H_dominates_image β ∈ S.count_in_N := S.action_membership_equiv.mpr hβ
    refine ⟨one_div_pos.mpr (hlq β hβ).1, ?_⟩
    have e : (lq (S.H_dominates_image β) : ℝ) = lq β := by
      rw [← (hlq _ hβ').2, ← (hlq _ hβ).2]
      exact ((co_intertwining β).2.2.2 hβ).2
    have e' : lq (S.H_dominates_image β) = lq β := by exact_mod_cast e
    simp only [hw, e']
  have gen_frame_properties : ∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ gauss_valuation_nondegeneracy M G ∧
      gauss_valuation_on_polynomials M G = 0 ∧ ∀ i, gauss_valuation_exponent M G i = n * e i := by
    intro e he
    have coroot_commutes_with_other_e : ∑ i, (e i : ℚ) = 0 := by exact_mod_cast he
    obtain ⟨hh, h_shifted_eval⟩ := hG L S w (fun i => (e i : ℚ)) h_covering_connected hw' coroot_commutes_with_other_e
    set r : S.dependent_pair_type → ℚ := fun β => (hh (S.H_dominates_image β).1 - hh β.1) * w β with hr
    set n : ℕ := (∏ i, (hh i).den) * ∏ β ∈ S.count_in_N, (r β).den with hn
    have quadratic_form_real_part_nonnegativity : 0 < n := Nat.mul_pos (Finset.prod_pos fun i _ => (hh i).den_pos)
      (Finset.prod_pos fun β _ => (r β).den_pos)
    have hH : ∀ i, ∃ z : ℤ, (z : ℚ) = n * hh i := fun i =>
      rational_evaluation_properties.kernel_is_integral_lattice _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
    choose H hH using hH
    have hK : ∀ β, ∃ z : ℤ, β ∈ S.count_in_N → (z : ℚ) = n * r β := by
      intro β
      by_cases hβ : β ∈ S.count_in_N
      · obtain ⟨z, hz⟩ := rational_evaluation_properties.kernel_is_integral_lattice (r β) (n := n)
          (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun β => (r β).den) hβ) _)
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h' => absurd h' hβ⟩
    choose henselian_fiber_existence hK using hK
    obtain ⟨u, hu0, hu1⟩ := rational_evaluation_properties.nonvanishing_evaluation_rational_evaluation_properties b
    have hs : ∀ i, neg_log (b.1 (u ^ H i)) = H i := by
      intro i
      rw [map_zpow₀, valuation_mul_pow, hu1, mul_one]
    have group_action_jet_smoothness : ∀ β ∈ S.count_in_N, neg_log (b.1 (u ^ H (S.H_dominates_image β).1)) - neg_log (b.1 (u ^ H β.1)) =
        henselian_fiber_existence β * M.edge_length β := by
      intro β hβ
      rw [hs, hs, (hlq β hβ).2]
      have h_last_bound : lq β ≠ 0 := (hlq β hβ).1.ne'
      have key : ((H (S.H_dominates_image β).1 : ℚ) - H β.1) = (henselian_fiber_existence β : ℚ) * lq β := by
        rw [hH, hH, hK β hβ]
        simp only [hr, hw]
        field_simp
      have := congrArg (fun q : ℚ => (q : ℝ)) key
      push_cast at this
      exact this
    obtain ⟨h_witness_59, h_height_bound_3, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hV L Ω F t h X b S M hM (fun i => u ^ H i) henselian_fiber_existence
      (fun β => (u ^ H β.1) • if β ∈ S.count_in_N then M.par β ^ henselian_fiber_existence β else 1)
      (fun i => zpow_ne_zero _ hu0) group_action_jet_smoothness (fun β => rfl)
    · refine ⟨n, _, quadratic_form_real_part_nonnegativity, h_witness_59, h_height_bound_3, fun i => ?_⟩
      rw [(log_height_upper_bound_height_bounds_and_monotonicity i).2]
      have key : ((-∑ β ∈ S.count_in_N with β.1 = i, henselian_fiber_existence β : ℤ) : ℚ) =
          ((n * e i : ℤ) : ℚ) := by
        push_cast
        rw [Finset.sum_congr rfl (fun β hβ => hK β (Finset.mem_filter.1 hβ).1), ← h_shifted_eval i,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β hβ => ?_
        simp only [hr]
        ring
      exact_mod_cast key
  refine ⟨gen_frame_properties, fun e c he kernel_nonzero => ?_⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i, e i ≠ 0 := by
    by_contra hc
    exact kernel_nonzero (funext fun i => not_not.mp fun h' => hc ⟨i, h'⟩)
  have hpos : 0 < e i0 := lt_of_le_of_ne (he i0) (Ne.symm kernel_preservation_bounded_height_polynomials_and_eigenform_exi)
  set f : S.ι → ℤ := fun i => 1 - if i = i0 then (Fintype.card S.ι : ℤ) else 0 with hf
  have bilinear_form_sub_left : ∑ i, f i = 0 := by
    simp [hf, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  obtain ⟨n1, forcing_extension_product, hn1, wronskian_valuation_bounds, moller_column_decomposition, hv1⟩ := gen_frame_properties f bilinear_form_sub_left
  have hm := ((hMul L Ω F t h X b S M hM).2 forcing_extension_product wronskian_valuation_bounds).1 (c.toNat : ℤ)
  refine ⟨(c - c.toNat * (n1 * (1 - Fintype.card S.ι))).toNat, forcing_extension_product ^ (c.toNat : ℤ), hm.1, ?_,
    fun n hn i => ?_⟩
  · rw [hm.2.1, moller_column_decomposition, smul_zero]
  · rw [(hm.2.2 i).2.1, hv1 i]
    have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
    have hc1 : (0 : ℤ) ≤ c.toNat := Int.natCast_nonneg _
    have n1_bound : (1 : ℤ) ≤ n1 := by exact_mod_cast hn1
    have explicit_5x5_matrix := he i
    have quadratic_form_real_part_nonnegativity : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    by_cases hi : i = i0
    · have hfi : f i = 1 - Fintype.card S.ι := by simp [hf, hi]
      rw [hfi]
      have hn' : c - c.toNat * (n1 * (1 - Fintype.card S.ι)) ≤ (n : ℤ) :=
        le_trans (Int.self_le_toNat _) (by exact_mod_cast hn)
      have hp : 0 < e i := hi ▸ hpos
      have h1 : (n : ℤ) * 1 ≤ n * e i := mul_le_mul_of_nonneg_left (by omega) quadratic_form_real_part_nonnegativity
      linarith
    · have hfi : f i = 1 := by simp [hf, hi]
      rw [hfi]
      have h1 : (0 : ℤ) ≤ n * e i := mul_nonneg quadratic_form_real_part_nonnegativity explicit_5x5_matrix
      have h2 : (c.toNat : ℤ) * 1 ≤ c.toNat * n1 := mul_le_mul_of_nonneg_left n1_bound hc1
      linarith

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
