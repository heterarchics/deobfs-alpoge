import Proofs.diophantine_approximation_conditions

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_integral_properties
open reduced_basis_valuation computable_polynomial_axioms_and_schanuel V.extended_scheme_height_properties
open scoped NNReal Classical IntermediateField

section
variable {Ω : Type} [Field Ω]

def valuation_to_absolute_value_valuation_integral_properties (b : Valuation Ω ℝ≥0) : AbsoluteValue Ω ℝ where
  toFun a := (b a : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (b x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    have h' : (b (x + y) : ℝ) ≤ max (b x : ℝ) (b y) := by exact_mod_cast b.map_add x y
    exact h'.trans (max_le_add_of_nonneg (b x).2 (b y).2)

theorem valuation_to_real_eq_coe (b : Valuation Ω ℝ≥0) (a : Ω) : valuation_to_absolute_value_valuation_integral_properties b a = (b a : ℝ) := rfl

theorem valuation_to_real_is_nonarchimedean (b : Valuation Ω ℝ≥0) : IsNonarchimedean (valuation_to_absolute_value_valuation_integral_properties b) := fun x y => by
  rw [valuation_to_real_eq_coe, valuation_to_real_eq_coe, valuation_to_real_eq_coe]
  exact_mod_cast b.map_add x y

theorem valuation_s_positive (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

end

section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def trivial_valuation_instance : finite_intermediate_fields L t := ⟨⊥, inferInstance⟩

theorem valuation_bounded_on_constants (b : ring_hom_data L t) (c : L) : (b.1 (algebraMap L Ω c) : ℝ) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; simp
  · rw [b.2.1 c hc]; simp

variable (diophantine_approximation_property_matrix_quadratic_form_bounds : integral_valuation_structure L t)
include diophantine_approximation_property_matrix_quadratic_form_bounds

theorem orthogonal_pair_valuation_sum_zero {φ ψ : ring_hom_data L t → ℝ} (hφ : finite_dg_structure φ) (hψ : finite_dg_structure ψ) :
    step_mean (fun b => φ b + ψ b) = step_mean φ + step_mean ψ := diophantine_approximation_property_matrix_quadratic_form_bounds.integral_axioms_2.add φ ψ hφ hψ

theorem mass_smul (c : ℝ) {φ : ring_hom_data L t → ℝ} (hφ : finite_dg_structure φ) : step_mean (fun b => c * φ b) = c * step_mean φ :=
  diophantine_approximation_property_matrix_quadratic_form_bounds.integral_axioms_2.smul c φ hφ

theorem average_monotone {φ ψ : ring_hom_data L t → ℝ} (hφ : finite_dg_structure φ) (hψ : finite_dg_structure ψ) (h : ∀ b, φ b ≤ ψ b) :
    step_mean φ ≤ step_mean ψ := by
  have hn : finite_dg_structure fun b => (-1 : ℝ) * φ b := diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u _ => (-1) * u) φ φ (by norm_num) hφ hφ
  have hs : finite_dg_structure fun b => ψ b + (-1 : ℝ) * φ b :=
    diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u v => u + v) ψ (fun b => (-1 : ℝ) * φ b) (by norm_num) hψ hn
  have h1 : 0 ≤ step_mean fun b => ψ b + (-1 : ℝ) * φ b :=
    diophantine_approximation_property_matrix_quadratic_form_bounds.integral_axioms_2.nonneg _ hs fun b => by
      have := h b
      show (0 : ℝ) ≤ ψ b + (-1) * φ b
      linarith
  rw [orthogonal_pair_valuation_sum_zero diophantine_approximation_property_matrix_quadratic_form_bounds hψ hn, mass_smul diophantine_approximation_property_matrix_quadratic_form_bounds (-1) hφ] at h1
  linarith

theorem integral_positive_if_positive {φ : ring_hom_data L t → ℝ} (hs : finite_dg_structure φ) (h0 : ∀ b, 0 ≤ φ b) (index_three : ring_hom_data L t) (corollary_Q : 0 < φ index_three) :
    0 < step_mean φ := by
  obtain ⟨⟨N, hN⟩, implies_hecke_eigenvec_and_sl2_triple_3⟩ := hs
  obtain ⟨hu, -, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies N index_three
  have hind : finite_dg_structure fun b => if ring_hom_data.equivalent_characters N index_three b then index_three.stdBasis_x N else 0 := by
    refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
    · have : ring_hom_data.equivalent_characters N index_three b ↔ ring_hom_data.equivalent_characters N index_three b' :=
        ⟨fun h1 a ha => (h1 a ha).trans (h a ha), fun h1 a ha => (h1 a ha).trans (h a ha).symm⟩
      simp only [this]
    · obtain ⟨c, hc, hc'⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.off N index_three
      exact ⟨c, hc, fun b hb => if_neg (hc' b hb)⟩
  have pos_log_bound := diophantine_approximation_property_matrix_quadratic_form_bounds.integral_axioms_2.place N index_three
  have hfin : (0 : ℝ) < Module.finrank L⟮t⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hc : 0 < φ index_three / index_three.stdBasis_x N := div_pos corollary_Q hu
  have hle : ∀ b, φ index_three / index_three.stdBasis_x N * (if ring_hom_data.equivalent_characters N index_three b then index_three.stdBasis_x N else 0) ≤ φ b := by
    intro b
    split_ifs with h
    · rw [← hN index_three b h, div_mul_cancel₀ _ hu.ne']
    · rw [mul_zero]; exact h0 b
  have aeval_homogeneous_scaling_span_integrality_transcendence : finite_dg_structure fun b => φ index_three / index_three.stdBasis_x N * (if ring_hom_data.equivalent_characters N index_three b then index_three.stdBasis_x N else 0) :=
    diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u _ => φ index_three / index_three.stdBasis_x N * u) _ _ (by simp) hind hind
  have hm := average_monotone diophantine_approximation_property_matrix_quadratic_form_bounds aeval_homogeneous_scaling_span_integrality_transcendence ⟨⟨N, hN⟩, implies_hecke_eigenvec_and_sl2_triple_3⟩ hle
  rw [mass_smul diophantine_approximation_property_matrix_quadratic_form_bounds _ hind, pos_log_bound] at hm
  have : 0 < φ index_three / index_three.stdBasis_x N * (1 / (Module.finrank L⟮t⟯ N.1 : ℝ)) := mul_pos hc (by positivity)
  linarith

theorem log_sup_valuation_is_admissible {r : ℕ} (a : Fin r → Ω) (ha : ∃ i, a i ≠ 0) :
    finite_dg_structure fun b : ring_hom_data L t => Real.log (⨆ i, (b.1 (a i) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N', -, hN', -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.level trivial_valuation_instance (Finset.univ.image a)
    refine ⟨N', fun b b' h => ?_⟩
    have : ∀ i, (b.1 (a i) : ℝ) = b'.1 (a i) := fun i => by
      rw [h (a i) (hN' _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))]
    simp only [this]
  · have cubic_diophantine_bound_for_helper_fn : ∀ s : Finset (Fin r),
        generic_valuation_property fun b : ring_hom_data L t => ∀ i ∈ s, a i ≠ 0 → b.1 (a i) = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ _ i hi => absurd hi (by simp)⟩
      | insert j s hj ih =>
        have hj' : generic_valuation_property fun b : ring_hom_data L t => a j ≠ 0 → b.1 (a j) = 1 := by
          by_cases h : a j = 0
          · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
          · exact ⟨a j, h, fun b hb _ => hb⟩
        obtain ⟨c, hc, hc'⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.both _ _ ih hj'
        exact ⟨c, hc, fun b hb i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact (hc' b hb).2
          · exact (hc' b hb).1 i hi⟩
    obtain ⟨c, hc, hc'⟩ := cubic_diophantine_bound_for_helper_fn Finset.univ
    refine ⟨c, hc, fun b hb => ?_⟩
    have h1 : ∀ i, (b.1 (a i) : ℝ) ≤ 1 := fun i => by
      by_cases h : a i = 0
      · rw [h, map_zero]; simp
      · rw [hc' b hb i (Finset.mem_univ i) h]; simp
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := ha
    haveI : Nonempty (Fin r) := ⟨i0⟩
    have : (⨆ i, (b.1 (a i) : ℝ)) = 1 := by
      refine le_antisymm (ciSup_le h1) ?_
      have := le_ciSup (Set.finite_range fun i => (b.1 (a i) : ℝ)).bddAbove i0
      rw [hc' b hb i0 (Finset.mem_univ _) kernel_preservation_bounded_height_polynomials_and_eigenform_exi] at this
      simpa using this
    show Real.log (⨆ i, (b.1 (a i) : ℝ)) = 0
    rw [this, Real.log_one]

theorem exists_valuation_gt_one_valuation_integral_properties (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) (hB : transcendental_extension_setup L t) : ∃ b : ring_hom_data L t, 1 < (b.1 t : ℝ) := by
  have homogeneous_submodule_as_span : Nonempty (ring_hom_data L t) := by
    obtain ⟨h_separation_3, π, hπ, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.nonempty_extension_existence_valuation_ideal_multiplicative_properties (trivial_valuation_instance (L := L) (t := t))
    haveI := h_separation_3
    haveI : Infinite (valuation_subring_data_reduced_basis_valuation L (trivial_valuation_instance (L := L) (t := t)).1) := group_action_orbit_separation.infinitely_many_valuations_2 L _
    obtain ⟨P⟩ := (inferInstance : Nonempty (valuation_subring_data_reduced_basis_valuation L (trivial_valuation_instance (L := L) (t := t)).1))
    obtain ⟨b, -⟩ := hπ P
    exact ⟨b⟩
  obtain ⟨b⟩ := homogeneous_submodule_as_span
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨b, ?_⟩
    by_contra hle
    push_neg at hle
    have := Real.log_nonpos (NNReal.coe_nonneg _) hle
    unfold neg_log at h
    linarith
  · have kernel_nonzero : t - algebraMap L Ω c ≠ 0 := fun h0 =>
      hB.trans (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c)
    obtain ⟨h_contour_integral_eq, h_sieve_weight⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.product _ kernel_nonzero
    have hex : ∃ b' : ring_hom_data L t, neg_log (b'.1 (t - algebraMap L Ω c)) < 0 := by
      by_contra hno
      push_neg at hno
      have := integral_positive_if_positive diophantine_approximation_property_matrix_quadratic_form_bounds h_contour_integral_eq hno b (by rw [hc]; norm_num)
      linarith
    obtain ⟨b', hb'⟩ := hex
    refine ⟨b', ?_⟩
    have h1 : 1 < (b'.1 (t - algebraMap L Ω c) : ℝ) := by
      by_contra hle
      push_neg at hle
      have := Real.log_nonpos (NNReal.coe_nonneg _) hle
      unfold neg_log at hb'
      linarith
    have h3 := valuation_bounded_on_constants b' c
    have h4 : (b'.1 (t - algebraMap L Ω c) : ℝ) ≤ max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) := by
      exact_mod_cast b'.1.map_sub t (algebraMap L Ω c)
    by_contra hle
    push_neg at hle
    have : max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) ≤ 1 := max_le hle h3
    linarith

end

end valuation_integral_properties

open reduced_basis_valuation valuation_integral_properties in
theorem main_conjecture_3 : main_conjecture_3_prop := by
  intro group_action_orbit_separation dominates_level h_intro_level L Ω _ _ _ τ hB r n N x γ w_mem hneg
  have diophantine_approximation_property_matrix_quadratic_form_bounds := dominates_level.mean L Ω τ hB
  haveI := hB.char
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := hneg
  have hs : ∃ i : Fin r, x (2 * (i : ℕ)) ≠ 0 := let ⟨i, hi, h⟩ := w_mem.1; ⟨⟨i, hi⟩, h⟩
  have ht : ∃ i : Fin r, x (2 * (i : ℕ) + 1) ≠ 0 := let ⟨i, hi, h⟩ := w_mem.2; ⟨⟨i, hi⟩, h⟩
  haveI : Nonempty (Fin r) := ⟨hs.choose⟩
  have g_nonzero_tau : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hA := log_sup_valuation_is_admissible diophantine_approximation_property_matrix_quadratic_form_bounds (fun i : Fin r => x (2 * (i : ℕ))) hs
  have hC := log_sup_valuation_is_admissible diophantine_approximation_property_matrix_quadratic_form_bounds (fun i : Fin r => x (2 * (i : ℕ) + 1)) ht
  obtain ⟨approximation_bound_transfer, hmf⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.product f rational_in_zmultiples_implies_zero
  obtain ⟨slice_membership, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.product τ g_nonzero_tau
  have hBf : finite_dg_structure fun b : ring_hom_data L τ => (-1 : ℝ) * neg_log (b.1 f) :=
    diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u _ => (-1) * u) _ _ (by norm_num) approximation_bound_transfer approximation_bound_transfer
  have hP : finite_dg_structure fun b : ring_hom_data L τ => max 0 ((-1 : ℝ) * neg_log (b.1 τ)) :=
    diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u _ => max 0 ((-1) * u)) _ _ (by norm_num) slice_membership slice_membership
  have h_step_mean_zero : step_mean (fun b : ring_hom_data L τ => (-1 : ℝ) * neg_log (b.1 f)) = 0 := by
    rw [mass_smul diophantine_approximation_property_matrix_quadratic_form_bounds (-1) approximation_bound_transfer, hmf, mul_zero]
  have mul_le_mul_right_6 : 0 < step_mean fun b : ring_hom_data L τ => max 0 ((-1 : ℝ) * neg_log (b.1 τ)) := by
    obtain ⟨index_three, corollary_Q⟩ := exists_valuation_gt_one_valuation_integral_properties diophantine_approximation_property_matrix_quadratic_form_bounds group_action_orbit_separation hB
    refine integral_positive_if_positive diophantine_approximation_property_matrix_quadratic_form_bounds hP (fun b => le_max_left _ _) index_three ?_
    have : 0 < Real.log (index_three.1 τ : ℝ) := Real.log_pos corollary_Q
    refine lt_max_of_lt_right ?_
    unfold neg_log
    linarith
  have hfac : ∀ b : ring_hom_data L τ, valuation_to_absolute_value_valuation_integral_properties b.1 ((N + 1).factorial : Ω) = 1 := fun b => by
    rw [valuation_to_real_eq_coe, ← map_natCast (algebraMap L Ω),
      b.2.1 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), NNReal.coe_one]
  have existence_special_eigenvector : ∀ b : ring_hom_data L τ, (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) +
      (-1 : ℝ) * neg_log (b.1 f) + max 0 ((-1 : ℝ) * neg_log (b.1 τ)) ≤
        (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) := by
    intro b
    obtain ⟨l, hl⟩ : ∃ l : Fin r, (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ) := exists_eq_ciSup_of_finite
    obtain ⟨i, hi⟩ : ∃ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) := exists_eq_ciSup_of_finite
    have h_t_pos_2 : 0 < (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) := by
      obtain ⟨j, hj⟩ := ht
      rw [hl]
      exact (valuation_s_positive b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) (Set.finite_range _).bddAbove j)
    have h_u_pos : 0 < (b.1 (x (2 * (i : ℕ))) : ℝ) := by
      obtain ⟨j, hj⟩ := hs
      rw [hi]
      exact (valuation_s_positive b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ))) : ℝ)) (Set.finite_range _).bddAbove j)
    have main_result_with_hypotheses_padic_matrix_lie_algebra : x (2 * (l : ℕ) + 1) ≠ 0 := fun h => by rw [h, map_zero] at h_t_pos_2; simp at h_t_pos_2
    have h_norm_pos_6 := valuation_s_positive b.1 rational_in_zmultiples_implies_zero
    have busemann_bundle_factor := valuation_s_positive b.1 g_nonzero_tau
    have key : ∀ e ≤ 1, (b.1 f : ℝ) * (b.1 (x (2 * (i : ℕ))) : ℝ) ^ n * (b.1 τ : ℝ) ^ e ≤
        (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) ^ n := by
      intro e he
      rcases hf l l.2 i i.2 e he with h | hc
      · exact absurd h main_result_with_hypotheses_padic_matrix_lie_algebra
      have hz : ∀ u, valuation_to_absolute_value_valuation_integral_properties b.1 (if u % 2 = 0 then algebraMap L Ω (γ (u / 2))
          else step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * (l : ℕ) + 1)) ≤ 1 := by
        intro u
        rw [valuation_to_real_eq_coe]
        split_ifs with hu
        · exact valuation_bounded_on_constants b (γ (u / 2))
        · unfold step_indicator_diff_orthogonal_pair_lattice_steps
          split_ifs with hu2
          · obtain ⟨j, rfl⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
            have hj : j < r := by omega
            rw [map_div₀, NNReal.coe_div, div_le_one h_t_pos_2]
            have := le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))
              (Set.finite_range _).bddAbove ⟨j, hj⟩
            rw [← hl] at this
            exact this
          · rw [zero_div, map_zero]; simp
      have := (h_intro_level.le (valuation_to_absolute_value_valuation_integral_properties b.1) hc hz).2 (valuation_to_real_is_nonarchimedean b.1)
      rw [hfac, one_mul, valuation_to_real_eq_coe, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow] at this
      push_cast at this
      rwa [div_le_one (pow_pos h_t_pos_2 n)] at this
    have drop_first_var_aeval := key 0 (by norm_num)
    have ceiling_quotient_formula := key 1 le_rfl
    simp only [pow_zero, mul_one, pow_one] at drop_first_var_aeval ceiling_quotient_formula
    have relative_measure_of_cell_submodule := Real.log_le_log (by positivity) drop_first_var_aeval
    have l1 := Real.log_le_log (by positivity) ceiling_quotient_formula
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at relative_measure_of_cell_submodule
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at l1
    rw [← hi, ← hl]
    unfold neg_log
    rcases le_total (Real.log (b.1 τ : ℝ)) 0 with hθ | hθ
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have h1 : finite_dg_structure fun b : ring_hom_data L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) :=
    diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hA hA
  have h2 := diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u v => u + v) _ _ (by simp) h1 hBf
  have h3 := diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u v => u + v) _ _ (by simp) h2 hP
  have h4 : finite_dg_structure fun b : ring_hom_data L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) :=
    diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hC hC
  have hm := average_monotone diophantine_approximation_property_matrix_quadratic_form_bounds h3 h4 existence_special_eigenvector
  rw [orthogonal_pair_valuation_sum_zero diophantine_approximation_property_matrix_quadratic_form_bounds h2 hP, orthogonal_pair_valuation_sum_zero diophantine_approximation_property_matrix_quadratic_form_bounds h1 hBf, mass_smul diophantine_approximation_property_matrix_quadratic_form_bounds _ hA, mass_smul diophantine_approximation_property_matrix_quadratic_form_bounds _ hC, h_step_mean_zero] at hm
  show step_mean (fun b : ring_hom_data L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) <
    step_mean (fun b : ring_hom_data L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)))
  by_contra hcon
  push_neg at hcon
  have : (n : ℝ) * step_mean (fun b : ring_hom_data L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))) ≤
      (n : ℝ) * step_mean (fun b : ring_hom_data L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) :=
    mul_le_mul_of_nonneg_left hcon (Nat.cast_nonneg n)
  linarith

end bounded_height_framework.algebraic_independence_bounding
