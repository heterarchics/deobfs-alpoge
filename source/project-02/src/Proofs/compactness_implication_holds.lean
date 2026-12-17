import Proofs.valuation_wronskian_implications
import Proofs.log_sup_valuation_bound
import Proofs.log_height_upper_bound
import Proofs.log_support_sup_bound

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

namespace bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

def instruction_term_natural_offset {K L : Type} {n M c s : ℕ} : step_case K L n M c s → ℕ
  | .integer n => n + 2
  | _ => 1

end bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

namespace bounded_height_framework.schneider_transcendence_height

theorem compactness_implication_holds : compactness_implication := by
  intro compactness nonarch_val_subring ax_approx_bound frame_eval_implies k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ last_component_3 hbase
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := compactness K (construction_data_structure_matrix_quadratic_forms Δ P) (active_denominator_set Δ P ι m f) (conditional_denominator_set Δ P) fun O =>
    let ⟨c, _, hA, hB⟩ := existence_of_good_coefficient Δ P ι m f frame_eval_implies last_component_3 hbase O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, h_u0_le_u, -⟩ := frame_eval_implies k K Y Δ p m τ f P ι h τ₀ f₀ last_component_3 hbase ⊤ fun _ => trivial
  set U : Finset (Fin P.n → P.K) :=
    insert u₀ ((s.filter (good_hypotheses Δ P)).biUnion fun c => (build_frame Δ P c).toFinset) with submatrix_def
  have hU : ∀ u ∈ U, P.determinant_ratio u ≠ 0 := by
    intro u hu
    rw [submatrix_def, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact h_u0_le_u
    · exact nonzero_denominator_value Δ P (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have param_in_u : ∀ c ∈ s, ∀ u, good_hypotheses Δ P c → build_frame Δ P c = some u → u ∈ U := fun c hc u frame_derivative_formula hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, frame_derivative_formula⟩, Option.mem_toFinset.2 hu⟩)
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ conditional_denominator_set Δ P c, O.valuation b < 1) → good_hypotheses Δ P c := by
    intro O c hB
    by_contra frame_derivative_formula
    have := hB 1 (by simp [conditional_denominator_set, frame_derivative_formula])
    simp at this
  set e := U.equivFin
  set psi_alpha : Fin U.card → Fin P.n → P.K := fun β => (e.symm β).1 with h_psi_def
  have h_u_le_pow13 : ∀ β, P.determinant_ratio (psi_alpha β) ≠ 0 := fun β => hU _ (e.symm β).2
  have h_psi_alpha_nonzero : ∀ β i, psi_alpha β i ≠ 0 := by
    intro β i h0
    apply h_u_le_pow13 β
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [h0]
  have hcov : ∀ (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) → ∀ i,
      ∃ β, f i / (ι (P.determinant_ratio (psi_alpha β))) ^ m ∈ O := by
    intro O hQ i
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have frame_derivative_formula := hvalid O c hB
    cases hfr : build_frame Δ P c with
    | none =>
      obtain ⟨n, rfl⟩ := none_implies_integer Δ P hfr
      exfalso
      have h1 : O.valuation ((n + 2 : ℕ) : K) < 1 := hB _ (by simp [conditional_denominator_set, frame_derivative_formula, numerator_set_valuation_ring_hom_properties_7])
      have h2 : (((n + 2 : ℕ) : K))⁻¹ ∈ O := by simpa using hQ ((n + 2 : ℚ))⁻¹
      have h3 : ((n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have h4 := (O.valuation_le_one_iff _).2 h2
      have h5 : O.valuation (((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K))⁻¹) < 1 := by
        rw [map_mul]
        calc O.valuation ((n + 2 : ℕ) : K) * O.valuation (((n + 2 : ℕ) : K))⁻¹
            ≤ O.valuation ((n + 2 : ℕ) : K) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [mul_inv_cancel₀ h3, map_one] at h5
      exact lt_irrefl _ h5
    | some u =>
      refine ⟨e ⟨u, param_in_u c hc u frame_derivative_formula hfr⟩, ?_⟩
      simp only [h_psi_def, Equiv.symm_apply_apply]
      exact coeff_div_jacobian_in_subring Δ P ι m f frame_derivative_formula hfr hA hB i
  have hg : ∀ β, (ι (P.determinant_ratio (psi_alpha β))) ^ m ≠ 0 := fun β => pow_ne_zero _ ((map_ne_zero ι).2 (h_u_le_pow13 β))
  choose eventual_bound_exists dyadic_lattice_vanishing box_bound_combined hNB hCB using fun i => ax_approx_bound K (Fin U.card)
    (fun β => (ι (P.determinant_ratio (psi_alpha β))) ^ m) (f i) hg (fun O hO => hcov O hO i)
  choose h_choice_2 h_proper_choice using Δ.proper
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := by
    intro h0
    apply last_component_3.2.1.1
    simp [omega_tprod, h0]
  set dyadic_product : ℕ := ∏ i, dyadic_lattice_vanishing i with h_jacobian_le_prod
  have h_prod_pos_2 : 0 < dyadic_product := Finset.prod_pos fun i _ => hNB i
  set computable_function_closure_3 : ℝ := 1 + ∑ i, (box_bound_combined i : ℝ) with h_aeval_eq_6
  have box_bound_le_closure : ∀ i, (box_bound_combined i : ℝ) ≤ computable_function_closure_3 := fun i => by
    have := Finset.single_le_sum (f := fun i => (box_bound_combined i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have one_le_function_closure : 1 ≤ computable_function_closure_3 := by
    have : 0 ≤ ∑ i, (box_bound_combined i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have closure_nonneg : 0 < computable_function_closure_3 := by linarith
  set L : ℕ := ∏ c ∈ s, instruction_term_natural_offset c with hL
  have h_l_pos : 0 < L := Finset.prod_pos fun c _ => by cases c <;> simp [instruction_term_natural_offset]
  set K1 : ℝ := m + Real.log computable_function_closure_3 / Real.log 2 with hK1
  have h_k1_nonneg : 0 ≤ K1 := by
    have := Real.log_nonneg one_le_function_closure
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set G : Finset K := Finset.univ.biUnion eventual_bound_exists ∪ s.biUnion (fun c => active_denominator_set Δ P ι m f c ∪ conditional_denominator_set Δ P c) ∪
    Finset.univ.image Y.x ∪ Finset.univ.image (fun i => (Y.x i)⁻¹) ∪
    Finset.univ.image (fun j_invariant_like : Fin Δ.count × Fin Δ.size => eval_equation_poly Δ j_invariant_like.1 j_invariant_like.2) ∪
    Finset.univ.image (fun j => (eval_equation_poly Δ j (h_choice_2 j))⁻¹) ∪ Finset.univ.image f ∪ {(f 0)⁻¹} ∪
    Finset.univ.biUnion (fun β => {ι (P.determinant_ratio (psi_alpha β)), (ι (P.determinant_ratio (psi_alpha β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (psi_alpha β i)) ∪ Finset.univ.image (fun i => (ι (psi_alpha β i))⁻¹)) with h_zero
  refine ⟨U.card, psi_alpha, G, Real.log computable_function_closure_3 + K1 * Real.log L + Real.log dyadic_product, h_u_le_pow13, ?_⟩
  intro F _ _ _ z hG hk
  have a_in_z_a : ∀ i, ∀ a ∈ eventual_bound_exists i, a ∈ z.A := fun i a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)))))))))
  have A_j_le_F : ∀ c ∈ s, ∀ a ∈ active_denominator_set Δ P ι m f c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_left _ ha⟩)))))))))
  have power_bound_formula : ∀ c ∈ s, ∀ a ∈ conditional_denominator_set Δ P c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_right _ ha⟩)))))))))
  have interleave_sequences_transcendental_element_existence : ∀ i, Y.x i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))))))
  have h_d'_prop : ∀ i, (Y.x i)⁻¹ ∈ z.A := fun i =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (Y.x i)⁻¹) (Finset.mem_univ i))))))))
  have E_in_algebra : ∀ j l, eval_equation_poly Δ j l ∈ z.A := fun j l =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j_invariant_like : Fin Δ.count × Fin Δ.size => eval_equation_poly Δ j_invariant_like.1 j_invariant_like.2) (Finset.mem_univ (j, l))))))))
  have mE' : ∀ j, (eval_equation_poly Δ j (h_choice_2 j))⁻¹ ∈ z.A := fun j =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (eval_equation_poly Δ j (h_choice_2 j))⁻¹) (Finset.mem_univ j))))))
  have coeff_lift_surjective : ∀ i, f i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : (f 0)⁻¹ ∈ z.A := hG _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have atom_beta_pair : ∀ β, ∀ a ∈ ({ι (P.determinant_ratio (psi_alpha β)), (ι (P.determinant_ratio (psi_alpha β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (psi_alpha β i)) ∪ Finset.univ.image (fun i => (ι (psi_alpha β i))⁻¹) : Finset K),
      a ∈ z.A := fun β a ha => hG _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩))
  have h_aux_4 : ∀ β, ι (P.determinant_ratio (psi_alpha β)) ∈ z.A := fun β => atom_beta_pair β _ (by simp)
  have substitution_preserves_property_2 : ∀ β, (ι (P.determinant_ratio (psi_alpha β)))⁻¹ ∈ z.A := fun β => atom_beta_pair β _ (by simp)
  have mu : ∀ β i, ι (psi_alpha β i) ∈ z.A := fun β i => atom_beta_pair β _ (by simp)
  have mu' : ∀ β i, (ι (psi_alpha β i))⁻¹ ∈ z.A := fun β i => atom_beta_pair β _ (by simp)
  set J : Fin U.card → F := fun β => z.val (ι (P.determinant_ratio (psi_alpha β))) with def_j_eq
  set lift_to_Q : Fin U.card → Fin P.n → F := fun β i => z.val (ι (psi_alpha β i)) with lift_def_x
  set evaluate_y_over_D : Fin (Y.M + 1) → F := fun i => z.val (Y.x i) with eval_def
  have j_nonzero : ∀ β, J β ≠ 0 := fun β => ring_hom_invertible_nonzero z (h_aux_4 β) (substitution_preserves_property_2 β) ((map_ne_zero ι).2 (h_u_le_pow13 β))
  have hUne : ∀ β i, lift_to_Q β i ≠ 0 := fun β i => ring_hom_invertible_nonzero z (mu β i) (mu' β i) ((map_ne_zero ι).2 (h_psi_alpha_nonzero β i))
  have h_val_nonzero_2 : z.val (f 0) ≠ 0 := ring_hom_invertible_nonzero z (coeff_lift_surjective 0) mf' rational_in_zmultiples_implies_zero
  have y_ne_zero_2 : ∀ i, evaluate_y_over_D i ≠ 0 := fun i => ring_hom_invertible_nonzero z (interleave_sequences_transcendental_element_existence i) (h_d'_prop i) (Y.x_ne i)
  have h_intro_90 : ∀ j l, aeval evaluate_y_over_D (Δ.eqn j l) = z.val (eval_equation_poly Δ j l) := fun j l =>
    ((valuation_aeval_commutes_parametrized_height_bounds_2 z hk Y.x interleave_sequences_transcendental_element_existence (Δ.eqn j l)).2).symm
  have h_e4_nonzero : ∀ j, ∃ l, aeval evaluate_y_over_D (Δ.eqn j l) ≠ 0 := fun j =>
    ⟨h_choice_2 j, by rw [h_intro_90]; exact ring_hom_invertible_nonzero z (E_in_algebra j (h_choice_2 j)) (mE' j) (h_proper_choice j)⟩
  have z_val_g_eq_ite : ∀ β, z.val ((ι (P.determinant_ratio (psi_alpha β))) ^ m) = J β ^ m := fun β => ring_hom_preserves_pow_discriminant_height_main z (h_aux_4 β) m
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose h_beta_max hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose valuation_subring_def_valuation_subring_approximation_5 h_degree_bound_32 using fun w : FinitePlace F => nonarch_val_subring K F z w.1 (hna w)
  choose option_indexed_sequence subring_approx h_seq_property approx_choice using fun w => hs (valuation_subring_def_valuation_subring_approximation_5 w)
  have good_hypotheses_valid : ∀ w, good_hypotheses Δ P (option_indexed_sequence w) := fun w => hvalid _ _ (approx_choice w)
  set vanishing_ideal_sum : FinitePlace F → Fin U.card := fun w => if hfr : (build_frame Δ P (option_indexed_sequence w)).isSome then
    e ⟨(build_frame Δ P (option_indexed_sequence w)).get hfr, param_in_u _ (subring_approx w) _ (good_hypotheses_valid w) (Option.some_get hfr).symm⟩ else h_beta_max w with h_psi_alpha_eq_u
  have h_beta_nat_multiple : ∀ w : FinitePlace F, Real.log 2 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w => by
    have h1 := finite_place_abs_norm_gt_one w
    have h2 : (2 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      have : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast h1
      exact_mod_cast this
    exact Real.log_le_log (by norm_num) h2
  have h_log_norm_nonneg_3 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    le_trans (Real.log_nonneg (by norm_num)) (h_beta_nat_multiple w)
  set T : FinitePlace F → ℝ := fun w => Real.log (w (J (vanishing_ideal_sum w))) -
    if ∃ i, w (lift_to_Q (vanishing_ideal_sum w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with ht_def
  set bounded_by_m : FinitePlace F → ℝ := fun w =>
    if Δ.height_bound_condition_delta_valuation_conditions evaluate_y_over_D w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_simp
  set search_witness : FinitePlace F → ℝ := fun w =>
    (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      -Real.log (w (dyadic_product : F)) with h_log_w
  have ne_zero_2 : (dyadic_product : F) ≠ 0 := by exact_mod_cast h_prod_pos_2.ne'
  have h_eval_eq_one : ∀ w : FinitePlace F, 0 < w (dyadic_product : F) := fun w => FinitePlace.pos_iff.2 ne_zero_2
  have root_system_nonneg : ∀ w, 0 ≤ search_witness w := fun w => by
    have h1 : Real.log (w (dyadic_product : F)) ≤ 0 := Real.log_nonpos (h_eval_eq_one w).le (valuation_natCast_le_one w _)
    have h2 : 0 ≤ (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      split_ifs
      · exact mul_nonneg h_k1_nonneg (h_log_norm_nonneg_3 w)
      · exact le_rfl
    simp only [h_log_w]
    linarith
  have h_matrix_action : ∀ (a : AbsoluteValue F ℝ) (β : Fin U.card), (∀ γ, a (J γ) ≤ a (J β)) → ∀ i,
      a (dyadic_lattice_vanishing i) * a (z.val (f i)) ≤ box_bound_combined i * a (J β) ^ m := by
    intro a β hβ i
    refine (hCB i F z (a_in_z_a i) a).trans ?_
    gcongr
    refine ciSup_le fun γ => ?_
    rw [z_val_g_eq_ite, map_pow]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hβ γ) m
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ m * Real.log (v (J (aI v))) + Real.log computable_function_closure_3 := by
    intro v
    refine (log_sup_bound_by_B v.1 (fun i => z.val (f i)) h_val_nonzero_2 one_pos closure_nonneg (v.pos_iff.2 (j_nonzero _)) m fun i => ?_).trans
      (by simp only [Real.log_one, sub_zero]; linarith)
    have h1 := h_matrix_action v.1 (aI v) (haI v) i
    have h2 : (1 : ℝ) ≤ v.1 (dyadic_lattice_vanishing i) := by
      rw [show v.1 (dyadic_lattice_vanishing i : F) = v (dyadic_lattice_vanishing i : F) from rfl, infinite_place_nat_value]
      exact_mod_cast hNB i
    have h3 : 0 ≤ v.1 (z.val (f i)) := AbsoluteValue.nonneg _ _
    have h4 : 0 ≤ v.1 (J (aI v)) ^ m := pow_nonneg (AbsoluteValue.nonneg _ _) m
    calc 1 * v.1 (z.val (f i)) ≤ v.1 (dyadic_lattice_vanishing i) * v.1 (z.val (f i)) := by gcongr
      _ ≤ box_bound_combined i * v.1 (J (aI v)) ^ m := h1
      _ ≤ computable_function_closure_3 * v.1 (J (aI v)) ^ m := by gcongr; exact box_bound_le_closure i
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * T w + m * bounded_by_m w + search_witness w := by
    intro w
    have h_log_bound_36 : Real.log (w (J (vanishing_ideal_sum w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ T w := by
      simp only [ht_def]
      split_ifs <;> linarith [h_log_norm_nonneg_3 w]
    have shift_le_nonneg : 0 ≤ bounded_by_m w := by
      simp only [h_simp]
      split_ifs
      exacts [h_log_norm_nonneg_3 w, le_rfl]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hfr : (build_frame Δ P (option_indexed_sequence w)).isSome
    · obtain ⟨u, hu⟩ : ∃ u, build_frame Δ P (option_indexed_sequence w) = some u := Option.isSome_iff_exists.1 hfr
      have exists_index_x : (build_frame Δ P (option_indexed_sequence w)).get hfr = u := Option.some_injective _ (by rw [Option.some_get, hu])
      have h_b_in_ideal : psi_alpha (vanishing_ideal_sum w) = u := by simp [h_psi_alpha_eq_u, hfr, h_psi_def, exists_index_x]
      have h_submodule_le : ∀ a ∈ active_denominator_set Δ P ι m f (option_indexed_sequence w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        ⟨A_j_le_F _ (subring_approx w) a ha, (h_degree_bound_32 w a (A_j_le_F _ (subring_approx w) a ha)).1.1 (h_seq_property w a ha)⟩
      have bdd_above_witness : ∀ b ∈ conditional_denominator_set Δ P (option_indexed_sequence w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        ⟨power_bound_formula _ (subring_approx w) b hb, (h_degree_bound_32 w b (power_bound_formula _ (subring_approx w) b hb)).2.1 (approx_choice w b hb)⟩
      have h_det_ratio_mem : ι (P.determinant_ratio u) ∈ z.A := h_b_in_ideal ▸ h_aux_4 (vanishing_ideal_sum w)
      have h_inv_mem : (ι (P.determinant_ratio u))⁻¹ ∈ z.A := h_b_in_ideal ▸ substitution_preserves_property_2 (vanishing_ideal_sum w)
      have key := log_sup_main_estimate Δ P ι m f z w (option_indexed_sequence w) u (good_hypotheses_valid w) hu hk h_submodule_le bdd_above_witness coeff_lift_surjective h_val_nonzero_2 h_det_ratio_mem h_inv_mem interleave_sequences_transcendental_element_existence h_d'_prop E_in_algebra
      have hT : T w = Real.log (w (z.val (ι (P.determinant_ratio u)))) -
          if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [ht_def, def_j_eq, lift_def_x, h_b_in_ideal]
      rw [hT]
      linarith [root_system_nonneg w]
    · have base_change_fiber : build_frame Δ P (option_indexed_sequence w) = none := Option.not_isSome_iff_eq_none.1 hfr
      obtain ⟨n, hn⟩ := none_implies_integer Δ P base_change_fiber
      have h_b_in_ideal : vanishing_ideal_sum w = h_beta_max w := by simp [h_psi_alpha_eq_u, hfr]
      have hnB : ((n + 2 : ℕ) : K) ∈ conditional_denominator_set Δ P (option_indexed_sequence w) := by
        have frame_derivative_formula := good_hypotheses_valid w
        rw [hn] at frame_derivative_formula ⊢
        simp [conditional_denominator_set, numerator_set_valuation_ring_hom_properties_7, frame_derivative_formula]
      have hnA := power_bound_formula _ (subring_approx w) _ hnB
      have hn1 : w (z.val ((n + 2 : ℕ) : K)) < 1 := (h_degree_bound_32 w _ hnA).2.1 (approx_choice w _ hnB)
      have complex_sign_to_zmod2 : z.val ((n + 2 : ℕ) : K) = ((n + 2 : ℕ) : F) := by
        have := hk ((n + 2 : ℕ) : k)
        simpa only [map_natCast] using this
      rw [complex_sign_to_zmod2] at hn1
      have complexification_tensor_lift : w (L : F) < 1 := by
        have hmem : option_indexed_sequence w ∈ s := subring_approx w
        have h2 : instruction_term_natural_offset (option_indexed_sequence w) = n + 2 := by rw [hn]; rfl
        rw [hL, ← Finset.mul_prod_erase s _ hmem, Nat.cast_mul, map_mul, h2]
        have h1 : w ((∏ c ∈ s.erase (option_indexed_sequence w), instruction_term_natural_offset c : ℕ) : F) ≤ 1 := valuation_natCast_le_one w _
        have h3 : 0 ≤ w ((n + 2 : ℕ) : F) := apply_nonneg w _
        calc w ((n + 2 : ℕ) : F) * w ((∏ c ∈ s.erase (option_indexed_sequence w), instruction_term_natural_offset c : ℕ) : F)
            ≤ w ((n + 2 : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left h1 h3
          _ < 1 := by rwa [mul_one]
      have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i, w (dyadic_product : F) * w (z.val (f i)) ≤ computable_function_closure_3 * w (J (h_beta_max w)) ^ m := by
        intro i
        have h1 := h_matrix_action w.1 (h_beta_max w) (hbmax w) i
        have h2 : w (dyadic_product : F) ≤ w (dyadic_lattice_vanishing i : F) := by
          rw [h_jacobian_le_prod, ← Finset.mul_prod_erase Finset.univ dyadic_lattice_vanishing (Finset.mem_univ i), Nat.cast_mul, map_mul]
          have h4 := valuation_natCast_le_one w (∏ j ∈ Finset.univ.erase i, dyadic_lattice_vanishing j)
          have h5 : 0 ≤ w (dyadic_lattice_vanishing i : F) := apply_nonneg w _
          calc w (dyadic_lattice_vanishing i : F) * w ((∏ j ∈ Finset.univ.erase i, dyadic_lattice_vanishing j : ℕ) : F) ≤ w (dyadic_lattice_vanishing i : F) * 1 :=
                mul_le_mul_of_nonneg_left h4 h5
            _ = w (dyadic_lattice_vanishing i : F) := mul_one _
        have reduction_coordinate_height_dichotomy : 0 ≤ w (z.val (f i)) := apply_nonneg w _
        have h7 : 0 ≤ w (J (h_beta_max w)) ^ m := pow_nonneg (apply_nonneg w _) m
        calc w (dyadic_product : F) * w (z.val (f i)) ≤ w (dyadic_lattice_vanishing i : F) * w (z.val (f i)) :=
              mul_le_mul_of_nonneg_right h2 reduction_coordinate_height_dichotomy
          _ ≤ box_bound_combined i * w (J (h_beta_max w)) ^ m := h1
          _ ≤ computable_function_closure_3 * w (J (h_beta_max w)) ^ m := mul_le_mul_of_nonneg_right (box_bound_le_closure i) h7
      have key := log_sup_bound_by_B w.1 (fun i => z.val (f i)) h_val_nonzero_2 (h_eval_eq_one w) closure_nonneg (w.pos_iff.2 (j_nonzero _)) m homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      have log_bound_ineq : Real.log computable_function_closure_3 ≤ Real.log computable_function_closure_3 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        exact mul_le_mul_of_nonneg_left (h_beta_nat_multiple w) (Real.log_nonneg one_le_function_closure)
      have h_poly_comb_prop : search_witness w = K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + -Real.log (w (dyadic_product : F)) := by
        simp only [h_log_w, complexification_tensor_lift, ↓reduceIte]
      rw [h_b_in_ideal] at h_log_bound_36
      have e1 : (m : ℝ) * (Real.log (w (J (h_beta_max w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ m * T w :=
        mul_le_mul_of_nonneg_left h_log_bound_36 hm0
      have e2 : 0 ≤ (m : ℝ) * bounded_by_m w := mul_nonneg hm0 shift_le_nonneg
      have eval_one_neg_three_sum_twelve : K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          Real.log computable_function_closure_3 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [hK1]; ring
      have eval_one_plus_three_sum_twelve : (m : ℝ) * (Real.log (w (J (h_beta_max w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
          m * Real.log (w (J (h_beta_max w))) - m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_sub _ _ _
      have F_a_relation : Real.log (⨆ i, w (z.val (f i))) ≤
          Real.log computable_function_closure_3 + m * Real.log (w (J (h_beta_max w))) - Real.log (w (dyadic_product : F)) := key
      rw [h_poly_comb_prop]
      linarith
  have analytic_approx : T.support.Finite := by
    rw [ht_def]
    convert log_support_finite_valuation_ring_hom_properties_7 J lift_to_Q j_nonzero hUne vanishing_ideal_sum
  have h_shift_finite : bounded_by_m.support.Finite := (degenerate_finite_places_finite Δ evaluate_y_over_D y_ne_zero_2 h_e4_nonzero).subset fun w hw => by
    by_contra hb
    simp only [Set.mem_ofPred_eq] at hb
    exact hw (by simp only [h_simp, hb, ↓reduceIte])
  have fourier_parity : (fun w : FinitePlace F => if w (L : F) < 1 then
      K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite :=
    (finite_place_small_nat_finite_set (F := F) L h_l_pos).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hc
      exact hw (by simp only [hc, ↓reduceIte])
  have implies_euclidean_plane : (fun w : FinitePlace F => -Real.log (w (dyadic_product : F))).support.Finite :=
    (FinitePlace.hasFiniteMulSupport ne_zero_2).subset fun w hw => by
      by_contra hc
      apply hw
      have : w (dyadic_product : F) = 1 := by simpa [Function.mem_mulSupport] using hc
      simp [this]
  have h_support_finite_15 : search_witness.support.Finite := (fourier_parity.union implies_euclidean_plane).subset (Function.support_add _ _)
  have h_applied_14 : (fun w => (m : ℝ) * T w).support.Finite := analytic_approx.subset (Function.support_mul_subset_right _ _)
  have h_abs_m_bound : (fun w => (m : ℝ) * bounded_by_m w).support.Finite := h_shift_finite.subset (Function.support_mul_subset_right _ _)
  have h_finite_support_5 : (fun w => (m : ℝ) * T w + m * bounded_by_m w).support.Finite :=
    (h_applied_14.union h_abs_m_bound).subset (Function.support_add _ _)
  have hsupp : (fun w => m * T w + m * bounded_by_m w + search_witness w).support.Finite :=
    (h_finite_support_5.union h_support_finite_15).subset (Function.support_add _ _)
  have hx : (fun i => z.val (f i)) ≠ 0 := fun h0 => h_val_nonzero_2 (congr_fun h0 0)
  refine ⟨aI, vanishing_ideal_sum, (logHeight_bound_from_valuation_bounds hx _ _ hsupp hinf hfin).trans ?_⟩
  have bilinear_form_sub_left : height_sum_diophantine_approximation_framework_2_2 J lift_to_Q aI vanishing_ideal_sum = ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w := by
    unfold height_sum_diophantine_approximation_framework_2_2
    rw [ht_def]
    try congr!
  have hbc : Δ.bad_valuation_sum evaluate_y_over_D = ∑ᶠ w, bounded_by_m w := by
    simp only [delta_structure.bad_valuation_sum, h_simp, finsum_eq_if]
  have hsum : ∑ᶠ w, ((m : ℝ) * T w + m * bounded_by_m w + search_witness w) = m * ∑ᶠ w, T w + m * ∑ᶠ w, bounded_by_m w + ∑ᶠ w, search_witness w := by
    rw [finsum_add_distrib h_finite_support_5 h_support_finite_15, finsum_add_distrib h_applied_14 h_abs_m_bound, mul_finsum, mul_finsum]
  have h_weight_bound_3 := sum_log_absnorm_bound_valuation_ring_hom_properties_7 (F := F) L h_l_pos
  have h_sum_bound_14 : ∑ᶠ w, search_witness w ≤ K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log dyadic_product := by
    simp only [h_log_w]
    rw [finsum_add_distrib fourier_parity implies_euclidean_plane, sum_log_finite_place_norm dyadic_product h_prod_pos_2]
    have : ∑ᶠ w : FinitePlace F, (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
        K1 * ∑ᶠ (w : FinitePlace F) (_ : w (L : F) < 1), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
      rw [mul_finsum]
      refine finsum_congr fun w => ?_
      rw [finsum_eq_if]
      split_ifs <;> simp
    rw [this]
    have := mul_le_mul_of_nonneg_left h_weight_bound_3 h_k1_nonneg
    linarith
  have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have infinite_place_sum : ∑ v : InfinitePlace F, (v.mult : ℝ) * (m * Real.log (v (J (aI v))) + Real.log computable_function_closure_3) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + Real.log computable_function_closure_3 * finrank ℚ F := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, infinite_place_sum, bilinear_form_sub_left, hbc]
  have e1 : (Real.log computable_function_closure_3 + K1 * Real.log L + Real.log dyadic_product) * finrank ℚ F =
      Real.log computable_function_closure_3 * finrank ℚ F + K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log dyadic_product := by ring
  have e2 : (m : ℝ) * (∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + m * ∑ᶠ w, T w := mul_add _ _ _
  rw [e1, e2]
  linarith

end bounded_height_framework.schneider_transcendence_height
