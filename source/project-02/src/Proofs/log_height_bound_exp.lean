import Proofs.galois_bounded_approximation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

theorem log_max_bound_exp {s : ℕ} (x y : Fin s → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, x i ≤ Real.exp c * max 1 (⨆ j, y j)) :
    Real.log (max 1 (⨆ i, x i)) ≤ Real.log (max 1 (⨆ j, y j)) + c := by
  have hM : 1 ≤ max 1 (⨆ j, y j) := le_max_left _ _
  have omega1_relation : 0 < max 1 (⨆ j, y j) := lt_of_lt_of_le one_pos hM
  have he := Real.one_le_exp hc
  have h1 : 1 ≤ Real.exp c * max 1 (⨆ j, y j) := by nlinarith
  have hle : max 1 (⨆ i, x i) ≤ Real.exp c * max 1 (⨆ j, y j) :=
    max_le h1 (Real.iSup_le h (by linarith))
  calc Real.log (max 1 (⨆ i, x i)) ≤ Real.log (Real.exp c * max 1 (⨆ j, y j)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = _ := by rw [Real.log_mul (Real.exp_pos c).ne' omega1_relation.ne', Real.log_exp]; ring

theorem height_bound_from_main_hypotheses_and_place_sum : height_bound_implication_main_approximation_theorem := by
  intro bounded_complexity_polynomial_closure target_type_from_choose_construction existence_of_special_jets d s
  obtain ⟨box_bound_combined, h_abs_nonneg_3, hCB⟩ := existence_of_special_jets d s
  refine ⟨box_bound_combined + 1, by linarith, ?_⟩
  intro F _ _ _ hd b r u η hη hP hM a
  obtain ⟨S, h_finite_support_7, h_cb_result⟩ := hCB F hd b hP
  obtain ⟨P⟩ := bounded_complexity_polynomial_closure.prime_count_in_range F
  obtain ⟨h_deriv_min_poly, derivative_min_poly⟩ := bounded_complexity_polynomial_closure.derivative_of_minimal_polynomial F P
  have safe_idx_nonneg : 0 ≤ safe_pair_index F := (bounded_complexity_polynomial_closure.plain F).2.2.2.1
  obtain ⟨E, _, _, _, hFE, morphism_evaluation_at_points⟩ :=
    (bounded_complexity_polynomial_closure.plain F).2.1 (Finset.univ.image b ∪ Finset.univ.image (u a))
  have h_b_le_e : ∀ i, is_rational_over E (b i) := fun i => morphism_evaluation_at_points _ (by simp)
  have u_exists_x : ∀ i, is_rational_over E (u a i) := fun i => morphism_evaluation_at_points _ (by simp)
  obtain ⟨T, hT⟩ := bounded_complexity_polynomial_closure.ext E
  obtain ⟨approximate_embedding⟩ := bounded_complexity_polynomial_closure.below F E T hFE
  obtain ⟨-, h_complexity_2, h_sum_bounded_2⟩ := bounded_complexity_polynomial_closure.sum E T (Fin s) (u a) u_exists_x
  obtain ⟨-, finite_subset_nonvanishing, sum_nonvanishing⟩ := bounded_complexity_polynomial_closure.sum E T (Fin s) b h_b_le_e
  simp only [Ext.sum_phi] at h_sum_bounded_2 sum_nonvanishing
  obtain ⟨φ, hφ⟩ : ∃ φ : FinitePlace F → ℝ,
      ∀ l, φ l = P.restricted_degree l + (↑S : Set (FinitePlace F)).indicator index_shift_fn l := ⟨_, fun l => rfl⟩
  have h_abs_val_nonneg : ∀ l, 0 ≤ P.restricted_degree l := by
    intro l
    have hp := P.prime l
    have uniformizer_prop : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have log_nonneg_7 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 uniformizer_prop
    have hle : 1 ≤ l (P.π l / P.p l) := by
      rw [map_div₀, le_div_iff₀ log_nonneg_7, one_mul]; exact P.top l _ (P.lt l)
    exact Real.log_nonneg hle
  have h_index_nonneg : ∀ l, 0 ≤ index_shift_fn l := fun l =>
    le_trans (Real.log_nonneg (by exact_mod_cast (P.prime l).one_lt.le)) (P.le l)
  have phi_bound : ∀ l, 0 ≤ φ l := fun l => by
    rw [hφ]; exact add_nonneg (h_abs_val_nonneg l) (Set.indicator_nonneg (fun l _ => h_index_nonneg l) l)
  have h_gen_witness : (Function.support φ).Finite := by
    apply (h_deriv_min_poly.union S.finite_toSet).subset
    intro l hl
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not, Finset.mem_coe] at hc
    apply hl
    rw [hφ, hc.1, Set.indicator_of_notMem (by simpa using hc.2)]
    simp
  have phi_sum_formula : ∑ᶠ l, φ l ≤ safe_pair_index F + box_bound_combined * (ht b + 1) := by
    rw [finsum_congr hφ, finsum_add_distrib h_deriv_min_poly
      (S.finite_toSet.subset Set.support_indicator_subset), ← finsum_mem_def,
      finsum_mem_coe_finset]
    linarith
  have h_support_finite_14 : (Function.support fun w => approximate_embedding.t w * φ (approximate_embedding.fin w)).Finite := by
    refine (h_gen_witness.preimage' fun l _ => approximate_embedding.fibre l).subset ?_
    intro w hw
    simp only [Set.mem_preimage, Function.mem_support] at hw ⊢
    intro h0
    exact hw (by rw [h0, mul_zero])
  have hinf : ∀ v : InfinitePlace E, Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      Real.log (max 1 (⨆ i, T.inf v (b i))) + η := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    apply log_max_bound_exp _ _ η hη
    intro i
    have hs := ((hM.inf σ) a).1 i
    have e1 : T.inf v (u a i) = T.inf v (u a i / b i) * T.inf v (b i) := by
      rw [← AbsoluteValue.map_mul, div_mul_cancel₀ _ (hP.ne i)]
    have hle : T.inf v (b i) ≤ max 1 (⨆ j, T.inf v (b j)) :=
      le_trans (le_ciSup (f := fun j => T.inf v (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    rw [e1, hσ (u a i / b i)]
    calc ‖σ (u a i / b i)‖ * T.inf v (b i) ≤ Real.exp η * T.inf v (b i) :=
          mul_le_mul_of_nonneg_right hs (AbsoluteValue.nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos η).le
  have hfin : ∀ w : FinitePlace E, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      Real.log (max 1 (⨆ i, T.fin w (b i))) + approximate_embedding.t w * φ (approximate_embedding.fin w) := by
    intro w
    set l := approximate_embedding.fin w with hl
    have height_eq_one_when_in_ring : 1 ≤ approximate_embedding.t w := approximate_embedding.pos w
    have h_covering_5 : weighted_homogeneous_support_condition (T.fin w) l := ⟨hT.fin w, approximate_embedding.t w, by linarith, approximate_embedding.finite_homogeneous_polynomial_vanishing w⟩
    have hp := P.prime l
    have uniformizer_prop : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have log_nonneg_7 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 uniformizer_prop
    have lt_one_at_p : l (P.p l) < 1 := P.lt l
    have l_pi_bounds : l (P.π l) = Real.exp (-index_shift_fn l) := P.size l
    have pi_ne_zero_2 : P.π l ≠ 0 :=
      NumberField.FinitePlace.pos_iff.1 (by rw [l_pi_bounds]; exact Real.exp_pos _)
    have h_diff_det_hyp : P.restricted_degree l = Real.log (l (P.π l)) - Real.log (l (P.p l)) := by
      unfold minkowski_data.restricted_degree
      rw [map_div₀, Real.log_div (by rw [l_pi_bounds]; exact (Real.exp_pos _).ne') log_nonneg_7.ne']
    have h_pullback_eq : T.fin w (P.p l : dual_algebraic_closure_Q) = l (P.p l) ^ approximate_embedding.t w := by
      rw [← approximate_embedding.finite_homogeneous_polynomial_vanishing w, up, map_natCast (algebraMap F dual_algebraic_closure_Q)]
    have hM1 : 1 ≤ max 1 (⨆ j, T.fin w (b j)) := le_max_left _ _
    have bm_def : ∀ i, T.fin w (b i) ≤ max 1 (⨆ j, T.fin w (b j)) := fun i =>
      le_trans (le_ciSup (f := fun j => T.fin w (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    by_cases hS : l ∈ S
    · have h_phi_eq_5 : φ l = P.restricted_degree l + index_shift_fn l := by
        rw [hφ, Set.indicator_of_mem (by simpa using hS)]
      rw [h_phi_eq_5]
      apply log_max_bound_exp _ _ _
        (mul_nonneg (by linarith) (add_nonneg (h_abs_val_nonneg l) (h_index_nonneg l)))
      intro i
      have h_approx_cond_2 := hM.fin (T.fin w) (hT.fin w) (P.p l) hp
        (by rw [h_pullback_eq]; exact Real.rpow_lt_one log_nonneg_7.le lt_one_at_p (by linarith))
      have hc := h_approx_cond_2.coord a i
      rw [AbsoluteValue.map_mul, h_pullback_eq] at hc
      have v_le_bound_expr : Real.exp (approximate_embedding.t w * (P.restricted_degree l + index_shift_fn l)) * l (P.p l) ^ approximate_embedding.t w = 1 := by
        rw [Real.rpow_def_of_pos log_nonneg_7, ← Real.exp_add, h_diff_det_hyp, l_pi_bounds, Real.log_exp, ← Real.exp_zero]
        congr 1
        ring
      calc T.fin w (u a i)
          = Real.exp (approximate_embedding.t w * (P.restricted_degree l + index_shift_fn l)) * (l (P.p l) ^ approximate_embedding.t w * T.fin w (u a i)) := by
            rw [← mul_assoc, v_le_bound_expr, one_mul]
        _ ≤ Real.exp (approximate_embedding.t w * (P.restricted_degree l + index_shift_fn l)) * T.fin w (b i) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (bm_def i) (Real.exp_pos _).le
    · have h_phi_eq_5 : φ l = P.restricted_degree l := by
        rw [hφ, Set.indicator_of_notMem (by simpa using hS), add_zero]
      rw [h_phi_eq_5]
      apply log_max_bound_exp _ _ _ (mul_nonneg (by linarith) (h_abs_val_nonneg l))
      intro i
      have hU := target_type_from_choose_construction F P s r b u η (T.fin w) l hP hM h_covering_5 (h_cb_result l hS (T.fin w) h_covering_5) a i
      rw [approximate_embedding.finite_homogeneous_polynomial_vanishing w] at hU
      have hpos : 0 < l (P.π l / P.p l) :=
        NumberField.FinitePlace.pos_iff.2 (div_ne_zero pi_ne_zero_2 uniformizer_prop)
      have e2 : l (P.π l / P.p l) ^ approximate_embedding.t w = Real.exp (approximate_embedding.t w * P.restricted_degree l) := by
        rw [Real.rpow_def_of_pos hpos, minkowski_data.restricted_degree, mul_comm]
      calc T.fin w (u a i) ≤ Real.exp (approximate_embedding.t w * P.restricted_degree l) := hU.trans_eq e2
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hM1
  have h_nonzero_conductor : ∑ v : InfinitePlace E, (v.mult : ℝ) = (finrank ℚ E : ℝ) := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq
  have infinite_place_sum : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      (finrank ℚ E : ℝ) * η +
        ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) := by
    calc _ ≤ ∑ v : InfinitePlace E,
          ((v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) + (v.mult : ℝ) * η) :=
          Finset.sum_le_sum fun v _ => by
            have h1 := hinf v
            have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
            nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h_nonzero_conductor]; ring
  have sum_finite_places : ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (b i))) + ∑ᶠ w, approximate_embedding.t w * φ (approximate_embedding.fin w) := by
    rw [← finsum_add_distrib finite_subset_nonvanishing h_support_finite_14]
    exact finsum_le_finsum h_complexity_2 (Function.HasFiniteSupport.fun_add finite_subset_nonvanishing h_support_finite_14) hfin
  have hg0 : 0 ≤ ∑ᶠ w, approximate_embedding.t w * φ (approximate_embedding.fin w) :=
    finsum_nonneg fun w => mul_nonneg (by linarith [approximate_embedding.pos w]) (phi_bound _)
  have hDF : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have bilinear_form_sub_left := approximate_embedding.place_sum_scaling_by_degree φ h_gen_witness
  have h_mul_le_17 := mul_le_mul_of_nonneg_left phi_sum_formula hDE.le
  have hg1 : ∑ᶠ w, approximate_embedding.t w * φ (approximate_embedding.fin w) ≤ (finrank ℚ E : ℝ) * (safe_pair_index F + box_bound_combined * (ht b + 1)) := by
    nlinarith
  have key : (finrank ℚ E : ℝ) * ht (u a) ≤
      (finrank ℚ E : ℝ) * (η + ht b + (safe_pair_index F + box_bound_combined * (ht b + 1))) := by
    nlinarith
  have h2 := le_of_mul_le_mul_left key hDE
  nlinarith [mul_nonneg h_abs_nonneg_3 safe_idx_nonneg]

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
