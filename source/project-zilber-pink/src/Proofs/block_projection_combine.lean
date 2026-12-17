import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F.pair_combination_and_block_projections

noncomputable section

open Filter Topology

def pair_combine_pair_combination_and_block_projections {ℓ : ℕ} (π h_witness_33 : valid_params_probabilistic_independence_bounds ℓ) : valid_params_probabilistic_independence_bounds ℓ where
  r := π.r + h_witness_33.r
  p := π.p + h_witness_33.p
  lam := fun m => Fin.append (π.lam m) (h_witness_33.lam m)
  c := fun m => Fin.append (π.c m) (h_witness_33.c m)
  κ := Fin.append π.κ h_witness_33.κ
  c_is_nonzero := fun m j => by
    induction j using Fin.addCases with
    | left i => simpa using π.c_is_nonzero m i
    | right i => simpa using h_witness_33.c_is_nonzero m i
  tendsto_lambda_real_valued := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left i => simpa using (tendsto_pi_nhds.1 π.tendsto_lambda_real_valued i)
    | right i => simpa using (tendsto_pi_nhds.1 h_witness_33.tendsto_lambda_real_valued i)

theorem pair_combine_lam_eq {ℓ : ℕ} (π h_witness_33 : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) :
    (pair_combine_pair_combination_and_block_projections π h_witness_33).lam m = Fin.append (π.lam m) (h_witness_33.lam m) := rfl

theorem pair_combine_arg_eq {ℓ : ℕ} (π h_witness_33 : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (E : Fin ℓ → ℂ) :
    (pair_combine_pair_combination_and_block_projections π h_witness_33).nonunit_iff_valuation_lt_one m E = Fin.append (π.nonunit_iff_valuation_lt_one m E) (h_witness_33.nonunit_iff_valuation_lt_one m E) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, pair_combine_pair_combination_and_block_projections]
  | right i => simp [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, pair_combine_pair_combination_and_block_projections]

def fst_block_projection (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def snd_block_projection (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projection_recovery (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) :=
  ⟨fst_block_projection r1 r2 p1 p2 N, (fst_block_projection r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

def cross_projection_vanishes (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) :=
  ⟨snd_block_projection r1 r2 p1 p2 N, (snd_block_projection r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

theorem fst_block_projection_apply (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    projection_recovery r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2) := rfl

theorem snd_block_projection_apply (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    cross_projection_vanishes r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2) := rfl

theorem pair_combine_fst_arg {N ℓ : ℕ} (π h_witness_33 : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (y : X N ℓ) :
    projection_recovery π.r h_witness_33.r π.p h_witness_33.p N ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m y) = π.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_left (π.lam m) (h_witness_33.lam m) i
  · funext i
    show (pair_combine_pair_combination_and_block_projections π h_witness_33).nonunit_iff_valuation_lt_one m y.2 (Fin.castAdd h_witness_33.p i) = π.nonunit_iff_valuation_lt_one m y.2 i
    rw [pair_combine_arg_eq]
    exact Fin.append_left _ _ i

theorem pair_combine_snd_arg {N ℓ : ℕ} (π h_witness_33 : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (y : X N ℓ) :
    cross_projection_vanishes π.r h_witness_33.r π.p h_witness_33.p N ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m y) = h_witness_33.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_right (π.lam m) (h_witness_33.lam m) i
  · funext i
    show (pair_combine_pair_combination_and_block_projections π h_witness_33).nonunit_iff_valuation_lt_one m y.2 (Fin.natAdd π.p i) = h_witness_33.nonunit_iff_valuation_lt_one m y.2 i
    rw [pair_combine_arg_eq]
    exact Fin.append_right _ _ i

theorem pair_combine_preserves_relation {N ℓ : ℕ} (T : ℕ → ℝ) (S : finite_set_sequence_pair N ℓ) (π h_witness_33 : valid_params_probabilistic_independence_bounds ℓ) (h1 : good_sequence_properties T π S)
    (h2 : good_sequence_properties T h_witness_33 S) : good_sequence_properties T (pair_combine_pair_combination_and_block_projections π h_witness_33) S := by
  intro C
  filter_upwards [h1 C, h2 C] with m hm1 exponential_inverse_for_level_two x hx
  have a := hm1 x hx
  have b := exponential_inverse_for_level_two x hx
  rw [pair_combine_arg_eq]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans a
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm _ i).trans b

theorem pair_combine_preserves_condition {N ℓ s : ℕ} (T : ℕ → ℝ) (S : finite_set_sequence_pair N ℓ) (π h_witness_33 : valid_params_probabilistic_independence_bounds ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (hT : admissible_frame_data T S s π A P) (h_good_sequence : good_sequence_properties T h_witness_33 S) :
    admissible_frame_data T S s (pair_combine_pair_combination_and_block_projections π h_witness_33) A (fun j w => P j (projection_recovery π.r h_witness_33.r π.p h_witness_33.p N w)) := by
  obtain ⟨hsN, hA, hP⟩ := hT
  refine ⟨hsN, pair_combine_preserves_relation T S π h_witness_33 hA h_good_sequence, fun j => ?_⟩
  obtain ⟨han, not_indep_x, hnd, hon⟩ := hP j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (P j) (projection_recovery π.r h_witness_33.r π.p h_witness_33.p N 0) := by rw [map_zero]; exact han
    exact h0.comp ((projection_recovery π.r h_witness_33.r π.p h_witness_33.p N).analyticAt 0)
  · have ht : Tendsto (projection_recovery π.r h_witness_33.r π.p h_witness_33.p N) (𝓝 0) (𝓝 0) := by
      simpa using (projection_recovery π.r h_witness_33.r π.p h_witness_33.p N).continuous.tendsto 0
    refine (ht.eventually not_indep_x).mono fun w hw => ?_
    simp only [fst_block_projection_apply] at hw ⊢
    exact hw
  · intro h
    apply hnd
    refine h.mono fun u hu => ?_
    exact hu
  · refine hon.mono fun m hm x hx => ?_
    obtain ⟨h1, h2⟩ := hm x hx
    have pair_fst_arg := pair_combine_fst_arg (N := N) π h_witness_33 m x
    refine ⟨by beta_reduce; rw [pair_fst_arg]; exact h1, ?_⟩
    have hd : DifferentiableAt ℂ (P j) (π.arg m x) := by
      by_contra h_not_diff
      exact h2 (by rw [fderiv_zero_of_not_differentiableAt h_not_diff]; rfl)
    have hg : HasFDerivAt (P j) (fderiv ℂ (P j) (π.arg m x))
        (projection_recovery π.r h_witness_33.r π.p h_witness_33.p N ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m x)) := pair_fst_arg ▸ hd.hasFDerivAt
    have hh := (hg.comp ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m x) (projection_recovery π.r h_witness_33.r π.p h_witness_33.p N).hasFDerivAt).fderiv
    intro h0
    apply h2
    have boolean_component_weight := congrArg (fun L => L ((0, 0, A.symm (successor_index_selector N j)) : (pair_combine_pair_combination_and_block_projections π h_witness_33).W N)) hh
    exact boolean_component_weight.symm.trans h0

theorem base_preserved_under {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : finite_set_sequence_pair N ℓ} (h : Base T S) (hs : good_decomposition_data_basis_existence_decomposition S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, holds_respects_refinement h hs⟩

theorem condition_monotone_in_S {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : finite_set_sequence_pair N ℓ} {π : valid_params_probabilistic_independence_bounds ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : admissible_frame_data T S s π A P) (hs : good_decomposition_data_basis_existence_decomposition S' S) : admissible_frame_data T S' s π A P := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun C => holds_respects_refinement (h2 C) hs,
    fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, holds_respects_refinement (h3 j).2.2.2 hs⟩⟩

theorem continuous_arg_map {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) :
    Continuous fun y : X N ℓ => π.arg m y := by
  have norm_sq_eq_4 : Continuous fun E : Fin ℓ → ℂ => π.nonunit_iff_valuation_lt_one m E := by
    refine continuous_pi fun j => ?_
    simp only [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, exp_decay_factor]
    fun_prop
  exact continuous_const.prodMk ((norm_sq_eq_4.comp continuous_snd).prodMk continuous_fst)

theorem approximation_by_root_set {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair N ℓ) (π : valid_params_probabilistic_independence_bounds ℓ)
    (Q : π.W N → Prop) (hB : Base T S) (hA : good_sequence_properties T π S) (hQ : ∀ᶠ w in 𝓝 (0 : π.W N), Q w) :
    is_pull_family S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, h_eta_bound_2⟩ := hB
  have h1 : ∀ᶠ m in good_element_structure_graded_factorization_step, ‖π.lam m‖ < ε := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 π.tendsto_lambda_real_valued ε hε
  have h2 : ∀ᶠ m in good_element_structure_graded_factorization_step, T m ^ (-η) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop hη).comp hT)).2 ε hε
  have h3 : ∀ᶠ m in good_element_structure_graded_factorization_step, T m ^ (-(1 : ℝ)) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop one_pos).comp hT)).2 ε hε
  filter_upwards [h1, h2, h3, h_eta_bound_2, hA 1] with m hm1 exponential_inverse_for_level_two m_ge_three exp_inv_level_two h_max_lt_chain x hx
  have hx0 : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    simp only [valid_params_probabilistic_independence_bounds.arg, Prod.norm_mk]
    exact max_lt hm1 (max_lt ((h_max_lt_chain x hx).trans_lt m_ge_three) ((exp_inv_level_two x hx).trans_lt exponential_inverse_for_level_two))
  exact Filter.mem_of_superset ((continuous_arg_map π m).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx0)) fun y hy => hball _ hy

theorem mem_open_map_mul {Y : Type} [TopologicalSpace Y] (x : Y) (Z : Set Y) (d : ℕ) (g : Fin d → Y → ℂ)
    (F : Y → ℂ)
    (fiber_product_construction : ∀ᶠ y in 𝓝[Z] x, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) = 0)
    (hfr : ∃ᶠ y in 𝓝[Z] x, F y ≠ 0) (hF0 : F x = 0) (hFc : ContinuousAt F x)
    (alg_elem_in_bot_over_alg_closed : ∀ i, ContinuousAt (g i) x) :
    ∃ i : Fin d, g i x = 0 ∧ ∃ᶠ y in 𝓝 x, g i y ≠ 0 := by
  classical
  let G : ℕ → Y → ℂ := fun i y => if h : i < d then g ⟨i, h⟩ y else 1
  have h_log_height_bound_11 : ∀ y, G d y = 1 := fun y => by simp [G]
  have h_continuous_on_3 : ∀ i, ContinuousAt (G i) x := by
    intro i
    by_cases h : i < d
    · simpa [G, h] using alg_elem_in_bot_over_alg_closed ⟨i, h⟩
    · simpa [G, h] using (continuousAt_const : ContinuousAt (fun _ : Y => (1 : ℂ)) x)
  have hsum : ∀ y, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) =
      ∑ i ∈ Finset.range (d + 1), G i y * F y ^ i := by
    intro y
    rw [Finset.sum_range_succ, h_log_height_bound_11, one_mul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [G, i.isLt]
  have not_eventually_zero : ¬ (G d =ᶠ[𝓝 x] fun _ => 0) := fun h => by
    have := h.self_of_nhds
    simp [h_log_height_bound_11] at this
  have hex : ∃ i, ¬ (G i =ᶠ[𝓝 x] fun _ => 0) := ⟨d, not_eventually_zero⟩
  obtain ⟨e, he, hlt⟩ : ∃ e, ¬ (G e =ᶠ[𝓝 x] fun _ => 0) ∧ ∀ i < e, G i =ᶠ[𝓝 x] fun _ => 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hed : e ≤ d := by
    by_contra h
    exact not_eventually_zero (hlt d (not_le.1 h))
  let H : Y → ℂ := fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k
  have delta_neighborhood : ∃ᶠ y in 𝓝[Z] x, H y = 0 := by
    have hz : ∀ᶠ y in 𝓝[Z] x, ∀ i ∈ Finset.range e, G i y = 0 :=
      (Filter.eventually_all_finset _).2 fun i hi =>
        ((hlt i (Finset.mem_range.1 hi)).filter_mono nhdsWithin_le_nhds).mono fun y hy => hy
    refine hfr.mp ((fiber_product_construction.and hz).mono fun y h12 kernel_nonzero => ?_)
    obtain ⟨h1, h2⟩ := h12
    rw [hsum] at h1
    have hsplit : d + 1 = e + (d + 1 - e) := by omega
    rw [hsplit, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by rw [h2 i hi, zero_mul]), zero_add] at h1
    have h3 : F y ^ e * H y = 0 := by
      rw [← h1]
      simp only [H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ kernel_nonzero)
  have h_continuous_on_2 : ContinuousAt H x := by
    show Tendsto (fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k) (𝓝 x)
      (𝓝 (∑ k ∈ Finset.range (d + 1 - e), G (e + k) x * F x ^ k))
    exact tendsto_finsetSum _ fun k _ => (h_continuous_on_3 (e + k)).mul (hFc.pow k)
  have h_remaining_19 : H x = G e x := by
    have h4 : d + 1 - e = (d - e) + 1 := by omega
    simp only [H]
    rw [h4, Finset.sum_range_succ']
    simp [hF0]
  have const_fn_bound : G e x = 0 := by
    by_contra kernel_nonzero
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ y in 𝓝 x, H y ≠ 0 := h_continuous_on_2.eventually_ne (by rw [h_remaining_19]; exact kernel_nonzero)
    obtain ⟨y, hy1, hy2⟩ := (delta_neighborhood.and_eventually (homogeneous_form_eval_diophantine_approximation_main_2.filter_mono nhdsWithin_le_nhds)).exists
    exact hy2 hy1
  have e_lt_d : e < d := by
    rcases lt_or_eq_of_le hed with h | h
    · exact h
    · exfalso
      rw [h, h_log_height_bound_11] at const_fn_bound
      exact one_ne_zero const_fn_bound
  have hG : G e = g ⟨e, e_lt_d⟩ := by
    funext y
    simp [G, e_lt_d]
  refine ⟨⟨e, e_lt_d⟩, ?_, ?_⟩
  · rw [← hG]; exact const_fn_bound
  · rw [← hG]
    exact Filter.not_eventually.1 he

theorem pigeonhole_finite_disjunction {α : Type} (T : ℕ → ℝ) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence α) (d : ℕ)
    (Q : ℕ → α → Fin d → Prop) (hS : growth_param_conditions T S) (hQ : is_pull_family S (fun m x => ∃ i, Q m x i)) :
    ∃ i : Fin d, ∃ S' : finite_set_sequence α, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ is_pull_family S' (fun m x => Q m x i) := by
  classical
  obtain ⟨η, hη, h_eta_8⟩ := hS
  let index_type_c : Fin d → finite_set_sequence α := fun i m => (S m).filter (fun x => Q m x i)
  have analytic_approx_3 : ∀ᶠ m in good_element_structure_graded_factorization_step, 1 ≤ T m := hT.eventually_ge_atTop 1
  have h_poly_ideal : ∀ᶠ m in good_element_structure_graded_factorization_step, (d : ℝ) ≤ T m ^ (η / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp hT).eventually_ge_atTop _
  have hcov : ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ i, (S m).card ≤ d * (index_type_c i m).card := by
    filter_upwards [hQ, h_eta_8, analytic_approx_3] with m hm card_lower_bound hm1
    have hpos : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
    have hcard : (0 : ℝ) < (S m).card := hpos.trans_le card_lower_bound
    have kernel_nonzero : (S m).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
    obtain ⟨x, hx⟩ := kernel_nonzero
    obtain ⟨i0, -⟩ := hm x hx
    have hsub : S m ⊆ Finset.univ.biUnion (fun i => index_type_c i m) := by
      intro y hy
      obtain ⟨i, hi⟩ := hm y hy
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hy, hi⟩⟩
    have hle : (S m).card ≤ ∑ i, (index_type_c i m).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h_card_sum : ∑ _i : Fin d, (S m).card ≤ ∑ i : Fin d, d * (index_type_c i m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left d hle
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨i0, Finset.mem_univ _⟩ h_card_sum
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ m in good_element_structure_graded_factorization_step, (S m).card ≤ d * (index_type_c i m).card := by
    by_contra hcon
    have phi_vanishes_on_const : ∀ i, ¬ ∀ᶠ m in good_element_structure_graded_factorization_step, (S m).card ≤ d * (index_type_c i m).card := fun i h => hcon ⟨i, h⟩
    have cubic_diophantine_bound_for_helper_fn : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ i, ¬ ((S m).card ≤ d * (index_type_c i m).card) := by
      rw [Filter.eventually_all]
      intro i
      exact (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (phi_vanishes_on_const i)
    obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := (hcov.and cubic_diophantine_bound_for_helper_fn).exists
    obtain ⟨i, hi⟩ := hm1
    exact exponential_inverse_for_level_two i hi
  refine ⟨i, index_type_c i, fun m => Finset.filter_subset _ _, ⟨η / 2, by positivity, ?_⟩,
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.1 hx).2⟩
  filter_upwards [hi, h_eta_8, analytic_approx_3, h_poly_ideal] with m h1 h2 h3 h4
  have hpos : 0 < T m ^ (η / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have h_coeff_eq_15 : ((S m).card : ℝ) ≤ d * (index_type_c i m).card := by exact_mod_cast h1
  have h5 : T m ^ (η / 2) * T m ^ (η / 2) ≤ T m ^ (η / 2) * (index_type_c i m).card :=
    calc T m ^ (η / 2) * T m ^ (η / 2) = T m ^ η := hsq.symm
      _ ≤ (S m).card := h2
      _ ≤ d * (index_type_c i m).card := h_coeff_eq_15
      _ ≤ T m ^ (η / 2) * (index_type_c i m).card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left h5 hpos

theorem main_result_placeholder_pair_combination_and_block_projections : ideal_geometry_conjectures.F.main_implication_analytic_properties_cover_refinement := by
  intro h_intro_var_43 h_pi_2 h_intro_2 h_intro_18 hypothesis_ctx h_intro_var_29 N ℓ s T hT S π A P f h_growth_conditions_2 h_exists_base h_extra_param hf h_main_implication_6
  obtain ⟨h_witness_33, h_factorization_5, h_good_sequence, h_factor_four, γ, hγ, h_mem_5⟩ := hf
  have h_combined_2 := pair_combine_preserves_condition T S π h_witness_33 A P h_extra_param h_good_sequence
  have h_chart_def : good_sequence_properties T (pair_combine_pair_combination_and_block_projections π h_witness_33) S := h_combined_2.2.1
  have diagonalize_cover_result : AnalyticAt ℂ (fun w : (pair_combine_pair_combination_and_block_projections π h_witness_33).W N => h_factorization_5 (cross_projection_vanishes π.r h_witness_33.r π.p h_witness_33.p N w)) 0 := by
    have h0 : AnalyticAt ℂ h_factorization_5 (cross_projection_vanishes π.r h_witness_33.r π.p h_witness_33.p N 0) := by rw [map_zero]; exact h_factor_four
    exact h0.comp ((cross_projection_vanishes π.r h_witness_33.r π.p h_witness_33.p N).analyticAt 0)
  obtain ⟨d, c, hc, fiber_product_construction⟩ := h_intro_2 _ _ _ _ A _
    ⟨h_combined_2.1, fun j => ⟨(h_combined_2.2.2 j).1, (h_combined_2.2.2 j).2.1, (h_combined_2.2.2 j).2.2.1⟩⟩ _ diagonalize_cover_result
  have existence_special_eigenvector : is_pull_family S (fun m x => ∃ i : Fin d, c i ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m x) = 0 ∧
      ∃ᶠ y in 𝓝 x, c i ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m y) ≠ 0) := by
    have e1 := approximation_by_root_set T hT S (pair_combine_pair_combination_and_block_projections π h_witness_33) _ h_exists_base h_chart_def fiber_product_construction
    have e2 := approximation_by_root_set T hT S (pair_combine_pair_combination_and_block_projections π h_witness_33)
      (fun w => (∀ i, AnalyticAt ℂ (c i) w) ∧
        AnalyticAt ℂ (fun w : (pair_combine_pair_combination_and_block_projections π h_witness_33).W N => h_factorization_5 (cross_projection_vanishes π.r h_witness_33.r π.p h_witness_33.p N w)) w) h_exists_base h_chart_def
      ((Filter.eventually_all.2 fun i => (hc i).1.eventually_analyticAt).and
        diagonalize_cover_result.eventually_analyticAt)
    filter_upwards [e1, e2, h_mem_5, h_main_implication_6] with m h1 h2 h3 h4 x hx
    obtain ⟨hfx, hfr⟩ := h4 x hx
    have hrep := h3 x hx
    obtain ⟨h_self_nhds, self_of_nhds_result⟩ := (h2 x hx).self_of_nhds
    have hca := (continuous_arg_map (N := N) (pair_combine_pair_combination_and_block_projections π h_witness_33) m).continuousAt (x := x)
    refine mem_open_map_mul x (definable_by_bounded_degree_polynomials π P m) d (fun i y => c i ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m y))
      (fun y => h_factorization_5 (cross_projection_vanishes π.r h_witness_33.r π.p h_witness_33.p N ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m y))) ?_ ?_ ?_ ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [h1 x hx] with y hy poly_arg_vanishes
      have h_zero_3 : ∀ j, P j (π.arg m y) = 0 := poly_arg_vanishes
      exact hy fun j => by
        show P j (projection_recovery π.r h_witness_33.r π.p h_witness_33.p N ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m y)) = 0
        rw [pair_combine_fst_arg]
        exact h_zero_3 j
    · have eventually_nhdd : ∀ᶠ y in 𝓝[definable_by_bounded_degree_polynomials π P m] x,
          f m y = γ m * h_factorization_5 (cross_projection_vanishes π.r h_witness_33.r π.p h_witness_33.p N ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m y)) :=
        (hrep.filter_mono nhdsWithin_le_nhds).mono fun y hy => by rw [hy, pair_combine_snd_arg]
      exact hfr.mp (eventually_nhdd.mono fun y hy kernel_nonzero h0 => kernel_nonzero (by rw [hy, h0, mul_zero]))
    · have h := hrep.eq_of_nhds
      rw [hfx] at h
      show h_factorization_5 (cross_projection_vanishes π.r h_witness_33.r π.p h_witness_33.p N ((pair_combine_pair_combination_and_block_projections π h_witness_33).arg m x)) = 0
      rw [pair_combine_snd_arg]
      exact (mul_eq_zero.1 h.symm).resolve_left (hγ m)
    · exact self_of_nhds_result.continuousAt.comp hca
    · exact fun i => (h_self_nhds i).continuousAt.comp hca
  obtain ⟨i, S', hsub, h_cell_property, h_eigen⟩ := pigeonhole_finite_disjunction T hT S d _ h_growth_conditions_2 existence_special_eigenvector
  obtain ⟨S'', h_combined_bound_2, h_res, hres⟩ := h_intro_18 hypothesis_ctx N ℓ s T hT S' (pair_combine_pair_combination_and_block_projections π h_witness_33) A _ (c i) h_cell_property
    (base_preserved_under h_exists_base hsub) (condition_monotone_in_S h_combined_2 hsub) (hc i).1 (hc i).2 h_eigen
  exact ⟨S'', fun m => (h_combined_bound_2 m).trans (hsub m), h_res, hres⟩

end

end ideal_geometry_conjectures.F.pair_combination_and_block_projections
