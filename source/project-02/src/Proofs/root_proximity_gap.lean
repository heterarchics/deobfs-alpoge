import Proofs.composite_algebraic_frame
import Proofs.nonseparable_specialization
import Proofs.root_continuity

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy Complex root_proximity_and_separation

variable {k d n : ℕ}


private lemma finite_set_min_gap {E : Set ℝ} (hE : E.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ E, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hE.sdiff (t := {c})).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs eval2_homogeneous_scaling_compatible_embedding_lifting => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, eval2_homogeneous_scaling_compatible_embedding_lifting⟩

private lemma insert_factorization_root_continuity_and_factorization_3 {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    involution_of_finset (insert i P) = involution_of_finset P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [involution_of_finset, product_eval]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private lemma root_proximity_invariance_under_shift (hW : cocycle_action_axioms) (left_kernel_of_one_minus_eps : continuity_and_partition_conditions) (hP : gram_and_fibre_conditions) (Q : extended_frame_structure k d n)
    (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop} (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable)
    (box_extension_bound : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (h_cone_admissibility : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4))
    (p : Fin (d + n + 2)) (hp : Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (Q.S.Y (rmk_dual (Q.ε' u p) j) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  classical
  have hk : 0 < k := Q.pos
  have kernel_component := ((left_kernel_of_one_minus_eps k d n Q).2 u).2.2
  have h_result_9 := hW (d + n) (Fin k) (Q.ε' u)
  have h_ball_re_bound : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.re - β₀.re ∧ T.re - β₀.re < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (T - β₀)) h)
  have h_ball_im_bound : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.im - β₀.im ∧ T.im - β₀.im < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (T - β₀)) h)
  have ideal_restriction_norm_bound : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, is_wth_power_form u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hAx hxB hxl
    have hadm : ext_is_good u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hAx, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by simp only; linarith⟩ fun hm => ?_
        have := (h_ball_re_bound hm).1
        simp only at this
        linarith
      · refine hreg _ ⟨hx'.1, le_trans hx'.2 hxB⟩ fun hm => ?_
        have := (h_ball_im_bound hm).1
        simp only at this
        linarith
    have key : ∀ S : Finset (Fin (d + n + 2)), (∀ q ∈ S, (Q.R'.y (Q.all u) q).re ∈
        Ioo (β₀.re - r / 2) x ∧ (Q.R'.y (Q.all u) q).im < β₀.im - r / 2) → involution_of_finset S = 1 := by
      intro S hS
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨h1, h2⟩ := hS q hq
        have hb := h_cone_admissibility q ⟨h1.1.le, by linarith [h1.2]⟩
        have := (h_ball_im_bound hb).1
        linarith
      subst this
      simp [involution_of_finset, product_eval]
    ext v
    rw [kernel_component _ _ _ v hadm, key _ fun q hq => by simpa using hq, (h_result_9 v).2.1]
    rfl
  have hfin : {T | ¬(u.1.1.F T).Separable}.Finite := ((hP k (d + 2) hk).2.2 u.1.1).2.1
  set false_side_finset : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range (Q.R'.y (Q.all u)) with h_im_symm
  have finite_set_x : false_side_finset.Finite := hfin.union (finite_range _)
  set c := (Q.R'.y (Q.all u) p).re with hc
  set e := (Q.R'.y (Q.all u) p).im with he
  obtain ⟨δ, hδ, sieve_nonzero_cond⟩ := finite_set_min_gap (finite_set_x.image Complex.re) c
  obtain ⟨η, hη, h_min_gap⟩ := finite_set_min_gap (finite_set_x.image Complex.im) e
  set δ' := min (δ / 2) (r / 8) with h_delta_prime_bound
  set η' := min (η / 2) (r / 8) with eta_bound
  have delta_nonneg : 0 < δ' := lt_min (by linarith) (by linarith)
  have h_eta_pos_3 : 0 < η' := lt_min (by linarith) (by linarith)
  have h_delta_le_half : δ' ≤ δ / 2 := min_le_left _ _
  have delta_le_r_div_8 : δ' ≤ r / 8 := min_le_right _ _
  have h_eta_bound_6 : η' ≤ η / 2 := min_le_left _ _
  have h_eta_le_r_div_eight : η' ≤ r / 8 := min_le_right _ _
  have h_result_5 := h_ball_re_bound hp
  have h_applied_31 := h_ball_im_bound hp
  have real_part_eq_c : ∀ T ∈ false_side_finset, |T.re - c| < δ → T.re = c := by
    intro T hT hlt
    by_contra kernel_nonzero
    have := sieve_nonzero_cond _ ⟨T, hT, rfl⟩ kernel_nonzero
    linarith
  have im_eq_e : ∀ T ∈ false_side_finset, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra kernel_nonzero
    have := h_min_gap _ ⟨T, hT, rfl⟩ kernel_nonzero
    linarith
  have has_deriv_at_smul_single : ∀ x, x ≠ c → |x - c| < δ → ∀ τ, is_wth_power_form u.1.1 x τ := by
    intro x hxc sub_one_lt_delta τ
    by_contra hT
    exact hxc (real_part_eq_c ⟨x, τ⟩ (Or.inl hT) sub_one_lt_delta)
  have hadm : ∀ h, h ≠ e → |h - e| < η → ext_is_good u.1.1 (c - δ') (c + δ') h := by
    intro h h_le_4 h_intro_assumption_5
    refine ⟨by linarith, fun τ => ⟨has_deriv_at_smul_single _ (by linarith) ?_ τ, has_deriv_at_smul_single _ (by linarith) ?_ τ⟩, fun x _ => ?_⟩
    · rw [show c - δ' - c = -δ' by ring, abs_neg, abs_of_pos delta_nonneg]; linarith
    · rw [show c + δ' - c = δ' by ring, abs_of_pos delta_nonneg]; linarith
    · by_contra hT
      exact h_le_4 (im_eq_e ⟨x, h⟩ (Or.inl hT) h_intro_assumption_5)
  have h_poly_coeff_nonneg : ext_is_good u.1.1 (c - δ') (c + δ') (e - η') :=
    hadm _ (by linarith) (by rw [show e - η' - e = -η' by ring, abs_neg, abs_of_pos h_eta_pos_3]; linarith)
  have hA1 : ext_is_good u.1.1 (c - δ') (c + δ') (e + η') :=
    hadm _ (by linarith) (by rw [show e + η' - e = η' by ring, abs_of_pos h_eta_pos_3]; linarith)
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun q q' h =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [h])
  have hcol : ∀ q, (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') → (Q.R'.y (Q.all u) q).re = c :=
    fun q hq => real_part_eq_c _ (Or.inr ⟨q, rfl⟩) (abs_sub_lt_iff.2 ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  have hsplit : ∀ S₁ S₀ : Finset (Fin (d + n + 2)),
      (∀ q, q ∈ S₁ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e + η') →
      (∀ q, q ∈ S₀ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e - η') →
      involution_of_finset S₁ = involution_of_finset S₀ * gen p := by
    intro S₁ S₀ h1 h0
    have hlt : ∀ q ∈ S₀, q < p := by
      intro q hq
      obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := (h0 q).1 hq
      apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hcol q integral_valued_implies_bounded_denominator, by simp only; linarith⟩)
    have h_algebraic_indep : S₁ = insert p S₀ := by
      ext q
      rw [Finset.mem_insert, h1, h0]
      constructor
      · rintro ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩
        by_cases h_approx_4 : (Q.R'.y (Q.all u) q).im = e
        · exact Or.inl (hinj (Complex.ext (hcol q integral_valued_implies_bounded_denominator) h_approx_4))
        · refine Or.inr ⟨integral_valued_implies_bounded_denominator, ?_⟩
          by_contra independent_on_Z
          have h3 := h_min_gap _ ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩ h_approx_4
          have h4 : |(Q.R'.y (Q.all u) q).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
          linarith
      · rintro (rfl | ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩)
        · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        · exact ⟨integral_valued_implies_bounded_denominator, by linarith⟩
    rw [h_algebraic_indep, insert_factorization_root_continuity_and_factorization_3 hlt]
  have hM : ∀ v, Q.S.M u.1.1 (c - δ') (c + δ') (e + η') v =
      rmk_dual (Q.ε' u p) (Q.S.M u.1.1 (c - δ') (c + δ') (e - η') v) := by
    intro v
    rw [kernel_component _ _ _ v hA1, kernel_component _ _ _ v h_poly_coeff_nonneg, hsplit _ _ (fun q => ?_) (fun q => ?_),
      (((h_result_9 v).2.2.2.2 _).1 _).1, ((h_result_9 _).2.2.2.1 p).1]
    · simp
    · simp
  have hx : β₀.re - r / 2 ≤ c - δ' := by linarith
  have hx' : c + δ' ≤ β₀.re + r / 2 := by linarith
  have e1 := root_approx_invariance_under_M Q.S u.1.1 hr hsep hreg box_extension_bound ideal_restriction_norm_bound hx hx' hA1
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  have e0 := root_approx_invariance_under_M Q.S u.1.1 hr hsep hreg box_extension_bound ideal_restriction_norm_bound hx hx' h_poly_coeff_nonneg
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  rw [hM, Equiv.apply_symm_apply] at e1
  rw [Equiv.apply_symm_apply] at e0
  exact e1.trans e0.symm

private lemma unique_interval_index_strict_mono {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Ioo (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private lemma uniform_gap_from_open_intervals {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hasFDeriv_re_of_hasDerivAt : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ δ > 0, ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
    refine (eventually_all_finset _).2 fun t ht => ?_
    have h := hasFDeriv_re_of_hasDerivAt t (Finset.mem_range.1 ht)
    have hm : (0 : ℝ) < min ((β t).re - a t) (a (t + 1) - (β t).re) := lt_min (by linarith [h.1]) (by linarith [h.2])
    filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
    exact ⟨by linarith [hδ.2, min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)],
      by linarith [hδ.2, min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]⟩
  obtain ⟨δ, h1, h2⟩ := (homogeneous_form_eval_diophantine_approximation_main_2.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun t ht => h1 t (Finset.mem_range.2 ht)⟩

private lemma abs_re_le_dist (T β : ℂ) : |T.re - β.re| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private lemma abs_im_le_dist (T β : ℂ) : |T.im - β.im| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

private lemma empty_finset_involution_product_is_one {D : ℕ} (S : Finset (Fin D)) (h : S = ∅) : involution_of_finset S = 1 := by
  subst h
  simp [involution_of_finset, product_eval]

private lemma eval_continuous_in_family (i : Fin n) :
    Continuous fun w : resolution_configuration_properties k d n => (w.1.F (w.2 i).1).eval (w.2 i).2 := by
  simp only [polynomial_family_separability.F_T_explicit_evaluation]
  fun_prop

private lemma column_consistency_near_initial_point (forall_transfer : composite_algebraic_properties_structure) (left_kernel_of_one_minus_eps : continuity_and_partition_conditions) (Q : extended_frame_structure k d n)
    {u₀ : resolution_configuration_properties k (d + 2) n} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_k_g_snd : is_valid_configuration u₀.1 L a β)
    (existence_special_eigenvector : ∀ i, ∃ t < L, (u₀.2 i).1 = β t) {δ : ℝ} (hδ : 0 < δ)
    (delta_pow_ne_zero : ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) {t : ℕ} (ht : t < L) :
    ∀ᶠ w in 𝓝 u₀, ∀ (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n), u.1 = w → ∀ col i i',
      monotone_column_assignment (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t → col (Q.m u i') = t →
      ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ sub_2 {p | col p = t}, transport_vertex (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
        u₀.2 i = u₀.2 i' := by
  have hk : 0 < k := Q.pos
  have hP : gram_and_fibre_conditions := forall_transfer.gram_fibre_conditions
  have hW : cocycle_action_axioms := forall_transfer.valuation_subring_conditions_hold.apply_swaps_along_list
  set β₀ := β t with hβ₀
  set P : ℂ → Prop := fun z => (u₀.1.F β₀).IsRoot z with h_p_def_4
  have hfin : {z | P z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (((hP k (d + 2) hk).2.2 u₀.1).1 β₀).1.ne_zero
  obtain ⟨ρ, hρ, hsep⟩ := exists_separating_evaluation hfin
  have hroots := roots_continuous_dependence forall_transfer.root_continuity_axiom_2 hk u₀.1 β₀ hρ
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hroots
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hroots
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  set r := min r₁ δ with hr
  have hr0 : 0 < r := lt_min hr₁ hδ
  have r_le_r1 : r ≤ r₁ := min_le_left _ _
  have h_mul_nonneg_3 : r ≤ δ := min_le_right _ _
  set ε₀ := min (min (r / 4) δ) ρ with hε₀
  have h_eps_pos : 0 < ε₀ := lt_min (lt_min (by linarith) hδ) hρ
  have hε₁ : ε₀ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have h_eps_div_three_pos : ε₀ ≤ ρ := min_le_right _ _
  have weighted_finsupp_sum_def : ∀ᶠ w : resolution_configuration_properties k (d + 2) n in 𝓝 u₀, pa w.1 := (continuous_fst.tendsto u₀).eventually hpa
  have E2 : ∀ᶠ w : resolution_configuration_properties k (d + 2) n in 𝓝 u₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) →
      T ∉ ball β₀ (r / 4) → (w.1.F T).Separable :=
    (continuous_fst.tendsto u₀).eventually (separability_near_base_point hP hk h_k_g_snd t (by linarith))
  have lie_adjugation_intertwining : ∀ᶠ w : resolution_configuration_properties k (d + 2) n in 𝓝 u₀, ∀ i, dist (w.2 i) (u₀.2 i) < ε₀ :=
    eventually_all.2 fun i => ((((continuous_apply i).comp continuous_snd).tendsto u₀).eventually
      (ball_mem_nhds _ h_eps_pos)).mono fun w hw => mem_ball.1 hw
  have weight_decomposition_proximity : ∀ᶠ w : resolution_configuration_properties k (d + 2) n in 𝓝 u₀, ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 →
      (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2 := by
    refine eventually_all.2 fun i => ?_
    by_cases h0 : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · exact Eventually.of_forall fun _ _ => h0
    · have k_nonneg : (u₀.1.F (u₀.2 i).1).eval (u₀.2 i).2 ≠ 0 := h0
      exact ((eval_continuous_in_family (k := k) (d := d + 2) i).continuousAt.eventually_ne k_nonneg).mono
        fun w hw hr => absurd hr hw
  filter_upwards [weighted_finsupp_sum_def, E2, lie_adjugation_intertwining, weight_decomposition_proximity] with w h1 h2 h3 h4
  intro u huw col i i' hcol hi hi' v frame_derivative_formula g hg hd
  subst huw
  have hA : a t + δ < β₀.re ∧ β₀.re + δ < a (t + 1) := delta_pow_ne_zero t ht
  have hfst : ∀ i₀, dist (u.1.2 i₀).1 (u₀.2 i₀).1 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_left _ _) this
  have hsnd : ∀ i₀, dist (u.1.2 i₀).2 (u₀.2 i₀).2 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_right _ _) this
  have hp_prime_exists : ∀ i₀, (Q.R'.y (Q.all u) (Q.m u i₀)).re ∈ Ioo (a t) (a (t + 1)) →
      (u₀.2 i₀).1 = β₀ ∧ (u.1.2 i₀).1 ∈ ball β₀ (r / 4) := by
    intro i₀ hasFDeriv_re_of_hasDerivAt
    obtain ⟨s, hs, orthogonal_bracket_yields_scalar⟩ := existence_special_eigenvector i₀
    have moller_column_decomposition := abs_re_le_dist (u.1.2 i₀).1 (u₀.2 i₀).1
    have hds := delta_pow_ne_zero s hs
    rw [orthogonal_bracket_yields_scalar] at moller_column_decomposition
    have opaque_X_property_from_group_data : (u.1.2 i₀).1.re ∈ Ioo (a s) (a (s + 1)) := by
      have := hfst i₀
      rw [orthogonal_bracket_yields_scalar] at this
      constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt moller_column_decomposition (lt_of_lt_of_le this hε₂))]
    rw [(Q.point u i₀).1] at hasFDeriv_re_of_hasDerivAt
    have hst : s = t := unique_interval_index_strict_mono h_k_g_snd.1 opaque_X_property_from_group_data hasFDeriv_re_of_hasDerivAt
    rw [hst] at orthogonal_bracket_yields_scalar
    refine ⟨orthogonal_bracket_yields_scalar, ?_⟩
    rw [mem_ball]
    have := hfst i₀
    rw [orthogonal_bracket_yields_scalar] at this
    exact lt_of_lt_of_le this hε₁

  have h_cone_admissibility : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Ioo (a t) (a (t + 1)) → Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := by
    intro p hasFDeriv_re_of_hasDerivAt
    by_cases hj : p ∈ range (Q.j u)
    · obtain ⟨i₀, rfl⟩ := hj
      rw [Q.branch u i₀] at hasFDeriv_re_of_hasDerivAt ⊢
      by_contra hb
      exact (Q.edges u.def_X).2.1 i₀ (h2 _ (Ioo_subset_Icc_self hasFDeriv_re_of_hasDerivAt) hb)
    · obtain ⟨i₀, rfl⟩ := (Q.cover u p).1 hj
      have := (hp_prime_exists i₀ hasFDeriv_re_of_hasDerivAt).2
      rwa [(Q.point u i₀).1]
  have hsq : ∀ x, x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → x ∈ Ioo (a t) (a (t + 1)) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable := fun T hT hb => h2 T (Ioo_subset_Icc_self (hsq _ hT)) hb
  have re_in_interval : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := fun p hp => h_cone_admissibility p (hsq _ hp)
  have box_extension_bound : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ :=
    fun T hT Y hY => hpab h1 (hball T (ball_subset_ball r_le_r1 hT)) Y hY
  have ideal_restriction_norm_bound : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, is_wth_power_form u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hx1 hx2 hxl
    have hadm : ext_is_good u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hx1, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by linarith⟩ fun hb => ?_
        have := abs_re_le_dist ⟨β₀.re - r / 2, τ⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
      · refine hreg _ ⟨hx'.1, hx'.2.trans hx2⟩ fun hb => ?_
        have := abs_im_le_dist ⟨x', β₀.im - r / 2⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
    refine Equiv.ext fun v => ?_
    rw [((left_kernel_of_one_minus_eps k d n Q).2 u).2.2 _ _ _ v hadm, empty_finset_involution_product_is_one _ (Finset.eq_empty_of_forall_notMem fun p hp => ?_)]
    · simpa using (hW (d + n) (Fin k) (Q.ε' u) v).2.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hb := re_in_interval p ⟨hp.1.1.le, hp.1.2.le.trans hx2⟩
      have := abs_im_le_dist (Q.R'.y (Q.all u) p) β₀
      rw [mem_ball] at hb
      linarith [(abs_lt.1 (lt_of_le_of_lt this hb)).1, hp.2]
  have hsub : ∀ g ∈ sub_2 ({p | col p = t} : Finset (Fin (d + n + 2))), ∀ j z, P z →
      (dist (Q.S.Y (transport_vertex (Q.ε' u) j g) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
        dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro j z hz
      rw [((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.1 p).1]
      refine root_proximity_invariance_under_shift hW left_kernel_of_one_minus_eps hP Q u hr0 hsep hreg box_extension_bound re_in_interval p ?_ j hz
      have hcp : col p = t := by simpa using hp
      apply h_cone_admissibility
      have := (hcol.2 p).2
      rwa [hcp] at this
    | one =>
      intro j z hz
      rw [(hW (d + n) (Fin k) (Q.ε' u) j).2.1]
    | mul x y _ _ hx hy =>
      intro j z hz
      rw [(((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x).1 y).1, hy _ _ hz, hx _ _ hz]
    | inv x _ hx =>
      intro j z hz
      have e : transport_vertex (Q.ε' u) (transport_vertex (Q.ε' u) j x⁻¹) x = j := by
        rw [← (((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x⁻¹).1 x).1, inv_mul_cancel,
          (hW (d + n) (Fin k) (Q.ε' u) j).2.1]
      have := hx (transport_vertex (Q.ε' u) j x⁻¹) z hz
      rw [e] at this
      exact this.symm
  obtain ⟨-, coeffs_in_subring_eventually_holds, tendsto_v, h_epsilon_eq_inv⟩ := (Q.point u i)
  obtain ⟨-, h_point_u, h_point_witness, h_point_prop⟩ := (Q.point u i')
  have h_re_in_interval : (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i)).2
    rwa [hi] at this
  have real_part_in_interval : (Q.R'.y (Q.all u) (Q.m u i')).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i')).2
    rwa [hi'] at this
  obtain ⟨hTi, main_hypothesis_chain_two_unconditional⟩ := hp_prime_exists i h_re_in_interval
  obtain ⟨h_perturbed, h_applied_9⟩ := hp_prime_exists i' real_part_in_interval
  have hv' : v = coeffs_in_subring_eventually_holds := by
    rw [h_epsilon_eq_inv] at frame_derivative_formula
    simpa using frame_derivative_formula
  have hd' : transport_vertex (Q.ε' u) v g = h_point_u := by
    rw [h_point_prop] at hd
    simpa using hd
  have hPi : P (u₀.2 i).2 := by
    have := h4 i (u.2.2.1 i).2.2
    rwa [hTi] at this
  have h_valuation_ge_one : P (u₀.2 i').2 := by
    have := h4 i' (u.2.2.1 i').2.2
    rwa [h_perturbed] at this
  have r1 := root_approx_from_ball_point Q.S u.1.1 hk hr0 hP hsep hreg box_extension_bound ideal_restriction_norm_bound main_hypothesis_chain_two_unconditional tendsto_v hPi
    ((hsnd i).trans_le h_eps_div_three_pos)
  have r2 := root_approx_from_ball_point Q.S u.1.1 hk hr0 hP hsep hreg box_extension_bound ideal_restriction_norm_bound h_applied_9 h_point_witness h_valuation_ge_one
    ((hsnd i').trans_le h_eps_div_three_pos)
  have real_inequality_convexity := (hsub g hg coeffs_in_subring_eventually_holds _ hPi).2 r1
  rw [← hv', hd'] at real_inequality_convexity
  have hz : (u₀.2 i).2 = (u₀.2 i').2 := by
    by_contra kernel_nonzero
    have h5 := hsep _ _ hPi h_valuation_ge_one kernel_nonzero
    have reduction_coordinate_height_dichotomy := dist_triangle_left (u₀.2 i).2 (u₀.2 i').2 (Q.S.Y h_point_u (u.1.1, β₀.re - r / 2, β₀.im - r / 2))
    linarith
  exact Prod.ext (hTi.trans h_perturbed.symm) hz

theorem main_result_153 : cond_a_d_g_l_implies_m := by
  intro forall_transfer _ left_kernel_of_one_minus_eps _ k d n Q u₀ L a β h_extra_90
  obtain ⟨h_k_g_snd, existence_special_eigenvector⟩ := h_extra_90
  obtain ⟨δ, hδ, delta_pow_ne_zero⟩ := uniform_gap_from_open_intervals h_k_g_snd.2.1
  refine ⟨_, (eventually_all_finset (Finset.range L)).2 fun t ht =>
    column_consistency_near_initial_point forall_transfer left_kernel_of_one_minus_eps Q h_k_g_snd existence_special_eigenvector hδ delta_pow_ne_zero (Finset.mem_range.1 ht), ?_⟩
  intro u hu col t i i' hcol hi hi' v frame_derivative_formula g hg hd
  have ht : t < L := hi ▸ (hcol.2 (Q.m u i)).1
  exact hu t (Finset.mem_range.2 ht) u rfl col i i' hcol hi hi' v frame_derivative_formula g hg hd

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
