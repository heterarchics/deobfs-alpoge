import Proofs.composite_algebraic_frame

open Set Filter Topology Metric Equiv bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent

variable {k d n : ℕ}

private theorem finite_set_min_gap {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs eval2_homogeneous_scaling_compatible_embedding_lifting => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, eval2_homogeneous_scaling_compatible_embedding_lifting⟩

private theorem insert_mul {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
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

private theorem inverse_product_preserved (apply_swaps_along_list : cocycle_action_axioms) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (D + 2) → Sym2 V} {g g' h h' : Order.involution_group (D + 2)} (hg : ∀ v, transport_vertex ε' v g' = transport_vertex ε v g)
    (hh : ∀ v, transport_vertex ε' v h' = transport_vertex ε v h) (v : V) : transport_vertex ε' v (g'⁻¹ * h') = transport_vertex ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (D + 2) → Sym2 V) w g h, transport_vertex e w (g * h) = transport_vertex e (transport_vertex e w g) h :=
    fun e w g h => (((apply_swaps_along_list D V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (D + 2) → Sym2 V) w, transport_vertex e w 1 = w := fun e w => (apply_swaps_along_list D V e w).2.1
  have inj : ∀ x y, transport_vertex ε x g = transport_vertex ε y g → x = y := by
    intro x y hxy
    have hx : transport_vertex ε (transport_vertex ε x g) g⁻¹ = x := by rw [← mul, mul_inv_cancel, one]
    have hy : transport_vertex ε (transport_vertex ε y g) g⁻¹ = y := by rw [← mul, mul_inv_cancel, one]
    rw [← hx, ← hy, hxy]
  have key : transport_vertex ε' v g'⁻¹ = transport_vertex ε v g⁻¹ := by
    apply inj
    have e1 : transport_vertex ε (transport_vertex ε' v g'⁻¹) g = v := by rw [← hg, ← mul, inv_mul_cancel, one]
    have e2 : transport_vertex ε (transport_vertex ε v g⁻¹) g = v := by rw [← mul, inv_mul_cancel, one]
    rw [e1, e2]
  rw [mul, mul, hh, key]

open Classical in
private theorem locally_constant_strip (cross : frame_multiplicativity_continuity) (edges : continuity_and_partition_conditions) (Q : extended_frame_structure k d n)
    (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) {a b h : ℝ} (hadm : ext_is_good u.1.1 a b h)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ p, (Q.R'.y (Q.all u) p).re ≠ a ∧ (Q.R'.y (Q.all u) p).re ≠ b ∧ (Q.R'.y (Q.all u) p).im ≠ h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, transport_vertex (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u')
      (involution_of_finset {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})) =
      transport_vertex (Q.ε' u) v (involution_of_finset {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}) := by
  have cubic_diophantine_bound_for_helper_fn : Continuous Q.all := (edges k d n Q).1
  have h_edge_surj := fun w => ((edges k d n Q).2 w).2.2
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P : Finset (Fin (d + n + 2)) := {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}
    with hP
  have hoff : ∀ j, j ∉ P → Q.R'.y (Q.all u) j ∈ out := by
    intro j hj
    obtain ⟨ha, hb, hh⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure j
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo, not_and, not_lt] at hj
    simp only [hout, mem_union, mem_ofPred_eq]
    by_cases h1 : (Q.R'.y (Q.all u) j).re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < (Q.R'.y (Q.all u) j).re
    · exact Or.inl (Or.inr h2)
    have opaque_X_property_from_group_data : a < (Q.R'.y (Q.all u) j).re ∧ (Q.R'.y (Q.all u) j).re < b :=
      ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ha), lt_of_le_of_ne (not_lt.1 h2) hb⟩
    exact Or.inr (lt_of_le_of_ne (hj opaque_X_property_from_group_data) (Ne.symm hh))
  have hbo : IsOpen {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have h_support_finite_13 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hdisj : ∀ T ∈ out, ¬(T.re ∈ Ioo a b ∧ T.im < h) := by
    intro T hT hT'
    simp only [hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have ht : ∀ p, Tendsto (fun w : approximation_conditions_one_point_action_gl_transform k (d + 2) n => Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)) (𝓝 u)
      (𝓝 (Q.R'.y (Q.all u) p)) := fun p => (Q.R'.of_target (Q.all u) p).comp (cubic_diophantine_bound_for_helper_fn.tendsto u)
  have weighted_finsupp_sum_def : ∀ᶠ w in 𝓝 u, ∀ p, (p ∈ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈
      {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h}) ∧
      (p ∉ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : p ∈ P
      · have hp' : Q.R'.y (Q.all u) p ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} := by
          simpa [hP] using hp
        exact ((ht p).eventually_mem (hbo.mem_nhds hp')).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : p ∈ P
      · exact Eventually.of_forall fun _ h' => absurd hp h'
      · exact ((ht p).eventually_mem (h_support_finite_13.mem_nhds (hoff p hp))).mono fun _ h' _ => h'
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re →
      (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) q)).re <
        (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have hcont : Continuous fun w : approximation_conditions_one_point_action_gl_transform k (d + 2) n => w.1.1 := continuous_fst.comp continuous_subtype_val
  have lie_adjugation_intertwining := (hcont.tendsto u).eventually ((cross k (d + 2) Q.S u.1.1 a b h Q.pos hadm).2.2)
  filter_upwards [weighted_finsupp_sum_def, E2, lie_adjugation_intertwining] with w h1 h2 h3 v
  have hat : ({p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h} : Finset _) =
      P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv]
    have hj : j = Q.R'.π (Q.all u) (Q.all w) ((Q.R'.π (Q.all u) (Q.all w)).symm j) :=
      (Equiv.apply_symm_apply _ j).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_contra hp
      have ideal_exclusion_hypothesis := (h1 _).2 hp
      rw [← hj] at ideal_exclusion_hypothesis
      exact hdisj _ ideal_exclusion_hypothesis hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have ideal_restriction_norm_bound : Q.R'.K (Q.all u) (Q.all w) (involution_of_finset P) =
      involution_of_finset (P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding) := by
    refine Q.R'.low _ _ P fun p hp q hq hqp => (Q.R'.sorted (Q.all w)).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have h_left_kernel_6 := (Q.R'.sorted (Q.all u)).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 h_left_kernel_6 with hasFDeriv_re_of_hasDerivAt | ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩
    · exact hasFDeriv_re_of_hasDerivAt
    · exfalso
      apply hq
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
      exact ⟨hasFDeriv_re_of_hasDerivAt ▸ hp.1, lt_trans hasFDeriv_im_of_hasDerivAt hp.2⟩
  calc transport_vertex (Q.ε' w) v (Q.R'.K (Q.all u) (Q.all w) (involution_of_finset P))
      = transport_vertex (Q.ε' w) v (involution_of_finset {p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h}) := by
        rw [ideal_restriction_norm_bound, hat]
    _ = Q.S.M w.1.1 a b h v := (h_edge_surj w a b h v h3.1).symm
    _ = Q.S.M u.1.1 a b h v := by rw [h3.2]
    _ = transport_vertex (Q.ε' u) v (involution_of_finset P) := h_edge_surj u a b h v hadm

private theorem locally_constant_gen (apply_swaps_along_list : cocycle_action_axioms) (half_module : gram_and_fibre_conditions) (cross : frame_multiplicativity_continuity) (edges : continuity_and_partition_conditions)
    (Q : extended_frame_structure k d n) (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) (i : Fin (d + n + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, transport_vertex (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) = transport_vertex (Q.ε' u) v (gen i) := by
  classical
  set y := Q.R'.y (Q.all u) with hy
  set Z : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range y with z_def_3
  have morphism_evaluation_at_points : Z.Finite := (((half_module k (d + 2) Q.pos).2.2 u.1.1).2.1).union (finite_range y)
  have poly_arg_vanishes : ∀ j, y j ∈ Z := fun j => Or.inr ⟨j, rfl⟩
  have hinj : Function.Injective y := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  set c := (y i).re with hc
  set e := (y i).im with he
  obtain ⟨δ, hδ, sieve_nonzero_cond⟩ := finite_set_min_gap (morphism_evaluation_at_points.image Complex.re) c
  obtain ⟨η, hη, h_min_gap⟩ := finite_set_min_gap (morphism_evaluation_at_points.image Complex.im) e
  have hcol : ∀ T ∈ Z, T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra kernel_nonzero
    have h1 := sieve_nonzero_cond T.re ⟨T, hT, rfl⟩ kernel_nonzero
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have height_bound_bilinear : ∀ T ∈ Z, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra kernel_nonzero
    have := h_min_gap T.im ⟨T, hT, rfl⟩ kernel_nonzero
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → ext_is_good u.1.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh kernel_nonzero
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ (Or.inl hT) ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ (Or.inl hT) ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      exact kernel_nonzero (height_bound_bilinear ⟨x, h⟩ (Or.inl hT) hh)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ h, |h - e| < η → h ≠ e → ∀ p, (y p).re ≠ c - δ / 2 ∧ (y p).re ≠ c + δ / 2 ∧ (y p).im ≠ h := by
    intro h hh kernel_nonzero p
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => kernel_nonzero ?_⟩
    · have := hcol _ (poly_arg_vanishes p) (by rw [hp]; exact ⟨le_rfl, by linarith⟩)
      linarith
    · have := hcol _ (poly_arg_vanishes p) (by rw [hp]; exact ⟨by linarith, le_rfl⟩)
      linarith
    · rw [← hp]
      exact height_bound_bilinear _ (poly_arg_vanishes p) (by rw [hp]; exact hh)
  have h0 : |e - η / 2 - e| < η := by
    rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h1 : |e + η / 2 - e| < η := by
    rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith
  have hasFDeriv_re_of_hasDerivAt : ∀ j, (y j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (y j).re = c :=
    fun j hj => hcol _ (poly_arg_vanishes j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))), j < i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hasFDeriv_re_of_hasDerivAt j hj.1, by simp only; linarith [hj.2]⟩)
  have h_algebraic_indep : ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) =
      insert i ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (y j).im = e
      · exact Or.inl (hinj (Complex.ext (hasFDeriv_re_of_hasDerivAt j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra independent_on_Z
        exact hji (height_bound_bilinear _ (poly_arg_vanishes j) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (involution_of_finset ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))))⁻¹ *
      involution_of_finset ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) := by
    rw [h_algebraic_indep, insert_mul hlt, inv_mul_cancel_left]
  have e_two_arg_function := locally_constant_strip cross edges Q u (hadm _ h0 (by linarith)) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ h0 (by linarith))
  have A1 := locally_constant_strip cross edges Q u (hadm _ h1 (by linarith)) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ h1 (by linarith))
  filter_upwards [e_two_arg_function, A1] with w g_at_base g1 v
  rw [hgen, map_mul, map_inv]
  convert inverse_product_preserved apply_swaps_along_list g_at_base g1 v using 4

private theorem gen_ne_one (apply_swaps_along_list : cocycle_action_axioms) {D : ℕ} (i : Fin (D + 2)) : gen i ≠ (1 : Order.involution_group (D + 2)) := by
  intro h
  have L := apply_swaps_along_list D (Fin 2) (fun _ => s(0, 1)) 0
  have h1 := (L.2.2.2.1 i).1
  rw [h, L.2.1] at h1
  simp [group_cocycle_and_valuation_axioms.rmk_dual] at h1

private theorem conjugated_gen_action_nontrivial (apply_swaps_along_list : cocycle_action_axioms) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε : Fin (D + 2) → Sym2 V} {q : Fin (D + 2)} {v w : V} (c : Order.involution_group (D + 2)) (hq : ε q = s(w, w))
    (hc : transport_vertex ε v c⁻¹ = w) : minimal_poly_product ε v (c⁻¹ * gen q * c) ≠ 1 := by
  have h_cost_bound_mul : ∀ x g h, transport_vertex ε x (g * h) = transport_vertex ε (transport_vertex ε x g) h ∧ minimal_poly_product ε x (g * h) = minimal_poly_product ε x g * minimal_poly_product ε (transport_vertex ε x g) h :=
    fun x g h => ((apply_swaps_along_list D V ε x).2.2.2.2 g).1 h
  have hw := (apply_swaps_along_list D V ε w).2.2.2.1 q
  have h_q_in_omega_set : transport_vertex ε w (gen q) = w := by rw [hw.1, hq]; simp [group_cocycle_and_valuation_axioms.rmk_dual]
  have hlq : minimal_poly_product ε w (gen q) = gen q := by rw [hw.2, hq]; simp
  have house_one_le_one_house_function_and_theta_polynomials : minimal_poly_product ε v c⁻¹ * minimal_poly_product ε w c = 1 := by
    have := (h_cost_bound_mul v c⁻¹ c).2
    rw [inv_mul_cancel, (apply_swaps_along_list D V ε v).2.2.1, hc] at this
    exact this.symm
  have hinv : minimal_poly_product ε w c = (minimal_poly_product ε v c⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right house_one_le_one_house_function_and_theta_polynomials
  intro h
  rw [(h_cost_bound_mul v _ c).2, (h_cost_bound_mul v c⁻¹ (gen q)).2, (h_cost_bound_mul v c⁻¹ (gen q)).1, hc, h_q_in_omega_set, hlq, hinv] at h
  apply gen_ne_one apply_swaps_along_list q
  have h' := congrArg (fun t => (minimal_poly_product ε v c⁻¹)⁻¹ * t * minimal_poly_product ε v c⁻¹) h
  simpa [mul_assoc] using h'

private theorem local_continuity_of_projection (edges : continuity_and_partition_conditions) (Q : extended_frame_structure k d n) (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n)
    (i : Fin n) : ∀ᶠ u' in 𝓝 u, Q.R'.π (Q.all u) (Q.all u') (Q.m u i) = Q.m u' i := by
  have cubic_diophantine_bound_for_helper_fn : Continuous Q.all := (edges k d n Q).1
  have existence_special_eigenvector : Continuous fun u' : approximation_conditions_one_point_action_gl_transform k (d + 2) n => (u'.1.2 i).1 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).fst
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [e])
  have h_eval_zero_15 : ∀ q, q ≠ Q.m u i → ∀ᶠ u' in 𝓝 u,
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    intro q hq
    have t1 := (Q.R'.of_target (Q.all u) q).comp (cubic_diophantine_bound_for_helper_fn.tendsto u)
    have t2 := existence_special_eigenvector.tendsto u
    have kernel_nonzero : Q.R'.y (Q.all u) q ≠ (u.1.2 i).1 := by
      rw [← (Q.point u i).1]
      exact fun e => hq (hinj e)
    exact (t1.prodMk_nhds t2).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show (_, _) ∈ {x : ℂ × ℂ | x.1 ≠ x.2} from kernel_nonzero))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ u' in 𝓝 u, ∀ q, q ≠ Q.m u i →
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : q = Q.m u i
    · exact Eventually.of_forall fun _ h => absurd hq h
    · exact (h_eval_zero_15 q hq).mono fun _ h _ => h
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with u' hu'
  by_contra kernel_nonzero
  have hq : (Q.R'.π (Q.all u) (Q.all u')).symm (Q.m u' i) ≠ Q.m u i := by
    intro e
    apply kernel_nonzero
    rw [← e, Equiv.apply_symm_apply]
  apply hu' _ hq
  rw [Equiv.apply_symm_apply]
  exact (Q.point u' i).1

private theorem local_constancy_of_interval_action (vertex : unique_limit_local_constancy) (edges : continuity_and_partition_conditions) (Q : extended_frame_structure k d n)
    (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) (i : Fin n) (v : Fin k) (frame_derivative_formula : right_limit_tendsto_condition Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, ∀ v', right_limit_tendsto_condition Q.S u'.1.1 (u'.1.2 i) v' →
      transport_vertex (Q.ε' u') v' (involution_of_finset {q | Q.R'.π (Q.all u) (Q.all u') (Q.m u i) < q ∧
        (Q.R'.π (Q.all u) (Q.all u'))⁻¹ q < Q.m u i}) = v := by
  have cubic_diophantine_bound_for_helper_fn : Continuous Q.all := (edges k d n Q).1
  set p := Q.m u i with hp
  set y := Q.R'.y (Q.all u) with hy
  set T := (u.1.2 i).1 with hT
  have hyp : y p = T := (Q.point u i).1
  have hinj : Function.Injective y := fun q q' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  have hV := (vertex k (d + 2) Q.S u.1.1 Q.pos (u.1.2 i) (u.2.2.1 i)).2 v frame_derivative_formula
  have hright : ∀ᶠ b in 𝓝[>] T.re, ∀ q, T.re < (y q).re → b < (y q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T.re < (y q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b, ⟨le_valuation_subring, commutator_in_r⟩, h_t_upper⟩ := ((hV.and hright).and self_mem_nhdsWithin).exists
  have h_t_upper : T.re < b := h_t_upper
  have hf : Continuous fun u' : approximation_conditions_one_point_action_gl_transform k (d + 2) n => (u'.1.1, u'.1.2 i) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  have bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo := (hf.tendsto u).eventually le_valuation_subring
  have ht : ∀ q, Tendsto (fun u' : approximation_conditions_one_point_action_gl_transform k (d + 2) n => Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)) (𝓝 u)
      (𝓝 (y q)) := fun q => (Q.R'.of_target (Q.all u) q).comp (cubic_diophantine_bound_for_helper_fn.tendsto u)
  have hasFDeriv_re_of_hasDerivAt : ∀ q, Tendsto (fun u' : approximation_conditions_one_point_action_gl_transform k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re)
      (𝓝 u) (𝓝 (y q).re) := fun q => (Complex.continuous_re.tendsto _).comp (ht q)
  have hasFDeriv_im_of_hasDerivAt : ∀ q, Tendsto (fun u' : approximation_conditions_one_point_action_gl_transform k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im)
      (𝓝 u) (𝓝 (y q).im) := fun q => (Complex.continuous_im.tendsto _).comp (ht q)
  have weighted_finsupp_sum_def : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).re < (y q').re →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).re := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).re < (y q').re
    · exact ((hasFDeriv_re_of_hasDerivAt q).eventually_lt (hasFDeriv_re_of_hasDerivAt q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have E2 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).im < (y q').im →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).im := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).im < (y q').im
    · exact ((hasFDeriv_im_of_hasDerivAt q).eventually_lt (hasFDeriv_im_of_hasDerivAt q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have lie_adjugation_intertwining : ∀ᶠ u' in 𝓝 u, ∀ q, ((y q).re < b → (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re < b) ∧
      (b < (y q).re → b < (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re) := by
    refine eventually_all.2 fun q => Eventually.and ?_ ?_
    · by_cases h : (y q).re < b
      · exact ((hasFDeriv_re_of_hasDerivAt q).eventually (eventually_lt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : b < (y q).re
      · exact ((hasFDeriv_re_of_hasDerivAt q).eventually (eventually_gt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [local_continuity_of_projection edges Q u i, weighted_finsupp_sum_def, E2, lie_adjugation_intertwining, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo] with u' h0 h1 h2 h3 hw v' hv'
  set π := Q.R'.π (Q.all u) (Q.all u') with hπ
  set y' := Q.R'.y (Q.all u') with hy'
  set T' := (u'.1.2 i).1 with hT'
  have hyp' : y' (π p) = T' := by rw [h0]; exact (Q.point u' i).1
  have hB := hw (u'.2.2.1 i) v' hv'
  have eventually_eval_fixes : ∀ᶠ b' in 𝓝[>] T'.re, ∀ q, T'.re < (y' q).re → b' < (y' q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T'.re < (y' q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b', ⟨⟨hadm, hM⟩, h_bound_42⟩, chebyshev_root_deriv⟩ := ((hB.and eventually_eval_fixes).and self_mem_nhdsWithin).exists
  have chebyshev_root_deriv : T'.re < b' := chebyshev_root_deriv
  have key := ((edges k d n Q).2 u').2.2 b' b T'.im v' hadm
  refine Eq.trans ?_ (key.symm.trans hM)
  congr 2
  ext q
  obtain ⟨q0, rfl⟩ := π.surjective q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  rw [show π⁻¹ (π q0) = q0 from by simp, ← hy']
  have h_lex_order : ∀ a c, a < c ↔ toLex ((y a).re, (y a).im) < toLex ((y c).re, (y c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u)).lt_iff_lt).symm
  have h_lex_order_2 : ∀ a c, a < c ↔ toLex ((y' a).re, (y' a).im) < toLex ((y' c).re, (y' c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u')).lt_iff_lt).symm
  rw [h_lex_order_2 (π p), h_lex_order q0 p, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, hyp', hyp]
  simp only
  have a1 := h1 q0 p
  have a2 := h1 p q0
  have a3 := h2 q0 p
  have a_le_t_minus_invR_times_J_with_Q := h2 p q0
  have ackermann_bound_by_A := h3 q0
  rw [hyp', hyp] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  rcases lt_trichotomy (y q0).re T.re with hr | hr | hr
  · have := a1 hr
    constructor
    · rintro ⟨h | h, _⟩ <;> [linarith; linarith [h.1]]
    · rintro ⟨⟨hb1, _⟩, _⟩
      linarith
  · rcases lt_trichotomy (y q0).im T.im with hi | hi | hi
    · have hA := a3 hi
      have prod_in_weight_submodule := ackermann_bound_by_A.1 (by linarith)
      constructor
      · rintro ⟨h | h, _⟩
        · exact ⟨⟨h_bound_42 _ h, prod_in_weight_submodule⟩, hA⟩
        · linarith [h.2]
      · rintro ⟨⟨hb1, _⟩, _⟩
        exact ⟨Or.inl (by linarith), Or.inr ⟨hr, hi⟩⟩
    · have e : q0 = p := hinj (by rw [hyp]; exact Complex.ext hr hi)
      subst e
      constructor
      · rintro ⟨_, h | h⟩
        · simp [hyp] at h
        · simp [hyp] at h
      · rintro ⟨⟨hb1, _⟩, _⟩
        rw [hyp'] at hb1
        linarith
    · have hA := a_le_t_minus_invR_times_J_with_Q hi
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · linarith [h.2]
      · rintro ⟨_, h⟩
        linarith
  · have hA := ackermann_bound_by_A.2 (commutator_in_r q0 hr)
    constructor
    · rintro ⟨_, h | h⟩
      · linarith
      · linarith [h.1]
    · rintro ⟨⟨_, hb2⟩, _⟩
      linarith

private theorem local_nontriviality_of_gen_edge_action (apply_swaps_along_list : cocycle_action_axioms) (vertex : unique_limit_local_constancy) (edges : continuity_and_partition_conditions)
    (Q : extended_frame_structure k d n) (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) (i : Fin n) (v : Fin k) (frame_derivative_formula : right_limit_tendsto_condition Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, minimal_poly_product (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen (Q.m u i))) ≠ 1 := by
  filter_upwards [local_continuity_of_projection edges Q u i, local_constancy_of_interval_action vertex edges Q u i v frame_derivative_formula]
    with u' hπ hab
  obtain ⟨v', hv', he⟩ := (Q.point u' i).2
  rw [Q.R'.lift (Q.all u) (Q.all u') (Q.m u i)]
  refine conjugated_gen_action_nontrivial apply_swaps_along_list _ (w := v') (by rw [hπ]; exact he) ?_
  have L := apply_swaps_along_list (d + n) (Fin k) (Q.ε' u') v'
  rw [← hab v' hv', ← ((L.2.2.2.2 _).1 _).1, mul_inv_cancel, L.2.1]

private theorem epsilon_locally_related (forall_transfer : composite_algebraic_properties_structure) (type_instance_cocycle_weight_difference_3 : cocycle_weight_difference.reduced_hypotheses_structure) (vertex : unique_limit_local_constancy)
    (edges : continuity_and_partition_conditions) (Q : extended_frame_structure k d n) (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) :
    ∀ᶠ u' in 𝓝 u, perm_preserves_agreement_sets (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u') := by
  have apply_swaps_along_list := forall_transfer.valuation_subring_conditions_hold.apply_swaps_along_list
  have h_offset_bound : ∀ᶠ u' in 𝓝 u, ∀ i v, transport_vertex (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) =
      transport_vertex (Q.ε' u) v (gen i) :=
    eventually_all.2 fun i => locally_constant_gen apply_swaps_along_list forall_transfer.gram_fibre_conditions forall_transfer.mobius_height edges Q u i
  have h_iterate_succ : ∀ᶠ u' in 𝓝 u, ∀ p, (Q.ε' u p).IsDiag → ∀ v ∈ Q.ε' u p,
      minimal_poly_product (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen p)) ≠ 1 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p ∈ range (Q.m u)
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨v0, cons_le_sum_pairs, he⟩ := (Q.point u i).2
      filter_upwards [local_nontriviality_of_gen_edge_action apply_swaps_along_list vertex edges Q u i v0 cons_le_sum_pairs] with u' hu' _ v frame_derivative_formula
      rw [he, Sym2.mem_iff, or_self] at frame_derivative_formula
      rw [frame_derivative_formula]
      exact hu'
    · refine Eventually.of_forall fun _ hd => absurd ((Q.cover u p).1 fun hj => ?_) hp
      obtain ⟨i, rfl⟩ := hj
      rw [((Q.extend u).1 i).1] at hd
      exact ((Q.extend u).1 i).2 hd
  filter_upwards [h_offset_bound, h_iterate_succ] with u' h1 h2
  refine type_instance_cocycle_weight_difference_3.conj_invariance (d + n) (Fin k) (Q.ε' u) _ _ (Q.ε' u') (Q.R'.lift _ _) (fun v i => ?_) h2
  rw [h1 i v, ((apply_swaps_along_list (d + n) (Fin k) (Q.ε' u) v).2.2.2.1 i).1]

private theorem monodromy_triviality (carry : isomorphism_relation_axioms) (Q : extended_frame_structure k d n)
    (of_target : ∀ u, ∀ᶠ u' in 𝓝 u, perm_preserves_agreement_sets (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u'))
    (x : ℝ → approximation_conditions_one_point_action_gl_transform k (d + 2) n) (φ : MulAut (Order.involution_group (d + n + 2))) (hx : Continuous x)
    (hφ : monodromy_around_circle Q.R'.K (Q.all ∘ x) φ) : perm_preserves_agreement_sets φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi))) := by
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero, hf2⟩ := hφ
  have L := carry (d + n) (Fin k)
  have valuation_inequality_via_constant_substitution : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R'.K (Q.all (x θ)) (Q.all (x θ')) * f θ ∧
      perm_preserves_agreement_sets (Q.R'.K (Q.all (x θ)) (Q.all (x θ'))) (Q.ε' (x θ)) (Q.ε' (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (of_target (x θ)))
  set A := {θ : ℝ | perm_preserves_agreement_sets (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} with hA
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [valuation_inequality_via_constant_substitution θ] with θ' ⟨h1, h2⟩
    show perm_preserves_agreement_sets _ _ _
    rw [h1]
    exact ((L _).2.1 _ _ hθ).2.1 _ _ h2
  have hclosed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [valuation_inequality_via_constant_substitution θ] with θ' ⟨h1, h2⟩ h_theta_2
    apply hθ
    have h3 := ((L _).2.1 _ _ h2).1
    have h4 := ((L _).2.1 _ _ h_theta_2).2.1 _ _ h3
    show perm_preserves_agreement_sets _ _ _
    rwa [h1, inv_mul_cancel_left] at h4)
  have h0 : (0 : ℝ) ∈ A := by
    show perm_preserves_agreement_sets _ _ _
    rw [rational_in_zmultiples_implies_zero]
    exact (L _).1
  have h2π : 2 * Real.pi ∈ A := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).symm ▸ mem_univ _
  rw [← hf2]
  exact h2π

theorem cond_a_f_d_g_implies_h_result : cond_a_f_d_g_implies_h := by
  intro forall_transfer type_instance_cocycle_weight_difference_3 vertex edges k d n Q
  have of_target := fun u => epsilon_locally_related forall_transfer type_instance_cocycle_weight_difference_3 vertex edges Q u
  exact ⟨of_target, monodromy_triviality forall_transfer.valuation_subring_conditions_hold.carry Q of_target⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
