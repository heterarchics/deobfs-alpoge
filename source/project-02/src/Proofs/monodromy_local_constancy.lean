import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

private theorem finite_set_min_gap {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs eval2_homogeneous_scaling_compatible_embedding_lifting => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, eval2_homogeneous_scaling_compatible_embedding_lifting⟩

private theorem insert_mul {d : ℕ} {P : Finset (Fin d)} {i : Fin d} (hP : ∀ j ∈ P, j < i) :
    involution_of_finset (insert i P) = involution_of_finset P * gen i := by
  have key : ∀ l : List (Fin d), l.Pairwise (· < ·) → i ∈ l →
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
  rw [key _ (List.pairwise_lt_finRange d) (List.mem_finRange i)]
  simp

private theorem inverse_product_preserved (apply_swaps_along_list : cocycle_action_axioms) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (d + 2) → Sym2 V} {g g' h h' : Order.involution_group (d + 2)} (hg : ∀ v, transport_vertex ε' v g' = transport_vertex ε v g)
    (hh : ∀ v, transport_vertex ε' v h' = transport_vertex ε v h) (v : V) : transport_vertex ε' v (g'⁻¹ * h') = transport_vertex ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (d + 2) → Sym2 V) w g h, transport_vertex e w (g * h) = transport_vertex e (transport_vertex e w g) h :=
    fun e w g h => (((apply_swaps_along_list d V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (d + 2) → Sym2 V) w, transport_vertex e w 1 = w := fun e w => (apply_swaps_along_list d V e w).2.1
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

private theorem locally_constant_strip (cross : frame_multiplicativity_continuity) {k d : ℕ} (Q : main_prop_structure k (d + 2))
    (u : good_function_structure_probabilistic_independence_bounds k (d + 2)) {a b h : ℝ} (hadm : ext_is_good u.1 a b h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, transport_vertex (Q.ε u') v (Q.R.K u.valid_frame_to_embedding u'.valid_frame_to_embedding
      (involution_of_finset (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))) =
      transport_vertex (Q.ε u) v (involution_of_finset (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  set box : Set ℂ := {T | T.re ∈ Ioo a b ∧ T.im < h} with height_product_bound_height_invariance_and_dependence
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P := Q.R.at u box with hP
  have h_box_iff : ∀ (w : good_function_structure_probabilistic_independence_bounds k (d + 2)) j, j ∈ Q.R.at w box ↔ Q.R.y w.valid_frame_to_embedding j ∈ box := by
    intro w j
    simp [braid_monodromy_data.at]
  have ht_result : ∀ j, ¬(u.1.F (Q.R.y u.valid_frame_to_embedding j)).Separable := (Q.edges u).2.1
  have hoff : ∀ j, Q.R.y u.valid_frame_to_embedding j ∉ box → Q.R.y u.valid_frame_to_embedding j ∈ out := by
    intro j hj
    set T := Q.R.y u.valid_frame_to_embedding j with hT
    have last_component_5 : T.re ≠ a := by
      intro he
      apply ht_result j
      have hr : (u.1.F ⟨a, T.im⟩).Separable := (hadm.2.1 T.im).1
      rwa [show (⟨a, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    have h_t_upper : T.re ≠ b := by
      intro he
      apply ht_result j
      have hr : (u.1.F ⟨b, T.im⟩).Separable := (hadm.2.1 T.im).2
      rwa [show (⟨b, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    simp only [height_product_bound_height_invariance_and_dependence, hout, mem_ofPred_eq, mem_union, mem_Ioo, not_and, not_lt] at hj ⊢
    by_cases h1 : T.re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < T.re
    · exact Or.inl (Or.inr h2)
    have opaque_X_property_from_group_data : a < T.re ∧ T.re < b := ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm last_component_5),
      lt_of_le_of_ne (not_lt.1 h2) h_t_upper⟩
    have height_product_bound : T.im ≠ h := by
      intro he
      apply ht_result j
      have hr : (u.1.F ⟨T.re, h⟩).Separable := hadm.2.2 T.re ⟨opaque_X_property_from_group_data.1.le, opaque_X_property_from_group_data.2.le⟩
      rwa [show (⟨T.re, h⟩ : ℂ) = T from Complex.ext rfl he.symm] at hr
    exact Or.inr (lt_of_le_of_ne (hj opaque_X_property_from_group_data) (Ne.symm height_product_bound))
  have hdisj : ∀ T ∈ out, T ∉ box := by
    intro T hT hT'
    simp only [height_product_bound_height_invariance_and_dependence, hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have hbo : IsOpen box :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have h_support_finite_13 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have h_valuation_prop_3 : Continuous fun w : good_function_structure_probabilistic_independence_bounds k (d + 2) => w.valid_frame_to_embedding :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have ht : ∀ p, Tendsto (fun w : good_function_structure_probabilistic_independence_bounds k (d + 2) => Q.R.y w.valid_frame_to_embedding (Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding p)) (𝓝 u)
      (𝓝 (Q.R.y u.valid_frame_to_embedding p)) := fun p => (Q.R.of_target u.valid_frame_to_embedding p).comp (h_valuation_prop_3.tendsto u)
  have weighted_finsupp_sum_def : ∀ᶠ w in 𝓝 u, ∀ p, (Q.R.y u.valid_frame_to_embedding p ∈ box → Q.R.y w.valid_frame_to_embedding (Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding p) ∈ box) ∧
      (Q.R.y u.valid_frame_to_embedding p ∈ out → Q.R.y w.valid_frame_to_embedding (Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : Q.R.y u.valid_frame_to_embedding p ∈ box
      · exact ((ht p).eventually_mem (hbo.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : Q.R.y u.valid_frame_to_embedding p ∈ out
      · exact ((ht p).eventually_mem (h_support_finite_13.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R.y u.valid_frame_to_embedding q).re < (Q.R.y u.valid_frame_to_embedding p).re →
      (Q.R.y w.valid_frame_to_embedding (Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding q)).re < (Q.R.y w.valid_frame_to_embedding (Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R.y u.valid_frame_to_embedding q).re < (Q.R.y u.valid_frame_to_embedding p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have lie_adjugation_intertwining := (continuous_subtype_val.tendsto u).eventually
    ((cross k (d + 2) Q.S u.1 a b h Q.pos hadm).2.2)
  filter_upwards [weighted_finsupp_sum_def, E2, lie_adjugation_intertwining] with w h1 h2 h3 v
  have hat : Q.R.at w box = P.map (Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding).toEmbedding := by
    ext j
    rw [h_box_iff, Finset.mem_map_equiv, hP, h_box_iff]
    have hj : j = Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding ((Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding).symm j) := (Equiv.apply_symm_apply _ j).symm
    constructor
    · intro hw
      by_contra hp
      have ideal_exclusion_hypothesis := (h1 _).2 (hoff _ hp)
      rw [← hj] at ideal_exclusion_hypothesis
      exact hdisj _ ideal_exclusion_hypothesis hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have ideal_restriction_norm_bound : Q.R.K u.valid_frame_to_embedding w.valid_frame_to_embedding (involution_of_finset P) =
      involution_of_finset (P.map (Q.R.π u.valid_frame_to_embedding w.valid_frame_to_embedding).toEmbedding) := by
    refine Q.R.low _ _ P fun p hp q hq hqp => (Q.R.sorted w.valid_frame_to_embedding).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have h_left_kernel_6 := (Q.R.sorted u.valid_frame_to_embedding).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 h_left_kernel_6 with hasFDeriv_re_of_hasDerivAt | ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩
    · exact hasFDeriv_re_of_hasDerivAt
    · exfalso
      apply hq
      rw [hP, h_box_iff] at hp ⊢
      simp only [height_product_bound_height_invariance_and_dependence, mem_ofPred_eq] at hp ⊢
      simp only at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
      exact ⟨hasFDeriv_re_of_hasDerivAt ▸ hp.1, lt_trans hasFDeriv_im_of_hasDerivAt hp.2⟩
  calc transport_vertex (Q.ε w) v (Q.R.K u.valid_frame_to_embedding w.valid_frame_to_embedding (involution_of_finset P))
      = transport_vertex (Q.ε w) v (involution_of_finset (Q.R.at w box)) := by rw [ideal_restriction_norm_bound, hat]
    _ = Q.S.M w.1 a b h v := ((Q.edges w).2.2 a b h v h3.1).symm
    _ = Q.S.M u.1 a b h v := by rw [h3.2]
    _ = transport_vertex (Q.ε u) v (involution_of_finset P) := (Q.edges u).2.2 a b h v hadm

private theorem locally_constant_gen (path : valuation_subring_conditions) (half_module : gram_and_fibre_conditions) (cross : frame_multiplicativity_continuity)
    {k d : ℕ} (Q : main_prop_structure k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2)) (i : Fin (d + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, transport_vertex (Q.ε u') v (Q.R.K u.valid_frame_to_embedding u'.valid_frame_to_embedding (gen i)) = transport_vertex (Q.ε u) v (gen i) := by
  have morphism_evaluation_at_points : {T : ℂ | ¬(u.1.F T).Separable}.Finite := ((half_module k (d + 2) Q.pos).2.2 u.1).2.1
  have poly_arg_vanishes : ∀ j, ¬(u.1.F (Q.R.y u.valid_frame_to_embedding j)).Separable := (Q.edges u).2.1
  have hinj : Function.Injective (Q.R.y u.valid_frame_to_embedding) := fun j j' e =>
    (Q.R.sorted u.valid_frame_to_embedding).injective (by simp only [e])
  have mem : ∀ (O : Set ℂ) j, j ∈ Q.R.at u O ↔ Q.R.y u.valid_frame_to_embedding j ∈ O := by
    intro O j
    simp [braid_monodromy_data.at]
  set c := (Q.R.y u.valid_frame_to_embedding i).re with hc
  set e := (Q.R.y u.valid_frame_to_embedding i).im with he
  obtain ⟨δ, hδ, sieve_nonzero_cond⟩ := finite_set_min_gap (morphism_evaluation_at_points.image Complex.re) c
  obtain ⟨η, hη, h_min_gap⟩ := finite_set_min_gap (morphism_evaluation_at_points.image Complex.im) e
  have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra kernel_nonzero
    have h1 := sieve_nonzero_cond T.re ⟨T, hT, rfl⟩ kernel_nonzero
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → ext_is_good u.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh kernel_nonzero
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ hT ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ hT ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      have := h_min_gap h ⟨⟨x, h⟩, hT, rfl⟩ kernel_nonzero
      linarith
  have e_two_arg_function := hadm (e - η / 2) (by rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have A1 := hadm (e + η / 2) (by rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have hasFDeriv_re_of_hasDerivAt : ∀ j, (Q.R.y u.valid_frame_to_embedding j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (Q.R.y u.valid_frame_to_embedding j).re = c :=
    fun j hj => hcol _ (poly_arg_vanishes j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}, j < i := by
    intro j hj
    rw [mem] at hj
    apply (Q.R.sorted u.valid_frame_to_embedding).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hasFDeriv_re_of_hasDerivAt j hj.1, by simp only; linarith [hj.2]⟩)
  have h_algebraic_indep : Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2} =
      insert i (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}) := by
    ext j
    rw [Finset.mem_insert, mem, mem]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (Q.R.y u.valid_frame_to_embedding j).im = e
      · exact Or.inl (hinj (Complex.ext (hasFDeriv_re_of_hasDerivAt j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra independent_on_Z
        have h1 := h_min_gap _ ⟨_, poly_arg_vanishes j, rfl⟩ hji
        have h2 : |(Q.R.y u.valid_frame_to_embedding j).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (involution_of_finset (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}))⁻¹ *
      involution_of_finset (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2}) := by
    rw [h_algebraic_indep, insert_mul hlt, inv_mul_cancel_left]
  filter_upwards [locally_constant_strip cross Q u e_two_arg_function, locally_constant_strip cross Q u A1] with w h0 h1 v
  rw [hgen, map_mul, map_inv]
  exact inverse_product_preserved path.apply_swaps_along_list h0 h1 v

private theorem epsilon_locally_related (path : valuation_subring_conditions) (half_module : gram_and_fibre_conditions) (cross : frame_multiplicativity_continuity)
    {k d : ℕ} (Q : main_prop_structure k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2)) :
    ∀ᶠ u' in 𝓝 u, perm_preserves_agreement_sets (Q.R.K u.valid_frame_to_embedding u'.valid_frame_to_embedding) (Q.ε u) (Q.ε u') := by
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ u' in 𝓝 u, ∀ i v, transport_vertex (Q.ε u') v (Q.R.K u.valid_frame_to_embedding u'.valid_frame_to_embedding (gen i)) =
      transport_vertex (Q.ε u) v (gen i) := eventually_all.2 fun i => locally_constant_gen path half_module cross Q u i
  filter_upwards [cubic_diophantine_bound_for_helper_fn] with u' hu'
  refine path.lift d (Fin k) (Q.ε u) _ _ _ (Q.R.lift _ _) (Q.edges u).1.1 fun v i => ?_
  rw [hu' i v, ((path.apply_swaps_along_list d (Fin k) (Q.ε u) v).2.2.2.1 i).1]

private theorem monodromy_triviality (carry : isomorphism_relation_axioms) {k d : ℕ} (Q : main_prop_structure k (d + 2))
    (of_target : ∀ u, ∀ᶠ u' in 𝓝 u, perm_preserves_agreement_sets (Q.R.K u.valid_frame_to_embedding u'.valid_frame_to_embedding) (Q.ε u) (Q.ε u'))
    (x : ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2)) (φ : MulAut (Order.involution_group (d + 2))) (hx : Continuous x)
    (hφ : monodromy_around_circle Q.R.K (fun θ => (x θ).valid_frame_to_embedding) φ) : perm_preserves_agreement_sets φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi))) := by
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero, hf2⟩ := hφ
  have L := carry d (Fin k)
  have valuation_inequality_via_constant_substitution : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R.K (x θ).valid_frame_to_embedding (x θ').valid_frame_to_embedding * f θ ∧
      perm_preserves_agreement_sets (Q.R.K (x θ).valid_frame_to_embedding (x θ').valid_frame_to_embedding) (Q.ε (x θ)) (Q.ε (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (of_target (x θ)))
  set A := {θ : ℝ | perm_preserves_agreement_sets (f θ) (Q.ε (x 0)) (Q.ε (x θ))} with hA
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

theorem implication_chain_prop_b_holds : prop_b_implication_chain_root_continuation_monodromy := by
  intro path half_module cross k d Q
  exact ⟨epsilon_locally_related path half_module cross Q,
    monodromy_triviality path.carry Q (epsilon_locally_related path half_module cross Q)⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
