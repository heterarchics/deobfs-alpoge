import Proofs.manifold_chart_structure

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory Asymptotics
open scoped ContDiff ComplexOrder InnerProductSpace

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

namespace quadratic_form_bounds_and_norm_estimates

theorem sq_le_sq_imp_le_quadratic_form_bounds_and_norm_estimates {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  have hc' : b < a := not_le.1 hc
  nlinarith

theorem sq_bound_via_cubic {C a b w : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (h : a ≤ C * b) (hw : C⁻¹ ≤ w) : a ^ 2 ≤ C ^ 3 * (w * b ^ 2) := by
  have h1 : a ^ 2 ≤ (C * b) ^ 2 := pow_le_pow_left₀ ha h 2
  have h2 : (C * b) ^ 2 = C ^ 3 * (C⁻¹ * b ^ 2) := by field_simp
  have h3 : C⁻¹ * b ^ 2 ≤ w * b ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))

theorem sq_bound_via_cubic_dual {C a b w : ℝ} (hC : 0 < C) (hb : 0 ≤ b) (h : b ≤ C * a) (hw : w ≤ C) : w * b ^ 2 ≤ C ^ 3 * a ^ 2 := by
  have h1 : b ^ 2 ≤ (C * a) ^ 2 := pow_le_pow_left₀ hb h 2
  have h2 : C * (C * a) ^ 2 = C ^ 3 * a ^ 2 := by ring
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_left h1 hC.le).trans h2.le)

theorem integral_re_commutes {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (h : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := Complex.reCLM.integral_comp_comm h

theorem bool_generator {M B : Type} [TopologicalSpace M] [CompactSpace M] {l : Filter B} {P : M → B → Prop}
    (h : ∀ x, ∀ᶠ q in 𝓝 x ×ˢ l, P q.1 q.2) : ∀ᶠ t in l, ∀ x, P x t := by
  have key : ∀ᶠ t in l, ∀ x ∈ (Set.univ : Set M), P x t := by
    refine isCompact_univ.induction_on (p := fun S : Set M => ∀ᶠ t in l, ∀ x ∈ S, P x t) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t x hx => hx.elim
    · intro S T hST hT
      exact hT.mono fun t ht x hx => ht x (hST hx)
    · intro S T hS hT
      filter_upwards [hS, hT] with t h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)
    · intro x _
      obtain ⟨U, hU, W, hW, hs⟩ := mem_prod_iff.1 (h x)
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ?_⟩
      filter_upwards [hW] with t ht y hy
      exact hs (Set.mk_mem_prod hy ht)
  exact key.mono fun t ht x => ht x (Set.mem_univ x)

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem cont_diff_apply {a : E n → V →L[ℂ] V} {u : E n → V} {y : E n} (ha : ContDiffAt ℝ ∞ a y)
    (hu : ContDiffAt ℝ ∞ u y) : ContDiffAt ℝ ∞ (fun z => a z (u z)) y := by
  have h0 : ContDiff ℂ ∞ fun p : (V →L[ℂ] V) × V => p.1 p.2 := contDiff_fst.clm_apply contDiff_snd
  exact (h0.restrict_scalars ℝ).contDiffAt.comp y (ha.prodMk hu)

variable [FiniteDimensional ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n}

theorem sigma_rep_preserves_invariant_property (d1 : smooth_and_lifting_property) (d2 : rep_bundle_conditions) (d3 : endomorphism_bundle_conditions) {u : Z.M → V} (hu : locally_smooth_on_charts (G.rep u)) :
    locally_smooth_on_charts (G.rep fun x => G.σ (Z.g x) (u x)) := by
  obtain ⟨-, h2, h3, -⟩ := d2 n V G Z
  obtain ⟨-, t2, -, symplectic_action_implies_matrix_en, -⟩ := d3 n V G Z
  refine h2 _ fun x => ?_
  have hc : smooth_chart_with_positive_determinant (chartAt (E n) x) := ((d1 n Z).1 _ (Z.c_prime_is_valid x)).1
  refine ⟨chartAt (E n) x, hc, mem_chart_source _ x, ?_⟩
  have hx := mem_chart_target (E n) x
  have ha : locally_smooth_on_charts (G.bundle_endomorphism_rep fun x : Z.M => G.σ (Z.g x)) := symplectic_action_implies_matrix_en _ (by simp)
  have h := cont_diff_apply (((t2 _ hc _ hx).1 _).1 ha) ((h3 u hu).2 _ hc _ hx).1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) x).open_target.mem_nhds hx] with y hy
  exact ((t2 _ hc y hy).1 (fun x : Z.M => G.σ (Z.g x))).2.1 u

theorem det_scalar_real_part_multiplicative (l : base_hypotheses_spectral_sl2_analytic_3) (x : Z.M) (w : ℂ) : (w / (Z.g x).det).re = w.re / (Z.g x).det.re := by
  obtain ⟨-, h2, -⟩ := (l.germ_at_zero n).2.1 _ (Z.pos x)
  conv_lhs => rw [h2, div_ofReal_re]

theorem rep_norm_squared (l : base_hypotheses_spectral_sl2_analytic_3) (u : Z.M → V) (x : Z.M) :
    hermitian_norm G Z u x ^ 2 = (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re := by
  refine Real.sq_sqrt ?_
  rw [det_scalar_real_part_multiplicative l]
  refine div_nonneg ?_ ((l.germ_at_zero n).2.1 _ (Z.pos x)).1.le
  by_cases h : u x = 0
  · simp [h]
  · exact ((l.dvr_uniformizer_order n V G _ (Z.pos x)).2.2.1 _ h).le

theorem quadratic_form_chart_expansion (l : base_hypotheses_spectral_sl2_analytic_3) (u : Z.M → V) (c : refined_local_solution_data n Z.M) (y : E n) :
    (G.q (G.rep u c y) (G.rep (fun x => G.σ (Z.g x) (u x)) c y)).re =
      (toP c y).det * (Z.g (c.symm y)).det.re * hermitian_norm G Z u (c.symm y) ^ 2 := by
  have h1 := ((l.germ_at_zero n).2.1 _ (Z.pos (c.symm y))).1.ne'
  have h3 : G.q (G.rep u c y) (G.rep (fun x => G.σ (Z.g x) (u x)) c y) =
      (((toP c y).det : ℝ) : ℂ) * G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y))) :=
    (l.G2 n V G).2.2.2.2.1 (toP c y) (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))
  rw [rep_norm_squared l, h3, re_ofReal_mul, det_scalar_real_part_multiplicative l]
  field_simp

omit [FiniteDimensional ℂ V] in
theorem sup_det_nonneg (u : Z.M → V) (x : Z.M) : 0 ≤ hermitian_norm G Z u x := Real.sqrt_nonneg _

theorem implies_loc (derivation_six_is_zero : regularity_conditions) (c : refined_local_solution_data n Z.M) (x : Z.M) (hc : smooth_chart_with_positive_determinant c) (hx : x ∈ c.source) :
    ∃ C > (0 : ℝ), ∀ᶠ x' in 𝓝 x, ∀ u : Z.M → V,
      ‖G.rep u c (c x')‖ ≤ C * hermitian_norm G Z u x' ∧ hermitian_norm G Z u x' ≤ C * ‖G.rep u c (c x')‖ := by
  obtain ⟨A, hA, hs, hK⟩ := local_compact_nhds (c.open_target.mem_nhds (c.map_source hx))
  obtain ⟨C, hC, hb⟩ := (derivation_six_is_zero n V G Z).2 c A hc hK hs
  refine ⟨C, hC, ?_⟩
  filter_upwards [(c.continuousAt hx).preimage_mem_nhds hA, c.open_source.mem_nhds hx] with x' h1 h2 u
  have := (hb _ h1).1 u
  rwa [c.left_inv h2] at this

section
variable (l : base_hypotheses_spectral_sl2_analytic_3) (d1 : smooth_and_lifting_property) (d2 : rep_bundle_conditions) (d3 : endomorphism_bundle_conditions) (derivation_six_is_zero : regularity_conditions) (K : cone_data_transcendence_cone_existence G Z)
include l d1 d2 d3 derivation_six_is_zero

theorem product_span_rank_bounds (s : K.S) : Continuous (hermitian_norm G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ := by
  haveI := K.atom_2.1
  have hu : locally_smooth_on_charts (G.rep (K.ι s)) := (K.range _).1 ⟨s, rfl⟩
  have hF := ((derivation_six_is_zero n V G Z).1 _ _ hu (sigma_rep_preserves_invariant_property d1 d2 d3 hu)).1
  refine ⟨Real.continuous_sqrt.comp (Complex.continuous_re.comp hF), ?_⟩
  have residue_field_alg_inst : Integrable (fun x => G.q (K.ι s x) (G.σ (Z.g x) (K.ι s x)) / (Z.g x).det) K.μ :=
    integrableOn_univ.1 (hF.continuousOn.integrableOn_compact isCompact_univ)
  simp only [rep_norm_squared l]
  rw [integral_re_commutes residue_field_alg_inst, ← K.inner s s]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) s).symm

theorem quadratic_form_squared_integrable (s : K.S) : Integrable (fun x => hermitian_norm G Z (K.ι s) x ^ 2) K.μ := by
  haveI := K.atom_2.1
  exact integrableOn_univ.1 (((product_span_rank_bounds l d1 d2 d3 derivation_six_is_zero K s).1.pow 2).continuousOn.integrableOn_compact isCompact_univ)

theorem basic_bounds (s s' : K.S) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, hermitian_norm G Z (K.ι s') x ≤ ε * hermitian_norm G Z (K.ι s) x) :
    ‖s'‖ ≤ ε * ‖s‖ := by
  refine sq_le_sq_imp_le_quadratic_form_bounds_and_norm_estimates (by positivity) ?_
  rw [mul_pow, (product_span_rank_bounds l d1 d2 d3 derivation_six_is_zero K s).2, (product_span_rank_bounds l d1 d2 d3 derivation_six_is_zero K s').2, ← integral_const_mul]
  refine integral_mono (quadratic_form_squared_integrable l d1 d2 d3 derivation_six_is_zero K s') ((quadratic_form_squared_integrable l d1 d2 d3 derivation_six_is_zero K s).const_mul _) fun x => ?_
  show hermitian_norm G Z (K.ι s') x ^ 2 ≤ ε ^ 2 * hermitian_norm G Z (K.ι s) x ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sup_det_nonneg _ _) (h x) 2

theorem norm_bound_from_uniform_quadratic_bound (s : K.S) (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ x, hermitian_norm G Z (K.ι s) x ≤ δ) :
    ‖s‖ ≤ (K.μ.real Set.univ + 1) * δ := by
  haveI := K.atom_2.1
  have hm : 0 ≤ K.μ.real Set.univ := measureReal_nonneg
  refine sq_le_sq_imp_le_quadratic_form_bounds_and_norm_estimates (by positivity) ?_
  have h1 : ∫ x, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ ≤ ∫ _x, δ ^ 2 ∂K.μ :=
    integral_mono (quadratic_form_squared_integrable l d1 d2 d3 derivation_six_is_zero K s) (integrable_const _) fun x => pow_le_pow_left₀ (sup_det_nonneg _ _) (h x) 2
  rw [integral_const, smul_eq_mul] at h1
  rw [(product_span_rank_bounds l d1 d2 d3 derivation_six_is_zero K s).2, mul_pow]
  exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem compact_integral_equivalence (c : refined_local_solution_data n Z.M) (A : Set (E n)) (hc : smooth_chart_with_positive_determinant c) (hA : IsCompact A) (hs : A ⊆ c.target) :
    ∃ D ≥ (0 : ℝ), ∀ s : K.S,
      ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ D * ∫ x in c.symm '' A, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ ∧
      ∫ x in c.symm '' A, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ ≤ D * ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 := by
  obtain ⟨p1, p2⟩ := derivation_six_is_zero n V G Z
  obtain ⟨C, hC, hb⟩ := p2 c A hc hA hs
  refine ⟨C ^ 3, by positivity, fun s => ?_⟩
  haveI := K.atom_2.1
  have hu : locally_smooth_on_charts (G.rep (K.ι s)) := (K.range _).1 ⟨s, rfl⟩
  have ratio_le_sum_cross := sigma_rep_preserves_invariant_property d1 d2 d3 hu
  obtain ⟨hF, hI⟩ := p1 _ _ hu ratio_le_sum_cross
  have hA' : IsCompact (c.symm '' A) := hA.image_of_continuousOn (c.continuousOn_symm.mono hs)
  have hsub : c.symm '' A ⊆ c.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_target (hs hy)
  have h_zero_locus_prop : c '' (c.symm '' A) = A := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [c.right_inv (hs hz)]
      exact hz
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, c.right_inv (hs hy)⟩
  have e1 := hI K.μ K.atom_2 c hc _ hsub hA'.measurableSet
  rw [h_zero_locus_prop] at e1
  have curry_pair : ContinuousOn (G.rep (K.ι s) c) A := fun y hy =>
    (((d2 n V G Z).2.2.1 _ hu).2 c hc y (hs hy)).1.continuousAt.continuousWithinAt
  have embed_real_vector : ContinuousOn (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c) A := fun y hy =>
    (((d2 n V G Z).2.2.1 _ ratio_le_sum_cross).2 c hc y (hs hy)).1.continuousAt.continuousWithinAt
  have int_to_rat_coe : ContinuousOn (fun y => G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)) A :=
    (G.q.continuous.comp_continuousOn curry_pair).clm_apply embed_real_vector
  have iq : IntegrableOn (fun y => G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)) A :=
    int_to_rat_coe.integrableOn_compact hA
  have residue_field_alg_inst : IntegrableOn (fun x => G.q (K.ι s x) (G.σ (Z.g x) (K.ι s x)) / (Z.g x).det) (c.symm '' A) K.μ :=
    hF.continuousOn.integrableOn_compact hA'
  have e2 : ∫ x in c.symm '' A, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ =
      ∫ y in A, (G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)).re := by
    rw [integral_re_commutes iq, ← e1, ← integral_re_commutes residue_field_alg_inst]
    simp only [rep_norm_squared l]
  have h_integrable_3 : IntegrableOn (fun y => (G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)).re) A :=
    (Complex.continuous_re.comp_continuousOn int_to_rat_coe).integrableOn_compact hA
  have valuation_prime_not_dvd : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) A := (curry_pair.norm.pow 2).integrableOn_compact hA
  rw [e2, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_on valuation_prime_not_dvd (h_integrable_3.const_mul _) hA.measurableSet fun y hy => ?_
    obtain ⟨box_power, box_scalar_multiple, -⟩ := hb y hy
    rw [quadratic_form_chart_expansion l]
    exact sq_bound_via_cubic hC (norm_nonneg _) (box_power _).1 box_scalar_multiple
  · refine setIntegral_mono_on h_integrable_3 (valuation_prime_not_dvd.const_mul _) hA.measurableSet fun y hy => ?_
    obtain ⟨box_power, -, card_le_two_pow_threshold⟩ := hb y hy
    rw [quadratic_form_chart_expansion l]
    exact sq_bound_via_cubic_dual hC (sup_det_nonneg _ _) (box_power _).2 card_le_two_pow_threshold

theorem frame_properties (c : refined_local_solution_data n Z.M) (A : Set (E n)) (hc : smooth_chart_with_positive_determinant c) (hA : IsCompact A) (hs : A ⊆ c.target) :
    ∃ C ≥ (0 : ℝ), ∀ s : K.S, ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧
      ∀ f : E n → V, compact_support_smooth A f → K.ι s = G.ext c f → ‖s‖ ≤ C * sum_type_cardinality_bound f := by
  obtain ⟨D, hD0, hD⟩ := compact_integral_equivalence l d1 d2 d3 derivation_six_is_zero K c A hc hA hs
  have h_eval_ne_zero : 0 ≤ D := hD0
  refine ⟨D + 1, by positivity, fun s => ⟨?_, fun f hf he => ?_⟩⟩
  · have h1 : ∫ x in c.symm '' A, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ ≤ ‖s‖ ^ 2 := by
      rw [(product_span_rank_bounds l d1 d2 d3 derivation_six_is_zero K s).2]
      exact setIntegral_le_integral (quadratic_form_squared_integrable l d1 d2 d3 derivation_six_is_zero K s) (Eventually.of_forall fun x => sq_nonneg _)
    refine (hD s).1.trans ((mul_le_mul_of_nonneg_left h1 h_eval_ne_zero).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have z : ∀ x, x ∉ c.symm '' A → hermitian_norm G Z (K.ι s) x ^ 2 = 0 := by
      intro x hx
      have h0 : K.ι s x = 0 := by
        rw [he]
        unfold clifford_module_structure.ext
        by_cases hx' : x ∈ c.source
        · rw [Set.indicator_of_mem hx', hf.2.2 (c x) fun h => hx ⟨_, h, c.left_inv hx'⟩, map_zero]
        · exact Set.indicator_of_notMem hx' _
      simp [hermitian_norm, h0]
    have e1 : ‖s‖ ^ 2 = ∫ x in c.symm '' A, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ := by
      rw [(product_span_rank_bounds l d1 d2 d3 derivation_six_is_zero K s).2]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero z).symm
    have z' : ∀ y, y ∉ A → ‖f y‖ ^ 2 = 0 := fun y hy => by simp [hf.2.2 y hy]
    have e2 : ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
      refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero z')
      refine setIntegral_congr_fun hA.measurableSet fun y hy => ?_
      simp only [he, ((d2 n V G Z).2.2.2 c A f hc hs hf).2.1 y (hs hy)]
    have degree_triple : 0 ≤ ∫ y, ‖f y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
    have phi_preserves_sum_condition : sum_type_cardinality_bound f ^ 2 = ∫ y, ‖f y‖ ^ 2 := Real.sq_sqrt degree_triple
    have square_cubic_bound : 0 ≤ sum_type_cardinality_bound f := Real.sqrt_nonneg _
    refine sq_le_sq_imp_le_quadratic_form_bounds_and_norm_estimates (by positivity) ?_
    rw [mul_pow, phi_preserves_sum_condition, e1]
    refine (hD s).2.trans ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) degree_triple

theorem partition_of_unity_norm_bound (m : ℕ) (c : Fin m → refined_local_solution_data n Z.M) (A : Fin m → Set (E n))
    (h : ∀ j, smooth_chart_with_positive_determinant (c j) ∧ IsCompact (A j) ∧ A j ⊆ (c j).target) (hcov : ∀ x, ∃ j, x ∈ (c j).source ∧ c j x ∈ A j) :
    ∃ C : ℝ, ∀ s : K.S, ‖s‖ ^ 2 ≤ C * ∑ j, ∫ y in A j, ‖G.rep (K.ι s) (c j) y‖ ^ 2 := by
  choose D hD0 hD using fun j => compact_integral_equivalence l d1 d2 d3 derivation_six_is_zero K (c j) (A j) (h j).1 (h j).2.1 (h j).2.2
  refine ⟨∑ j, D j, fun s => ?_⟩
  have hm : ∀ j, MeasurableSet ((c j).symm '' A j) := fun j =>
    ((h j).2.1.image_of_continuousOn ((c j).continuousOn_symm.mono (h j).2.2)).measurableSet
  have hi := quadratic_form_squared_integrable l d1 d2 d3 derivation_six_is_zero K s
  have h1 : ∫ x, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ ≤
      ∫ x, ∑ j, ((c j).symm '' A j).indicator (fun x => hermitian_norm G Z (K.ι s) x ^ 2) x ∂K.μ := by
    refine integral_mono hi (integrable_finset_sum _ fun j _ => hi.indicator (hm j)) fun x => ?_
    obtain ⟨j, hj, hj'⟩ := hcov x
    have hx : x ∈ (c j).symm '' A j := ⟨_, hj', (c j).left_inv hj⟩
    refine le_trans (le_of_eq (Set.indicator_of_mem hx fun x => hermitian_norm G Z (K.ι s) x ^ 2).symm) ?_
    exact Finset.single_le_sum (f := fun j => ((c j).symm '' A j).indicator (fun x => hermitian_norm G Z (K.ι s) x ^ 2) x)
      (fun k _ => Set.indicator_nonneg (fun y _ => sq_nonneg _) x) (Finset.mem_univ j)
  rw [integral_finset_sum _ fun j _ => hi.indicator (hm j)] at h1
  rw [(product_span_rank_bounds l d1 d2 d3 derivation_six_is_zero K s).2, Finset.mul_sum]
  refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [integral_indicator (hm j)]
  exact (hD j s).2.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := D) (fun k _ => hD0 k) (Finset.mem_univ j)) (integral_nonneg fun y => sq_nonneg _))

theorem operator_family_is_o_of_rho {B : Type} (F : Filter B) (ρ : B → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (X : B → K.S →L[ℂ] K.S)
    (hX : ∀ x, ∃ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ F, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) : X =o[F] ρ := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have key : ∀ᶠ t in F, ∀ x, ∀ s, hermitian_norm G Z (K.ι (X t s)) x ≤ (ε * ρ t) * hermitian_norm G Z (K.ι s) x := by
    refine bool_generator (P := fun x t => ∀ s, hermitian_norm G Z (K.ι (X t s)) x ≤ (ε * ρ t) * hermitian_norm G Z (K.ι s) x) fun x => ?_
    obtain ⟨c, hc, hx, h⟩ := hX x
    obtain ⟨C, hC, hb⟩ := implies_loc (G := G) derivation_six_is_zero c x hc hx
    have hC' : 0 < C := hC
    have t1 : Tendsto (fun q : Z.M × B => (c q.1, q.2)) (𝓝 x ×ˢ F) (𝓝 (c x) ×ˢ F) :=
      ((c.continuousAt hx).tendsto.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [t1.eventually (h (ε / C ^ 2) (by positivity)), tendsto_fst.eventually hb] with q a b s
    have r := hρ q.2
    calc hermitian_norm G Z (K.ι (X q.2 s)) q.1 ≤ C * ‖G.rep (K.ι (X q.2 s)) c (c q.1)‖ := (b _).2
      _ ≤ C * (ε / C ^ 2 * ρ q.2 * (C * hermitian_norm G Z (K.ι s) q.1)) :=
        mul_le_mul_of_nonneg_left ((a s).trans (mul_le_mul_of_nonneg_left (b _).1 (by positivity))) hC'.le
      _ = _ := by field_simp
  filter_upwards [key] with t ht
  have r := hρ t
  rw [Real.norm_of_nonneg r]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s =>
    basic_bounds l d1 d2 d3 derivation_six_is_zero K s (X t s) _ (by positivity) fun x => ht x s

theorem section_family_is_o_of_rho {B : Type} (F : Filter B) (ρ : B → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (s : B → K.S)
    (hX : ∀ x, ∃ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ F,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) : s =o[F] ρ := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have hm : 0 ≤ K.μ.real Set.univ := measureReal_nonneg
  have key : ∀ᶠ t in F, ∀ x, hermitian_norm G Z (K.ι (s t)) x ≤ ε / (K.μ.real Set.univ + 1) * ρ t := by
    refine bool_generator (P := fun x t => hermitian_norm G Z (K.ι (s t)) x ≤ ε / (K.μ.real Set.univ + 1) * ρ t) fun x => ?_
    obtain ⟨c, hc, hx, h⟩ := hX x
    obtain ⟨C, hC, hb⟩ := implies_loc (G := G) derivation_six_is_zero c x hc hx
    have hC' : 0 < C := hC
    have t1 : Tendsto (fun q : Z.M × B => (c q.1, q.2)) (𝓝 x ×ˢ F) (𝓝 (c x) ×ˢ F) :=
      ((c.continuousAt hx).tendsto.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [t1.eventually (h (ε / (K.μ.real Set.univ + 1) / C) (by positivity)), tendsto_fst.eventually hb]
      with q a b
    calc hermitian_norm G Z (K.ι (s q.2)) q.1 ≤ C * ‖G.rep (K.ι (s q.2)) c (c q.1)‖ := (b _).2
      _ ≤ C * (ε / (K.μ.real Set.univ + 1) / C * ρ q.2) := mul_le_mul_of_nonneg_left a hC'.le
      _ = _ := by field_simp
  filter_upwards [key] with t ht
  have r := hρ t
  rw [Real.norm_of_nonneg r]
  refine (norm_bound_from_uniform_quadratic_bound l d1 d2 d3 derivation_six_is_zero K (s t) _ (by positivity) ht).trans (le_of_eq ?_)
  field_simp

end

end quadratic_form_bounds_and_norm_estimates

theorem main_theorem_as_type : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → rep_bundle_conditions → endomorphism_bundle_conditions → regularity_conditions → isometry_and_asymptotics := by
  intro l d1 d2 d3 derivation_six_is_zero n V _ _ _ G Z K
  exact ⟨quadratic_form_bounds_and_norm_estimates.product_span_rank_bounds l d1 d2 d3 derivation_six_is_zero K, quadratic_form_bounds_and_norm_estimates.basic_bounds l d1 d2 d3 derivation_six_is_zero K, quadratic_form_bounds_and_norm_estimates.frame_properties l d1 d2 d3 derivation_six_is_zero K, quadratic_form_bounds_and_norm_estimates.partition_of_unity_norm_bound l d1 d2 d3 derivation_six_is_zero K,
    fun _ F ρ hρ => ⟨quadratic_form_bounds_and_norm_estimates.operator_family_is_o_of_rho l d1 d2 d3 derivation_six_is_zero K F ρ hρ, quadratic_form_bounds_and_norm_estimates.section_family_is_o_of_rho l d1 d2 d3 derivation_six_is_zero K F ρ hρ⟩⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
