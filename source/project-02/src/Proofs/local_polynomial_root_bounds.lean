import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.local_root_bounds_and_continuity
open Complex

variable {k d : ℕ}

private theorem multiset_fintype_representation {k : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = k) :
    ∃ Y : Fin k → ℂ, m = Multiset.map Y Finset.univ.val := by
  subst hm
  refine ⟨fun j => m.toList.get (j.cast (by simp)), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList m]
  congr 1
  apply List.ext_get <;> simp

private theorem norm_bound_via_determinant {k : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = k) (g : ℂ → Fin k → ℂ)
    (f : Fin k → ℂ) (M D : ℝ) (hM : 1 ≤ M) (hD : 0 < D) (hg : ∀ Y ∈ m, ‖g Y‖ ≤ M)
    (he : ∀ Y ∈ m, ‖∑ a, f a * g Y a‖ ≤ 1)
    (det_bound_divisibility : D ≤ ‖(Matrix.of fun a a' => (m.map fun Y => g Y a * g Y a').sum).det‖) :
    ‖f‖ ≤ k.factorial * M ^ k / Real.sqrt D := by
  obtain ⟨Y, rfl⟩ := multiset_fintype_representation m hm
  set A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j a => g (Y j) a with hA
  have gram_det_result : (Matrix.of fun a a' => ((Multiset.map Y Finset.univ.val).map fun Y => g Y a * g Y a').sum) =
      A.transpose * A := by
    ext a a'
    simp [hA, Matrix.mul_apply, Finset.sum_eq_multiset_sum]
    rfl
  rw [gram_det_result, Matrix.det_mul, Matrix.det_transpose, norm_mul] at det_bound_divisibility
  have hsq : Real.sqrt D ≤ ‖A.det‖ := by
    rw [Real.sqrt_le_left]
    · nlinarith [norm_nonneg A.det]
    · exact norm_nonneg _
  have h_sqrt_pos_3 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  set e : Fin k → ℂ := A.mulVec f with coroot_commutes_with_other_e
  have h_basis_ext : A.cramer e = A.det • f := by
    rw [Matrix.cramer_eq_adjugate_mulVec, coroot_commutes_with_other_e, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hentry : ∀ a i j, ‖A.updateCol a e i j‖ ≤ M := by
    intro a i j
    rw [Matrix.updateCol_apply]
    split_ifs
    · have := he (Y i) (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _)))
      simp only [coroot_commutes_with_other_e, Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
      calc _ = ‖∑ a, f a * g (Y i) a‖ := by rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        _ ≤ 1 := this
        _ ≤ M := hM
    · exact (norm_le_pi_norm (g (Y i)) j).trans (hg _ (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  have hdl : ‖(A.updateCol a e).det‖ ≤ k.factorial * M ^ k := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := A.updateCol a e) (x := M)
      (by intro i j; simpa using hentry a i j)
    simpa [NormedField.toAbsoluteValue_apply, nsmul_eq_mul] using this
  have bilinear_form_add_left_pointwise_product_bilinear_shift : A.det * f a = (A.updateCol a e).det := by
    rw [← Matrix.cramer_apply, h_basis_ext]; simp
  rw [le_div_iff₀ h_sqrt_pos_3]
  calc ‖f a‖ * Real.sqrt D ≤ ‖f a‖ * ‖A.det‖ := by gcongr
    _ = ‖(A.updateCol a e).det‖ := by rw [← bilinear_form_add_left_pointwise_product_bilinear_shift, norm_mul, mul_comm]
    _ ≤ _ := hdl

private theorem local_uniform_bound_roots (gram_fibre_conditions : gram_and_fibre_conditions) (hk : 0 < k) (u : ℂ → integral_data k d) (hu : ContinuousAt u 0)
    (b : ℂ × ℂ × ℂ → Fin k → ℂ) (T₀ : ℂ) (hsep : ((u 0).F T₀).Separable)
    (hb : ∀ Y, ((u 0).F T₀).IsRoot Y → ContinuousAt b (0, T₀, Y)) :
    ∃ M, ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ∀ Y, ((u z.1).F z.2).IsRoot Y → ‖b (z.1, z.2, Y)‖ ≤ M := by
  obtain ⟨hcov, -, -⟩ := gram_fibre_conditions k d hk
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := hcov (u 0, T₀) hsep
  classical
  let G : _ → integral_data k d × ℂ → ℂ := fun i y => if h : y ∈ U then (H.symm (⟨y, h⟩, i)).1.1.2 else 0
  have surjective_on_roots : ∀ y (hy : y ∈ U) Y, (y.1.F y.2).IsRoot Y → ∃ i, G i y = Y := by
    intro y hy Y hY
    let z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨(y, Y), hY⟩
    have hz : z ∈ (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U := hy
    refine ⟨(H ⟨z, hz⟩).2, ?_⟩
    have hq : ((⟨y, hy⟩ : U), (H ⟨z, hz⟩).2) = H ⟨z, hz⟩ := Prod.ext (Subtype.ext (by rw [hH])) rfl
    simp only [G, hq, Homeomorph.symm_apply_apply, z]
    simp [hy]
  have h_continuous_on_9 : ∀ i, ContinuousAt (G i) (u 0, T₀) := by
    intro i
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hxU)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun y : U => (H.symm (y, i)).1.1.2 by fun_prop).congr ?_
    intro y
    simp [G, y.2]
  have scaled_denominator_result : ∀ i, ((u 0).F T₀).IsRoot (G i (u 0, T₀)) := by
    intro i
    have h1 := (H.symm (⟨(u 0, T₀), hxU⟩, i)).1.2
    have h2 : (H.symm (⟨(u 0, T₀), hxU⟩, i)).1.1.1 = (u 0, T₀) := by
      have := hH (H.symm (⟨(u 0, T₀), hxU⟩, i))
      rw [Homeomorph.apply_symm_apply] at this
      exact this.symm
    simp only [G, hxU, ↓reduceDIte]
    rw [h2] at h1
    exact h1
  have hfin : Finite ((fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' {(u 0, T₀)}) := by
    have kernel_nonzero : (u 0).F T₀ ≠ 0 := hsep.ne_zero
    have hrf : Set.Finite {Y | ((u 0).F T₀).IsRoot Y} := Polynomial.finite_setOfPred_isRoot kernel_nonzero
    have := hrf.to_subtype
    refine Finite.of_injective (β := {Y | ((u 0).F T₀).IsRoot Y})
      (fun i => ⟨i.1.1.2, by
        have h := i.1.2
        have he : i.1.1.1 = (u 0, T₀) := i.2
        rw [he] at h; exact h⟩) ?_
    intro i j hij
    have hi : i.1.1.1 = (u 0, T₀) := i.2
    have hj : j.1.1.1 = (u 0, T₀) := j.2
    have h2 : i.1.1.2 = j.1.1.2 := congrArg Subtype.val hij
    exact Subtype.ext (Subtype.ext (Prod.ext (hi.trans hj.symm) h2))
  have := Fintype.ofFinite ((fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹'
    {(u 0, T₀)})
  refine ⟨∑ i, (‖b (0, T₀, G i (u 0, T₀))‖ + 1), ?_⟩
  have h_smul_in_poly : ContinuousAt (fun z : ℂ × ℂ => (u z.1, z.2)) (0, T₀) :=
    (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst).prodMk continuousAt_snd
  have h_eventually_in : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), (u z.1, z.2) ∈ U := h_smul_in_poly.preimage_mem_nhds (hU.mem_nhds hxU)
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ∀ i, ‖b (z.1, z.2, G i (u z.1, z.2))‖ < ‖b (0, T₀, G i (u 0, T₀))‖ + 1 := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun z : ℂ × ℂ => b (z.1, z.2, G i (u z.1, z.2))) (0, T₀) := by
      have h1 : ContinuousAt (fun z : ℂ × ℂ => (z.1, z.2, G i (u z.1, z.2))) (0, T₀) :=
        continuousAt_fst.prodMk (continuousAt_snd.prodMk (ContinuousAt.comp (g := G i) (f := fun z : ℂ × ℂ => (u z.1, z.2)) (h_continuous_on_9 i) h_smul_in_poly))
      exact ContinuousAt.comp (g := b) (hb _ (scaled_denominator_result i)) h1
    exact hc.norm.eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [h_eventually_in, cubic_diophantine_bound_for_helper_fn] with z hz hz' Y hY
  obtain ⟨i, rfl⟩ := surjective_on_roots _ hz Y hY
  refine (hz' i).le.trans ?_
  exact Finset.single_le_sum (f := fun i => ‖b (0, T₀, G i (u 0, T₀))‖ + 1)
    (fun j _ => by positivity) (Finset.mem_univ i)

private theorem continuous_eval_polynomial_family : Continuous fun p : (Fin d → ℂ) × ℂ => (pad_with_N p.1).eval p.2 := by
  simp only [pad_with_N, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  fun_prop

private theorem local_separability_and_boundedness (gram_fibre_conditions : gram_and_fibre_conditions) (hk : 0 < k) (u : ℂ → integral_data k d) (hu : ContinuousAt u 0)
    (b : ℂ × ℂ × ℂ → Fin k → ℂ) (K : Set ℂ) (hK : IsCompact K)
    (h_separable_adjoin : ∀ T ∈ K, ((u 0).F T).Separable ∧ (pad_with_N (u 0).2).eval T ≠ 0)
    (hb : ∀ z ∈ (u 0).def_X univ, ContinuousAt b (0, z)) :
    ∃ M, ∃ m > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ), ∀ T ∈ K, ((u s).F T).Separable ∧
      m ≤ ‖(pad_with_N (u s).2).eval T‖ ∧ ∀ Y, ((u s).F T).IsRoot Y → ‖b (s, T, Y)‖ ≤ M := by
  refine hK.induction_on (p := fun S => ∃ M, ∃ m > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ), ∀ T ∈ S,
      ((u s).F T).Separable ∧ m ≤ ‖(pad_with_N (u s).2).eval T‖ ∧ ∀ Y, ((u s).F T).IsRoot Y → ‖b (s, T, Y)‖ ≤ M)
    ⟨0, 1, one_pos, Filter.Eventually.of_forall fun _ T hT => absurd hT (Set.notMem_empty T)⟩ ?_ ?_ ?_
  · rintro S S' h_eq_11 ⟨M, m, hm, h⟩
    exact ⟨M, m, hm, h.mono fun s hs T hT => hs T (h_eq_11 hT)⟩
  · rintro S S' ⟨M, m, hm, h⟩ ⟨M', m', hm', h'⟩
    refine ⟨max M M', min m m', lt_min hm hm', ?_⟩
    filter_upwards [h, h'] with s hs hs' T hT
    rcases hT with hT | hT
    · obtain ⟨h1, h2, h3⟩ := hs T hT
      exact ⟨h1, (min_le_left _ _).trans h2, fun Y hY => (h3 Y hY).trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2, h3⟩ := hs' T hT
      exact ⟨h1, (min_le_right _ _).trans h2, fun Y hY => (h3 Y hY).trans (le_max_right _ _)⟩
  · intro T₀ hT₀
    obtain ⟨sep_instance, h_t0_bound⟩ := h_separable_adjoin T₀ hT₀
    obtain ⟨M, hM⟩ := local_uniform_bound_roots gram_fibre_conditions hk u hu b T₀ sep_instance fun Y hY => hb (T₀, Y) ⟨trivial, sep_instance, hY⟩
    have h_smul_in_poly : ContinuousAt (fun z : ℂ × ℂ => (u z.1, z.2)) (0, T₀) :=
      (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst).prodMk continuousAt_snd
    have h_separable_eventually : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ((u z.1).F z.2).Separable :=
      h_smul_in_poly.preimage_mem_nhds ((gram_fibre_conditions k d hk).2.1.mem_nhds sep_instance)
    have h_nat_degree_bound_3 : ContinuousAt (fun z : ℂ × ℂ => (pad_with_N (u z.1).2).eval z.2) (0, T₀) := by
      have h1 : ContinuousAt (fun z : ℂ × ℂ => ((u z.1).2, z.2)) (0, T₀) :=
        (continuousAt_snd.comp (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst)).prodMk
          continuousAt_snd
      exact ContinuousAt.comp (g := fun p : (Fin d → ℂ) × ℂ => (pad_with_N p.1).eval p.2)
        continuous_eval_polynomial_family.continuousAt h1
    have hpos : 0 < ‖(pad_with_N (u 0).2).eval T₀‖ / 2 := by positivity
    have h_eventually_norm : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ‖(pad_with_N (u 0).2).eval T₀‖ / 2 < ‖(pad_with_N (u z.1).2).eval z.2‖ :=
      h_nat_degree_bound_3.norm.eventually (Ioi_mem_nhds (by linarith [norm_pos_iff.mpr h_t0_bound]))
    have cubic_diophantine_bound_for_helper_fn := (hM.and (h_separable_eventually.and h_eventually_norm))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at cubic_diophantine_bound_for_helper_fn
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := cubic_diophantine_bound_for_helper_fn
    refine ⟨{T | pb T}, mem_nhdsWithin_of_mem_nhds hpb, M, _, hpos, ?_⟩
    filter_upwards [hpa] with s hs T hT
    obtain ⟨h1, h2, h3⟩ := hp hs hT
    exact ⟨h2, h3.le, h1⟩

private theorem roots_multiset_card_eq_degree (gram_fibre_conditions : gram_and_fibre_conditions) (hk : 0 < k) (u : integral_data k d) (T : ℂ) :
    Multiset.card (u.F T).roots = k := by
  have h := ((gram_fibre_conditions k d hk).2.2 u).1 T
  exact IsAlgClosed.card_roots_eq_natDegree.trans h.2

theorem local_lipschitz_estimate (gram_fibre_conditions : gram_and_fibre_conditions) (trivial_index_instantiation : norm_axiomatization_property) (u : ℂ → integral_data k d)
    (B : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) (hk : 0 < k) (hu : ContinuousAt u 0) (hframe : integral_data.base_change_fiber_data u B b)
    (ρ₀ : ℝ) (h_q_pow_le_rho : 0 < ρ₀)
    (hiso : ∀ T ∈ closedBall B ρ₀, T ≠ B → ((u 0).F T).Separable ∧ (pad_with_N (u 0).2).eval T ≠ 0)
    (O : Set ℂ) (hO : IsOpen O) (h_subset_13 : B ∈ O) :
    ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ball B ρ ⊆ O ∧ ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e : ℂ × ℂ → ℂ, (u s).good_function_structure_probabilistic_independence_bounds →
      (∀ z ∈ (u s).def_X O, ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[(u s).def_X univ] z, e z' = e z) →
      ∀ z ∈ (u s).def_X (ball B ρ), ∀ z' ∈ (u s).def_X (ball B ρ), z'.1 = z.1 →
        ‖e z' - e z‖ ≤ C * ‖b (s, z') - b (s, z)‖ := by
  obtain ⟨χ, has_compact_support, h_embed_exists, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hframe
  set c₀ := ‖χ (0, B)‖ / 2 with hc₀
  have h_c0_pos : 0 < c₀ := by have := norm_pos_iff.mpr h_embed_exists; positivity
  have h_eventually_diff : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, B), c₀ < ‖χ p‖ :=
    has_compact_support.norm.eventually (Ioi_mem_nhds (by linarith [norm_pos_iff.mpr h_embed_exists]))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_eventually_diff
  obtain ⟨pa, hpa, pb, hpb, point_separation⟩ := h_eventually_diff
  obtain ⟨ε, hε, h_free_module_equiv⟩ := Metric.mem_nhds_iff.mp hpb
  obtain ⟨ε', hε', h_eps_ball⟩ := Metric.isOpen_iff.mp hO B h_subset_13
  set r := min (min ε ε') (min ρ₀ 1) with hr
  have finrank_pos_7 : 0 < r := lt_min (lt_min hε hε') (lt_min h_q_pow_le_rho one_pos)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h_le_eps : r ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have r_le_rho : r ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := r / 4 with hρ
  have rho_pos : 0 < ρ := by positivity
  have h_ball_subset_9 : ball B (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans h_eps_ball
  have hb₀ : ∀ z ∈ (u 0).def_X univ, ContinuousAt b (0, z) := fun z hz => (homogeneous_form_eval_diophantine_approximation_main_2.self_of_nhds.1 z hz).continuousAt
  have sphere_separable_eval : ∀ T ∈ sphere B ρ, ((u 0).F T).Separable ∧ (pad_with_N (u 0).2).eval T ≠ 0 := by
    intro T hT
    refine hiso T (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hT) ?_
    rintro rfl
    simp at hT
    exact rho_pos.ne hT
  obtain ⟨M, m, hm, hK⟩ := local_separability_and_boundedness gram_fibre_conditions hk u hu b _ (isCompact_sphere B ρ) sphere_separable_eval hb₀
  set M₁ := max M 1
  set D := m * c₀ ^ 2
  have hD : 0 < D := by positivity
  set galois_orbit_finiteness_2 := (k.factorial : ℝ) * M₁ ^ k / Real.sqrt D
  have hCf : 0 ≤ galois_orbit_finiteness_2 := by positivity
  refine ⟨ρ, rho_pos, k * galois_orbit_finiteness_2 + 1, by positivity, (ball_subset_ball (by linarith)).trans h_ball_subset_9, ?_⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, hK, hpa] with s ⟨h_reaches, ⟨graded_module_and_diophantine_approximation, hMb⟩, det_bound_divisibility⟩ h_sphere_subset hχs e cone_satisfaction he z hz z' hz' hdet_eq
  have h_rewrite_5 : ∀ T ∈ ball B (r / 2), c₀ < ‖χ (s, T)‖ := fun T hT =>
    point_separation hχs (h_free_module_equiv (ball_subset_ball (by linarith) hT))
  obtain ⟨f, hfd, hfe⟩ := trivial_index_instantiation k d (u s) (ball B (r / 2)) (fun z => b (s, z)) e (c₀ ^ 2) (max graded_module_and_diophantine_approximation 1) hk
    isOpen_ball (by positivity) cone_satisfaction
    (fun z hz => ⟨(h_reaches z ⟨trivial, hz.2⟩).comp (analyticAt_const.prod analyticAt_id),
      (hMb z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩).trans (le_max_left _ _),
      (he z ⟨h_ball_subset_9 hz.1, hz.2⟩).1.trans (le_max_right _ _), (he z ⟨h_ball_subset_9 hz.1, hz.2⟩).2⟩)
    (fun T hT hsep => by
      rw [det_bound_divisibility T hsep, norm_mul, norm_pow, mul_comm]
      gcongr
      exact (h_rewrite_5 T hT).le)
  have bilinear_form_sub_left : ∀ T ∈ sphere B ρ, ‖f T‖ ≤ galois_orbit_finiteness_2 := by
    intro T hT
    obtain ⟨h_index_bound_7, h_applied_14, h_ball_bound_2⟩ := h_sphere_subset T hT
    have h_t_upper : T ∈ ball B (r / 2) := sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)) hT
    refine norm_bound_via_determinant ((u s).F T).roots (roots_multiset_card_eq_degree gram_fibre_conditions hk (u s) T) (fun Y => b (s, T, Y)) (f T) M₁ D
      (le_max_right _ _) hD (fun Y hY => (h_ball_bound_2 Y (isRoot_of_mem_roots hY)).trans (le_max_left _ _)) ?_ ?_
    · intro Y hY
      have hY' : ((u s).F T).IsRoot Y := isRoot_of_mem_roots hY
      have hz : ((T, Y) : ℂ × ℂ) ∈ (u s).def_X (ball B (r / 2)) := ⟨h_t_upper, h_index_bound_7, hY'⟩
      have h_xj_in_o : ((T, Y) : ℂ × ℂ) ∈ (u s).def_X O := ⟨h_ball_subset_9 h_t_upper, h_index_bound_7, hY'⟩
      have h1 := hfe (T, Y) hz
      have h2 := (he _ h_xj_in_o).1
      rw [h1] at h2
      exact h2
    · have h3 := det_bound_divisibility T h_index_bound_7
      refine le_of_le_of_eq ?_ (congrArg norm h3).symm
      rw [norm_mul, norm_pow]
      exact mul_le_mul h_applied_14 (pow_le_pow_left₀ h_c0_pos.le (h_rewrite_5 T h_t_upper).le 2) (by positivity) (norm_nonneg _)
  have hfb : ∀ T ∈ closedBall B ρ, ‖f T‖ ≤ galois_orbit_finiteness_2 := by
    intro T hT
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ?_ ?_ (by rwa [closure_ball B rho_pos.ne'])
    · refine DifferentiableOn.diffContOnCl (hfd.mono ?_)
      rw [closure_ball B rho_pos.ne']
      exact closedBall_subset_ball (by linarith)
    · rwa [frontier_ball B rho_pos.ne']
  have h_ball_membership := hfe z' ⟨ball_subset_ball (by linarith) hz'.1, hz'.2⟩
  have h_pos_im := hfe z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  rw [h_ball_membership, h_pos_im, hdet_eq, ← Finset.sum_sub_distrib]
  have hfz := hfb z.1 (ball_subset_closedBall hz.1)
  calc ‖∑ a, (f z.1 a * b (s, z') a - f z.1 a * b (s, z) a)‖
      ≤ ∑ a : Fin k, galois_orbit_finiteness_2 * ‖b (s, z') - b (s, z)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (f z.1) a).trans hfz)
          (norm_le_pi_norm (b (s, z') - b (s, z)) a) (norm_nonneg _) hCf
    _ = k * galois_orbit_finiteness_2 * ‖b (s, z') - b (s, z)‖ := by simp [mul_assoc]
    _ ≤ (k * galois_orbit_finiteness_2 + 1) * ‖b (s, z') - b (s, z)‖ := by gcongr; linarith

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.local_root_bounds_and_continuity
