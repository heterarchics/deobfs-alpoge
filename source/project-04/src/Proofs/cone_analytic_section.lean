import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

private lemma mv_poly_has_fderiv (G : MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    HasFDerivAt (fun p : complex_vector_main_multivariable_approximation N => MvPolynomial.eval p G)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i G) • ContinuousLinearMap.proj i : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ) y := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const (MvPolynomial.eval y (MvPolynomial.C a)) y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext x; simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    convert hp.mul (hasFDerivAt_apply i y) using 1
    · ext x; simp
    · ext v
      simp [MvPolynomial.pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [apply_ite, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring_nf

private lemma analytic_at_mv_poly_eval (G : MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    AnalyticAt ℂ (fun p : complex_vector_main_multivariable_approximation N => MvPolynomial.eval p G) y := by
  exact AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation N)) G y trivial

private lemma cone_tangent_vector_criterion (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} {μ : Fin C.cone_dim → Fin C.count}
    {h : MvPolynomial (Fin N) ℂ} (hy : y ∈ C.cone_set) (hh : MvPolynomial.eval y h ≠ 0)
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {V : complex_vector_main_multivariable_approximation N}
    (hV : ∀ a, braid_vector (C.eqn (μ a)) y ⬝ᵥ V = 0) : C.busemann_retraction_structure y V := by
  intro j
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have key : MvPolynomial.eval y h • braid_vector (C.eqn j) y = ∑ a, MvPolynomial.eval y (c a) • braid_vector (C.eqn (μ a)) y := by
    ext i
    have := congrArg (fun P => MvPolynomial.eval y (MvPolynomial.pderiv i P)) hc
    simp [hy.2] at this
    simp [braid_vector, this]
  have h2 := congrArg (· ⬝ᵥ V) key
  simp only [smul_dotProduct, smul_eq_mul] at h2
  rw [sum_dotProduct] at h2
  simp [smul_dotProduct, hV] at h2
  tauto

private lemma cone_membership_via_ideal (C : Cone N n) {μ : Fin C.cone_dim → Fin C.count} {h : MvPolynomial (Fin N) ℂ}
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {p : complex_vector_main_multivariable_approximation N} (hp : p ≠ 0)
    (hh : MvPolynomial.eval p h ≠ 0) (hz : ∀ a, MvPolynomial.eval p (C.eqn (μ a)) = 0) : p ∈ C.cone_set := by
  refine ⟨hp, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have := congrArg (MvPolynomial.eval p) hc
  simp [hz] at this
  tauto

private lemma cone_local_analytic_section_main_multivariable_approximation_4 (hC : cone_regularization_property) (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} {B L : Fin (n + 1) → complex_vector_main_multivariable_approximation N}
    (hB : C.matrix_submodule_retraction y B) (hL : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) :
    ∃ (S : Set (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N))) (W : Set (complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)))
      (g : complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) → complex_vector_main_multivariable_approximation N),
      IsOpen S ∧ (y, L) ∈ S ∧ IsOpen W ∧ ((fun a => L a ⬝ᵥ y), L) ∈ W ∧
      (∀ p q L', p ∈ C.cone_set → q ∈ C.cone_set → (p, L') ∈ S → (q, L') ∈ S →
        (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.cone_set ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
  classical
  obtain ⟨hy, hBt, hBi⟩ := hB
  obtain ⟨μ, -, h, hh, hμ⟩ := C.smooth y hy.1 hy.2
  let f : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) → (Fin C.cone_dim → ℂ) × complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) :=
    fun x => (fun a => MvPolynomial.eval x.1 (C.eqn (μ a)), fun a => x.2 a ⬝ᵥ x.1, x.2)
  let fst_block_projection_continuous := ContinuousLinearMap.fst ℂ (complex_vector_main_multivariable_approximation N) (Fin (n + 1) → complex_vector_main_multivariable_approximation N)
  let snd_block_projection_continuous := ContinuousLinearMap.snd ℂ (complex_vector_main_multivariable_approximation N) (Fin (n + 1) → complex_vector_main_multivariable_approximation N)
  let card_bound_trivial : Fin (n + 1) → Fin N → (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) →L[ℂ] ℂ :=
    fun a i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj a).comp snd_block_projection_continuous)
  let pt : Fin N → (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) →L[ℂ] ℂ := fun i => (ContinuousLinearMap.proj i).comp fst_block_projection_continuous
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ x, AnalyticAt ℂ f x := by
    intro x
    refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ analyticAt_snd)
    · exact analyticAt_pi_iff.2 fun a => (analytic_at_mv_poly_eval _ _).comp analyticAt_fst
    · refine analyticAt_pi_iff.2 fun a => ?_
      have : (fun x : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => x.2 a ⬝ᵥ x.1) = ∑ i, fun x => card_bound_trivial a i x * pt i x := by
        ext x; simp [dotProduct, card_bound_trivial, pt, fst_block_projection_continuous, snd_block_projection_continuous]
      rw [this]
      exact Finset.analyticAt_sum _ fun i _ => ((card_bound_trivial a i).analyticAt x).mul ((pt i).analyticAt x)
  let valuation_ring_lift : Fin C.cone_dim → complex_vector_main_multivariable_approximation N →L[ℂ] ℂ :=
    fun a => ∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ a))) • ContinuousLinearMap.proj i
  let D : (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) →L[ℂ] (Fin C.cone_dim → ℂ) × complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) :=
    (ContinuousLinearMap.pi fun a => (valuation_ring_lift a).comp fst_block_projection_continuous).prod
      ((ContinuousLinearMap.pi fun a => ∑ i, (L a i • pt i + y i • card_bound_trivial a i)).prod snd_block_projection_continuous)
  have hD : HasFDerivAt f D (y, L) := by
    refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ snd_block_projection_continuous.hasFDerivAt)
    · exact hasFDerivAt_pi.2 fun a => (mv_poly_has_fderiv _ _).comp (y, L) hasFDerivAt_fst
    · refine hasFDerivAt_pi.2 fun a => ?_
      have : (fun x : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => x.2 a ⬝ᵥ x.1) = fun x => ∑ i, card_bound_trivial a i x * pt i x := by
        ext x; simp [dotProduct, card_bound_trivial, pt, fst_block_projection_continuous, snd_block_projection_continuous]
      rw [this]
      exact HasFDerivAt.fun_sum fun i _ => ((card_bound_trivial a i).hasFDerivAt.mul (pt i).hasFDerivAt).congr_fderiv (by
        ext u <;> simp [card_bound_trivial, pt, fst_block_projection_continuous, snd_block_projection_continuous, add_comm])
  have hinj : Function.Injective D := by
    intro u v huv
    have h0 : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h3 : (u - v).2 = 0 := congrArg (fun z => z.2.2) h0
    have h2 : ∀ a, L a ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.2.1) h0) a
      simpa [D, card_bound_trivial, pt, fst_block_projection_continuous, snd_block_projection_continuous, h3, dotProduct] using this
    have h1 : ∀ a, braid_vector (C.eqn (μ a)) y ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.1) h0) a
      simpa [D, valuation_ring_lift, fst_block_projection_continuous, braid_vector, dotProduct] using this
    have h_deformation := ((hC N n C).2.2 y hy).2.2.1 B ⟨hy, hBt, hBi⟩ _ (cone_tangent_vector_criterion C hy hh hμ h1)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_deformation
    have hc0 : ∀ a, c a = 0 := by
      intro a
      have := h2 a
      rw [← hc, dotProduct_sum] at this
      simpa [dotProduct_smul, hL] using this
    have h4 : (u - v).1 = 0 := by rw [← hc]; simp [hc0]
    exact sub_eq_zero.1 (Prod.ext h4 h3)
  have hdim : Module.finrank ℂ (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) =
      Module.finrank ℂ ((Fin C.cone_dim → ℂ) × complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) := by
    have := C.dim
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
    omega
  let e := (LinearMap.linearEquivOfInjective (D : _ →ₗ[ℂ] _) hinj hdim).toContinuousLinearEquiv
  have he : (e : (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) →L[ℂ] _) = D := ContinuousLinearMap.ext fun x => rfl
  have hstrict : HasStrictFDerivAt f (e : (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) →L[ℂ] _) (y, L) := by
    rw [he, ← hD.fderiv]; exact (bilinear_form_add_left_pointwise_product_bilinear_shift _).hasStrictFDerivAt
  let pair_relation_def := hstrict.toOpenPartialHomeomorph f
  let O : Set (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) := {x | x.1 ≠ 0 ∧ MvPolynomial.eval x.1 h ≠ 0 ∧
    fderiv ℂ f x ∈ range ((↑) : ((complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) ≃L[ℂ]
      ((Fin C.cone_dim → ℂ) × complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N))) → _ →L[ℂ] _)}
  have hfd : Continuous (fderiv ℂ f) := by
    have hf' : AnalyticOnNhd ℂ f univ := fun x _ => bilinear_form_add_left_pointwise_product_bilinear_shift x
    exact continuous_iff_continuousAt.2 fun x => ((hf'.fderiv_of_isOpen isOpen_univ) x (mem_univ x)).continuousAt
  have hO : IsOpen O := (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun (Continuous.comp (MvPolynomial.continuous_eval (p := h)) continuous_fst) continuous_const).inter
      (ContinuousLinearEquiv.isOpen.preimage hfd))
  let R := pair_relation_def.restrOpen O hO
  have hR : ∀ x, R x = f x := fun x => rfl
  have hfy : f (y, L) = (0, (fun a => L a ⬝ᵥ y), L) := by
    simp only [f, Prod.mk.injEq, and_true, and_true]
    exact funext fun a => hy.2 (μ a)
  have hsrc : (y, L) ∈ R.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hy.1, hh, e, he.trans hD.fderiv.symm⟩
  refine ⟨R.source, {w | ((0 : Fin C.cone_dim → ℂ), w) ∈ R.target}, fun w => (R.symm (0, w)).1, R.open_source, hsrc,
    R.open_target.preimage (continuous_const.prodMk continuous_id), ?_, ?_, ?_⟩
  · show (0, ((fun a => L a ⬝ᵥ y), L)) ∈ R.target
    rw [← hfy, ← hR]; exact R.map_source hsrc
  · intro p q L' hp hq hpS q_in_set hpq
    have hf2 : R (p, L') = R (q, L') := by
      rw [hR, hR]
      simp only [f, Prod.mk.injEq, and_true]
      exact ⟨funext fun a => (hp.2 (μ a)).trans (hq.2 (μ a)).symm, funext hpq⟩
    exact congrArg Prod.fst (R.injOn hpS q_in_set hf2)
  · intro w hw
    have hz : R.symm (0, w) ∈ R.source := R.map_target hw
    have hfz : f (R.symm (0, w)) = (0, w) := R.right_inv hw
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    obtain ⟨-, coordinate_satisfies_H, hz2, i, hi⟩ := hz
    have hz3 : (R.symm (0, w)).2 = w.2 := congrArg (fun u => u.2.2) hfz
    refine ⟨?_, cone_membership_via_ideal C hμ coordinate_satisfies_H hz2 fun a => congrFun (congrArg (fun u => u.1) hfz) a, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => ((0 : Fin C.cone_dim → ℂ), w)) w :=
        analyticAt_const.prod analyticAt_id
      have h2 : AnalyticAt ℂ R.symm (0, w) := R.analyticAt_symm hw (bilinear_form_add_left_pointwise_product_bilinear_shift _) hi.symm
      exact analyticAt_fst.comp (h2.comp h1)
    · have : ((R.symm (0, w)).1, w.2) = R.symm (0, w) := Prod.ext rfl hz3.symm
      rw [this]; exact R.map_target hw
    · intro a
      have := congrFun (congrArg (fun u => u.2.1) hfz) a
      simp only [f] at this
      rw [← hz3]; exact this

private lemma cone_jet_compactness (C : Cone N n) (T : ℝ) :
    IsCompact {x : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) |
      (∀ j, MvPolynomial.eval x.1 (C.eqn j) = 0) ∧ (∀ b j, braid_vector (C.eqn j) x.1 ⬝ᵥ x.2.2 b = 0) ∧
      ‖x.1‖ ≤ T ∧ 1 ≤ T * ‖x.1‖ ∧ ‖x.2.2‖ ≤ T ∧ ‖x.2.1‖ ≤ T ∧
      ∀ a b, x.2.1 a ⬝ᵥ x.2.2 b = if a = b then 1 else 0} := by
  have hg : ∀ j, Continuous fun p : complex_vector_main_multivariable_approximation N => braid_vector (C.eqn j) p := fun j =>
    continuous_pi fun i => MvPolynomial.continuous_eval _
  have hL : Continuous fun x : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have hB : Continuous fun x : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => x.2.2 :=
    continuous_snd.comp continuous_snd
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [ofPred_and, ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun j =>
        isClosed_eq ((MvPolynomial.continuous_eval _).comp continuous_fst) continuous_const) <|
      IsClosed.inter (isClosed_iInter fun b => isClosed_iInter fun j =>
        isClosed_eq (((hg j).comp continuous_fst).dotProduct ((continuous_apply b).comp hB)) continuous_const) <|
      IsClosed.inter (isClosed_le continuous_fst.norm continuous_const) <|
      IsClosed.inter (isClosed_le continuous_const (continuous_const.mul continuous_fst.norm)) <|
      IsClosed.inter (isClosed_le hB.norm continuous_const) <|
      IsClosed.inter (isClosed_le hL.norm continuous_const) <|
      isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (((continuous_apply a).comp hL).dotProduct ((continuous_apply b).comp hB)) continuous_const
  · refine (isBounded_closedBall (x := 0) (r := T)).subset fun x hx => ?_
    obtain ⟨-, -, h1, -, h3, h4, -⟩ := hx
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff]
    exact ⟨h1, h4, h3⟩

private lemma cone_frame_compactness (C : Cone N n) (T : ℝ) :
    IsCompact {k : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) | ∃ B, C.matrix_submodule_retraction k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} := by
  convert (cone_jet_compactness C T).image (f := fun x => (x.1, x.2.1)) (by fun_prop) using 1
  ext ⟨y, L⟩
  simp only [mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨B, ⟨⟨-, hy⟩, htan, -⟩, h1, h2, h3, h4, hd⟩
    exact ⟨y, L, B, ⟨hy, fun b j => htan b j, h1, h2, h3, h4, hd⟩, rfl, rfl⟩
  · rintro ⟨y', L', B, ⟨hy, htan, h1, h2, h3, h4, hd⟩, rfl, rfl⟩
    refine ⟨B, ⟨⟨?_, hy⟩, fun b j => htan b j, ?_⟩, h1, h2, h3, h4, hd⟩
    · rintro rfl
      norm_num at h2
    · rw [Fintype.linearIndependent_iff]
      intro c hc a
      have := congrArg (fun v => L' a ⬝ᵥ v) hc
      simpa [dotProduct_sum, dotProduct_smul, hd] using this

theorem main_result_hypothesis_chain_placeholder : prop_g_hypothesis_chain := by
  classical
  intro hC N n C T
  set K : Set (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) := {k | ∃ B, C.matrix_submodule_retraction k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} with h_k_def_2
  have hK : IsCompact K := cone_frame_compactness C T
  have hloc : ∀ k ∈ K, ∃ (S : Set (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)))
      (W : Set (complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N))) (g : complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) → complex_vector_main_multivariable_approximation N),
      IsOpen S ∧ k ∈ S ∧ IsOpen W ∧ ((fun a => k.2 a ⬝ᵥ k.1), k.2) ∈ W ∧
      (∀ p q L', p ∈ C.cone_set → q ∈ C.cone_set → (p, L') ∈ S → (q, L') ∈ S → (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.cone_set ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
    rintro ⟨y, L⟩ ⟨B, hB, -, -, -, -, hL⟩
    exact cone_local_analytic_section_main_multivariable_approximation_4 hC C hB hL
  choose! S W g hSo h_local_property h_is_open_w local_witness cover_by_balls_2 hW using hloc
  have k_subset_finsupp : ∀ k ∈ K, k.1 ∈ C.cone_set := fun k ⟨B, hB, _⟩ => hB.1
  obtain ⟨μ, hμ, hμK⟩ := lebesgue_number_lemma_of_metric hK (c := fun k : K => S k) (fun k => hSo k k.2)
    (fun k hk => mem_iUnion.2 ⟨⟨k, hk⟩, h_local_property k hk⟩)
  have uniq : ∀ k ∈ K, ∀ p q L', p ∈ C.cone_set → q ∈ C.cone_set → dist p k.1 < μ → dist q k.1 < μ → dist L' k.2 < μ →
      (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q := by
    intro k hk p q L' hp hq hpk q_in_weight_submodule cardinality_bound_3 hpq
    obtain ⟨i, hi⟩ := hμK k hk
    exact cover_by_balls_2 i i.2 p q L' hp hq (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt hpk cardinality_bound_3))
      (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt q_in_weight_submodule cardinality_bound_3)) hpq
  let good_function_structure_probabilistic_independence_bounds : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N → Prop := fun q p =>
    p ∈ C.cone_set ∧ dist p q.1 < μ / 2 ∧ ∀ a, q.2.1 a ⬝ᵥ (p - q.1) = q.2.2 a
  let E : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N := fun q =>
    if h : ∃ p, good_function_structure_probabilistic_independence_bounds q p then h.choose else q.1
  have hE : ∀ q, (∃ p, good_function_structure_probabilistic_independence_bounds q p) → good_function_structure_probabilistic_independence_bounds q (E q) := fun q h => by
    simp only [E, h, ↓reduceDIte]; exact h.choose_spec
  have unique_good : ∀ q p, good_function_structure_probabilistic_independence_bounds q p → (∀ p', good_function_structure_probabilistic_independence_bounds q p' → p' = p) → E q = p := fun q p hp hu => hu _ (hE q ⟨p, hp⟩)
  let τ : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation (n + 1) × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) :=
    fun q => (fun a => q.2.1 a ⬝ᵥ q.1 + q.2.2 a, q.2.1)
  have hτ : ∀ q, AnalyticAt ℂ τ q := by
    intro q
    have hf : AnalyticAt ℂ (fun q : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) => q.1) q := analyticAt_fst
    have hs : AnalyticAt ℂ (fun q : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) => q.2.1) q :=
      analyticAt_fst.comp analyticAt_snd
    have ht : AnalyticAt ℂ (fun q : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) => q.2.2) q :=
      analyticAt_snd.comp analyticAt_snd
    have h0 := analyticAt_pi_iff.1 hf
    have h2 := analyticAt_pi_iff.1 ht
    have h1 : ∀ a i, AnalyticAt ℂ (fun q : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) => q.2.1 a i) q :=
      fun a i => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hs a) i
    refine AnalyticAt.prod ?_ hs
    rw [analyticAt_pi_iff]
    intro a
    simp only [dotProduct]
    exact (Finset.analyticAt_fun_sum _ fun i _ => (h1 a i).fun_mul (h0 i)).fun_add (h2 a)
  have h_g_action : ∀ k ∈ K, g k ((fun a => k.2 a ⬝ᵥ k.1), k.2) = k.1 := by
    intro k hk
    obtain ⟨-, h2, h3, h4⟩ := hW k hk _ (local_witness k hk)
    exact cover_by_balls_2 k hk _ _ _ h2 (k_subset_finsupp k hk) h3 (h_local_property k hk) h4
  let U : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) → Set (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1)) := fun k =>
    {q | dist q.1 k.1 < μ / 4} ∩ {q | dist q.2.1 k.2 < μ} ∩ τ ⁻¹' (W k ∩ g k ⁻¹' ball k.1 (μ / 4))
  have hUo : ∀ k ∈ K, IsOpen (U k) := by
    intro k hk
    refine ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)).inter ?_
    have alg_elem_in_bot_over_alg_closed : ContinuousOn (g k) (W k) := fun w hw => (hW k hk w hw).1.continuousAt.continuousWithinAt
    exact (alg_elem_in_bot_over_alg_closed.isOpen_inter_preimage (h_is_open_w k hk) isOpen_ball).preimage
      (continuous_iff_continuousAt.2 fun q => (hτ q).continuousAt)
  have h_bound_70 : ∀ k ∈ K, ∀ q ∈ U k, good_function_structure_probabilistic_independence_bounds q (g k (τ q)) ∧ E q = g k (τ q) := by
    intro k hk q hq
    obtain ⟨⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩, hqW, denominator_exists⟩ := hq
    change dist q.1 k.1 < μ / 4 at integral_valued_implies_bounded_denominator
    change dist q.2.1 k.2 < μ at norm_inv_two_rat_le_one
    rw [mem_preimage, mem_ball] at denominator_exists
    obtain ⟨-, hp, -, pair_eq_p⟩ := hW k hk _ hqW
    have dot_product_eq : ∀ a, q.2.1 a ⬝ᵥ g k (τ q) = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := pair_eq_p
    have key : ∀ p', good_function_structure_probabilistic_independence_bounds q p' → ∀ a, q.2.1 a ⬝ᵥ p' = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := by
      intro p' hp' a
      have := hp'.2.2 a
      rw [dotProduct_sub] at this
      rw [← this]; ring
    have cone_satisfaction : good_function_structure_probabilistic_independence_bounds q (g k (τ q)) := ⟨hp, by linarith [dist_triangle (g k (τ q)) k.1 q.1, dist_comm q.1 k.1],
      fun a => by rw [dotProduct_sub, dot_product_eq a]; ring⟩
    refine ⟨cone_satisfaction, unique_good q _ cone_satisfaction fun p' hp' => uniq k hk p' _ q.2.1 hp'.1 hp ?_ ?_ norm_inv_two_rat_le_one fun a => by
      rw [key p' hp' a, dot_product_eq a]⟩
    · linarith [dist_triangle p' q.1 k.1, hp'.2.1]
    · linarith
  have hK0 : IsCompact ((fun k : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => (k.1, k.2, (0 : complex_vector_main_multivariable_approximation (n + 1)))) '' K) :=
    hK.image (by fun_prop)
  obtain ⟨ε, hε, lebesgue_cover⟩ := lebesgue_number_lemma_of_metric hK0 (c := fun k : K => U k) (fun k => hUo k k.2) (by
    rintro _ ⟨k, hk, rfl⟩
    refine mem_iUnion.2 ⟨⟨k, hk⟩, ?_⟩
    have h_tau_fixed : τ (k.1, k.2, 0) = ((fun a => k.2 a ⬝ᵥ k.1), k.2) := by simp [τ]
    refine ⟨⟨by simp; positivity, by simp; positivity⟩, ?_, ?_⟩ <;> simp only [mem_preimage, h_tau_fixed]
    · exact local_witness k hk
    · rw [h_g_action k hk]; exact mem_ball_self (by positivity))
  refine ⟨ε / 2, by positivity, E, ?_⟩
  intro y B L hB hyT h_t_eq_s h_busemann_retraction_3 h_le_smul_symm hL
  have hk : (y, L) ∈ K := ⟨B, hB, hyT, h_t_eq_s, h_busemann_retraction_3, h_le_smul_symm, hL⟩
  refine ⟨?_, fun v fatou_component => ?_⟩
  · have cone_satisfaction : good_function_structure_probabilistic_independence_bounds (y, L, 0) y := ⟨hB.1, by simp; positivity, fun a => by simp⟩
    refine unique_good _ y cone_satisfaction fun p' hp' => uniq (y, L) hk p' y L hp'.1 hB.1 ?_ (by simp; positivity)
      (by simp; positivity) fun a => ?_
    · have := hp'.2.1
      simp only at this ⊢
      linarith
    · have := hp'.2.2 a
      rw [dotProduct_sub] at this
      simpa [sub_eq_zero] using this
  · obtain ⟨i, hi⟩ := lebesgue_cover (y, L, 0) ⟨(y, L), hk, rfl⟩
    have hsub : ball (y, L, v) (ε / 2) ⊆ U i := fun q hq => hi (by
      rw [mem_ball] at hq ⊢
      have : dist (y, L, v) (y, L, (0 : complex_vector_main_multivariable_approximation (n + 1))) ≤ ε / 2 := by
        simpa [Prod.dist_eq] using fatou_component
      linarith [dist_triangle q (y, L, v) (y, L, 0)])
    have hxU := hsub (mem_ball_self (by positivity))
    obtain ⟨cone_satisfaction, h_poly_comb_prop⟩ := h_bound_70 i i.2 _ hxU
    have heq : (fun q => g i (τ q)) =ᶠ[𝓝 (y, L, v)] E :=
      eventually_of_mem (ball_mem_nhds _ (by positivity)) fun q hq => (h_bound_70 i i.2 q (hsub hq)).2.symm
    rw [h_poly_comb_prop]
    exact ⟨((hW i i.2 _ hxU.2.1).1.comp (hτ _)).congr heq, cone_satisfaction.1, cone_satisfaction.2.2⟩

end bounded_height_framework.main_multivariable_approximation
