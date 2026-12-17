import Proofs.analytic_chart_structure
import Proofs.spec_morphism_factorization
import Proofs.etale_local_analytic_coords
import Proofs.additive_map_agreement

namespace kz_exponential_property.standard_etale_charts

open galois_stabilizer_arithmetic Filter Topology
section
open Polynomial etale_algebra_analytic_topology
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}
  [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

theorem standard_etale_local_chart_standard_etale_charts [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S] (o : S →ₐ[F] ℂ) :
    ∃ e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ), o ∈ e.source ∧
      (∀ w l, e w l = w (algebraMap (MvPolynomial (Fin n) F) S (.X l)) -
        o (algebraMap (MvPolynomial (Fin n) F) S (.X l))) ∧
      ∀ a, AnalyticAt ℂ (fun x => e.symm x a) 0 := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  let t : Fin n → S := fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)
  let c : (S →ₐ[F] ℂ) → (Fin n → ℂ) × ℂ := fun w => (fun l => w (t l), w P.x)
  have cc : Continuous c := (continuous_pi fun l => evaluation_continuous_etale_algebra_analytic_topology _).prodMk (evaluation_continuous_etale_algebra_analytic_topology _)
  have h0 : ∀ w : S →ₐ[F] ℂ, w.comp (IsScalarTower.toAlgHom F _ S) = MvPolynomial.aeval (c w).1 :=
    fun w => MvPolynomial.algHom_ext fun l => by simp [c, t]
  have h1 : ∀ (w : S →ₐ[F] ℂ) (q : (MvPolynomial (Fin n) F)[X]),
      w (aeval P.x q) = ev q (c w) := fun w q => by
    rw [ev, ← h0]
    exact hom_eval₂ q _ (w : S →+* ℂ) P.x
  have hf : ∀ w, ev P.f (c w) = 0 := fun w => by rw [← h1, P.hasMap.1, map_zero]
  have hg : ∀ w, ev P.g (c w) ≠ 0 := fun w => h1 w _ ▸ (P.hasMap.2.map w).ne_zero
  choose p k hp using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have h2 : ∀ (w : S →ₐ[F] ℂ) a, w a = ev (p a) (c w) / ev P.g (c w) ^ k a := fun w a => by
    rw [eq_div_iff (pow_ne_zero _ (hg w)), ← h1, ← h1, ← hp, map_mul, map_pow]
  have h3 : ∀ z, ev P.f z = 0 → ev P.g z ≠ 0 → ∃ w, c w = z := fun z a b => by
    let _ := (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ).toAlgebra
    have : IsScalarTower F (MvPolynomial (Fin n) F) ℂ :=
      .of_algebraMap_eq fun a => ((MvPolynomial.aeval z.1).commutes a).symm
    let u := (P.lift z.2 ⟨a, b.isUnit⟩).comp P.equivRing.toAlgHom
    exact ⟨u.restrictScalars F, Prod.ext (funext fun l => (u.commutes _).trans
      (MvPolynomial.aeval_X _ _)) 
        ((congrArg (P.lift z.2 ⟨a, b.isUnit⟩) P.equivRing_x).trans (P.lift_X _ _))⟩
  have := Nonempty.intro o
  choose! m hm using h3
  obtain ⟨φ₀, f1, f2, parametric_hypotheses_imply_cardinality_bound⟩ := ev_local_inverse_analytic P.f (z := c o)
    (h1 o _ ▸ (P.hasMap.isUnit_derivative_f.map o).ne_zero)
  obtain ⟨φ, f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and⟩ : ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      c o ∈ φ.source ∧ (∀ y, φ y = (y.1, ev P.f y)) ∧ AnalyticAt ℂ φ.symm (φ (c o)) ∧
      ∀ y ∈ φ.source, ev P.g y ≠ 0 :=
    ⟨φ₀.restrOpen _ (isOpen_ne_fun (ev_continuous P.g) continuous_const), ⟨f1, hg o⟩, f2, parametric_hypotheses_imply_cardinality_bound,
      fun _ h => h.2⟩
  let j : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun x => (x + (c o).1, 0)
  have transition_matrix_e7_padic_matrix_and_dense_action : ∀ x, AnalyticAt ℂ j x := fun x => (analyticAt_id.add analyticAt_const).prod analyticAt_const
  have tau_power_action : Continuous j := by fun_prop
  have h4 : ∀ w, j ((c w).1 - (c o).1) = φ (c w) := fun w => by simp [j, f2, hf]
  have h5 : ∀ x, j x ∈ φ.target → c (m (φ.symm (j x))) = φ.symm (j x) := fun x hx =>
    hm _ (congrArg Prod.snd ((f2 _).symm.trans (φ.right_inv hx))) (pair_four_eq_and _ (φ.map_target hx))
  let e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ) :=
    { toFun w := (c w).1 - (c o).1
      invFun x := m (φ.symm (j x))
      source := c ⁻¹' φ.source
      target := j ⁻¹' φ.target
      map_source' w hw := by rw [Set.mem_preimage, h4]; exact φ.map_source hw
      map_target' x hx := by rw [Set.mem_preimage, h5 x hx]; exact φ.map_target hx
      left_inv' w hw := AlgHom.ext fun a => by rw [h4, φ.left_inv hw, h2, hm _ (hf w) (hg w), ← h2]
      right_inv' x hx := by
        rw [h5 x hx, sub_eq_iff_eq_add]
        exact congrArg Prod.fst ((f2 _).symm.trans (φ.right_inv hx))
      open_source := φ.open_source.preimage cc
      open_target := φ.open_target.preimage tau_power_action
      continuousOn_toFun := (cc.fst.sub continuous_const).continuousOn
      continuousOn_invFun := pair_shift.continuousOn_iff.2 (continuousOn_pi.2 fun a => by
        have reduction_coordinate_height_dichotomy := φ.continuousOn_symm.comp tau_power_action.continuousOn (Set.mapsTo_preimage _ _)
        exact (((ev_continuous (p a)).comp_continuousOn reduction_coordinate_height_dichotomy).div
          (((ev_continuous P.g).comp_continuousOn reduction_coordinate_height_dichotomy).pow (k a))
          fun x hx => pow_ne_zero _ (pair_four_eq_and _ (φ.map_target hx))).congr fun x hx =>
            (h2 _ a).trans (by rw [h5 x hx]; rfl)) }
  have e0 : e o = 0 := sub_self _
  have e1 : ∀ᶠ x in 𝓝 0, x ∈ e.target := e.open_target.mem_nhds (e0 ▸ e.map_source f1)
  refine ⟨e, f1, fun _ _ => rfl, fun a => ?_⟩
  · have reduction_coordinate_height_dichotomy := parametric_hypotheses_imply_cardinality_bound.comp_of_eq (transition_matrix_e7_padic_matrix_and_dense_action 0) (by rw [← h4, sub_self])
    exact (((ev_analytic_at (p a) _).comp reduction_coordinate_height_dichotomy).div (((ev_analytic_at P.g _).comp reduction_coordinate_height_dichotomy).pow (k a))
      (pow_ne_zero _ (pair_four_eq_and _ (φ.map_target e1.self_of_nhds)))).congr (e1.mono fun x hx =>
        ((h2 _ a).trans (by rw [show c (e.symm x) = _ from h5 x hx]; rfl)).symm)

end

section
open normed_space_linearization Metric

theorem additive_fderiv_is_linear {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : V →+ W} {L : V →L[ℝ] W} (h : HasFDerivAt F L 0) (v : V) :
    F v = L v := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (h.lim v (c := fun n : ℕ => (n : ℝ)) (l := atTop)
      (tendsto_natCast_atTop_atTop.congr fun n => by simp))
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [zero_add, map_zero, sub_zero, Nat.cast_smul_eq_nsmul, ← map_nsmul, nat_smul_inv_nat_smul_id_normed_space_linearization hn]

theorem compact_group_exponential_classification_standard_etale_charts {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {g : ℕ} {e : OpenPartialHomeomorph G (Fin g → ℂ)}
    (he : triple_valuation_structure e) (hd : ∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : G => x ^ N) :
    ∃ ex : (Fin g → ℂ) →+ Additive G, Function.Surjective ex ∧ DiscreteTopology ex.ker ∧
      Submodule.span ℝ (ex.ker : Set (Fin g → ℂ)) = ⊤ ∧
      (∃ k : (Fin g → ℂ) → Fin g → ℂ, (∀ᶠ v in 𝓝 0, (ex v).toMul = e.symm (k v)) ∧ k 0 = 0 ∧
        HasFDerivAt k (ContinuousLinearMap.id ℂ _) 0) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E →+ Additive G)
        (L : E →L[ℝ] (Fin g → ℂ)), Tendsto (fun v => (w v).toMul) (𝓝 0) (𝓝 1) →
        HasFDerivAt (fun v => e (w v).toMul) L 0 → ∀ v, w v = ex (L v) := by
  classical
  have u0 : e.symm 0 = 1 := he.zero ▸ e.left_inv he.mem
  have t0 : Tendsto e.symm (𝓝 0) (𝓝 1) := he.zero ▸ e.tendsto_symm he.mem
  have t1 : Tendsto e (𝓝 1) (𝓝 0) := he.zero ▸ (e.continuousAt he.mem).tendsto
  have l1 : ∀ᶠ a in 𝓝 1, e.symm (e a) = a := e.eventually_left_inverse he.mem
  have q_times_H1_times_exp_le_H1_pi : ∀ᶠ x in 𝓝 0, e (e.symm x) = x := he.zero ▸ e.eventually_right_inverse' he.mem
  have p1 : Tendsto (Prod.fst : (Fin g → ℂ) × (Fin g → ℂ) → _) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto 0
  have p2 : Tendsto (Prod.snd : (Fin g → ℂ) × (Fin g → ℂ) → _) (𝓝 0) (𝓝 0) :=
    continuous_snd.tendsto 0
  have tm : ∀ {f f' : (Fin g → ℂ) × (Fin g → ℂ) → Fin g → ℂ}, Tendsto f (𝓝 0) (𝓝 0) →
      Tendsto f' (𝓝 0) (𝓝 0) → Tendsto (fun z => e.symm (f z) * e.symm (f' z)) (𝓝 0) (𝓝 1) :=
    fun h h' => by simpa using (t0.comp h).mul (t0.comp h')
  obtain ⟨l, a0, a1, a2⟩ := linearization_of_analytic_addition he.law (q_times_H1_times_exp_le_H1_pi.mono fun x h => by simp [u0, h])
    (q_times_H1_times_exp_le_H1_pi.mono fun x h => by simp [u0, h]) (by
      filter_upwards [(tm p1 p2).eventually l1, (tm p1 p1).eventually l1,
        (tm p2 p2).eventually l1] with z h1 h2 h3
      simp only [h1, h2, h3]
      rw [mul_mul_mul_comm])
  replace a1 : HasStrictFDerivAt l (ContinuousLinearEquiv.refl ℝ (Fin g → ℂ) :
    (Fin g → ℂ) →L[ℝ] Fin g → ℂ) 0 := a1
  obtain ⟨k, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ : ∃ k : (Fin g → ℂ) → Fin g → ℂ, (∀ᶠ x in 𝓝 0, k (l x) = x) ∧
      (∀ᶠ x in 𝓝 0, l (k x) = x) ∧ HasFDerivAt k (ContinuousLinearMap.id ℝ _) 0 :=
    ⟨_, a1.eventually_left_inverse, by simpa only [a0] using a1.eventually_right_inverse,
      by simpa only [a0] using! a1.to_localInverse.hasFDerivAt⟩
  have drop_first_var_aeval : k 0 = 0 := by simpa only [a0] using ceiling_quotient_formula.self_of_nhds
  have t2 : Tendsto k (𝓝 0) (𝓝 0) := by simpa only [drop_first_var_aeval] using unit_shift_lemma.continuousAt.tendsto
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [a0] using a1.continuousAt.tendsto
  have pair : ∀ {f f' : (Fin g → ℂ) × (Fin g → ℂ) → Fin g → ℂ}, Tendsto f (𝓝 0) (𝓝 0) →
      Tendsto f' (𝓝 0) (𝓝 0) → Tendsto (fun z => (f z, f' z)) (𝓝 0) (𝓝 0) :=
    fun h h' => h.prodMk_nhds h'
  obtain ⟨F, hF⟩ := fractional_ideal_norm_extension (E := fun v => Additive.ofMul (e.symm (k v))) (by
    have h1 := tm (t2.comp p1) (t2.comp p2)
    filter_upwards [(pair (t2.comp p1) (t2.comp p2)).eventually a2, p1.eventually degree_formula_local_embedding_approximation,
      p2.eventually degree_formula_local_embedding_approximation, h1.eventually l1, (t1.comp h1).eventually ceiling_quotient_formula] with z h2 h3 h4 h5 reduction_coordinate_height_dichotomy
    simp only [Function.comp] at h2 h5 reduction_coordinate_height_dichotomy
    rw [h3, h4] at h2
    rw [← h2, reduction_coordinate_height_dichotomy, h5]
    rfl)
  have symplectic_action_implies_matrix_en : Tendsto (fun v => (F v).toMul) (𝓝 0) (𝓝 1) :=
    (t0.comp t2).congr' (hF.mono fun v h => by simp [h])
  have exponential_size_bound : ∀ᶠ a in 𝓝 1, F (l (e a)) = Additive.ofMul a := by
    filter_upwards [(bound_on_bind_one_pow_lie_lattice_entry_bounds.comp t1).eventually hF, t1.eventually ceiling_quotient_formula, l1] with a h1 h2 h3
    simpa only [Function.comp, h2, h3] using h1
  have hs : Function.Surjective F := fun a => by
    let H : Subgroup G := F.range.toSubgroup'
    have h1 : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (exponential_size_bound.mono fun a h => ⟨_, h⟩)
    have := H.quotient_finite_of_isOpen h1
    obtain ⟨b, hb⟩ := hd H.index H.index_ne_zero_of_finite a.toMul
    have h2 : a.toMul ∈ H := hb ▸ H.pow_index_mem b
    exact h2
  refine ⟨F, hs, ?_, ?_, ⟨k, hF.mono fun v h => congrArg Additive.toMul h, drop_first_var_aeval,
    hasFDerivAt_of_restrictScalars ℝ unit_shift_lemma rfl⟩, fun E _ _ w L height_decrease_and_nor_bound_conclusion h2 => ?_⟩
  · have h1 : ∀ᶠ v in 𝓝 0, F v = 0 → v = 0 := by
      filter_upwards [hF, t2.eventually q_times_H1_times_exp_le_H1_pi, degree_formula_local_embedding_approximation] with v h1 h2 h3 h4
      have h5 : e.symm (k v) = 1 := h1.symm.trans h4
      rw [← h3, ← h2, h5, he.zero, a0]
    obtain ⟨U, h2, h3, h4⟩ := _root_.eventually_nhds_iff.1 h1
    refine discreteTopology_iff_isOpen_singleton_zero.2 ⟨U, h3, Set.ext fun v => ⟨fun h => ?_, ?_⟩⟩
    · exact Subtype.ext (h2 _ h v.2)
    · rintro rfl
      exact h4
  · have h1 : ∀ᶠ a in 𝓝 (1 : G), ∃ v, ‖v‖ ≤ 1 ∧ F v = Additive.ofMul a := by
      filter_upwards [exponential_size_bound, (bound_on_bind_one_pow_lie_lattice_entry_bounds.comp t1).eventually (closedBall_mem_nhds 0 one_pos)] with a h h'
      exact ⟨_, mem_closedBall_zero_iff.1 h', h⟩
    obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover
      (fun a : G => {b | ∃ v, ‖v‖ ≤ 1 ∧ F v = Additive.ofMul (a⁻¹ * b)}) fun a =>
        ((continuous_const_mul a⁻¹).tendsto' a 1 (inv_mul_cancel a)).eventually h1
    choose s hs using hs
    refine bounded_set_spans_full_space (R := 1 + ∑ a ∈ T, ‖s (Additive.ofMul a)‖) fun v => ?_
    obtain ⟨a, h2, w, h3, h4⟩ := Set.mem_iUnion₂.1 (hT.ge (Set.mem_univ (F v).toMul))
    refine ⟨v - (w + s (Additive.ofMul a)), ?_, ?_⟩
    · simp [h4, hs]
    · rw [sub_sub_cancel]
      exact (norm_add_le _ _).trans (add_le_add h3
        (Finset.single_le_sum (f := fun a => ‖s (Additive.ofMul a)‖) (fun _ _ => norm_nonneg _) h2))
  · have q_bracket_bound : Tendsto (Prod.fst : E × E → _) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    have pm_identity : Tendsto (Prod.snd : E × E → _) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
    obtain ⟨F', hF'⟩ := fractional_ideal_norm_extension (E := fun v => l (e (w v).toMul)) (by
      filter_upwards [((t1.comp (height_decrease_and_nor_bound_conclusion.comp q_bracket_bound)).prodMk_nhds (t1.comp (height_decrease_and_nor_bound_conclusion.comp pm_identity))).eventually a2,
        (height_decrease_and_nor_bound_conclusion.comp q_bracket_bound).eventually l1, (height_decrease_and_nor_bound_conclusion.comp pm_identity).eventually l1] with z h3 h4 h5
      simp only [Function.comp] at h3 h4 h5
      rw [← h3, h4, h5, map_add, toMul_add])
    have h3 : HasFDerivAt F' L 0 := by
      have reduction_coordinate_height_dichotomy : (fun v => e (w v).toMul) 0 = 0 := by simp [he.zero]
      have h4 := HasFDerivAt.comp (0 : E) (reduction_coordinate_height_dichotomy.symm ▸ a1.hasFDerivAt) h2
      exact (h4.congr_of_eventuallyEq hF').congr_fderiv (by ext; simp)
    refine away_ring_hom_ext (F := w) (F' := F.comp L.toLinearMap.toAddMonoidHom) ?_
    filter_upwards [hF', height_decrease_and_nor_bound_conclusion.eventually exponential_size_bound] with v h4 h5
    rw [additive_fderiv_is_linear h3] at h4
    exact h5.symm.trans (congrArg F h4.symm)

end

section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

structure derivation_structure_standard_etale_charts (ρ : S →+* ℂ) (i : F →+* S) {M : Type} [AddCommGroup M] [Module ℂ M] (D : S →+ M) :
    Prop where
  mul : ∀ a b, D (a * b) = ρ a • D b + ρ b • D a
  const : ∀ r, D (i r) = 0

def greedy_basis_inductive (o : S →+* F) (i : F →+* S) (t : Fin n → S) (a x : S) (d : F) : Prop :=
  ∃ c : Fin n → F, ∀ (e : F →+* ℂ) (M : Type) [AddCommGroup M] [Module ℂ M] (D : S →+ M),
    derivation_structure_standard_etale_charts (e.comp o) i D → D a = e d • D x + ∑ l, e (c l) • D (t l)

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

theorem greedy_basis_inductive.add (h : greedy_basis_inductive o i t a x d) (h' : greedy_basis_inductive o i t b x d') : greedy_basis_inductive o i t (a + b) x (d + d') := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c', fun e M _ _ D hD => ?_⟩
  simp only [map_add, h e M D hD, h' e M D hD, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem greedy_basis_inductive.mul (h : greedy_basis_inductive o i t a x d) (h' : greedy_basis_inductive o i t b x d') :
    greedy_basis_inductive o i t (a * b) x (o a * d' + o b * d) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨o a • c' + o b • c, fun e M _ _ D hD => ?_⟩
  rw [hD.mul, h e M D hD, h' e M D hD]
  simp only [map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, smul_add, Finset.smul_sum, RingHom.comp_apply]
  abel

theorem greedy_basis_inductive.const (r : F) : greedy_basis_inductive o i t (i r) x 0 := ⟨0, fun e M _ _ D hD => by simp [hD.const]⟩

theorem greedy_basis_inductive.almost_leq_of_scaled (h : greedy_basis_inductive o i t (a * b) x 0) (h' : greedy_basis_inductive o i t b x 0) (hb : o b ≠ 0) :
    greedy_basis_inductive o i t a x 0 := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨(o b)⁻¹ • (c - o a • c'), fun e M _ _ D hD => ?_⟩
  have := h e M D hD
  rw [hD.mul, h' e M D hD, map_zero, zero_smul, zero_add, zero_add, ← eq_sub_iff_add_eq',
    RingHom.comp_apply, ← eq_inv_smul_iff₀ ((map_ne_zero e).2 hb)] at this
  rw [this]
  simp only [map_zero, zero_smul, zero_add, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul,
    map_inv₀, map_sub, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    RingHom.comp_apply]

open Polynomial in
theorem standard_etale_zero_derivative_standard_etale_charts [Algebra F S] [Algebra (MvPolynomial (Fin n) F) S]
    [IsScalarTower F (MvPolynomial (Fin n) F) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S] (o : S →+* F) (a y : S) :
    greedy_basis_inductive o (algebraMap F S) (fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)) a y 0 := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  have h1 : ∀ (x : S) (r : MvPolynomial (Fin n) F), greedy_basis_inductive o (algebraMap F S)
      (fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)) (algebraMap _ S r) x 0 := fun x r => by
    induction r using MvPolynomial.induction_on with
    | C r => exact IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n) F) S r ▸ greedy_basis_inductive.const r
    | add p q hp hq => simpa using hp.add hq
    | mul_X p l hp =>
      simpa using hp.mul (b := algebraMap (MvPolynomial (Fin n) F) S (.X l)) (d' := 0)
        ⟨Pi.single l 1, fun e M _ _ D _ => by simp [Pi.single_apply, apply_ite e, ite_smul]⟩
  have h2 : ∀ q : (MvPolynomial (Fin n) F)[X], greedy_basis_inductive o (algebraMap F S)
      (fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)) (aeval P.x q) P.x
      (o (aeval P.x (derivative q))) := fun q => by
    induction q using Polynomial.induction_on with
    | C r => simpa using h1 P.x r
    | add p q hp hq => simpa using hp.add hq
    | monomial k r h =>
      have := h.mul (b := P.x) (d' := 1) ⟨0, fun e M _ _ D _ => by simp⟩
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X]
      simpa only [map_mul, map_add, aeval_X, mul_one, add_comm, mul_comm (o P.x)] using this
  have h3 : ∀ q : (MvPolynomial (Fin n) F)[X], greedy_basis_inductive o (algebraMap F S)
      (fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)) (aeval P.x q) y 0 := fun q => by
    obtain ⟨c, hc⟩ := h2 P.f
    obtain ⟨c', hc'⟩ := h2 q
    have u := (P.hasMap.isUnit_derivative_f.map o).ne_zero
    refine ⟨c' - (o (aeval P.x (derivative q)) * (o (aeval P.x (derivative P.f)))⁻¹) • c,
      fun e M _ _ D hD => ?_⟩
    have := hc e M D hD
    rw [P.hasMap.1, map_zero, eq_comm, add_eq_zero_iff_eq_neg,
      ← eq_inv_smul_iff₀ ((map_ne_zero e).2 u)] at this
    rw [hc' e M D hD, this]
    simp only [map_zero, zero_smul, zero_add, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul,
      map_inv₀, map_sub, mul_smul, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_neg]
    abel
  obtain ⟨p, k, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
  rw [← map_pow] at hp
  exact greedy_basis_inductive.almost_leq_of_scaled (hp ▸ h3 p) (h3 _) (by
    rw [map_pow]; exact ((P.hasMap.2.pow k).map o).ne_zero)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem derivation_from_differentiable_family {Z : E → S →+* ℂ} {e : F →+* ℂ} (h1 : ∀ x q, Z x (i q) = e q)
    (h2 : ∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) : ∃ D : S →+ (E →L[ℂ] ℂ),
      derivation_structure_standard_etale_charts (Z 0) i D ∧ ∀ a, D a = fderiv ℂ (fun x => Z x a) 0 :=
  ⟨AddMonoidHom.mk' (fun a => fderiv ℂ (fun x => Z x a) 0) fun a b => by
    simp only [map_add]; exact fderiv_fun_add (h2 a) (h2 b),
    ⟨fun a b => by simpa only [map_mul, AddMonoidHom.mk'_apply] using fderiv_fun_mul (h2 a) (h2 b),
      fun r => by simp [h1]⟩, fun _ => rfl⟩

end

theorem maximal_ideal_height_eq_num_vars (K : Type) [Field K] : ∀ (s : ℕ) (m : Ideal (MvPolynomial (Fin s) K))
    [m.IsMaximal], m.height = s
  | 0, m, _ => by
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsMaximal.ne_top ‹m.IsMaximal›)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h
    exact nonpos_iff_eq_zero.mp (WithBot.coe_le_coe.mp (h.trans_eq (by simp)))
  | s + 1, m, _ => by
    let e := (MvPolynomial.finSuccEquiv K s).toRingEquiv
    have : (m.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : ((m.map e).under (MvPolynomial (Fin s) K)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing _
    have : (m.map e).LiesOver ((m.map e).under (MvPolynomial (Fin s) K)) := ⟨rfl⟩
    rw [← e.height_map m, Polynomial.height_eq_height_add_one ((m.map e).under _), maximal_ideal_height_eq_num_vars K s]
    rfl

theorem dim_le_s_of_adic_system {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] {n : ℕ} (h : Algebra.trdeg K R ≤ n) : ringKrullDim R ≤ n := by
  obtain ⟨s, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg K R
  have h1 := (trdeg_le_of_injective g hg).trans h
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  let _ := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) R := ⟨hi⟩
  refine (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g.toRingHom) fun p q hpq =>
    Ideal.IsIntegral.comap_lt_comap (R := MvPolynomial (Fin s) K) hpq).trans ?_
  rw [← ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simpa using h1

end kz_exponential_property.standard_etale_charts
