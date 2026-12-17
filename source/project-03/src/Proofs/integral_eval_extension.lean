module
public import Proofs.integral_criterion_algebra_homs

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Filter Topology Polynomial

private theorem alg_hom_extension_integral_gaussian_theta_transformations {B A : Type} [CommRing B] [Algebra ℂ B] [CommRing A]
    [Algebra ℂ A] (f : B →ₐ[ℂ] A) (hf : Function.Injective f)
    (hint : ∀ a : A, ∃ p : Polynomial B, p.Monic ∧ p.eval₂ (f : B →+* A) a = 0)
    (y : B →ₐ[ℂ] ℂ) : ∃ x : A →ₐ[ℂ] ℂ, x.comp f = y := by
  let _ : Algebra B A := (f : B →+* A).toAlgebra
  have : Algebra.IsIntegral B A := ⟨fun a => hint a⟩
  have hsurj : Function.Surjective y := fun c => ⟨algebraMap ℂ B c, y.commutes c⟩
  have : (RingHom.ker y).IsMaximal := RingHom.ker_isMaximal_of_surjective y hsurj
  have existence_of_differentiable_determinant_function : RingHom.ker (algebraMap B A) ≤ RingHom.ker y := by
    intro b hb
    have hb' : f b = f 0 := by rw [map_zero]; exact hb
    rw [hf hb']
    exact Ideal.zero_mem _
  obtain ⟨Q, hQ, one_minus_eps_commutes_with_ad⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker y) existence_of_differentiable_determinant_function
  have key : ∀ b, Ideal.Quotient.mk Q (f b) = algebraMap ℂ (A ⧸ Q) (y b) := by
    intro b
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    have hb : b - algebraMap ℂ B (y b) ∈ RingHom.ker y := by
      simp [RingHom.mem_ker]
    rw [← one_minus_eps_commutes_with_ad] at hb
    have hb' : algebraMap B A (b - algebraMap ℂ B (y b)) ∈ Q := hb
    rw [map_sub] at hb'
    convert hb' using 2
    all_goals first | rfl | exact (f.commutes _).symm
  let _ : Field (A ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.IsIntegral ℂ (A ⧸ Q) := ⟨fun w => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨p, hp, h⟩ := hint a
    refine ⟨p.map (y : B →+* ℂ), hp.map _, ?_⟩
    have hc : (algebraMap ℂ (A ⧸ Q)).comp (y : B →+* ℂ) =
        (Ideal.Quotient.mk Q).comp (f : B →+* A) := RingHom.ext fun b => (key b).symm
    rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, h, map_zero]⟩
  let e : ℂ ≃ₐ[ℂ] A ⧸ Q :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ Q)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q), ?_⟩
  ext b
  change e.symm (Ideal.Quotient.mk Q (f b)) = y b
  rw [key b]
  exact e.symm_apply_eq.mpr rfl

private theorem root_norm_bound_gaussian_theta_transformations {q : Polynomial ℂ} (hq : q.Monic) {z : ℂ} (hz : q.IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hq.ne_zero hz
  have h2 : (q.cauchyBound : ℝ) ≤ 1 + ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
    have hs : (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) ≤
        ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖₊ :=
      Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖q.coeff i‖₊)
        (fun _ _ => zero_le) hi
    have hs' : (((Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) : NNReal) : ℝ) ≤
        ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
      have := NNReal.coe_le_coe.mpr hs
      simpa using this
    simp only [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one, NNReal.coe_add,
      NNReal.coe_one]
    linarith
  have h3 : ‖z‖ < q.cauchyBound := by exact_mod_cast h1
  linarith

section Subalgebra

variable {A : Type} [CommRing A] [Algebra ℂ A] {d : ℕ} {t : Fin d → A}

private def adjoin_eval_hom (hind : AlgebraicIndependent ℂ t) (σ : Fin d → ℂ) :
    Algebra.adjoin ℂ (Set.range t) →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval σ).comp hind.repr

private theorem adjoin_eval_hom_on_generators (hind : AlgebraicIndependent ℂ t) (σ : Fin d → ℂ) (i : Fin d) :
    adjoin_eval_hom hind σ ⟨t i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = σ i := by
  have h : hind.aevalEquiv (MvPolynomial.X i) =
      ⟨t i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ := Subtype.ext (by simp)
  simp [adjoin_eval_hom, AlgebraicIndependent.repr, ← h]

private theorem adjoin_eval_hom_unique (hind : AlgebraicIndependent ℂ t) {x : A →ₐ[ℂ] ℂ}
    {σ : Fin d → ℂ} (hx : ∀ i, x (t i) = σ i) (r : Algebra.adjoin ℂ (Set.range t)) :
    x r = adjoin_eval_hom hind σ r := by
  have h : x.comp (MvPolynomial.aeval t) = MvPolynomial.aeval σ := by
    ext i
    simp [hx]
  calc x r = x (MvPolynomial.aeval t (hind.repr r)) := by rw [hind.aeval_repr]
    _ = adjoin_eval_hom hind σ r := by rw [← AlgHom.comp_apply,    h]; rfl

private theorem adjoin_eval_hom_continuous (hind : AlgebraicIndependent ℂ t) {s : ℕ → Fin d → ℂ}
    {σ : Fin d → ℂ} (hs : Tendsto s atTop (𝓝 σ)) (r : Algebra.adjoin ℂ (Set.range t)) :
    Tendsto (fun n => adjoin_eval_hom hind (s n) r) atTop (𝓝 (adjoin_eval_hom hind σ r)) := by
  simp only [adjoin_eval_hom, AlgHom.comp_apply]
  exact ((MvPolynomial.continuous_eval _).tendsto σ).comp hs

private theorem minpoly_root_transfer (hind : AlgebraicIndependent ℂ t) {x : A →ₐ[ℂ] ℂ}
    {σ : Fin d → ℂ} (hx : ∀ i, x (t i) = σ i) {a : A}
    {p : Polynomial (Algebra.adjoin ℂ (Set.range t))} (hp : Polynomial.aeval a p = 0) :
    (p.map (adjoin_eval_hom hind σ).toRingHom).IsRoot (x a) := by
  have hc : (adjoin_eval_hom hind σ).toRingHom = (x : A →+* ℂ).comp (algebraMap _ A) :=
    RingHom.ext fun r => (adjoin_eval_hom_unique hind hx r).symm
  rw [Polynomial.IsRoot, Polynomial.eval_map, hc]
  refine (Polynomial.hom_eval₂ p (algebraMap _ A) (x : A →+* ℂ) a).symm.trans ?_
  rw [← Polynomial.aeval_def, hp, map_zero]

private theorem uniform_bound_exists_multivariable_power_series_bounds (hind : AlgebraicIndependent ℂ t)
    [Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range t)) A] {s : ℕ → Fin d → ℂ} {σ : Fin d → ℂ}
    (hs : Tendsto s atTop (𝓝 σ)) (x : ℕ → A →ₐ[ℂ] ℂ) (hx : ∀ n i, x n (t i) = s n i) (a : A) :
    ∃ C, ∀ n, ‖x n a‖ ≤ C := by
  obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := Algebra.adjoin ℂ (Set.range t)) a
  have hlim : Tendsto (fun n => 1 + ∑ i ∈ Finset.range p.natDegree,
      ‖adjoin_eval_hom hind (s n) (p.coeff i)‖) atTop (𝓝 (1 + ∑ i ∈ Finset.range p.natDegree,
      ‖adjoin_eval_hom hind σ (p.coeff i)‖)) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => (adjoin_eval_hom_continuous hind hs _).norm)
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  refine ⟨C, fun n => ?_⟩
  have bounded_integral_power_and_root := minpoly_root_transfer hind (hx n) (p := p) (by rwa [Polynomial.aeval_def])
  have h1 := root_norm_bound_gaussian_theta_transformations (hp.map _) bounded_integral_power_and_root
  rw [hp.natDegree_map] at h1
  simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  exact h1.trans (hC ⟨n, rfl⟩)

private theorem hom_ext_from_surjective_mv {m : ℕ} {f : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A}
    (hf : Function.Surjective f) {x y : A →ₐ[ℂ] ℂ}
    (h : ∀ k, x (f (MvPolynomial.X k)) = y (f (MvPolynomial.X k))) : x = y :=
  (AlgHom.cancel_right hf).mp (MvPolynomial.algHom_ext h)

private theorem incomparable_subrings_unit_element (hind : AlgebraicIndependent ℂ t)
    [Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range t)) A] {m : ℕ}
    (f : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) (hf : Function.Surjective f) (x₀ : A →ₐ[ℂ] ℂ) :
    ∃ ℓ : A, ∀ x : A →ₐ[ℂ] ℂ, (∀ i, x (t i) = x₀ (t i)) → x ℓ = x₀ ℓ → x = x₀ := by
  set F : Set (A →ₐ[ℂ] ℂ) := {x | ∀ i, x (t i) = x₀ (t i)}
  have hF : F.Finite := by
    have hroots : ∀ k : Fin m, ∃ T : Finset ℂ, ∀ x ∈ F, x (f (MvPolynomial.X k)) ∈ T := by
      intro k
      obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral
        (R := Algebra.adjoin ℂ (Set.range t)) (f (MvPolynomial.X k))
      refine ⟨(p.map (adjoin_eval_hom hind fun i => x₀ (t i)).toRingHom).roots.toFinset,
        fun x hx => ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hp.map _).ne_zero]
      exact minpoly_root_transfer hind hx (by rwa [Polynomial.aeval_def])
    choose T hT using hroots
    refine Set.Finite.of_finite_image
      (f := fun x : A →ₐ[ℂ] ℂ => fun k => x (f (MvPolynomial.X k))) ?_ ?_
    · refine (Set.Finite.pi (t := fun k => (T k : Set ℂ)) fun k => (T k).finite_toSet).subset ?_
      rintro _ ⟨x, hx, rfl⟩ k _
      exact hT k x hx
    · intro x _ y _ hxy
      exact hom_ext_from_surjective_mv hf fun k => congrFun hxy k
  set Q : (A →ₐ[ℂ] ℂ) → Polynomial ℂ := fun x => ∑ k : Fin m,
    Polynomial.C (x (f (MvPolynomial.X k)) - x₀ (f (MvPolynomial.X k))) * Polynomial.X ^ (k : ℕ)
  have hQ : ∀ x, x ≠ x₀ → Q x ≠ 0 := by
    intro x hx h0
    apply hx
    refine hom_ext_from_surjective_mv hf fun k => ?_
    have := Polynomial.ext_iff.mp h0 k
    simp only [Q, Polynomial.coeff_zero] at this
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k] at this
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
      exact sub_eq_zero.mp this
    · intro j _ hj
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h).symm hj
    · simp
  have ht_result : (⋃ x ∈ F \ {x₀}, {c : ℂ | (Q x).IsRoot c}).Finite :=
    (hF.subset Set.sdiff_subset).biUnion fun x hx => Polynomial.finite_setOfPred_isRoot (hQ x hx.2)
  obtain ⟨c, hc⟩ := ht_result.infinite_compl.nonempty
  refine ⟨∑ k : Fin m, c ^ (k : ℕ) • f (MvPolynomial.X k), fun x hx h_eval_eq_11 => ?_⟩
  by_contra kernel_nonzero
  apply hc
  refine Set.mem_biUnion (x := x) ⟨hx, kernel_nonzero⟩ ?_
  show (Q x).IsRoot c
  simp only [Q, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [map_sum, map_smul, smul_eq_mul] at h_eval_eq_11
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h_eval_eq_11
  rw [← h_eval_eq_11]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem realize_root_via_homomorphism [IsDomain A] (hind : AlgebraicIndependent ℂ t)
    [Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range t)) A] (ℓ : A) (σ : Fin d → ℂ) (z : ℂ)
    (hz : ((minpoly (Algebra.adjoin ℂ (Set.range t)) ℓ).map
      (adjoin_eval_hom hind σ).toRingHom).IsRoot z) :
    ∃ x : A →ₐ[ℂ] ℂ, (∀ i, x (t i) = σ i) ∧ x ℓ = z := by
  set R := Algebra.adjoin ℂ (Set.range t)
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  set μ := minpoly R ℓ
  have hℓ : IsIntegral R ℓ := Algebra.IsIntegral.isIntegral ℓ
  have hμ : μ.eval₂ (IsScalarTower.toAlgHom ℂ R A : R →+* A) ℓ = 0 := minpoly.aeval R ℓ
  have hz' : μ.eval₂ (adjoin_eval_hom hind σ : R →+* ℂ) z = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hz
    exact hz
  let spec_inclusion_localization : AdjoinRoot μ →ₐ[ℂ] A := AdjoinRoot.liftAlgHom μ (IsScalarTower.toAlgHom ℂ R A) ℓ hμ
  let y : AdjoinRoot μ →ₐ[ℂ] ℂ := AdjoinRoot.liftAlgHom μ (adjoin_eval_hom hind σ) z hz'
  have upper_half_apply : ∀ r : R, spec_inclusion_localization (AdjoinRoot.of μ r) = algebraMap R A r := fun r =>
    AdjoinRoot.liftAlgHom_of _ _ _ _ r
  have hinj : Function.Injective spec_inclusion_localization := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.liftAlgHom_mk] at hb
      exact AdjoinRoot.mk_eq_zero.mpr (minpoly.isIntegrallyClosed_dvd hℓ hb)
  have hint : ∀ a : A, ∃ p : Polynomial (AdjoinRoot μ), p.Monic ∧
      p.eval₂ (spec_inclusion_localization : AdjoinRoot μ →+* A) a = 0 := by
    intro a
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := R) a
    refine ⟨p.map (AdjoinRoot.of μ), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpa using 2
    exact RingHom.ext upper_half_apply
  obtain ⟨x, hx⟩ := alg_hom_extension_integral_gaussian_theta_transformations spec_inclusion_localization hinj hint y
  have hxy : ∀ b, x (spec_inclusion_localization b) = y b := fun b => by rw [← AlgHom.comp_apply, hx]
  refine ⟨x, fun i => ?_, ?_⟩
  · have h := hxy (AdjoinRoot.of μ ⟨t i, Algebra.subset_adjoin (Set.mem_range_self i)⟩)
    rw [upper_half_apply, AdjoinRoot.liftAlgHom_of, adjoin_eval_hom_on_generators] at h
    exact h
  · have h := hxy (AdjoinRoot.root μ)
    rwa [AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_root] at h

end Subalgebra

private theorem eval_mv_polynomial_via_hom {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (f : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) (y : A →ₐ[ℂ] ℂ) (P : MvPolynomial (Fin m) ℂ) :
    y (f P) = MvPolynomial.eval (fun k => y (f (MvPolynomial.X k))) P := by
  have e : y.comp f = MvPolynomial.aeval (fun k => y (f (MvPolynomial.X k))) :=
    MvPolynomial.algHom_ext fun k => by simp
  rw [← MvPolynomial.coe_aeval_eq_eval, ← e]
  rfl

private theorem tendsto_eval_mv_polynomial_gaussian_theta_transformations {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (f : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) {l : Filter ℕ} (y : ℕ → A →ₐ[ℂ] ℂ)
    {v : Fin m → ℂ} (h : Tendsto (fun n k => y n (f (MvPolynomial.X k))) l (𝓝 v))
    (P : MvPolynomial (Fin m) ℂ) :
    Tendsto (fun n => y n (f P)) l (𝓝 (MvPolynomial.eval v P)) := by
  have e : (fun n => y n (f P)) =
      fun n => MvPolynomial.eval (fun k => y n (f (MvPolynomial.X k))) P :=
    funext fun n => eval_mv_polynomial_via_hom f (y n) P
  rw [e]
  exact ((MvPolynomial.continuous_eval P).tendsto v).comp h

theorem roots_continuous_in_coefficients_implies_algebra_hom_extension_limit : implication_prop_1 := by
  intro hroots A _ _ _ _ d t hind hint x₀ s hs
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    ‹Algebra.FiniteType ℂ A›
  obtain ⟨ℓ, hsep⟩ := incomparable_subrings_unit_element hind f hf x₀
  set R := Algebra.adjoin ℂ (Set.range t)
  have hℓ : IsIntegral R ℓ := Algebra.IsIntegral.isIntegral ℓ
  set μ := minpoly R ℓ
  have hμ : μ.Monic := minpoly.monic hℓ
  have total_coeff_degree : 0 < μ.natDegree := minpoly.natDegree_pos hℓ
  set σ : Fin d → ℂ := fun i => x₀ (t i)
  set q : (Fin d → ℂ) → Polynomial ℂ := fun τ => μ.map (adjoin_eval_hom hind τ).toRingHom
  have hqm : ∀ τ, (q τ).Monic := fun τ => hμ.map _
  have h_fourth_component_3 : ∀ τ, (q τ).natDegree = μ.natDegree := fun τ => hμ.natDegree_map _
  have hz₀ : (q σ).IsRoot (x₀ ℓ) :=
    minpoly_root_transfer hind (fun i => rfl) (minpoly.aeval R ℓ)
  have box_extension_bound : ∀ n, ∃ z, (q (s n)).IsRoot z ∧
      ∀ w, (q (s n)).IsRoot w → ‖z - x₀ ℓ‖ ≤ ‖w - x₀ ℓ‖ := by
    intro n
    have kernel_nonzero : ((q (s n)).roots.toFinset).Nonempty := by
      obtain ⟨w, hw⟩ := Complex.exists_root (f := q (s n)) (by
        rw [Polynomial.degree_eq_natDegree (hqm _).ne_zero, h_fourth_component_3]
        exact_mod_cast total_coeff_degree)
      exact ⟨w, by rw [Multiset.mem_toFinset, Polynomial.mem_roots (hqm _).ne_zero]; exact hw⟩
    obtain ⟨z, hz, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image _ (fun w => ‖w - x₀ ℓ‖) kernel_nonzero
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hqm _).ne_zero] at hz
    refine ⟨z, hz, fun w hw => exists_orthogonal_nilpotent_element w ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hqm _).ne_zero]
    exact hw
  choose z hz hz_prop using box_extension_bound
  have h_cone_admissibility : ∀ n, ∃ x : A →ₐ[ℂ] ℂ, (∀ i, x (t i) = s n i) ∧ x ℓ = z n := fun n =>
    realize_root_via_homomorphism hind ℓ (s n) (z n) (hz n)
  choose x hxt h_eval_eq_11 using h_cone_admissibility
  have tendsto_z_nhds : Tendsto z atTop (𝓝 (x₀ ℓ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hroots (q σ) (hqm σ) (x₀ ℓ) hz₀ ε hε
    have h_deg : ∀ᶠ n in atTop, ∀ i, ‖(q (s n)).coeff i - (q σ).coeff i‖ < δ := by
      have hfin : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (μ.natDegree + 1),
          ‖(q (s n)).coeff i - (q σ).coeff i‖ < δ := by
        rw [Filter.eventually_all_finset]
        intro i _
        have := (adjoin_eval_hom_continuous hind hs (μ.coeff i)).eventually (Metric.ball_mem_nhds _ hδ)
        filter_upwards [this] with n hn
        simpa [q, Polynomial.coeff_map, dist_eq_norm] using hn
      filter_upwards [hfin] with n hn i
      by_cases hi : i ∈ Finset.range (μ.natDegree + 1)
      · exact hn i hi
      · have hlt : μ.natDegree < i := by
          simp only [Finset.mem_range, not_lt] at hi
          omega
        simp [q, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, hδ]
    filter_upwards [h_deg] with n hn
    obtain ⟨w, hw, h_wd_eq⟩ := H (q (s n)) (hqm _) (by rw [h_fourth_component_3, h_fourth_component_3]) hn
    rw [dist_eq_norm]
    exact (hz_prop n w hw).trans_lt h_wd_eq
  set u : ℕ → Fin m → ℂ := fun n k => x n (f (MvPolynomial.X k))
  have hbound : ∃ C, ∀ n, ‖u n‖ ≤ C := by
    choose C hC using fun k : Fin m => uniform_bound_exists_multivariable_power_series_bounds hind hs x hxt (f (MvPolynomial.X k))
    have valuation_compat_3 : 0 ≤ ∑ k, |C k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    refine ⟨∑ k, |C k|, fun n => (pi_norm_le_iff_of_nonneg valuation_compat_3).mpr fun k => ?_⟩
    exact (hC k n).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)))
  obtain ⟨C, hC⟩ := hbound
  have hgen : Tendsto u atTop (𝓝 fun k => x₀ (f (MvPolynomial.X k))) := by
    refine tendsto_of_subseq_tendsto fun poincare_series_poincare_series_automorphic_2 hns => ?_
    obtain ⟨v, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
      (Metric.isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := C))
      (x := fun n => u (poincare_series_poincare_series_automorphic_2 n)) (fun n => by rw [mem_closedBall_zero_iff]; exact hC _)
    refine ⟨φ, ?_⟩
    set y : ℕ → A →ₐ[ℂ] ℂ := fun n => x (poincare_series_poincare_series_automorphic_2 (φ n))
    have hy : Tendsto (fun n k => y n (f (MvPolynomial.X k))) atTop (𝓝 v) := hlim
    have existence_of_differentiable_determinant_function : ∀ P, f P = 0 → MvPolynomial.eval v P = 0 := by
      intro P hP
      have h1 := tendsto_eval_mv_polynomial_gaussian_theta_transformations f y hy P
      simp only [hP, map_zero] at h1
      exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
    let x' : A →ₐ[ℂ] ℂ := AlgHom.liftOfSurjective f hf (MvPolynomial.aeval v) (fun P hP => by
      simpa [RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using existence_of_differentiable_determinant_function P hP)
    have eval_extension : ∀ P, x' (f P) = MvPolynomial.eval v P := fun P => by
      simp [x']
    have hconv : ∀ a, Tendsto (fun n => y n a) atTop (𝓝 (x' a)) := by
      intro a
      obtain ⟨P, rfl⟩ := hf a
      rw [eval_extension]
      exact tendsto_eval_mv_polynomial_gaussian_theta_transformations f y hy P
    have hsub : Tendsto (fun n => poincare_series_poincare_series_automorphic_2 (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
    have h_x_eq_x0 : ∀ i, x' (t i) = x₀ (t i) := by
      intro i
      refine tendsto_nhds_unique (hconv (t i)) ?_
      simp only [y, hxt]
      exact ((continuous_apply i).tendsto _).comp (hs.comp hsub)
    have h_x_eq_at_l : x' ℓ = x₀ ℓ := by
      refine tendsto_nhds_unique (hconv ℓ) ?_
      simp only [y, h_eval_eq_11]
      exact tendsto_z_nhds.comp hsub
    have hx' := hsep x' h_x_eq_x0 h_x_eq_at_l
    have boolean_component_weight : v = fun k => x₀ (f (MvPolynomial.X k)) := by
      funext k
      rw [← hx', eval_extension, MvPolynomial.eval_X]
    rw [← boolean_component_weight]
    exact hlim
  refine ⟨x, hxt, fun a => ?_⟩
  obtain ⟨P, rfl⟩ := hf a
  rw [eval_mv_polynomial_via_hom f x₀]
  exact tendsto_eval_mv_polynomial_gaussian_theta_transformations f x hgen P

end bounded_height_framework.gaussian_theta_transformations
