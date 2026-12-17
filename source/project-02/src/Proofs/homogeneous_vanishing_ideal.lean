import Proofs.ideal_sheaf_implication_chain

namespace bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian

open MvPolynomial

variable {k : Type} [Field k] {N : ℕ}

def homogeneous_vanishing_ideal_set {K : Type} [CommRing K] [Algebra k K] (x : Fin N → K) :
    Set (MvPolynomial (Fin N) k) :=
  {G | (∃ e, G.IsHomogeneous e) ∧ aeval x G = 0}

theorem finite_generation_homogeneous_vanishing {K : Type} [CommRing K] [Algebra k K] (x : Fin N → K) :
    ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin N) k), (∀ j, G j ∈ homogeneous_vanishing_ideal_set x) ∧
      Ideal.span (Set.range G) = Ideal.span (homogeneous_vanishing_ideal_set (k := k) x) := by
  classical
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Ideal.span (homogeneous_vanishing_ideal_set (k := k) x))
  have hfin : ∀ t ∈ T, ∃ U : Finset (MvPolynomial (Fin N) k),
      (U : Set _) ⊆ homogeneous_vanishing_ideal_set (k := k) x ∧ t ∈ Ideal.span (U : Set _) := fun t ht =>
    Submodule.mem_span_finite_of_mem_span
      (by change t ∈ Ideal.span _; rw [← hT]; exact Submodule.subset_span ht)
  choose U hUS hUt using hfin
  set W : Set (MvPolynomial (Fin N) k) := ⋃ t : T, (U t.1 t.2 : Set _)
  have h_tau_3 : W ⊆ homogeneous_vanishing_ideal_set (k := k) x := Set.iUnion_subset fun t => hUS t.1 t.2
  have h_finite_subset : W.Finite := Set.finite_iUnion fun t => Finset.finite_toSet _
  obtain ⟨r, G, hG⟩ := h_finite_subset.fin_embedding
  refine ⟨r, G, fun j => h_tau_3 (by rw [← hG]; exact ⟨j, rfl⟩), ?_⟩
  rw [hG]
  refine le_antisymm (Ideal.span_mono h_tau_3) ?_
  have h_kernel_bound_3 : ∀ t ∈ T, t ∈ Ideal.span W := fun t ht =>
    Ideal.span_mono (Set.subset_iUnion_of_subset (⟨t, ht⟩ : T) subset_rfl) (hUt t ht)
  calc Ideal.span (homogeneous_vanishing_ideal_set x) = Submodule.span _ (T : Set (MvPolynomial (Fin N) k)) := hT.symm
    _ ≤ Ideal.span W := Submodule.span_le.2 h_kernel_bound_3

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {A : Type} [CommRing A] [Algebra k A]
    {G : MvPolynomial (Fin N) k} {e : ℕ} (hG : G.IsHomogeneous e) (c : A) (y : Fin N → A) :
    aeval (c • y) G = c ^ e * aeval y G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := hG.degree_eq_sum_deg_support hd
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  rw [total_coeff_degree, Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  ring

theorem kernel_normalized_eval_ideal {K : Type} [Field K] [Algebra k K] (x : Fin N → K) (b : Fin N)
    (hb : x b ≠ 0) :
    RingHom.ker (aeval (R := k) fun i => x i / x b) =
      Ideal.span (insert (X b - 1) (homogeneous_vanishing_ideal_set (k := k) x)) := by
  classical
  set z : Fin N → K := fun i => x i / x b
  have hxz : x b • z = x := by
    funext i
    simp [z, mul_div_cancel₀ _ hb]
  have group_convolution_form : ∀ {G : MvPolynomial (Fin N) k} {e : ℕ}, G.IsHomogeneous e →
      aeval x G = x b ^ e * aeval z G := fun {G e} hG => by
    have := aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG (x b) z
    rwa [hxz] at this
  ext F
  rw [RingHom.mem_ker]
  constructor
  · intro hF
    set D := F.totalDegree
    set h_finite_cover : MvPolynomial (Fin N) k :=
      ∑ e ∈ Finset.range (D + 1), X b ^ (D - e) * homogeneousComponent e F with h_f_prop
    have hsum : ∑ e ∈ Finset.range (D + 1), homogeneousComponent e F = F :=
      sum_homogeneousComponent F
    have morphism_eval_result : h_finite_cover.IsHomogeneous D := by
      refine IsHomogeneous.sum _ _ D fun e he => ?_
      have := (isHomogeneous_X_pow (R := k) b (D - e)).mul (homogeneousComponent_isHomogeneous e F)
      rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))] at this
    have h_aeval_zero_15 : aeval x h_finite_cover = 0 := by
      have : aeval x h_finite_cover = x b ^ D * aeval z F := by
        rw [h_f_prop, map_sum]
        conv_rhs => rw [← hsum]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [map_mul, map_pow, aeval_X, group_convolution_form (homogeneousComponent_isHomogeneous e F),
          ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))]
      rw [this, hF, mul_zero]
    have hdiff : h_finite_cover - F ∈ Ideal.span {X b - 1} := by
      have : h_finite_cover - F =
          ∑ e ∈ Finset.range (D + 1), (X b ^ (D - e) - 1) * homogeneousComponent e F := by
        conv_lhs => rw [← hsum]
        rw [h_f_prop, ← Finset.sum_sub_distrib]
        simp only [sub_mul, one_mul]
      rw [this]
      exact Ideal.sum_mem _ fun e _ => Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.2 (sub_one_dvd_pow_sub_one _ _))
    have h_mem_span_2 : h_finite_cover ∈ Ideal.span (insert (X b - 1) (homogeneous_vanishing_ideal_set (k := k) x)) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨⟨D, morphism_eval_result⟩, h_aeval_zero_15⟩)
    have h_in_span_4 : h_finite_cover - F ∈ Ideal.span (insert (X b - 1) (homogeneous_vanishing_ideal_set (k := k) x)) :=
      Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hdiff
    simpa using Ideal.sub_mem _ h_mem_span_2 h_in_span_4
  · intro hF
    have hle : Ideal.span (insert (X b - 1) (homogeneous_vanishing_ideal_set (k := k) x)) ≤
        RingHom.ker (aeval (R := k) z) := by
      refine Ideal.span_le.2 fun G hG => ?_
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hG with rfl | ⟨⟨e, hG⟩, hx0⟩
      · simp [z, div_self hb]
      · rw [group_convolution_form hG] at hx0
        exact (mul_eq_zero.1 hx0).resolve_left (pow_ne_zero _ hb)
    exact (RingHom.mem_ker).1 (hle hF)

theorem ideal_membership_lift_nonvanishing {κ : Type} {f : κ → MvPolynomial (Fin N) k}
    (hf : ∀ a, ∃ e, (f a).IsHomogeneous e) {g h : MvPolynomial (Fin N) k}
    (hg : ∃ e, g.IsHomogeneous e)
    {F : Type} [Field F] [Algebra k F] {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0)
    (hh : aeval ((y b)⁻¹ • y) h ≠ 0) (hmem : h * g ∈ Ideal.span (insert (X b - 1) (Set.range f))) :
    ∃ H, aeval y H ≠ 0 ∧ H * g ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨eg, h_witt_in_filter⟩ := hg
  let P := MvPolynomial (Fin N) k
  let L := Localization.Away (X b : P)
  let ι : L := IsLocalization.Away.invSelf (S := L) (X b : P)
  have hι : algebraMap P L (X b) * ι = 1 := IsLocalization.Away.mul_invSelf (X b : P)
  let ψ : P →ₐ[k] L := aeval (ι • fun i => algebraMap P L (X i))
  have hinj : Function.Injective (algebraMap P L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero b))
  have halg : ∀ p : P, aeval (fun i => algebraMap P L (X i)) p = algebraMap P L p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, IsScalarTower.algebraMap_apply k P L]; rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have h_homogeneous_eval : ∀ {p : P} {e : ℕ}, p.IsHomogeneous e → ψ p = ι ^ e * algebraMap P L p :=
    fun {p e} hp => by rw [← halg]; exact aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hp _ _
  have psi_eq_inj_map : ∀ i, ψ (X i) = ι * algebraMap P L (X i) := fun i => aeval_X _ _
  have h_embed_prop : ψ (X b - 1) = 0 := by
    rw [map_sub, map_one, psi_eq_inj_map, mul_comm, hι, sub_self]
  set J : Ideal P := Ideal.span (Set.range f)
  have h_psi_zero : J ≤ (J.map (algebraMap P L)).comap ψ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨e, he⟩ := hf a
    rw [SetLike.mem_coe, Ideal.mem_comap, h_homogeneous_eval he]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨a, rfl⟩))
  rw [Ideal.span_insert, Submodule.mem_sup] at hmem
  obtain ⟨u, hu, w, hw, huw⟩ := hmem
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  have h1 : ψ h * (ι ^ eg * algebraMap P L g) ∈ J.map (algebraMap P L) := by
    rw [← h_homogeneous_eval h_witt_in_filter, ← map_mul, ← huw, map_add, map_mul, h_embed_prop, mul_zero, zero_add]
    exact h_psi_zero hw
  obtain ⟨⟨⟨w', hw'⟩, s⟩, hs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (X b : P)) L).1 h1
  obtain ⟨n, hn⟩ := s.2
  obtain ⟨m, H0, h_alg_indep_apply⟩ := IsLocalization.Away.surj (X b : P) (ψ h)
  simp only at hs
  rw [← hn, map_pow] at hs
  refine ⟨H0 * X b ^ n, ?_, ?_⟩
  ·
    have hu : IsUnit ((aeval y : P →ₐ[k] F).toRingHom (X b)) := by
      simpa using hb
    let ev : L →+* F := IsLocalization.Away.lift (X b : P) hu
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : P, ev (algebraMap P L p) = aeval y p := fun p =>
      IsLocalization.Away.lift_eq (X b : P) hu p
    have ev_eq_inv : ev ι = (y b)⁻¹ := by
      have := congrArg ev hι
      rw [map_mul, map_one, homogeneous_form_eval_diophantine_approximation_main_2, aeval_X] at this
      exact eq_inv_of_mul_eq_one_right this
    have h_ev_comp_psi : ev.comp ψ.toRingHom = (aeval ((y b)⁻¹ • y) : P →ₐ[k] F).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · change ev (ψ (C r)) = aeval ((y b)⁻¹ • y) (C r)
        rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply k P L, homogeneous_form_eval_diophantine_approximation_main_2, (aeval y).commutes]
      · change ev (ψ (X i)) = aeval ((y b)⁻¹ • y) (X i)
        rw [psi_eq_inj_map, map_mul, ev_eq_inv, homogeneous_form_eval_diophantine_approximation_main_2, aeval_X, aeval_X]
        rfl
    have h_aeval_eq_5 : aeval y H0 = aeval ((y b)⁻¹ • y) h * y b ^ m := by
      rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← h_alg_indep_apply, map_mul, map_pow, homogeneous_form_eval_diophantine_approximation_main_2, aeval_X]
      congr 1
      exact RingHom.congr_fun h_ev_comp_psi h
    rw [map_mul, map_pow, aeval_X, h_aeval_eq_5]
    exact mul_ne_zero (mul_ne_zero hh (pow_ne_zero _ hb)) (pow_ne_zero _ hb)
  · have heq : H0 * X b ^ n * g = w' * X b ^ (m + eg) := by
      apply hinj
      have algebra_map_pow_eq_one : algebraMap P L (X b) ^ eg * ι ^ eg = 1 := by rw [← mul_pow, hι, one_pow]
      simp only [map_mul, map_pow, pow_add]
      rw [← h_alg_indep_apply, ← hs]
      linear_combination
        -(ψ h * algebraMap P L (X b) ^ m * algebraMap P L (X b) ^ n * algebraMap P L g) * algebra_map_pow_eq_one
    rw [heq]
    exact J.mul_mem_right _ hw'

end bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian
