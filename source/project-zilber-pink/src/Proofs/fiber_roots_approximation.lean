module
public import Proofs.continuous_root_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial Finset

variable {d : ℕ}

private def fiber_roots (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  (F.map (MvPolynomial.eval s)).roots.toFinset

private def root_power_sum (F : Polynomial (MvPolynomial (Fin d) ℂ)) (v : (Fin d → ℂ) × ℂ → ℂ)
    (k : ℕ) (s : Fin d → ℂ) : ℂ :=
  ∑ r ∈ fiber_roots F s, v (s, r) * r ^ k

private theorem mem_fiber_roots_iff_eval_eq_zero {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (s : Fin d → ℂ) (y : ℂ) : y ∈ fiber_roots F s ↔ eval_poly_at_point_gaussian_theta_transformations F s y = 0 := by
  rw [fiber_roots, Multiset.mem_toFinset, Polynomial.mem_roots (hF.map _).ne_zero]
  rfl

private theorem fiber_roots_card_eq_nat_degree {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) :
    #(fiber_roots F s) = F.natDegree := by
  rw [fiber_roots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    IsAlgClosed.card_roots_eq_natDegree, hF.natDegree_map]

private theorem fiber_eval_factorization {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) (y : ℂ) :
    eval_poly_at_point_gaussian_theta_transformations F s y = ∏ r ∈ fiber_roots F s, (y - r) := by
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hF.map
    (MvPolynomial.eval s)) IsAlgClosed.card_roots_eq_natDegree
  rw [eval_poly_at_point_gaussian_theta_transformations, ← hp, Polynomial.eval_multiset_prod, Multiset.map_map, fiber_roots,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hs).dedup]
  simp

private theorem root_approximation {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) {y : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ‖eval_poly_at_point_gaussian_theta_transformations F s y‖ < ε ^ F.natDegree) :
    ∃ r ∈ fiber_roots F s, ‖y - r‖ < ε := by
  by_contra kernel_nonzero
  simp only [not_exists, not_and, not_lt] at kernel_nonzero
  refine h.not_ge ?_
  rw [fiber_eval_factorization hF hs, norm_prod, ← fiber_roots_card_eq_nat_degree hF hs, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hε) kernel_nonzero

private theorem poly_of_mv_poly_eval_sum (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : eval_poly_at_point_gaussian_theta_transformations F s y =
      ∑ j ∈ range (F.natDegree + 1), MvPolynomial.eval s (F.coeff j) * y ^ j := by
  rw [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem polynomial_evaluation_continuity (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 := by
  simp_rw [poly_of_mv_poly_eval_sum]
  exact continuous_finsetSum _ fun j _ =>
    ((MvPolynomial.continuous_eval (p := F.coeff j)).comp continuous_fst).mul
      (continuous_snd.pow j)

private theorem root_power_sum_continuous_on {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {v : (Fin d → ℂ) × ℂ → ℂ}
    (boolean_component_weight : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 = 0})
    (k : ℕ) : ContinuousOn (root_power_sum F v k) {s : Fin d → ℂ | eval s D ≠ 0} := by
  have hU : IsOpen {s : Fin d → ℂ | eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval (p := D)) continuous_const
  refine hU.continuousOn_iff.2 fun s₀ hs₀ => ?_
  set C := {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 = 0} with hC
  set g : (Fin d → ℂ) × ℂ → ℂ := fun p => v p * p.2 ^ k with def_g_def
  have hg : ContinuousOn g C := boolean_component_weight.mul (continuous_snd.pow k).continuousOn
  set n := F.natDegree with hn
  set R₀ := fiber_roots F s₀ with hR₀
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have eta_bound : 0 < η / (n + 1) := by positivity
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ p ∈ C,
      dist p (s₀, a) < ε → dist (g p) (g (s₀, a)) < η / (n + 1) := by
    refine (Filter.eventually_all_finset R₀).2 fun a ha => ?_
    have intertwining_structured_decomposition_partition_2 : (s₀, a) ∈ C := ⟨hs₀, (mem_fiber_roots_iff_eval_eq_zero hF s₀ a).1 ha⟩
    obtain ⟨δ, hδ, h_delta_g_le⟩ := Metric.continuousWithinAt_iff.1 (hg _ intertwining_structured_decomposition_partition_2) _ eta_bound
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with ε hε p hp hpd
    exact h_delta_g_le hp (hpd.trans hε)
  have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ b ∈ R₀,
      a ≠ b → 2 * ε < ‖a - b‖ := by
    refine (Filter.eventually_all_finset R₀).2 fun a _ => ?_
    refine (Filter.eventually_all_finset R₀).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    · have hpos : 0 < ‖a - b‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hab))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε _
      linarith
  obtain ⟨ε, hε0, inv_g_le_eps, h_epsilon_bound_5⟩ := (h1.and (h2.and h3)).exists
  have box_extension_bound : ∀ a ∈ R₀, ∀ᶠ s in nhds s₀, ‖eval_poly_at_point_gaussian_theta_transformations F s a‖ < ε ^ n := by
    intro a ha
    have hcont : Continuous fun s => eval_poly_at_point_gaussian_theta_transformations F s a :=
      (polynomial_evaluation_continuity F).comp (continuous_id.prodMk continuous_const)
    have h0 : ‖eval_poly_at_point_gaussian_theta_transformations F s₀ a‖ < ε ^ n := by
      rw [(mem_fiber_roots_iff_eval_eq_zero hF s₀ a).1 ha, norm_zero]
      exact pow_pos hε0 n
    exact (hcont.norm.tendsto s₀).eventually (eventually_lt_nhds h0)
  filter_upwards [hU.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hε0,
    (Filter.eventually_all_finset R₀).2 box_extension_bound] with s hs quadratic_form_bound_by_rank hsn
  have h_separated := hsep s hs
  have sep_instance := hsep s₀ hs₀
  choose! τ tau_choice h_choice_fn using fun a (ha : a ∈ R₀) =>
    root_approximation hF h_separated hε0.le (hsn a ha)
  have hinj : ∀ a ∈ R₀, ∀ b ∈ R₀, τ a = τ b → a = b := by
    intro a ha b hb hab
    by_contra kernel_nonzero
    have hlt := h_epsilon_bound_5 a ha b hb kernel_nonzero
    have : ‖a - b‖ < 2 * ε := by
      calc ‖a - b‖ = ‖(a - τ a) - (b - τ b)‖ := by rw [hab]; congr 1; ring
        _ ≤ ‖a - τ a‖ + ‖b - τ b‖ := norm_sub_le _ _
        _ < 2 * ε := by linarith [h_choice_fn a ha, h_choice_fn b hb]
    linarith
  have himage : R₀.image τ = fiber_roots F s := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      exact tau_choice a ha
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h),
        fiber_roots_card_eq_nat_degree hF h_separated, hR₀, fiber_roots_card_eq_nat_degree hF sep_instance]
  have hsum : root_power_sum F v k s = ∑ a ∈ R₀, g (s, τ a) := by
    rw [root_power_sum, ← himage, Finset.sum_image hinj]
  have h_sum_eq_n : root_power_sum F v k s₀ = ∑ a ∈ R₀, g (s₀, a) := rfl
  have log_height_bound_2 : ∀ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ ≤ η / (n + 1) := by
    intro a ha
    rw [← dist_eq_norm]
    have h_is_algebraic_2 : (s, τ a) ∈ C := ⟨hs, (mem_fiber_roots_iff_eval_eq_zero hF s (τ a)).1 (tau_choice a ha)⟩
    refine (inv_g_le_eps a ha (s, τ a) h_is_algebraic_2 ?_).le
    rw [Prod.dist_eq]
    refine max_lt (Metric.mem_ball.1 quadratic_form_bound_by_rank) ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact h_choice_fn a ha
  rw [dist_eq_norm, hsum, h_sum_eq_n, ← Finset.sum_sub_distrib]
  calc ‖∑ a ∈ R₀, (g (s, τ a) - g (s₀, a))‖ ≤ ∑ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ R₀, η / (n + 1) := Finset.sum_le_sum log_height_bound_2
    _ = n * (η / (n + 1)) := by
        rw [Finset.sum_const, hR₀, fiber_roots_card_eq_nat_degree hF sep_instance, nsmul_eq_mul]
    _ < η := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

private def fiber_eval_ring_hom (D : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ →+* ({s : Fin d → ℂ // eval s D ≠ 0} → ℂ) :=
  RingHom.pi fun s => MvPolynomial.eval s.1

private theorem eval2_fiber_eval_eq {D : MvPolynomial (Fin d) ℂ}
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) (x : {s : Fin d → ℂ // eval s D ≠ 0} → ℂ)
    (s : {s : Fin d → ℂ // eval s D ≠ 0}) :
    P.eval₂ (fiber_eval_ring_hom D) x s = (P.map (MvPolynomial.eval s.1)).eval (x s) := by
  rw [Polynomial.eval_map]
  change Pi.evalRingHom (fun _ => ℂ) s (P.eval₂ (fiber_eval_ring_hom D) x) = _
  rw [Polynomial.hom_eval₂]
  have h : (Pi.evalRingHom (fun _ => ℂ) s).comp (fiber_eval_ring_hom D) = MvPolynomial.eval s.1 :=
    RingHom.ext fun _ => rfl
  rw [h]
  rfl

private theorem existence_of_vanishing_monic_polynomial_gaussian_theta_transformations_2 {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ))} {v : (Fin d → ℂ) × ℂ → ℂ}
    (hQ : Q.Monic)
    (bounded_integral_power_and_root : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0)
    (k : ℕ) : ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧
      ∀ s : Fin d → ℂ, eval s D ≠ 0 →
        (P.map (MvPolynomial.eval s)).eval (root_power_sum F v k s) = 0 := by
  let U := {s : Fin d → ℂ // eval s D ≠ 0}
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (U → ℂ) := (fiber_eval_ring_hom D).toAlgebra
  have halg : algebraMap (MvPolynomial (Fin d) ℂ) (U → ℂ) = fiber_eval_ring_hom D := rfl
  let σ : ∀ s : U, Fin F.natDegree ≃ fiber_roots F s.1 := fun s =>
    (Finset.equivFinOfCardEq (fiber_roots_card_eq_nat_degree hF (hsep s.1 s.2))).symm
  let Y : Fin F.natDegree → U → ℂ := fun i s => (σ s i : ℂ)
  let W : Fin F.natDegree → U → ℂ := fun i s => v (s.1, Y i s)
  have eval_poly_zero : ∀ i s, eval_poly_at_point_gaussian_theta_transformations F s.1 (Y i s) = 0 := fun i s =>
    (mem_fiber_roots_iff_eval_eq_zero hF _ _).1 (σ s i).2
  have hY : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Y i) := fun i =>
    ⟨F, hF, funext fun s => by
      rw [halg, eval2_fiber_eval_eq]
      exact eval_poly_zero i s⟩
  have hW : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (W i) := by
    intro i
    let S := integralClosure (MvPolynomial (Fin d) ℂ) (U → ℂ)
    let φ : Polynomial (MvPolynomial (Fin d) ℂ) →+* S :=
      (Polynomial.aeval (⟨Y i, (mem_integralClosure_iff _ _).2 (hY i)⟩ : S)).toRingHom
    refine isIntegral_trans (A := S) _ ⟨Q.map φ, hQ.map φ, funext fun s => ?_⟩
    rw [Polynomial.eval₂_map]
    change Pi.evalRingHom (fun _ => ℂ) s (Q.eval₂ ((algebraMap S (U → ℂ)).comp φ) (W i)) = 0
    rw [Polynomial.hom_eval₂]
    have hφ : (Pi.evalRingHom (fun _ : U => ℂ) s).comp ((algebraMap S (U → ℂ)).comp φ) =
        Polynomial.eval₂RingHom (MvPolynomial.eval s.1) (Y i s) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          Polynomial.aeval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      · simp [φ]
    rw [hφ]
    have h := bounded_integral_power_and_root (s.1, Y i s) s.2 (eval_poly_zero i s)
    rwa [Polynomial.eval_map] at h
  have hE : (fun s : U => root_power_sum F v k s.1) = ∑ i, W i * Y i ^ k := by
    funext s
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    rw [root_power_sum, ← Finset.sum_coe_sort (fiber_roots F s.1)]
    exact ((σ s).sum_comp (fun r : fiber_roots F s.1 => v (s.1, r) * (r : ℂ) ^ k)).symm
  have integral_instance : IsIntegral (MvPolynomial (Fin d) ℂ) (fun s : U => root_power_sum F v k s.1) := by
    rw [hE, ← mem_integralClosure_iff]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      ((mem_integralClosure_iff _ _).2 (hW i))
      (Subalgebra.pow_mem _ ((mem_integralClosure_iff _ _).2 (hY i)) k)
  obtain ⟨P, p_eq_maximal_ideal, hP⟩ := integral_instance
  refine ⟨P, p_eq_maximal_ideal, fun s hs => ?_⟩
  have h := congrFun hP ⟨s, hs⟩
  rw [halg, eval2_fiber_eval_eq] at h
  exact h

private theorem bezout_identity_for_irreducible_monic {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (hirr : Irreducible F) :
    ∃ (H K : Polynomial (MvPolynomial (Fin d) ℂ)) (B : MvPolynomial (Fin d) ℂ), B ≠ 0 ∧
      H * Polynomial.derivative F + K * F = Polynomial.C B := by
  let L := FractionRing (MvPolynomial (Fin d) ℂ)
  have h_irreducible_map : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) ℂ) L)) :=
    (hF.irreducible_iff_irreducible_map_fraction_map).1 hirr
  obtain ⟨a, b, hab⟩ := h_irreducible_map.separable
  obtain ⟨α, hα, ha⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a
  obtain ⟨β, hβ, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b
  refine ⟨Polynomial.C α *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b,
    Polynomial.C β *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a, α * β,
    mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ), ?_⟩
  apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin d) ℂ) L)
    (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) L)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb,
    ← Polynomial.derivative_map, map_mul]
  linear_combination (Polynomial.C (algebraMap _ L α) * Polynomial.C (algebraMap _ L β)) * hab

private def shifted_coefficient_polynomial (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ j ∈ range (F.natDegree + 1),
    if k < j then Polynomial.C (F.coeff j) * Polynomial.X ^ (j - 1 - k) else 0

private theorem eval_mul_multiplicative_gaussian_theta_transformations (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : eval_poly_at_point_gaussian_theta_transformations (P * R) s y = eval_poly_at_point_gaussian_theta_transformations P s y * eval_poly_at_point_gaussian_theta_transformations R s y := by
  simp [eval_poly_at_point_gaussian_theta_transformations]

private theorem fiber_eval_add (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : eval_poly_at_point_gaussian_theta_transformations (P + R) s y = eval_poly_at_point_gaussian_theta_transformations P s y + eval_poly_at_point_gaussian_theta_transformations R s y := by
  simp [eval_poly_at_point_gaussian_theta_transformations]

private theorem eval_const_eq_eval (c : MvPolynomial (Fin d) ℂ) (s : Fin d → ℂ) (y : ℂ) :
    eval_poly_at_point_gaussian_theta_transformations (Polynomial.C c) s y = eval s c := by
  simp [eval_poly_at_point_gaussian_theta_transformations]

private theorem eval_poly_sum_distributes (t : Finset ℕ) (P : ℕ → Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : eval_poly_at_point_gaussian_theta_transformations (∑ k ∈ t, P k) s y = ∑ k ∈ t, eval_poly_at_point_gaussian_theta_transformations (P k) s y := by
  simp only [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.eval₂_finsetSum]

private theorem eval_poly_derivative_coefficient (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ)
    (s : Fin d → ℂ) (y : ℂ) : eval_poly_at_point_gaussian_theta_transformations (shifted_coefficient_polynomial F k) s y =
      ∑ j ∈ range (F.natDegree + 1),
        if k < j then eval s (F.coeff j) * y ^ (j - 1 - k) else 0 := by
  rw [shifted_coefficient_polynomial, eval_poly_sum_distributes]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [eval_mul_multiplicative_gaussian_theta_transformations, eval_const_eq_eval]
    simp [eval_poly_at_point_gaussian_theta_transformations]
  · simp [eval_poly_at_point_gaussian_theta_transformations]

private theorem monic_derivative_evaluation_identity {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hF : F.Monic) {s : Fin d → ℂ} (v : (Fin d → ℂ) × ℂ → ℂ) {y : ℂ}
    (hy : y ∈ fiber_roots F s) :
    ∑ k ∈ range F.natDegree, root_power_sum F v k s * eval_poly_at_point_gaussian_theta_transformations (shifted_coefficient_polynomial F k) s y =
      v (s, y) * eval_poly_at_point_gaussian_theta_transformations (Polynomial.derivative F) s y := by
  set n := F.natDegree
  let cross : ℂ → ℂ := fun r => ∑ j ∈ range (n + 1),
    eval s (F.coeff j) * ∑ i ∈ range j, r ^ i * y ^ (j - 1 - i)
  have h_shift_degree_eq : ∀ r, ∑ k ∈ range n, r ^ k * eval_poly_at_point_gaussian_theta_transformations (shifted_coefficient_polynomial F k) s y = cross r := by
    intro r
    simp_rw [eval_poly_derivative_coefficient, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have weight_filter_eq : (range n).filter (· < j) = range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, weight_filter_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmul : ∀ r, cross r * (r - y) = eval_poly_at_point_gaussian_theta_transformations F s r - eval_poly_at_point_gaussian_theta_transformations F s y := by
    intro r
    rw [poly_of_mv_poly_eval_sum, poly_of_mv_poly_eval_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Commute.geom_sum₂_mul (Commute.all r y), mul_sub]
  have homogeneous_component_id : cross y = eval_poly_at_point_gaussian_theta_transformations (Polynomial.derivative F) s y := by
    rw [eval_poly_at_point_gaussian_theta_transformations, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) (n + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geom_sum₂_self, Polynomial.coeff_map]
    ring
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ r ∈ fiber_roots F s, r ≠ y → cross r = 0 := by
    intro r hr kernel_nonzero
    have h := hmul r
    rw [(mem_fiber_roots_iff_eval_eq_zero hF s r).1 hr, (mem_fiber_roots_iff_eval_eq_zero hF s y).1 hy, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 kernel_nonzero)
  calc ∑ k ∈ range n, root_power_sum F v k s * eval_poly_at_point_gaussian_theta_transformations (shifted_coefficient_polynomial F k) s y
      = ∑ r ∈ fiber_roots F s, v (s, r) *
          ∑ k ∈ range n, r ^ k * eval_poly_at_point_gaussian_theta_transformations (shifted_coefficient_polynomial F k) s y := by
        simp_rw [root_power_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ r ∈ fiber_roots F s, v (s, r) * cross r := by simp_rw [h_shift_degree_eq]
    _ = v (s, y) * cross y := Finset.sum_eq_single_of_mem y hy fun r hr kernel_nonzero => by
        rw [house_zero_eq_zero_house_function_and_theta_polynomials r hr kernel_nonzero, mul_zero]
    _ = v (s, y) * eval_poly_at_point_gaussian_theta_transformations (Polynomial.derivative F) s y := by rw [homogeneous_component_id]

theorem polynomialization_implies_bound_gaussian_theta_transformations_3 : polynomialization_implies_bound_gaussian_theta_transformations_2 := by
  intro hbase d F D hF hirr hD hsep Q v hQ bounded_integral_power_and_root boolean_component_weight
  obtain ⟨H, K, B, hB, hHK⟩ := bezout_identity_for_irreducible_monic hF hirr
  have hc : ∀ k, ∃ c : MvPolynomial (Fin d) ℂ,
      ∀ s : Fin d → ℂ, eval s D ≠ 0 → root_power_sum F v k s = eval s c := by
    intro k
    obtain ⟨P, hP, h_vanishing_poly⟩ := existence_of_vanishing_monic_polynomial_gaussian_theta_transformations_2 hF hsep hQ bounded_integral_power_and_root k
    exact hbase d D P (root_power_sum F v k) hD hP h_vanishing_poly (root_power_sum_continuous_on hF hsep boolean_component_weight k)
  choose c hc using hc
  refine ⟨B, H * ∑ k ∈ range F.natDegree, Polynomial.C (c k) * shifted_coefficient_polynomial F k, hB, ?_⟩
  rintro ⟨s, y⟩ hs hy
  dsimp only at hs hy ⊢
  have key := monic_derivative_evaluation_identity hF v ((mem_fiber_roots_iff_eval_eq_zero hF s y).2 hy)
  have h1 := congrArg (fun P => eval_poly_at_point_gaussian_theta_transformations P s y) hHK
  simp only [fiber_eval_add, eval_mul_multiplicative_gaussian_theta_transformations, eval_const_eq_eval, hy, mul_zero, add_zero] at h1
  rw [← h1, eval_mul_multiplicative_gaussian_theta_transformations, eval_poly_sum_distributes, mul_assoc, mul_comm (eval_poly_at_point_gaussian_theta_transformations _ s y) (v (s, y)), ← key]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul_multiplicative_gaussian_theta_transformations, eval_const_eq_eval, hc k s hs]

end bounded_height_framework.gaussian_theta_transformations
