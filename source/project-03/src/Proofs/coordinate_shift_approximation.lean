module
public import Proofs.theta_quotient_local_ring

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Filter Asymptotics Topology
open scoped ContDiff

variable {g : ℕ}

private def coordinate_shift_map (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) (I : Fin g → derivation_rank_kernel_structure g M) : (Fin g → ℂ) → Fin g → ℂ :=
  fun z j => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b -
    quotient_function M τ b (I j) z₀

private def composition_algebra_hom (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) (I : Fin g → derivation_rank_kernel_structure g M) :
    ((Fin g → ℂ) → ℂ) →ₐ[ℂ] (nonvanishing_set M τ b → ℂ) where
  toFun f y := f (coordinate_shift_map M τ b z₀ I y)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : derivation_rank_kernel_structure g M}
  {z₀ : nonvanishing_set M τ b} {I : Fin g → derivation_rank_kernel_structure g M}

private lemma coordinate_hom_eval (j : Fin g) (y : nonvanishing_set M τ b) :
    (localized_generator_minus_value M τ b z₀ I j : nonvanishing_set M τ b → ℂ) y =
      coordinate_shift_map M τ b z₀ I y j :=
  rfl

private lemma coordinate_shift_at_basepoint_zero : coordinate_shift_map M τ b z₀ I z₀ = 0 :=
  funext fun _ => sub_self _

private lemma adjoin_element_in_range {T : (Fin g → ℂ) → ℂ}
    (hT : T ∈ Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j)) :
    composition_algebra_hom M τ b z₀ I T ∈ quotient_adjoin_algebra M τ b := by
  have h : (Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j)).map
      (composition_algebra_hom M τ b z₀ I) ≤ quotient_adjoin_algebra M τ b := by
    rw [AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact (localized_generator_minus_value M τ b z₀ I j).2
  exact h ⟨T, hT, rfl⟩

private lemma constant_diagonal_multilinear_in_adjoin {n : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin g → ℂ) ℂ) :
    (fun w : Fin g → ℂ => f fun _ => w) ∈
      Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j) := by
  classical
  have key : (fun w : Fin g → ℂ => f fun _ => w) = ∑ r : Fin n → Fin g,
      (∏ m, fun w : Fin g → ℂ => w (r m)) *
        algebraMap ℂ ((Fin g → ℂ) → ℂ) (f fun m => Pi.single (r m) 1) := by
    funext w
    have hw : (fun _ : Fin n => w) =
        fun _ => ∑ j, w j • (Pi.single j 1 : Fin g → ℂ) := by
      funext _
      ext k
      simp [Pi.single_apply]
    rw [hw, f.map_sum]
    simp only [ContinuousMultilinearMap.map_smul_univ, Finset.sum_apply, Pi.mul_apply,
      Finset.prod_apply, smul_eq_mul]
    rfl
  rw [key]
  refine Subalgebra.sum_mem _ fun r _ => Subalgebra.mul_mem _
    (Subalgebra.prod_mem _ fun m _ => Algebra.subset_adjoin ⟨r m, rfl⟩) ?_
  exact Subalgebra.algebraMap_mem _ _

private lemma local_ring_taylor_decomposition {G : (Fin g → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0) (k : ℕ) :
    ∃ T ∈ Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j),
      (fun w => G w - T w) =O[𝓝 0] fun w => ‖w‖ ^ k := by
  obtain ⟨p, hp⟩ := hG
  refine ⟨fun w => p.partialSum k w, ?_, by simpa using hp.isBigO_sub_partialSum_pow k⟩
  have h : (fun w => p.partialSum k w) = ∑ i ∈ Finset.range k, fun w => p i fun _ => w := by
    funext w
    simp [FormalMultilinearSeries.partialSum, Finset.sum_apply]
  rw [h]
  exact Subalgebra.sum_mem _ fun i _ => constant_diagonal_multilinear_in_adjoin (p i)

private lemma homogeneous_vanishing_beyond_degree {k : ℕ} {Q : (Fin g → ℂ) → ℂ}
    (hQ : ∀ (t : ℂ) w, Q (t • w) = t ^ k * Q w)
    (hO : Q =O[𝓝 0] fun w => ‖w‖ ^ (k + 1)) (w : Fin g → ℂ) : Q w = 0 := by
  by_contra hw
  have ht : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (continuous_id.smul continuous_const) 0 0 (by simp)
  have h1 : (fun t : ℂ => Q (t • w)) =O[𝓝 0] fun t => ‖t • w‖ ^ (k + 1) := hO.comp_tendsto ht
  have h2 : (fun t : ℂ => ‖t • w‖ ^ (k + 1)) =O[𝓝 0] fun t : ℂ => t ^ (k + 1) :=
    IsBigO.of_bound (‖w‖ ^ (k + 1)) (Eventually.of_forall fun t => by
      simp [norm_smul, mul_pow, mul_comm])
  have h3 : (fun t : ℂ => Q w * t ^ k) =O[𝓝 0] fun t : ℂ => t ^ (k + 1) :=
    (h1.trans h2).congr_left fun t => by rw [hQ, mul_comm]
  have h5 : (fun t : ℂ => t ^ k) =o[𝓝[≠] 0] fun t : ℂ => t ^ k :=
    (((isBigO_const_mul_left_iff hw).mp h3).trans_isLittleO
      (isLittleO_pow_pow (Nat.lt_succ_self k))).mono nhdsWithin_le_nhds
  exact isLittleO_irrefl
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ ({0}ᶜ : Set ℂ)) =>
      pow_ne_zero k ht).frequently h5

private lemma ideal_membership_via_evaluation_gaussian_theta_transformations_3 {a : quotient_adjoin_algebra M τ b} :
    a ∈ evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀ ↔ (a : nonvanishing_set M τ b → ℂ) z₀ = 0 :=
  RingHom.mem_ker

private lemma analytic_extension_of_ring_element
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ))
    {a : nonvanishing_set M τ b → ℂ} (ha : a ∈ quotient_adjoin_algebra M τ b) :
    ∃ F : (Fin g → ℂ) → ℂ, AnalyticAt ℂ F (z₀ : Fin g → ℂ) ∧ ∀ y, a y = F y := by
  change a ∈ Algebra.adjoin ℂ (Set.range (quotient_function M τ b)) at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b, (hθ c).div (hθ b) z₀.2,
      fun _ => rfl⟩
  | algebraMap r => exact ⟨fun _ => r, analyticAt_const, fun _ => rfl⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨F', hF', h_exists_f⟩ := hx'
    exact ⟨F + F', hF.add hF', fun y => by rw [Pi.add_apply, hxF, h_exists_f]; rfl⟩
  | mul x x' _ _ hx hx' =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨F', hF', h_exists_f⟩ := hx'
    exact ⟨F * F', hF.mul hF', fun y => by rw [Pi.mul_apply, hxF, h_exists_f]; rfl⟩

private lemma ring_element_continuous_at_z0
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ))
    {a : nonvanishing_set M τ b → ℂ} (ha : a ∈ quotient_adjoin_algebra M τ b) :
    Tendsto a (𝓝 z₀) (𝓝 (a z₀)) := by
  obtain ⟨F, hF, haF⟩ := analytic_extension_of_ring_element hθ ha
  have h : a = fun y : nonvanishing_set M τ b => F y := funext haF
  rw [h]
  exact hF.continuousAt.tendsto.comp (continuous_subtype_val.tendsto z₀)

private lemma vanishing_element_big_O_linear
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ))
    {a : quotient_adjoin_algebra M τ b} (ha : (a : nonvanishing_set M τ b → ℂ) z₀ = 0) :
    (fun y : nonvanishing_set M τ b => (a : nonvanishing_set M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ := by
  obtain ⟨F, hF, haF⟩ := analytic_extension_of_ring_element hθ a.2
  have h0 : F z₀ = 0 := (haF z₀).symm.trans ha
  have h := (hF.differentiableAt.hasFDerivAt.isBigO_sub).comp_tendsto
    (continuous_subtype_val.tendsto z₀)
  exact h.norm_right.congr_left fun y => by simp [haF, h0]

private lemma ideal_power_element_big_O
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ)) (n : ℕ)
    {a : quotient_adjoin_algebra M τ b} (ha : a ∈ evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀ ^ n) :
    (fun y : nonvanishing_set M τ b => (a : nonvanishing_set M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ n := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero]
    exact (ring_element_continuous_at_z0 hθ a.2).isBigO_one ℝ
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun m hm p hp => ?_) (fun x x' hx hx' => ?_)
    · have h := (ih hm).mul (vanishing_element_big_O_linear hθ (ideal_membership_via_evaluation_gaussian_theta_transformations_3.mp hp))
      exact h.congr (fun y => rfl) (fun y => (pow_succ _ _).symm)
    · exact (hx.add hx').congr_left fun y => rfl

private lemma maximal_ideal_power_big_O
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ)) (n : ℕ)
    {a : quotient_adjoin_algebra M τ b}
    (ha : algebraMap _ (local_ring_at_point M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) ^ n) :
    (fun y : nonvanishing_set M τ b => (a : nonvanishing_set M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ n := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.mem_map_algebraMap_iff (evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀).primeCompl] at ha
  obtain ⟨⟨i, s⟩, hs⟩ := ha
  rw [← map_mul, IsLocalization.eq_iff_exists (evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀).primeCompl] at hs
  obtain ⟨t, ht⟩ := hs
  have kernel_nonzero : ∀ u : (evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀).primeCompl,
      ((u : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ) z₀ ≠ 0 :=
    fun u h => u.2 (ideal_membership_via_evaluation_gaussian_theta_transformations_3.mpr h)
  have hw0 : (((t : quotient_adjoin_algebra M τ b) * s : quotient_adjoin_algebra M τ b) :
      nonvanishing_set M τ b → ℂ) z₀ ≠ 0 := mul_ne_zero (kernel_nonzero t) (kernel_nonzero s)
  have hw := ring_element_continuous_at_z0 hθ ((t : quotient_adjoin_algebra M τ b) * s).2
  have h1 := ideal_power_element_big_O hθ n (Ideal.mul_mem_left _ (t : quotient_adjoin_algebra M τ b) i.2)
  have h2 := (hw.inv₀ hw0).isBigO_one ℝ
  refine (h1.mul h2).congr' ?_ (Eventually.of_forall fun y => mul_one _)
  filter_upwards [hw.eventually_ne hw0] with y hy
  have e := congrArg (fun x : quotient_adjoin_algebra M τ b => (x : nonvanishing_set M τ b → ℂ) y) ht
  set fin_measurable := ((t : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ)
  set sf := ((s : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ)
  set twisted_determinant := ((i : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ)
  change fin_measurable y * ((a : nonvanishing_set M τ b → ℂ) y * sf y) = fin_measurable y * twisted_determinant y at e
  change fin_measurable y * sf y ≠ 0 at hy
  change fin_measurable y * twisted_determinant y * (fin_measurable y * sf y)⁻¹ = _
  rw [← e, show fin_measurable y * ((a : nonvanishing_set M τ b → ℂ) y * sf y) =
    (a : nonvanishing_set M τ b → ℂ) y * (fin_measurable y * sf y) by ring, mul_inv_cancel_right₀ hy]

private lemma localization_element_mod_maximal_ideal (x : local_ring_at_point M τ b z₀) : ∃ c : ℂ,
    x - algebraMap _ _ (algebraMap ℂ (quotient_adjoin_algebra M τ b) c) ∈
      IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) := by
  obtain ⟨⟨r, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀).primeCompl x
  set sf := ((s : quotient_adjoin_algebra M τ b) : nonvanishing_set M τ b → ℂ)
  have hs : sf z₀ ≠ 0 := fun h => s.2 (ideal_membership_via_evaluation_gaussian_theta_transformations_3.mpr h)
  refine ⟨(r : nonvanishing_set M τ b → ℂ) z₀ / sf z₀, ?_⟩
  have hu : IsUnit (algebraMap _ (local_ring_at_point M τ b z₀) (s : quotient_adjoin_algebra M τ b)) :=
    IsLocalization.map_units _ s
  rw [← Ideal.mul_unit_mem_iff_mem _ hu, sub_mul, IsLocalization.mk'_spec, ← map_mul, ← map_sub,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀),
    ideal_membership_via_evaluation_gaussian_theta_transformations_3]
  change (r : nonvanishing_set M τ b → ℂ) z₀ - (r : nonvanishing_set M τ b → ℂ) z₀ / sf z₀ * sf z₀ = 0
  rw [div_mul_cancel₀ _ hs, sub_self]

private def degree_k_representability (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) (I : Fin g → derivation_rank_kernel_structure g M) (k : ℕ)
    (x : local_ring_at_point M τ b z₀) : Prop :=
  ∃ (a : quotient_adjoin_algebra M τ b) (Q : (Fin g → ℂ) → ℂ),
    (∀ y, (a : nonvanishing_set M τ b → ℂ) y = Q (coordinate_shift_map M τ b z₀ I y)) ∧
    (∀ (t : ℂ) w, Q (t • w) = t ^ k * Q w) ∧
    x - algebraMap _ _ a ∈ IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) ^ (k + 1)

private lemma degree_k_representability_additive {k : ℕ} {x x' : local_ring_at_point M τ b z₀}
    (hx : degree_k_representability M τ b z₀ I k x) (hx' : degree_k_representability M τ b z₀ I k x') :
    degree_k_representability M τ b z₀ I k (x + x') := by
  obtain ⟨a, Q, ha, hQ, hd⟩ := hx
  obtain ⟨a', Q', ha', hQ', hd'⟩ := hx'
  refine ⟨a + a', fun w => Q w + Q' w, fun y => ?_, fun t w => ?_, ?_⟩
  · change (a : nonvanishing_set M τ b → ℂ) y + (a' : nonvanishing_set M τ b → ℂ) y = _
    rw [ha, ha']
  · change Q (t • w) + Q' (t • w) = t ^ k * (Q w + Q' w)
    rw [hQ, hQ']; ring
  · rw [map_add, add_sub_add_comm]
    exact add_mem hd hd'

private lemma maximal_ideal_degree_one_representability (hgen : maximal_ideal_spanned_by_generators M τ b z₀ I)
    (x : local_ring_at_point M τ b z₀)
    (hx : x ∈ IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀)) :
    degree_k_representability M τ b z₀ I 1 x := by
  rw [hgen] at hx
  refine Submodule.span_induction ?_ ?_ (fun x x' _ _ hx hx' => degree_k_representability_additive hx hx')
    ?_ hx
  · rintro _ ⟨j, rfl⟩
    exact ⟨localized_generator_minus_value M τ b z₀ I j, fun w => w j, coordinate_hom_eval j,
      fun t w => by simp, by simp⟩
  · exact ⟨0, 0, fun _ => rfl, fun _ _ => by simp, by simp⟩
  · intro c x hxm hx
    obtain ⟨a, Q, ha, hQ, hd⟩ := hx
    obtain ⟨l, hl⟩ := localization_element_mod_maximal_ideal c
    have x_in_maximal_ideal : x ∈ IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) := by
      rw [hgen]; exact hxm
    refine ⟨algebraMap ℂ _ l * a, fun w => l * Q w, fun y => ?_, fun t w => ?_, ?_⟩
    · change l * (a : nonvanishing_set M τ b → ℂ) y = _
      rw [ha]
    · change l * Q (t • w) = t ^ 1 * (l * Q w)
      rw [hQ]; ring
    · rw [smul_eq_mul, map_mul, show c * x - algebraMap _ _ (algebraMap ℂ _ l) * algebraMap _ _ a =
        (c - algebraMap _ _ (algebraMap ℂ (quotient_adjoin_algebra M τ b) l)) * x +
          algebraMap _ _ (algebraMap ℂ (quotient_adjoin_algebra M τ b) l) * (x - algebraMap _ _ a) by ring]
      rw [pow_succ, pow_one] at hd ⊢
      exact add_mem (Ideal.mul_mem_mul hl x_in_maximal_ideal) (Ideal.mul_mem_left _ _ hd)

private lemma maximal_ideal_power_representability (hgen : maximal_ideal_spanned_by_generators M τ b z₀ I) (k : ℕ) :
    ∀ x ∈ IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) ^ k,
      degree_k_representability M τ b z₀ I k x := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨c, hc⟩ := localization_element_mod_maximal_ideal x
    exact ⟨algebraMap ℂ _ c, fun _ => c, fun _ => rfl, fun t w => by simp, by simpa using hc⟩
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun m hm n hn => ?_)
      (fun x x' hx hx' => degree_k_representability_additive hx hx')
    obtain ⟨a, Q, ha, hQ, hd⟩ := ih m hm
    obtain ⟨a', Q', ha', hQ', hd'⟩ := maximal_ideal_degree_one_representability hgen n hn
    refine ⟨a * a', fun w => Q w * Q' w, fun y => ?_, fun t w => ?_, ?_⟩
    · change (a : nonvanishing_set M τ b → ℂ) y * (a' : nonvanishing_set M τ b → ℂ) y = _
      rw [ha, ha']
    · change Q (t • w) * Q' (t • w) = t ^ (k + 1) * (Q w * Q' w)
      rw [hQ, hQ']; ring
    · have hA : algebraMap _ (local_ring_at_point M τ b z₀) a ∈
          IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) ^ k := by
        have h := Ideal.sub_mem _ hm (Ideal.pow_le_pow_right (Nat.le_succ k) hd)
        simpa using h
      rw [map_mul, show m * n - algebraMap _ _ a * algebraMap _ _ a' =
        (m - algebraMap _ _ a) * n + algebraMap _ _ a * (n - algebraMap _ _ a') by ring]
      refine add_mem ?_ ?_
      · rw [pow_succ _ (k + 1)]
        exact Ideal.mul_mem_mul hd hn
      · rw [show k + 1 + 1 = k + (1 + 1) by ring, pow_add]
        exact Ideal.mul_mem_mul hA hd'

private lemma big_O_subtype_iff {D : Set (Fin g → ℂ)} {x : D} (hD : D ∈ 𝓝 (x : Fin g → ℂ))
    {f : (Fin g → ℂ) → ℂ} {h : (Fin g → ℂ) → ℝ} :
    (fun y : D => f y) =O[𝓝 x] (fun y : D => h y) ↔ f =O[𝓝 (x : Fin g → ℂ)] h := by
  rw [← nhdsWithin_eq_nhds.mpr hD, ← map_nhds_subtype_val, isBigO_map]
  rfl

private lemma analyticity_of_coordinate_map
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ)) :
    AnalyticAt ℂ (coordinate_shift_map M τ b z₀ I) (z₀ : Fin g → ℂ) :=
  AnalyticAt.pi fun j => ((hθ (I j)).div (hθ b) z₀.2).sub analyticAt_const

private lemma local_analytic_inverse_exists_gaussian_theta_transformations
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ))
    (left_kernel_of_one_minus_eps : jacobian_determinant_of_ratios M τ b I z₀ ≠ 0) :
    ∃ ψ : (Fin g → ℂ) → Fin g → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = z₀ ∧
      (∀ᶠ z in 𝓝 (z₀ : Fin g → ℂ), ψ (coordinate_shift_map M τ b z₀ I z) = z) ∧
      ∀ᶠ w in 𝓝 0, coordinate_shift_map M τ b z₀ I (ψ w) = w := by
  have hΦ := analyticity_of_coordinate_map hθ (I := I)
  have phi_zero : coordinate_shift_map M τ b z₀ I z₀ = 0 := coordinate_shift_at_basepoint_zero
  have hcomp : ∀ j, DifferentiableAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) /
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z b - quotient_function M τ b (I j) z₀) (z₀ : Fin g → ℂ) :=
    fun j => (((hθ (I j)).div (hθ b) z₀.2).sub analyticAt_const).differentiableAt
  have hL : ∀ v j, fderiv ℂ (coordinate_shift_map M τ b z₀ I) z₀ v j =
      fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z₀ v := by
    intro v j
    change fderiv ℂ (fun z j => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b -
      quotient_function M τ b (I j) z₀) z₀ v j = _
    rw [fderiv_pi (φ := fun j z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b -
      quotient_function M τ b (I j) z₀) hcomp]
    simp [fderiv_sub_const]
  have det_bound_divisibility : LinearMap.det (fderiv ℂ (coordinate_shift_map M τ b z₀ I) z₀ :
      (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix']
    unfold jacobian_determinant_of_ratios at left_kernel_of_one_minus_eps
    convert left_kernel_of_one_minus_eps using 2
    ext j k
    rw [LinearMap.toMatrix'_apply, Matrix.of_apply, ContinuousLinearMap.coe_coe, hL]
  let e := ((fderiv ℂ (coordinate_shift_map M τ b z₀ I) z₀ :
    (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ).equivOfDetNeZero det_bound_divisibility).toContinuousLinearEquiv
  have he : (e : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) = fderiv ℂ (coordinate_shift_map M τ b z₀ I) z₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  have hf' : HasFDerivAt (coordinate_shift_map M τ b z₀ I) (e : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) z₀ := by
    rw [he]; exact hΦ.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ω (coordinate_shift_map M τ b z₀ I) z₀ := hΦ.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hf' hn
  have han := (hc.to_localInverse hf' hn).analyticAt
  have hinv := hs.localInverse_apply_image
  have hright := hs.eventually_right_inverse
  rw [phi_zero] at han hinv hright
  exact ⟨hc.localInverse hf' hn, han, hinv, hs.eventually_left_inverse, hright⟩

private lemma big_O_implies_maximal_ideal_power
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ))
    (hgen : maximal_ideal_spanned_by_generators M τ b z₀ I) {ψ : (Fin g → ℂ) → Fin g → ℂ}
    (hψ : AnalyticAt ℂ ψ 0) (psi_zero_eq : ψ 0 = z₀)
    (hright : ∀ᶠ w in 𝓝 0, coordinate_shift_map M τ b z₀ I (ψ w) = w) (k : ℕ)
    (a : quotient_adjoin_algebra M τ b)
    (ha : (fun z : nonvanishing_set M τ b => (a : nonvanishing_set M τ b → ℂ) z) =O[𝓝 z₀]
      fun z : nonvanishing_set M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) :
    algebraMap (quotient_adjoin_algebra M τ b) (local_ring_at_point M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) ^ k := by
  have hD : nonvanishing_set M τ b ∈ 𝓝 (z₀ : Fin g → ℂ) := (hθ b).continuousAt.eventually_ne z₀.2
  have h_psi_fixes : (fun w => ψ w - z₀) =O[𝓝 0] fun w => w := by
    simpa [psi_zero_eq] using hψ.differentiableAt.hasFDerivAt.isBigO_sub
  have h_tendsto : Tendsto ψ (𝓝 0) (𝓝 (z₀ : Fin g → ℂ)) := by
    simpa [psi_zero_eq] using hψ.continuousAt.tendsto
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hk : (fun y : nonvanishing_set M τ b => ‖(y : Fin g → ℂ) - z₀‖ ^ (k + 1)) =O[𝓝 z₀]
        fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ k := by
      have h1 : (fun y : nonvanishing_set M τ b => ‖(y : Fin g → ℂ) - z₀‖) =O[𝓝 z₀]
          fun _ => (1 : ℝ) :=
        (((continuous_subtype_val.sub continuous_const).norm).tendsto z₀).isBigO_one ℝ
      simpa [pow_succ] using (isBigO_refl (fun y : nonvanishing_set M τ b =>
        ‖(y : Fin g → ℂ) - z₀‖ ^ k) _).mul h1
    obtain ⟨c, Q, hc, hQ, hd⟩ := maximal_ideal_power_representability hgen k _ (ih a (ha.trans hk))
    rw [← map_sub] at hd
    have h1 := maximal_ideal_power_big_O hθ (k + 1) hd
    have h2 : (fun y : nonvanishing_set M τ b => (c : nonvanishing_set M τ b → ℂ) y) =O[𝓝 z₀]
        fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ (k + 1) :=
      (ha.sub h1).congr_left fun y => by
        change (a : nonvanishing_set M τ b → ℂ) y - ((a : nonvanishing_set M τ b → ℂ) y -
          (c : nonvanishing_set M τ b → ℂ) y) = _
        ring
    have h3 : (fun z => Q (coordinate_shift_map M τ b z₀ I z)) =O[𝓝 (z₀ : Fin g → ℂ)]
        fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ (k + 1) := by
      rw [← big_O_subtype_iff hD]
      exact h2.congr_left fun y => hc y
    have h4 : Q =O[𝓝 0] fun w => ‖w‖ ^ (k + 1) := by
      have h5 := h3.comp_tendsto h_tendsto
      have reduction_coordinate_height_dichotomy : (fun w => ‖ψ w - z₀‖ ^ (k + 1)) =O[𝓝 0] fun w => ‖w‖ ^ (k + 1) :=
        h_psi_fixes.norm_norm.pow (k + 1)
      exact (h5.trans reduction_coordinate_height_dichotomy).congr' (hright.mono fun w hw => by
        change Q (coordinate_shift_map M τ b z₀ I (ψ w)) = Q w
        rw [hw]) EventuallyEq.rfl
    have hc0 : c = 0 := Subtype.ext (funext fun y => by
      rw [hc y, homogeneous_vanishing_beyond_degree hQ h4]; rfl)
    simpa [hc0] using hd

private lemma approximation_by_algebraic_function
    (hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ))
    {ψ : (Fin g → ℂ) → Fin g → ℂ} (hψ : AnalyticAt ℂ ψ 0) (psi_zero_eq : ψ 0 = z₀)
    (hleft : ∀ᶠ z in 𝓝 (z₀ : Fin g → ℂ), ψ (coordinate_shift_map M τ b z₀ I z) = z)
    (H : (Fin g → ℂ) → ℂ) (hH : AnalyticAt ℂ H z₀) (k : ℕ) :
    ∃ a : quotient_adjoin_algebra M τ b,
      (fun z : nonvanishing_set M τ b => H z - (a : nonvanishing_set M τ b → ℂ) z) =O[𝓝 z₀]
        fun z : nonvanishing_set M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k := by
  have hD : nonvanishing_set M τ b ∈ 𝓝 (z₀ : Fin g → ℂ) := (hθ b).continuousAt.eventually_ne z₀.2
  have hΦ := analyticity_of_coordinate_map hθ (I := I)
  have phi_zero : coordinate_shift_map M τ b z₀ I z₀ = 0 := coordinate_shift_at_basepoint_zero
  have h_is_o : (fun z => coordinate_shift_map M τ b z₀ I z) =O[𝓝 (z₀ : Fin g → ℂ)] fun z => z - z₀ := by
    simpa [phi_zero] using hΦ.differentiableAt.hasFDerivAt.isBigO_sub
  have h_trace_lt_n : Tendsto (coordinate_shift_map M τ b z₀ I) (𝓝 (z₀ : Fin g → ℂ)) (𝓝 0) := by
    simpa [phi_zero] using hΦ.continuousAt.tendsto
  have hG : AnalyticAt ℂ (H ∘ ψ) 0 := by
    refine AnalyticAt.comp ?_ hψ
    rw [psi_zero_eq]; exact hH
  obtain ⟨T, hT, image_subset_2⟩ := local_ring_taylor_decomposition hG k
  refine ⟨⟨composition_algebra_hom M τ b z₀ I T, adjoin_element_in_range hT⟩, ?_⟩
  change (fun y : nonvanishing_set M τ b =>
      (fun z => H z - T (coordinate_shift_map M τ b z₀ I z)) (y : Fin g → ℂ)) =O[𝓝 z₀]
    fun y : nonvanishing_set M τ b =>
      (fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ k) (y : Fin g → ℂ)
  refine (big_O_subtype_iff hD (f := fun z => H z - T (coordinate_shift_map M τ b z₀ I z))
    (h := fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ k)).mpr ?_
  have h1 := image_subset_2.comp_tendsto h_trace_lt_n
  have h2 : (fun z => ‖coordinate_shift_map M τ b z₀ I z‖ ^ k) =O[𝓝 (z₀ : Fin g → ℂ)]
      fun z => ‖z - z₀‖ ^ k := h_is_o.norm_norm.pow k
  refine (h1.trans h2).congr' (hleft.mono fun z hz => ?_) EventuallyEq.rfl
  change H (ψ (coordinate_shift_map M τ b z₀ I z)) - T (coordinate_shift_map M τ b z₀ I z) = _
  rw [hz]

theorem main_result_gaussian_theta_transformations_12 : ideal_generation_implies_analytic_structure := by
  intro hT g M τ hτ b z₀ I left_kernel_of_one_minus_eps hgen
  have hθ : ∀ c, AnalyticAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (z₀ : Fin g → ℂ) :=
    fun c => hT g M τ hτ c z₀ (Set.mem_univ _)
  obtain ⟨ψ, hψ, psi_zero_eq, hleft, hright⟩ := local_analytic_inverse_exists_gaussian_theta_transformations hθ left_kernel_of_one_minus_eps
  exact ⟨fun k a ha => big_O_implies_maximal_ideal_power hθ hgen hψ psi_zero_eq hright k a ha,
    fun H hH k => approximation_by_algebraic_function hθ hψ psi_zero_eq hleft H hH k⟩

end bounded_height_framework.gaussian_theta_transformations
