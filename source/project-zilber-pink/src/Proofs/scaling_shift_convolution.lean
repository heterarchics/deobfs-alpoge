module

public import Proofs.shifted_convolution_exponent

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem scale_mul (e : weighted_family A) (a b : ℝ) : (e.scaling a).scaling b = e.scaling (b * a) := by
  simp only [weighted_family.scaling, smul_smul, mul_assoc]

omit [Fintype A] in
theorem scale_zero_id (e : weighted_family A) : e.up 0 = e := by
  simp only [weighted_family.up, add_zero]

omit [Fintype A] in
theorem up_T_commute_with_scaling (e : weighted_family A) (c t : ℝ) : (e.up c).scaling t = (e.scaling t).up (t * c) := by
  simp only [weighted_family.scaling, weighted_family.up, mul_add]
  rfl

theorem shift_zero_is_identity_convolution_scaling_limits (t : ℝ) : (weighted_family.pair_bounded A).scaling t = weighted_family.pair_bounded A := by
  simp only [weighted_family.pair_bounded, weighted_family.scaling, smul_zero, mul_zero]

theorem of_A_is_zero : (weighted_family.pair_bounded A).max_distance = 0 := by
  simp only [weighted_family.max_distance, weighted_family.pair_bounded, norm_zero, ciSup_const]

theorem product_up_sum_decomposition {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, weighted_family (B p)) (c : P → ℝ) :
    (weighted_family.iInf_mem_x fun p => (e p).up (c p)) = (weighted_family.iInf_mem_x e).up (∑ p, c p) := by
  simp only [weighted_family.iInf_mem_x, weighted_family.up, sum_add_distrib]
  rfl

theorem unit_T_nonzero_exists [Nonempty A] : ∃ ω, (weighted_family.pair_bounded A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [weighted_family.pair_bounded, ite_true] at this
    exact this⟩

theorem scaled_element_nonzero_T (s : ℝ) {u : weighted_family A} (hu : ∃ ω, u.T ω ≠ 0) :
    (pair_height_add s (weighted_family.pair_bounded A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  simp only [pair_height_add, opaque_ext_implies_bound, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.pair_bounded] at this
  classical
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  exact hx this

theorem flow_time_rescaling (s t : ℝ) (τ u : weighted_family A) :
    pair_height_add (t * s) (τ.scaling t) (u.scaling t) = (pair_height_add s τ u).scaling t := by
  unfold pair_height_add opaque_ext_implies_bound flat_instance_indexed_norm_entropy_fiber.up flat_instance_indexed_norm_entropy_fiber.scaling flat_instance_indexed_norm_entropy_fiber.update_fields weighted_family.scaling
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem convolution_scaling_convolution_scaling_limits (hF : F.diophantine_approximation_main_3) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : weighted_family A) :
    (pair_height_add (t * s) (τ.scaling t) (u.scaling t)).int_to_real_add_hom F = t * (pair_height_add s τ u).int_to_real_add_hom F := by
  rw [flow_time_rescaling, flat_instance_indexed_norm_entropy_fiber.integral_scale_linear F hF _ ht]

theorem flow_shift_additive (s c : ℝ) (τ u : weighted_family A) :
    (pair_height_add s (τ.up c) u).int_to_real_add_hom F = (pair_height_add s τ u).int_to_real_add_hom F + c := by
  rw [← flat_instance_indexed_norm_entropy_fiber.up_shifts]
  congr 1
  unfold pair_height_add opaque_ext_implies_bound flat_instance_indexed_norm_entropy_fiber.up weighted_family.up
  congr 1
  dsimp only
  ring

theorem flow_time_linear_F (hF : F.diophantine_approximation_main_3) {t : ℝ} (ht : 0 ≤ t) (τ : weighted_family A) :
    (τ.scaling t).power_param F = t * τ.power_param F := by
  simpa only [weighted_family.power_param, mul_zero, shift_zero_is_identity_convolution_scaling_limits] using convolution_scaling_convolution_scaling_limits F hF 0 ht τ (weighted_family.pair_bounded A)

theorem shift_additive_F (c : ℝ) (τ : weighted_family A) : (τ.up c).power_param F = τ.power_param F + c :=
  flow_shift_additive F 0 c τ (weighted_family.pair_bounded A)

theorem ex_eq_ad_exp {a : flat_instance_indexed_norm_entropy_fiber} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.int_to_real_add_hom F / G) :=
  flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F G h

theorem flow_zero_F_component [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (pair_height_add s (weighted_family.pair_bounded A) (weighted_family.pair_bounded A)).int_to_real_add_hom F = 0 := by
  have h := bilinear_form_trivial_expectation (A := A) F hs 1
  rwa [ex_eq_ad_exp F (scaled_element_nonzero_T s (unit_T_nonzero_exists (A := A))), Real.exp_eq_one_iff, div_one] at h

theorem flow_F_subadditivity (s : ℝ) {τ u : weighted_family A} (h : (pair_height_add s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (pair_height_add 0 τ (weighted_family.pair_bounded A)).T ≠ 0) :
    (pair_height_add s τ u).int_to_real_add_hom F ≤ (pair_height_add s (weighted_family.pair_bounded A) u).int_to_real_add_hom F + τ.power_param F := by
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_entropy_le F (shifted_convolution_special_case s τ u) h).trans_eq ?_
  rw [flat_instance_indexed_norm_entropy_fiber.mul_entropy_additive F (b := (pair_height_add 0 τ _).shift !₂[0, s]) (scaled_element_nonzero_T s hu) hτ,
    flat_instance_indexed_norm_entropy_fiber.integral_shift_invariant F _ hτ]
  rfl

private theorem convexity_F_component (a : flat_instance_indexed_norm_entropy_fiber) (h0 : a.T ≠ 0) (y y' : a.V → grid_pair) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.update_fields (s • y + t • y') (s • w + t • w') (s * c + t * c')).int_to_real_add_hom F ≤
      s * (a.update_fields y w c).int_to_real_add_hom F + t * (a.update_fields y' w' c').int_to_real_add_hom F := by
  have := (entropy_convex_on_univ F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  show (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (s • y + t • y')).sup_valuation_ratio a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).sup_valuation_ratio a.T w + c) + t * ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y').sup_valuation_ratio a.T w' + c')
  linarith

private theorem config_congruence (a : flat_instance_indexed_norm_entropy_fiber) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.update_fields y w c = a.update_fields y' w' c' := by
  subst hy hw hc
  rfl

theorem flow_convexity_bound {τ u : weighted_family A} (h : (pair_height_add 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (pair_height_add ((1 - θ) * s + θ * s') τ (u.scaling ((1 - θ) * a + θ * a'))).int_to_real_add_hom F ≤
      (1 - θ) * (pair_height_add s τ (u.scaling a)).int_to_real_add_hom F + θ * (pair_height_add s' τ (u.scaling a')).int_to_real_add_hom F := by
  refine (congrArg (flat_instance_indexed_norm_entropy_fiber.int_to_real_add_hom F) ?_).trans_le <| convexity_F_component F (pair_height_add 0 τ u) h
    (pair_height_add s τ (u.scaling a)).y (pair_height_add s' τ (u.scaling a')).y (pair_height_add s τ (u.scaling a)).wt
    (pair_height_add s' τ (u.scaling a')).wt (pair_height_add s τ (u.scaling a)).w_is_grade_zero (pair_height_add s' τ (u.scaling a')).w_is_grade_zero
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine config_congruence (pair_height_add 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [pair_height_add, opaque_ext_implies_bound, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.scaling]
    ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits
