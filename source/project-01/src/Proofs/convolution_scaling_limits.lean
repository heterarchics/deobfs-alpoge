module

public import Proofs.exponentiation_tensor_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem scale_scale_mul (e : weighted_family A) (a b : ℝ) : (e.loc_scale a).loc_scale b = e.loc_scale (b * a) := by
  simp only [weighted_family.loc_scale, smul_smul, mul_assoc]

omit [Fintype A] in
theorem scale_zero_id (e : weighted_family A) : e.up 0 = e := by
  simp only [weighted_family.up, add_zero]

omit [Fintype A] in
theorem scale_up_commute (e : weighted_family A) (c t : ℝ) : (e.up c).loc_scale t = (e.loc_scale t).up (t * c) := by
  simp only [weighted_family.up, weighted_family.loc_scale, mul_add]
  rfl

theorem shift_zero_is_identity_convolution_scaling_limits (t : ℝ) : (weighted_family.delta_family A).loc_scale t = weighted_family.delta_family A := by
  simp only [weighted_family.delta_family, weighted_family.loc_scale, smul_zero, mul_zero]

theorem trivial_entropy_is_zero : (weighted_family.delta_family A).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz = 0 := by
  simp [weighted_family.delta_family, weighted_family.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz]

theorem product_up_sum_decomposition {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, weighted_family (B p)) (c : P → ℝ) :
    (weighted_family.Sub_prod fun p => (e p).up (c p)) = (weighted_family.Sub_prod e).up (∑ p, c p) := by
  simp only [weighted_family.Sub_prod, weighted_family.up, sum_add_distrib]
  rfl

theorem unit_T_nonzero [Nonempty A] : ∃ ω, (weighted_family.delta_family A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (weighted_family.delta_family A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [weighted_family.delta_family] at h1

theorem convolution_preserves_nonzero_T (s : ℝ) {u : weighted_family A} (hu : ∃ ω, u.T ω ≠ 0) : (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [computable_pair_computable_function_closure_5_2, growth_estimate, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.delta_family, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem convolution_shift_commutes (s t : ℝ) (τ u : weighted_family A) : computable_pair_computable_function_closure_5_2 (t * s) (τ.loc_scale t) (u.loc_scale t) = (computable_pair_computable_function_closure_5_2 s τ u).loc_scale t := by
  simp only [computable_pair_computable_function_closure_5_2, growth_estimate, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.loc_scale, flat_instance_indexed_norm_entropy_fiber.flat_set_fields, weighted_family.loc_scale]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem convolution_scaling_convolution_scaling_limits (hF : F.diophantine_approximation_main_2) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : weighted_family A) :
    (computable_pair_computable_function_closure_5_2 (t * s) (τ.loc_scale t) (u.loc_scale t)).flat_energy F = t * (computable_pair_computable_function_closure_5_2 s τ u).flat_energy F := by
  rw [convolution_shift_commutes, flat_instance_indexed_norm_entropy_fiber.scaling_entropy_homogeneity F hF _ ht]

theorem convolution_up_shift_additive (s c : ℝ) (τ u : weighted_family A) : (computable_pair_computable_function_closure_5_2 s (τ.up c) u).flat_energy F = (computable_pair_computable_function_closure_5_2 s τ u).flat_energy F + c := by
  rw [← flat_instance_indexed_norm_entropy_fiber.weight_shift_by_up]
  congr 1
  simp only [computable_pair_computable_function_closure_5_2, growth_estimate, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.up]
  congr 1
  ring

theorem shift_scaling_convolution_scaling_limits (hF : F.diophantine_approximation_main_2) {t : ℝ} (ht : 0 ≤ t) (τ : weighted_family A) : (τ.loc_scale t).modified_energy_functional F = t * τ.modified_energy_functional F := by
  have h := convolution_scaling_convolution_scaling_limits F hF 0 ht τ (weighted_family.delta_family A)
  rwa [mul_zero, shift_zero_is_identity_convolution_scaling_limits] at h

theorem up_shift_additive (c : ℝ) (τ : weighted_family A) : (τ.up c).modified_energy_functional F = τ.modified_energy_functional F + c := convolution_up_shift_additive F 0 c τ _

theorem ex_equals_exp_ratio {a : flat_instance_indexed_norm_entropy_fiber} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.flat_energy F / G) := by simp [flat_instance_indexed_norm_entropy_fiber.ex, h]

theorem convolution_canonical_zero [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family A) (weighted_family.delta_family A)).flat_energy F = 0 := by
  have h := ex_of_scaled_pair_eq_one (A := A) F hs 1
  rwa [ex_equals_exp_ratio F (convolution_preserves_nonzero_T s unit_T_nonzero), div_one, Real.exp_eq_one_iff] at h

theorem convolution_subadditivity (s : ℝ) {τ u : weighted_family A} (h : (computable_pair_computable_function_closure_5_2 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (computable_pair_computable_function_closure_5_2 0 τ (weighted_family.delta_family A)).T ≠ 0) :
    (computable_pair_computable_function_closure_5_2 s τ u).flat_energy F ≤ (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family A) u).flat_energy F + τ.modified_energy_functional F := by
  have cut := flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.counting_at_N_bound F (ex_zero_shift_decomposition s τ u) h
  rwa [flat_instance_indexed_norm_entropy_fiber.weight_mul_additive F (convolution_preserves_nonzero_T s hu) (by exact hτ), flat_instance_indexed_norm_entropy_fiber.shift_entropy_invariance F _ hτ] at cut

theorem convexity_bound (a : flat_instance_indexed_norm_entropy_fiber) (h : a.T ≠ 0) (y y' : a.V → grid_pair) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.flat_set_fields ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).flat_energy F ≤
      (1 - θ) * (a.flat_set_fields y w c).flat_energy F + θ * (a.flat_set_fields y' w' c').flat_energy F := by
  have key := flat_instance_indexed_norm_entropy_fiber.entropy_convexity_inequality F a y y' w w' c c' hθ one_pos
  rw [ex_equals_exp_ratio F (by exact h), ex_equals_exp_ratio F (by exact h), ex_equals_exp_ratio F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem convolution_convexity_bound {τ u : weighted_family A} (h : (computable_pair_computable_function_closure_5_2 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (computable_pair_computable_function_closure_5_2 ((1 - θ) * s + θ * s') τ (u.loc_scale ((1 - θ) * a + θ * a'))).flat_energy F ≤
      (1 - θ) * (computable_pair_computable_function_closure_5_2 s τ (u.loc_scale a)).flat_energy F + θ * (computable_pair_computable_function_closure_5_2 s' τ (u.loc_scale a')).flat_energy F := by
  refine le_of_eq_of_le ?_ (convexity_bound F (computable_pair_computable_function_closure_5_2 0 τ u) h (computable_pair_computable_function_closure_5_2 s τ (u.loc_scale a)).y (computable_pair_computable_function_closure_5_2 s' τ (u.loc_scale a')).y
    (computable_pair_computable_function_closure_5_2 s τ (u.loc_scale a)).wt (computable_pair_computable_function_closure_5_2 s' τ (u.loc_scale a')).wt (computable_pair_computable_function_closure_5_2 s τ (u.loc_scale a)).kronecker_delta_index (computable_pair_computable_function_closure_5_2 s' τ (u.loc_scale a')).kronecker_delta_index hθ)
  congr 1
  simp only [computable_pair_computable_function_closure_5_2, growth_estimate, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.flat_set_fields, weighted_family.loc_scale]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits
