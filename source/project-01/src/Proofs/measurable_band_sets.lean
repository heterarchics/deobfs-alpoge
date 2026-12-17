module

public import Proofs.simplex_volume_bounds
import Proofs.gaussian_product_density

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (gl_integral_lift j κ) := by unfold gl_integral_lift; infer_instance
theorem measurable_pair_of_nnreal_functions (s t : B → ℝ≥0) : Measurable (linear_map_preserves_reduction s t) := by
  unfold linear_map_preserves_reduction
  fun_prop
theorem measurable_unitary_approximation_setup : Measurable (second_projection_is_family : growth_parameters B → B → ℝ) := by
  unfold second_projection_is_family
  fun_prop
private theorem measurableSet_countable_intersection {q : B → growth_parameters B → Prop} (h : ∀ β, MeasurableSet {ω | q β ω}) :
    MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
private theorem measurable_eval_x (β : B) : Measurable fun ω : growth_parameters B => second_projection_is_family ω β := (measurable_pi_apply β).comp measurable_unitary_approximation_setup
namespace sieve_parameter_conditions
variable (P : sieve_parameter_conditions)
theorem measurableSet_P_band_measure_sets_2 : MeasurableSet (P.lower_bound_set : Set (growth_parameters B)) :=
  measurableSet_countable_intersection fun β => (measurableSet_le measurable_const (measurable_eval_x β)).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun ω : growth_parameters B => (ω β).2))
theorem measurableSet_P_band_measure_sets_3 : MeasurableSet (P.escape_set : Set (growth_parameters B)) := by
  refine P.measurableSet_P_band_measure_sets_2.inter (.union ?_ (measurableSet_le measurable_const (by fun_prop)))
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun β => measurableSet_le measurable_const (measurable_eval_x β)
theorem measurableSet_P_band_measure_sets_4 : MeasurableSet (P.band_set : Set (growth_parameters B)) :=
  measurableSet_countable_intersection fun β => (measurableSet_le measurable_const (measurable_eval_x β)).inter
    (measurableSet_lt (measurable_eval_x β) measurable_const)
theorem measurableSet_P_band_measure_sets_5 : MeasurableSet (P.good_ring : Set (growth_parameters B)) :=
  P.measurableSet_P_band_measure_sets_4.inter <| measurableSet_countable_intersection fun β =>
    have h : Measurable fun ω : growth_parameters B => (ω β).2 := by fun_prop
    (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
theorem measurable_P_y : Measurable (P.y : growth_parameters B → B → ℝ) := by
  unfold y
  fun_prop
theorem measurableSet_P_band_measure_sets_6 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.second_component_in_G G) :=
  P.measurableSet_P_band_measure_sets_4.inter ((by fun_prop : Measurable fun (ω : growth_parameters B) β => (ω β).2) h)
theorem measurableSet_P_band_measure_sets_7 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.y_in_G G) :=
  P.measurableSet_P_band_measure_sets_4.inter (P.measurable_P_y h)

private theorem volume_P_inter_G (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.band_set ∩ {ω : growth_parameters B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have height_product_bound_height_invariance_and_dependence : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (height_product_bound_height_invariance_and_dependence.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [band_set, second_projection_is_family, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem volume_P_eq_band_measure_sets_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.second_component_in_G G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volume_P_inter_G hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
theorem volume_P_eq_band_measure_sets_3 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.y_in_G G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.volume_P_inter_G hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (gaussian_pair_density.integrand j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (growth_parameters B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (height_product_bound_height_invariance_and_dependence : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(gl_integral_lift j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have h_top_val_finite_2 : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_top_val_finite_2
  have finrank_eq_3 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := gaussian_pair_density.measure_real_part_approximation j hκ hS hfin fun ω hω => gaussian_pair_density.product_gaussian_density_local_bound j hκ hε hε' hA hAN hN (height_product_bound_height_invariance_and_dependence ω hω)
  rw [finrank_eq_3] at h
  simpa only [hr, mul_assoc] using h
end sieve_parameter_conditions

private theorem exists_A_exp_decay_bound (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists

private theorem exists_rho_bounding_ratio (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists

private theorem scaling_identity_for_unitary_approximation_setup_2 (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (gaussian_pair_density.integrand j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [gaussian_pair_density.integrand, gaussian_pair_density.gaussian_pair_scaling_identity _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring

theorem exists_z_pair_eq_sig (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : sieve_parameter_conditions, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.density_condition_good_points_density j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (simplex_x B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      add_le_add_left (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, h_j_bound_4⟩ := exists_A_exp_decay_bound b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have error_nonzero : 0 < ν := by positivity
  have h_nu_le_eps : ν ≤ ε := div_le_self hε.le hA₁
  have h_a_nu_eq_eps : A * ν = ε := by rw [hν]; field_simp
  set c := (gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => gaussian_pair_density.gaussian_pair_density_positive _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, eps_ratio_le_rho, htail⟩ := exists_rho_bounding_ratio (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ h_convolution => ?_⟩
  have h_sigma_ge_three : 3 ≤ σ := (le_max_left _ _).trans h_convolution
  have hσ : 0 < σ := by linarith
  have h_det_norm_lower_bound : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans h_convolution)
  let P : sieve_parameter_conditions :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (gaussian_pair_density.integrand j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using scaling_identity_for_unitary_approximation_setup_2 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos error_nonzero hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have delta_le_n : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have homogeneous_lift_valuation_coefficient_matrix_encoding := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← h_a_nu_eq_eps]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, epsilon_upper_bound_one_over_hundred := hε', equiv_preserves_discriminant := rfl, A_pos := mul_pos hA hσ
        sigma_tendsto_at_top := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        h_five_n_le_r := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        h_meas_bound := fun G hG hG' => homogeneous_lift_valuation_coefficient_matrix_encoding hG' (P.measurableSet_P_band_measure_sets_6 hG) (P.volume_P_eq_band_measure_sets_2 hΔ.le hG) ?_
        measurable_set_bound := fun G hG hG' => homogeneous_lift_valuation_coefficient_matrix_encoding hG' (P.measurableSet_P_band_measure_sets_7 hG) (P.volume_P_eq_band_measure_sets_3 hΔ.le hG) ?_
        tail := ?_
        s_nonneg := show 0 ≤ A * σ / (2 * n) by positivity
        distance_p1X_2L := fun β => ?_
        small := ?_ }
    · rintro ω ⟨ratio_le_sum_cross, hx⟩ β
      have h₁ := ratio_le_sum_cross β
      have h₂ := hG' _ hx β
      simp only [second_projection_is_family, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨ratio_le_sum_cross, hx⟩ β
      have h₁ := ratio_le_sum_cross β
      have h₂ := hG' _ hx β
      simp only [second_projection_is_family, sieve_parameter_conditions.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (gaussian_pair_density.gaussian_tail_bound_gaussian_pair_density_2 j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (h_nu_le_eps.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_j_bound_4 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cube_volume_lower_bound hN) hr₀.le

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
