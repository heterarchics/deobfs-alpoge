module

public import Proofs.simplex_volume_bounds
import Proofs.product_gaussian_density

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (shifted_finsupp_construction j κ) := by unfold shifted_finsupp_construction; infer_instance
theorem measurable_pair_nnreal_function (s t : B → ℝ≥0) : Measurable (linear_combination_of_evaluations s t) := by
  unfold linear_combination_of_evaluations; fun_prop
theorem measurable_real_valued_map : Measurable (abs_ev : OpSubgroupStructure B → B → ℝ) := by
  unfold abs_ev; fun_prop
namespace valid_params_probabilistic_independence_bounds
variable (P : valid_params_probabilistic_independence_bounds)
theorem measurable_set_band_measure_sets_2 : MeasurableSet (P.matrix_is_real : Set (OpSubgroupStructure B)) := by
  unfold matrix_is_real abs_ev; measurability
theorem measurable_set_band_measure_sets_3 : MeasurableSet (P.escape_set : Set (OpSubgroupStructure B)) := by
  unfold escape_set abs_ev
  exact P.measurable_set_band_measure_sets_2.inter
    (.union (by measurability) (measurableSet_le measurable_const (by fun_prop)))
theorem measurable_set_band_measure_sets_4 : MeasurableSet (P.band_set : Set (OpSubgroupStructure B)) := by
  unfold band_set abs_ev; measurability
theorem measurable_set_band_measure_sets_5 : MeasurableSet (P.PerfectoidData : Set (OpSubgroupStructure B)) := by
  unfold PerfectoidData band_set abs_ev; measurability
theorem measurable_y_map : Measurable (P.y : OpSubgroupStructure B → B → ℝ) := by
  unfold y; fun_prop
theorem measurable_set_preimage_band_measure_sets_2 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.second_component_in_G G) :=
  P.measurable_set_band_measure_sets_4.inter (h.preimage (f := fun ω : OpSubgroupStructure B => fun β => (ω β).2) (by fun_prop))
theorem measurable_set_preimage_band_measure_sets_3 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.y_in_G G) :=
  P.measurable_set_band_measure_sets_4.inter (h.preimage P.measurable_y_map)

private theorem volume_intersection_measure_preserving (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.band_set ∩ {ω : OpSubgroupStructure B | (fun β => g (ω β)) ∈ G}) =
      ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hF := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi _ _ fun _ : B => hg)
  refine Eq.trans ?_ ((hF.measure_preimage (((MeasurableSet.univ_pi fun _ : B =>
    measurableSet_Ico (a := P.A) (b := P.A + P.Δ)).prod h).nullMeasurableSet)).trans ?_)
  · congr 1
    ext ω
    exact ⟨fun h => ⟨fun i _ => h.1 i, h.2⟩, fun h => ⟨fun i => h.1 i trivial, h.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp [ENNReal.ofReal_pow hΔ]

theorem volume_formula_band_measure_sets_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.second_component_in_G G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volume_intersection_measure_preserving hΔ (g := fun u => u.2) (measurePreserving_add_prod (volume : Measure ℝ) volume) h
theorem volume_formula_band_measure_sets_3 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.y_in_G G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volume_intersection_measure_preserving hΔ (g := fun u => P.A + P.Δ - u.1) (((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume _)).comp (Measure.measurePreserving_swap.comp
    (measurePreserving_prod_add (volume : Measure ℝ) volume))) h

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ)
    (hAN : P.A * P.N = P.ε * κ) (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ)
    (hr : P.r = (gaussian_pair_density.integrand j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (OpSubgroupStructure B)}
    (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (height_product_bound_height_invariance_and_dependence : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(shifted_finsupp_construction j κ).real S - P.r * volume.real G| ≤
      10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hsub : G ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (4 * P.N) := fun x hx =>
    Set.mem_univ_pi.2 fun β => hG x hx β
  have hfin : volume S ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans_lt
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne
  have coord_i_le_k_sq : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    simp only [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _)]
  have := gaussian_pair_density.gaussian_integral_approx j hκ hS hfin fun ω hω =>
    gaussian_pair_density.product_gaussian_local_bound j hκ hε hε' hA hAN hN (height_product_bound_height_invariance_and_dependence ω hω)
  simpa only [coord_i_le_k_sq, hr, mul_assoc] using this
end valid_params_probabilistic_independence_bounds

private theorem exists_large_A_exponential_decay (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have ht : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 4 * n)))).mul_const ((3 : ℝ) ^ b)
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (ht.eventually (eventually_le_nhds (by positivity))))).exists

private theorem exists_positive_rho_bound (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c :=
  ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually
      (eventually_le_nhds hc)))).exists

private theorem scaling_identity_for_unitary_approximation_setup_3 (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (gaussian_pair_density.integrand j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B *
        σ ^ Fintype.card B =
      (gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [gaussian_pair_density.integrand, gaussian_pair_density.gaussian_scaling_gaussian_pair_density _ hσ, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  field_simp
  ring

theorem exists_z_pair_eq_sig (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : valid_params_probabilistic_independence_bounds, P.A = A * σ ∧ P.N = ε / A * σ ∧
      P.R = ρ * σ ∧
      P.ε = ε ∧ P.base_change_data j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (simplex_x B P.N) := by
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β => by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := j) (Finset.mem_univ β)) 1⟩
  obtain ⟨A, hA1, h_sigma_lower_bound, submatrix_from_rows⟩ := exists_large_A_exponential_decay (Fintype.card B) hn hε
  have hA : 0 < A := by linarith
  have epsilon_minus_one_mem : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card B)) hε.le]
  set ν := ε / A
  have h_nonneg_5 : 0 < ν := by positivity
  have h_nu_le_eps : ν ≤ ε := div_le_self hε.le hA1
  have h_a_nu_eq_eps : A * ν = ε := mul_div_cancel₀ ε hA.ne'
  have hd : ∀ κ : ℝ, 0 < κ → ∀ ω, 0 < gaussian_pair_density.integrand j κ ω := fun κ hκ ω =>
    Finset.prod_pos fun β _ => gaussian_pair_density.gaussian_pdf_pos _ hκ _
  set c := (gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * (ε * ν) ^ Fintype.card B
  have hc0 : 0 < c := mul_pos (hd 1 one_pos _) (by positivity)
  obtain ⟨ρ, hρ, eps_ratio_le_rho, h_teichmuller_mem⟩ := exists_positive_rho_bound (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (by positivity : 0 < ε ^ 2 * (c * (ε * ν) ^ Fintype.card B))
  have cons_le_sum_pairs : 0 < (ν / Fintype.card B) ^ Fintype.card B := by
    rcases (Fintype.card B).eq_zero_or_pos with h | h
    · simp [h]
    · exact pow_pos (div_pos h_nonneg_5 (Nat.cast_pos.2 h)) _
  refine ⟨A, ρ, c * (ν / Fintype.card B) ^ Fintype.card B, max 3 (8 / (ε ^ 2 * ν)), hA,
    mul_pos hc0 cons_le_sum_pairs, fun σ hσ => ?_⟩
  have sigma_cube_fixes : 3 ≤ σ := le_of_max_le_left hσ
  have h_div_le_bound_2 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * ν)).1 (le_of_max_le_right hσ)
  have h_sigma_exists_2 : 0 < σ := by linarith
  have hκ : (0 : ℝ) < σ ^ 2 := by positivity
  have hn' := hn.ne'
  have hσ' := h_sigma_exists_2.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (gaussian_pair_density.integrand j (σ ^ 2) fun _ => (A * σ, 0)) *
      (ε * (ν * σ)) ^ Fintype.card B := ⟨_, rfl⟩
  have hrs : r * σ ^ Fintype.card B = c := by
    rw [hr, ← mul_assoc ε ν σ]; exact scaling_identity_for_unitary_approximation_setup_3 j A (ε * ν) h_sigma_exists_2
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (hd _ hκ _) (by positivity)
  obtain ⟨P, shift_span_pair_third, hPN, h_delta_eq_2, hPR, hPε, h_t_2, hPs⟩ : ∃ P : valid_params_probabilistic_independence_bounds, P.A = A * σ ∧ P.N = ν * σ ∧
      P.Δ = ε * (ν * σ) ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.r = r ∧ P.s = A * σ / (2 * n) :=
    ⟨⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have valuation_bound_submodule_2 : 0 < P.N := by rw [hPN]; positivity
  have h_ne_zero_right : 0 ≤ P.Δ := by rw [h_delta_eq_2]; positivity
  have delta_le_n : P.Δ ≤ P.N := by rw [h_delta_eq_2, hPN]; nlinarith [mul_pos h_nonneg_5 h_sigma_exists_2]
  have h_poly_coeff_nonneg : 0 < P.A := by rw [shift_span_pair_third]; positivity
  have hAN : P.A * P.N = P.ε * σ ^ 2 := by rw [shift_span_pair_third, hPN, hPε]; linear_combination σ ^ 2 * h_a_nu_eq_eps
  have hNN : P.N ^ 2 ≤ P.ε ^ 2 * σ ^ 2 := by rw [hPN, hPε, ← mul_pow]; gcongr
  have h_r_le_r_prime : P.r = (gaussian_pair_density.integrand j (σ ^ 2) fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B := by
    rw [h_t_2, shift_span_pair_third, h_delta_eq_2, hr]
  have height_product_bound_height_invariance_and_dependence : ∀ {G : Set (B → ℝ)}, (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
      (∀ ω ∈ P.second_component_in_G G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) ∧
      ∀ ω ∈ P.y_in_G G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N := by
    intro G hG
    refine ⟨fun ω hω β => ?_, fun ω hω β => ?_⟩
    all_goals
      have h1 := hω.1 β
      have h2 := hG _ hω.2 β
      simp only [abs_ev, valid_params_probabilistic_independence_bounds.y] at h1 h2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨P, shift_span_pair_third, hPN, hPR, hPε, ⟨hPε ▸ hε, hPε ▸ hε', by rw [h_delta_eq_2, hPε, hPN], ?_, h_poly_coeff_nonneg,
    ?_, h_t_2 ▸ hr0, fun G hG approx_comap_prop => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') h_poly_coeff_nonneg.le h_ne_zero_right hAN hNN h_r_le_r_prime approx_comap_prop
      (P.measurable_set_preimage_band_measure_sets_2 hG) (P.volume_formula_band_measure_sets_2 h_ne_zero_right hG) (height_product_bound_height_invariance_and_dependence approx_comap_prop).1,
    fun G hG approx_comap_prop => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') h_poly_coeff_nonneg.le h_ne_zero_right hAN hNN h_r_le_r_prime approx_comap_prop
      (P.measurable_set_preimage_band_measure_sets_3 hG) (P.volume_formula_band_measure_sets_3 h_ne_zero_right hG) (height_product_bound_height_invariance_and_dependence approx_comap_prop).2, ?_, by rw [hPs]; positivity,
    ?_, ?_⟩, ?_⟩
  · rw [hPε, h_delta_eq_2]; linarith [show ε * (ε * (ν * σ)) = σ * (ε ^ 2 * ν) by ring]
  · rw [hPN, hPR, ← mul_assoc]; exact mul_le_mul_of_nonneg_right eps_ratio_le_rho h_sigma_exists_2.le
  · refine (gaussian_pair_density.gaussian_tail_bound_gaussian_pair_density_3 j hκ (by rw [hPR]; positivity)).trans ?_
    rw [hPR, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hσ'), hPε, h_t_2, h_delta_eq_2]
    convert h_teichmuller_mem using 2
    rw [← hrs]; ring
  · intro β
    rw [hPs, shift_span_pair_third, h_delta_eq_2, hPN]
    have hq : 5 * σ ≤ A * σ / (4 * n) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [h_sigma_lower_bound, h_sigma_exists_2]
    have h4 := div_le_div₀ (by positivity)
      (le_add_of_nonneg_right (a := A * σ) (by positivity : 0 ≤ ε * (ν * σ))) (by positivity)
      (hjn β)
    have : ν * σ ≤ σ := by nlinarith only [h_nu_le_eps, epsilon_minus_one_mem, h_sigma_exists_2]
    linarith [show A * σ / (2 * n) = 2 * (A * σ / (4 * n)) by ring,
      show A * σ / n = 4 * (A * σ / (4 * n)) by ring]
  · rw [hPs, hPN, hPε, h_delta_eq_2, show -(A * σ / (2 * n)) ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 by
      field_simp; ring]
    have := mul_le_mul_of_nonneg_right submatrix_from_rows
      (pow_nonneg (by positivity : (0 : ℝ) ≤ ν * σ) (Fintype.card B))
    convert this using 1 <;> ring
  · rw [h_t_2]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (lower_bound_volume_simplex valuation_bound_submodule_2) hr0.le)
    rw [hPN, ← hrs]; ring

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
