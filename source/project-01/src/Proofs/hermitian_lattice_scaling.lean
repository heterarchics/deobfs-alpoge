import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix NumberField Height Module shimura_data_matrix_quadratic_forms

namespace lattice_scaling_hermitian_bounds

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ}

theorem lattice_function_scaling_lattice_scaling_hermitian_bounds {r : ℕ} {F : V (Fin g) → ℂ} (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F) (ν : ℕ) :
    is_periodic_function_matrix_quadratic_forms X.Ω X.lattice ((r * ν) ^ 2) fun x => F ((ν : ℝ) • x) := by
  have e : (((r * ν) ^ 2 : ℕ) : ℝ) = (ν : ℝ) ^ 2 * ((r ^ 2 : ℕ) : ℝ) := by push_cast; ring
  exact ⟨e ▸ growth_bound_scaling h.1 _, fun l hl => by rw [e, operator_scaling_compatibility, ← eval_smul_nat, h.2 _ (nsmul_mem hl ν)]⟩

theorem bilinear_form_scaling_lattice_scaling_hermitian_bounds {σ : Γ} {a : V (Fin g)} (h : X.equivariant_ratio_condition σ a a) {ν : ℕ} (w_measure : ν ≠ 0) :
    X.equivariant_ratio_condition σ (ν • a) (ν • a) := by
  intro r r₀ hr
  obtain ⟨κ, infinite_place_coefficient_data, e⟩ := h (r * ν) (mul_ne_zero r₀ w_measure) (hr.mul_right ν)
  refine ⟨κ, infinite_place_coefficient_data, fun F F' hF hF' c => ?_⟩
  have c' : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (fun x => F ((ν : ℝ) • x)) fun x => F' ((ν : ℝ) • x) := by
    simpa only [Nat.cast_one, div_one] using c.loc_scale ν one_ne_zero
  have := e _ _ (lattice_function_scaling_lattice_scaling_hermitian_bounds hF ν) (lattice_function_scaling_lattice_scaling_hermitian_bounds hF' ν) c'
  simpa only [Nat.cast_smul_eq_nsmul] using this

theorem fixed_point_scalar_mul {a : V (Fin g)} (h : X.is_g_invariant_measurable a) {ν : ℕ} (w_measure : ν ≠ 0) : X.is_g_invariant_measurable (ν • a) :=
  fun σ => bilinear_form_scaling_lattice_scaling_hermitian_bounds (h σ) w_measure

theorem lattice_membership_under_scaling (hU : lattice_action_equivariance) {a a' : V (Fin g)} (h : X.is_g_invariant_measurable a) {ν : ℕ} (w_measure : ν ≠ 0)
    (hp : ν • a - a' ∈ X.lattice_from_period_matrix_abelian_variety_classification) : X.is_g_invariant_measurable a' := fun σ => by
  have m : a' - ν • a ∈ X.lattice_from_period_matrix_abelian_variety_classification := by rw [← neg_sub]; exact neg_mem hp
  exact ((hU g k Γ X σ).1 _ _ a' a' (bilinear_form_scaling_lattice_scaling_hermitian_bounds (h σ) w_measure) m).2 m

theorem lattice_periodicity_of_function_family {r : ℕ} {ι L : Type} [Field L] {G : ι → V (Fin g) → ℂ}
    (hG : ∀ l, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) (G l)) {x p : V (Fin g)} (hp : p ∈ X.lattice_from_period_matrix_abelian_variety_classification)
    {i : L →+* ℂ} {y : ι → L} (h : residue_pair_def i y (G · x)) : residue_pair_def i y (G · (x + p)) := by
  obtain ⟨l, hl, rfl⟩ := shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 hp
  obtain ⟨κ, infinite_place_coefficient_data, e⟩ := h
  obtain ⟨c, c₀, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ m, G m x = c * G m (x + replace_form l) := by
    refine ⟨ex (((r ^ 2 : ℕ) : ℝ) * sym (replace_form l) x), approximation_hypotheses_valuation_definitions.exp_complex_nonzero _, fun m => ?_⟩
    have t := congrFun ((hG m).2 l hl) x
    rw [sqrt_eight_lambda_eta] at t
    exact t.symm
  refine ⟨c⁻¹ * κ, mul_ne_zero (inv_ne_zero c₀) infinite_place_coefficient_data, funext fun m => ?_⟩
  have e' := congrFun e m
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at e' ⊢
  rw [hc m] at e'
  rw [mul_assoc, ← e', ← mul_assoc, inv_mul_cancel₀ c₀, one_mul]

theorem quadratic_lower_bound_eventually (c : ℝ) {K : ℝ} (K₀ : 0 < K) : ∀ᶠ j : ℕ in Filter.atTop, c ≤ K * (j : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (c / K)
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with j hj
  have h1 : (N : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have h2 : c ≤ K * N := by rw [div_le_iff₀ K₀] at hN; linarith
  have h3 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  calc c ≤ K * N := h2
    _ ≤ K * j := by gcongr; linarith
    _ ≤ K * j ^ 2 := by gcongr

theorem hermitian_form_nonnegativity (hC : dual_height_comparison) {a : V (Fin g)} {η : ℝ} (ha : X.is_g_invariant_measurable a) {r : ℕ} {ι : Type} [Fintype ι]
    {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.form_even_nonvanishing_structure r F) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : log_height_growth_bound F a (r ^ 2 * η)) : 0 ≤ η := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r r ι ι F F hΓ hF hF hz
  by_contra! hη
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have ε₀ : 0 < -(r ^ 2 * η) / 2 := by nlinarith
  obtain ⟨j, hj, j₁⟩ := ((hg _ ε₀).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨x, -, hx, -, -⟩ := hc (j • a) (fixed_point_scalar_mul ha (by omega))
  have b := hj L i x hx
  have j₀ : (1 : ℝ) ≤ j := by exact_mod_cast j₁
  have n : (r ^ 2 * η + -(r ^ 2 * η) / 2) * (j : ℝ) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have := mul_neg_of_pos_of_neg d₀ n
  linarith [logHeight_nonneg x]

theorem hermitian_form_bound_transfer (hH : field_range_compositum) (hC : dual_height_comparison) {a : V (Fin g)} {η : ℝ} (ha : X.is_g_invariant_measurable a)
    {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ}
    (hΓ : Γ.index ≠ 0) (hF : X.form_even_nonvanishing_structure r F) (hG : X.form_even_nonvanishing_structure s G) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : log_height_growth_bound F a (r ^ 2 * η)) : log_height_growth_bound G a (s ^ 2 * η) := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r s ι κ F G hΓ hF hG hz
  intro ε ε₀
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have s₀ : (0 : ℝ) < s ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hG.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have δ₀ : 0 < r ^ 2 * ε / (2 * s ^ 2) := by positivity
  have K₀ : 0 < r ^ 2 * finrank ℚ L * (ε / 2) := by positivity
  filter_upwards [hg _ δ₀, quadratic_lower_bound_eventually c K₀, Filter.eventually_ge_atTop 1] with j hj hb j₁ L' _ _ i' y' hy'
  obtain ⟨x, y, hx, hy, hxy⟩ := hc (j • a) (fixed_point_scalar_mul ha (by omega))
  have e := hH κ L L' i i' (G · (j • a)) y y' hy hy'
  have bounded_function_finset := hj L i x hx
  have log_height_bound_14 : r ^ 2 * logHeight y ≤ r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) :=
    calc r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c := hxy
      _ ≤ s ^ 2 * (finrank ℚ L * ((r ^ 2 * η + r ^ 2 * ε / (2 * s ^ 2)) * j ^ 2)) +
          r ^ 2 * finrank ℚ L * (ε / 2) * j ^ 2 := by gcongr
      _ = r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) := by
        have s₁ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hG.ne_zero
        field_simp
        ring
  have h_mul_le_left_2 := le_of_mul_le_mul_left log_height_bound_14 r₀
  have h_finrank_pos_3 : (0 : ℝ) < finrank ℚ L' := Nat.cast_pos.2 finrank_pos
  have : logHeight y' / finrank ℚ L' ≤ (s ^ 2 * η + ε) * j ^ 2 := by
    rw [← e, div_le_iff₀ d₀]
    linarith
  rw [div_le_iff₀ h_finrank_pos_3] at this
  linarith

theorem hermitian_form_to_property (hH : field_range_compositum) (hC : dual_height_comparison) {a : V (Fin g)} {η : ℝ} (ha : X.is_g_invariant_measurable a) {r : ℕ}
    {ι : Type} [Fintype ι] {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.form_even_nonvanishing_structure r F)
    (hz : ∀ x, ∃ l, F l x ≠ 0) (hg : log_height_growth_bound F a (r ^ 2 * η)) : X.subquadratic_height_growth a η :=
  ⟨hermitian_form_nonnegativity hC ha hΓ hF hz hg, fun _ _ _ _ hG => hermitian_form_bound_transfer hH hC ha hΓ hF hG hz hg⟩

theorem property_scaling_under_lattice {a a' : V (Fin g)} {η : ℝ} {ν : ℕ} (w_measure : ν ≠ 0) (hp : ν • a - a' ∈ X.lattice_from_period_matrix_abelian_variety_classification)
    (h : X.subquadratic_height_growth a η) : X.subquadratic_height_growth a' (ν ^ 2 * η) := by
  have v₀ : (0 : ℝ) < ν ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero w_measure)) 2
  refine ⟨mul_nonneg v₀.le h.1, fun r ι _ G hG ε ε₀ => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.2 r ι G hG (ε / ν ^ 2) (div_pos ε₀ v₀))
  refine Filter.eventually_atTop.2 ⟨N, fun j hj L _ _ i y hy => ?_⟩
  have h_n_le_j_nu : N ≤ j * ν := le_trans hj (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero w_measure))
  have e : j • a' + j • (ν • a - a') = (j * ν) • a := by rw [← smul_add, add_sub_cancel, mul_smul]
  have := hN _ h_n_le_j_nu L i y (e ▸ lattice_periodicity_of_function_family hG.form (nsmul_mem hp j) hy)
  calc logHeight y ≤ finrank ℚ L * ((r ^ 2 * η + ε / ν ^ 2) * ((j * ν : ℕ) : ℝ) ^ 2) := this
    _ = finrank ℚ L * ((r ^ 2 * (ν ^ 2 * η) + ε) * j ^ 2) := by push_cast; field_simp

end lattice_scaling_hermitian_bounds

open lattice_scaling_hermitian_bounds in
theorem main_theorem_composition_height_approximation_main_3 : lattice_action_equivariance → field_range_compositum → dual_height_comparison → lattice_scaling_hermitian_bounds := by
  intro hU hH hC g k Γ X a η ha
  exact ⟨fun _ _ _ _ hΓ hF hz hg => hermitian_form_to_property hH hC ha hΓ hF hz hg,
    fun _ _ w_measure hp => ⟨lattice_membership_under_scaling hU ha w_measure hp, property_scaling_under_lattice w_measure hp⟩⟩

end matrix_quadratic_forms_2.height_approximation_main
