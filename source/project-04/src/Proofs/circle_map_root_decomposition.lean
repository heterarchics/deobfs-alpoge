import Proofs.order_weight_cocycle_props

noncomputable section

open Set Real

namespace bounded_height_framework.height_bound_conjectures_2.Order

private lemma circle_map_power_identity {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    circleMap 0 (r ^ (e : ℝ)⁻¹) α ^ e = circleMap 0 r (e * α) := by
  rw [circleMap_zero_pow, Real.rpow_inv_natCast_pow hr.le he.ne']

private lemma composition_with_circle_map (b : Option ℂ) {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    branch_map b e (circleMap 0 (r ^ (e : ℝ)⁻¹) θ) = circle_map_with_pole b r (e * θ) := by
  have hc := circle_map_power_identity he hr θ
  cases b with
  | none => simp only [branch_map, circle_map_with_pole, Option.elim, hc]
  | some c =>
    simp only [branch_map, circle_map_with_pole, Option.elim]
    rw [hc]
    simp [circleMap]

private lemma circle_map_angle_shift_decomposition (e : ℕ) (ρ θ : ℝ) (j : ℕ) :
    circleMap 0 ρ ((θ + 2 * π * j) / e) = circleMap 0 ρ (θ / e) * Complex.exp (2 * π * Complex.I / e) ^ j := by
  simp only [circleMap_zero]
  rw [← Complex.exp_nat_mul, mul_assoc (ρ : ℂ), ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma e_th_root_classification {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (θ : ℝ) {t : ℂ}
    (ht : t ^ e = circleMap 0 r θ) : ∃ j < e, t = circleMap 0 (r ^ (e : ℝ)⁻¹) ((θ + 2 * π * j) / e) := by
  have hρ : r ^ (e : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hw : circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e) ≠ 0 := circleMap_ne_center hρ
  have hwe : circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e) ^ e = circleMap 0 r θ := by
    rw [circle_map_power_identity he hr, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne')]
  have h1 : (t / circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e)) ^ e = 1 := by
    rw [div_pow, ht, hwe, div_self (circleMap_ne_center hr.ne')]
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨j, hj, hζ⟩ := (Complex.isPrimitiveRoot_exp e he.ne').eq_pow_of_pow_eq_one h1
  exact ⟨j, hj, by rw [circle_map_angle_shift_decomposition, hζ, mul_div_cancel₀ _ hw]⟩

private lemma fiber_membership_implies_root_condition {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hE : C.chart_parametrization_condition β e σ r₀) (hr : 0 < r)
    (hr₀ : r < r₀) (hb : ∀ c, b = some c → c ∈ discriminant_zero_set C) (θ : ℝ) (i : Fin k) (t : ℂ)
    (ht : t ∈ punctured_disk (e i) r₀) (h : branch_map (β i) (e i) t = circle_map_with_pole b r θ) :
    β i = b ∧ t ^ e i = circleMap 0 r θ := by
  obtain ⟨hr_zero, hroots, h_log_bound_10, -⟩ := hE
  obtain ⟨height_of_finite_family_nonneg, pred_trace⟩ := ht
  have hte : ‖t ^ e i‖ < r₀ := by rwa [norm_pow]
  have h_norm_pow_pos : 0 < ‖t ^ e i‖ := norm_pos_iff.mpr (pow_ne_zero _ height_of_finite_family_nonneg)
  have hinv : r₀⁻¹ < ‖(t ^ e i)⁻¹‖ := by
    rw [norm_inv]; exact inv_strictAnti₀ h_norm_pow_pos hte
  have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  rcases theta_matrix_eq : β i with _ | c' <;> rcases b with _ | c <;>
    simp only [branch_map, circle_map_with_pole, theta_matrix_eq, Option.elim] at h ⊢
  · exact ⟨trivial, inv_injective h⟩
  · exfalso
    have hc := (hroots c (hb c rfl)).1
    have preservation : circleMap c r θ = c + circleMap 0 r θ := by rw [← circleMap_sub_center c r θ]; ring
    have : ‖circleMap c r θ‖ ≤ ‖c‖ + r := by
      rw [preservation]; exact (norm_add_le _ _).trans_eq (by rw [hnc])
    rw [← h] at this
    linarith
  · exfalso
    have hc := (hroots c' ((h_log_bound_10 i).2.1 c' theta_matrix_eq)).1
    have h2 : ‖(circleMap 0 r θ)⁻¹‖ = r⁻¹ := by rw [norm_inv, hnc]
    have h3 : ‖c' + t ^ e i‖ ≤ ‖c'‖ + ‖t ^ e i‖ := norm_add_le _ _
    rw [h, h2] at h3
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr₀
    linarith
  · have h_aux_result_2 := (h_log_bound_10 i).2.1 c' theta_matrix_eq
    by_cases hcc : c' = c
    · subst hcc
      refine ⟨rfl, ?_⟩
      rw [← circleMap_sub_center c' r θ, ← h]
      ring
    · exfalso
      have h2 := (hroots c (hb c rfl)).2 c' h_aux_result_2 hcc
      have h3 : c' - c = circleMap 0 r θ - t ^ e i := by
        rw [← circleMap_sub_center c r θ, ← h]; ring
      have h4 : ‖circleMap 0 r θ - t ^ e i‖ ≤ r + ‖t ^ e i‖ := (norm_sub_le _ _).trans_eq (by rw [hnc])
      rw [← h3] at h4
      linarith

private lemma finsum_decomposition_over_branches {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hE : C.chart_parametrization_condition β e σ r₀) (hr : 0 < r)
    (hr₀ : r < r₀) (hb : ∀ c, b = some c → c ∈ discriminant_zero_set C) (θ : ℝ) (f : X → ℝ) :
    ∑ᶠ x ∈ C.fiber_of_p (frame_point_map (circle_map_with_pole b r θ)), f x = ∑ i with β i = b, ∑ j ∈ Finset.range (e i),
      f (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i))) := by
  have h_k_exists_2 := hE
  obtain ⟨hr_zero, hroots, h_log_bound_10, huniq⟩ := h_k_exists_2
  set S : Finset (Σ _ : Fin k, ℕ) :=
    (Finset.univ.filter fun i => β i = b).sigma fun i => Finset.range (e i) with hS
  set s : Fin k → ℕ → ℂ := fun i j => circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i) with hs
  set G : (Σ _ : Fin k, ℕ) → X := fun z => σ z.1 (s z.1 z.2) with h_zero
  have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  have s_pow_in_product : ∀ i j, s i j ^ e i = circleMap 0 r θ := by
    intro i j
    have he : (e i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h_log_bound_10 i).1.ne'
    simp only [hs]
    rw [circle_map_power_identity (h_log_bound_10 i).1 hr, mul_div_cancel₀ _ he, mul_comm (2 * π), ← add_comm,
      ← add_comm θ, (periodic_circleMap 0 r).nat_mul j θ]
  have h_s_in_punctured_disk : ∀ i j, s i j ∈ punctured_disk (e i) r₀ := by
    intro i j
    refine ⟨fun h0 => circleMap_ne_center (c := 0) (θ := θ) hr.ne' ?_, ?_⟩
    · rw [← s_pow_in_product i j, h0, zero_pow (h_log_bound_10 i).1.ne']
    · rw [← norm_pow, s_pow_in_product, hnc]; exact hr₀
  have multi_index_state_construction : ∀ i, β i = b → ∀ t : ℂ, t ^ e i = circleMap 0 r θ → branch_map (β i) (e i) t = circle_map_with_pole b r θ := by
    intro i hi t ht
    rw [hi]
    rcases b with _ | c
    · simp [branch_map, circle_map_with_pole, ht]
    · simp only [branch_map, circle_map_with_pole, Option.elim, ht]
      rw [← circleMap_sub_center c r θ]; ring
  have box_extension_bound : r₀⁻¹ < ‖circle_map_with_pole b r θ‖ ∨ ∃ c, MvPolynomial.eval (fun _ => c) C.Δ = 0 ∧ ‖circle_map_with_pole b r θ - c‖ < r₀ := by
    rcases b with _ | c
    · left
      simp only [circle_map_with_pole, Option.elim, norm_inv, hnc]
      exact inv_strictAnti₀ hr hr₀
    · right
      refine ⟨c, hb c rfl, ?_⟩
      simp only [circle_map_with_pole, Option.elim, circleMap_sub_center, hnc]
      exact hr₀
  have image_in_v : ∀ z, z ∈ S ↔ β z.1 = b ∧ z.2 < e z.1 := by
    intro z; simp [hS]
  have hG : ∀ z ∈ S, G z ∈ C.Ω ∧ C.p (G z) 0 = circle_map_with_pole b r θ := by
    intro z hz
    obtain ⟨hzb, -⟩ := (image_in_v z).1 hz
    obtain ⟨h1, h2⟩ := (h_log_bound_10 z.1).2.2.2 _ (h_s_in_punctured_disk z.1 z.2)
    exact ⟨h1, h2.trans (multi_index_state_construction z.1 hzb _ (s_pow_in_product _ _))⟩
  have hζ : ∀ i j, s i j = circleMap 0 (r ^ (e i : ℝ)⁻¹) (θ / e i) * Complex.exp (2 * π * Complex.I / e i) ^ j :=
    fun i j => circle_map_angle_shift_decomposition _ _ _ _
  have hinj : Set.InjOn G S := by
    rintro ⟨i, j⟩ hz ⟨i', j'⟩ hz' h_iso
    have hx := hG _ hz
    have hn : r₀⁻¹ < ‖C.p (G ⟨i, j⟩) 0‖ ∨
        ∃ c, MvPolynomial.eval (fun _ => c) C.Δ = 0 ∧ ‖C.p (G ⟨i, j⟩) 0 - c‖ < r₀ := by
      rw [hx.2]; exact box_extension_bound
    have h_exists_u := (huniq _ hx.1 hn).unique (y₁ := (i, s i j)) (y₂ := (i', s i' j'))
      ⟨h_s_in_punctured_disk i j, rfl⟩ ⟨h_s_in_punctured_disk i' j', h_iso.symm⟩
    simp only [Prod.mk.injEq] at h_exists_u
    obtain ⟨rfl, hss⟩ := h_exists_u
    have j_eq_j_prime : j = j' := by
      have hρ : r ^ (e i : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      rw [hζ, hζ] at hss
      exact (Complex.isPrimitiveRoot_exp (e i) (h_log_bound_10 i).1.ne').pow_inj ((image_in_v _).1 hz).2 ((image_in_v _).1 hz').2
        (mul_left_cancel₀ (circleMap_ne_center hρ) hss)
    rw [j_eq_j_prime]
  have last_component_3 : C.fiber_of_p (frame_point_map (circle_map_with_pole b r θ)) = G '' S := by
    ext x
    constructor
    · rintro ⟨h_sub_eq, hxp⟩
      have hx0 : C.p x 0 = circle_map_with_pole b r θ := congrFun hxp 0
      obtain ⟨⟨i, t⟩, ⟨htd, hσ⟩, -⟩ := huniq x h_sub_eq (by rw [hx0]; exact box_extension_bound)
      have hep : branch_map (β i) (e i) t = circle_map_with_pole b r θ := by
        rw [← hx0, ← hσ]; exact ((h_log_bound_10 i).2.2.2 t htd).2.symm
      obtain ⟨hβ, hte⟩ := fiber_membership_implies_root_condition hE hr hr₀ hb θ i t htd hep
      obtain ⟨j, hj, rfl⟩ := e_th_root_classification (h_log_bound_10 i).1 hr θ hte
      exact ⟨⟨i, j⟩, (image_in_v _).2 ⟨hβ, hj⟩, hσ⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hG z hz).1, ?_⟩
      show C.p (G z) = frame_point_map (circle_map_with_pole b r θ)
      funext y
      rw [Subsingleton.elim y 0]
      exact (hG z hz).2
  rw [last_component_3, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.sum_sigma]

private lemma integral_substitution_for_periodic_function {e : ℕ} (he : 0 < e) (F : ℝ → ℂ → ℝ) (D : ℝ → ℂ)
    (hF : Continuous (Function.uncurry F)) (hhom : ∀ θ v (l : ℝ), 0 ≤ l → F θ (l • v) = l * F θ v)
    (hD : Continuous D) (hper : Function.Periodic D (2 * π)) :
    ∫ θ in (0 : ℝ)..2 * π, F θ ((e : ℝ) • D (e * θ)) =
      ∑ j ∈ Finset.range e, ∫ θ in (0 : ℝ)..2 * π, F ((θ + 2 * π * j) / e) (D θ) := by
  have coroot_commutes_with_other_e : (e : ℝ) ≠ 0 := by positivity
  set G : ℝ → ℝ := fun φ => F (φ / e) (D φ) with hG
  have h_continuous_on_6 : Continuous G := hF.comp ((continuous_id.div_const _).prodMk hD)
  have h1 : ∀ θ, F θ ((e : ℝ) • D (e * θ)) = e * G (e * θ) := by
    intro θ
    rw [hhom _ _ _ (Nat.cast_nonneg e), hG]
    simp only
    congr 2
    field_simp
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun φ => G φ) coroot_commutes_with_other_e,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ coroot_commutes_with_other_e, one_mul, mul_zero]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := MeasureTheory.volume)
    (a := fun j : ℕ => 2 * π * j) (n := e) (fun j _ => h_continuous_on_6.intervalIntegrable _ _)
  simp only [Nat.cast_zero, mul_zero] at h2
  rw [show (e : ℝ) * (2 * π) = 2 * π * e by ring, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : ∀ θ, F ((θ + 2 * π * j) / e) (D θ) = G (θ + 2 * π * j) := by
    intro θ
    rw [hG]
    simp only
    rw [show θ + 2 * π * j = θ + j * (2 * π) by ring, (hper.nat_mul j) θ]
  simp_rw [h3]
  rw [intervalIntegral.integral_comp_add_right G (2 * π * j)]
  congr 1 <;> push_cast <;> ring

private lemma deriv_continuity_and_periodicity (b : Option ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (deriv (circle_map_with_pole b r)) ∧ Function.Periodic (deriv (circle_map_with_pole b r)) (2 * π) := by
  have hsmooth : ContDiff ℝ 1 (circle_map_with_pole b r) := by
    cases b with
    | none =>
      exact (contDiff_circleMap 0 r).inv fun θ => by simp [circleMap, hr.ne', Complex.exp_ne_zero]
    | some c => exact contDiff_circleMap c r
  have hper : Function.Periodic (circle_map_with_pole b r) (2 * π) := by
    intro θ
    cases b <;> simp [circle_map_with_pole, periodic_circleMap _ r θ]
  refine ⟨hsmooth.continuous_deriv le_rfl, fun θ => ?_⟩
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · θ) (funext hper)

theorem order_circle_integral_formula : order_circle_integral_formula_property := by
  intro X _ C k β e σ r₀ r Φ b hE hr hr₀ hb hΦ hhom
  obtain ⟨hdc_2, h_prime_2⟩ := deriv_continuity_and_periodicity b hr
  have multi_index_state_construction : ∀ i, Continuous (Function.uncurry fun θ v => Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) v) := by
    intro i
    obtain ⟨explicit_5x5_matrix, -, h_derivation_in, hσ⟩ := hE.2.2.1 i
    have hmem : ∀ θ, circleMap 0 (r ^ (e i : ℝ)⁻¹) θ ∈ punctured_disk (e i) r₀ := by
      intro θ
      have hρ : 0 < r ^ (e i : ℝ)⁻¹ := Real.rpow_pos_of_pos hr _
      refine ⟨?_, ?_⟩
      · simp [circleMap, hρ.ne', Complex.exp_ne_zero]
      · rw [norm_circleMap_zero, abs_of_pos hρ, Real.rpow_inv_natCast_pow hr.le explicit_5x5_matrix.ne']
        exact hr₀
    have hcont : Continuous fun z : ℝ × ℂ => (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) z.1), z.2) :=
      ((h_derivation_in.comp_continuous (continuous_circleMap _ _) hmem).comp continuous_fst).prodMk continuous_snd
    exact hΦ.comp_continuous hcont fun z => ⟨(hσ _ (hmem z.1)).1, mem_univ _⟩
  have log_height_bound : ∀ i (j : ℕ), Continuous fun θ =>
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i))) (deriv (circle_map_with_pole b r) θ) := fun i j =>
    (multi_index_state_construction i).comp (((continuous_id.add continuous_const).div_const _).prodMk hdc_2)
  unfold circle_integral_of_form
  simp only [finsum_decomposition_over_branches hE hr hr₀ hb]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => log_height_bound i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have explicit_5x5_matrix := (hE.2.2.1 i).1
  rw [intervalIntegral.integral_finsetSum fun j _ => (log_height_bound i j).intervalIntegrable _ _]
  have h_sum_elim_eq : (fun θ => branch_map b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) = fun θ => circle_map_with_pole b r (e i * θ) :=
    funext (composition_with_circle_map b explicit_5x5_matrix hr)
  simp only [h_sum_elim_eq, deriv_comp_mul_left]
  rw [integral_substitution_for_periodic_function explicit_5x5_matrix (fun θ v => Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) v) _ (multi_index_state_construction i)
    (fun θ v l hl => hhom _ v l hl) hdc_2 h_prime_2]

end bounded_height_framework.height_bound_conjectures_2.Order
