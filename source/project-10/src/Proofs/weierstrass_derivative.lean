module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_4

open Filter Topology

variable {L : PeriodPair}

private theorem weierstrass_p_deriv_identity {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0) (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0)
    (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    -2 * (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      g₂ ^ 3 - 27 * g₃ ^ 2 := by
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have h : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₂
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₂)
  have lift_up_eq_zeta : g₂ = 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) := by
    have h : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₃
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₃)
  have h_e_def : e₃ = -e₁ - e₂ := by
    have h : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (lift_up_eq_zeta - hg₂) / 4
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₂₃)
  have hg₃ : g₃ = 4 * e₁ * e₂ * e₃ := by linear_combination -h₁ - e₁ * hg₂ - 4 * e₁ * e₂ * h_e_def
  subst hg₃ hg₂ h_e_def
  ring

private def is_half_lattice_point (L : PeriodPair) (t : ℂ) : Prop := t ∉ L.lattice ∧ 2 * t ∈ L.lattice

private theorem is_half_lattice_point.tag_negate {t : ℂ} (ht : is_half_lattice_point L t) : is_half_lattice_point L (-t) :=
  ⟨fun h ↦ ht.1 (by simpa using neg_mem h), by simpa using neg_mem ht.2⟩

private theorem is_half_lattice_point.sub_2 {s t : ℂ} (hs : is_half_lattice_point L s) (ht : is_half_lattice_point L t)
    (hst : is_half_lattice_point L (s + t)) : is_half_lattice_point L (s - t) := by
  refine ⟨fun h ↦ hst.1 ?_, ?_⟩
  · rw [show s + t = s - t + 2 * t by ring]
    exact add_mem h ht.2
  · rw [show 2 * (s - t) = 2 * s - 2 * t by ring]
    exact sub_mem hs.2 ht.2

private theorem deriv_weierstrass_p_periodic {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

private theorem deriv_weierstrass_p_order_nonneg (hD : deriv_weierstrass_p_pole_orders) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w := by
  by_cases h2 : 2 * w ∈ L.lattice
  · rw [(hD L w).2.1 hw h2]
    exact zero_le_one
  · exact ((hD L w).2.2 h2).ge

private theorem deriv_weierstrass_p_order_one_at_lattice (hD : deriv_weierstrass_p_pole_orders) {w t u : ℂ} (hw : w ∈ L.lattice)
    (ht : is_half_lattice_point L t) (hu : u = w + t) : meromorphicOrderAt L.derivWeierstrassP u = 1 := by
  subst hu
  refine (hD L (w + t)).2.1 (fun h ↦ ht.1 (by simpa using sub_mem h hw)) ?_
  rw [mul_add, two_mul w]
  exact add_mem (add_mem hw hw) ht.2

private noncomputable def product_shifted_deriv_weierstrass_p (L : PeriodPair) (a b z : ℂ) : ℂ :=
  L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
    L.derivWeierstrassP (z + (a + b))

private theorem deriv_weierstrass_p_shifted_meromorphic_at (a x : ℂ) :
    MeromorphicAt (fun z ↦ L.derivWeierstrassP (z + a)) x :=
  meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2 (L.meromorphic_derivWeierstrassP _)

private theorem product_shifted_deriv_weierstrass_p_meromorphic (a b : ℂ) :
    Meromorphic (product_shifted_deriv_weierstrass_p L a b) := fun x ↦
  (((L.meromorphic_derivWeierstrassP x).mul (deriv_weierstrass_p_shifted_meromorphic_at a x)).mul
    (deriv_weierstrass_p_shifted_meromorphic_at b x)).mul (deriv_weierstrass_p_shifted_meromorphic_at (a + b) x)

private theorem product_shifted_deriv_weierstrass_p_order_additive (a b z : ℂ) :
    meromorphicOrderAt (product_shifted_deriv_weierstrass_p L a b) z =
      meromorphicOrderAt L.derivWeierstrassP z + meromorphicOrderAt L.derivWeierstrassP (z + a) +
        meromorphicOrderAt L.derivWeierstrassP (z + b) +
          meromorphicOrderAt L.derivWeierstrassP (z + (a + b)) := by
  have hP := L.meromorphic_derivWeierstrassP z
  have hA := deriv_weierstrass_p_shifted_meromorphic_at (L := L) a z
  have hB := deriv_weierstrass_p_shifted_meromorphic_at (L := L) b z
  have hC := deriv_weierstrass_p_shifted_meromorphic_at (L := L) (a + b) z
  rw [show product_shifted_deriv_weierstrass_p L a b = L.derivWeierstrassP *
      (fun z ↦ L.derivWeierstrassP (z + a)) * (fun z ↦ L.derivWeierstrassP (z + b)) *
        (fun z ↦ L.derivWeierstrassP (z + (a + b))) from rfl,
    meromorphicOrderAt_mul ((hP.mul hA).mul hB) hC,
    meromorphicOrderAt_mul (hP.mul hA) hB, meromorphicOrderAt_mul hP hA,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]

private theorem product_shifted_deriv_weierstrass_p_order_nonneg (hD : deriv_weierstrass_p_pole_orders) {a b : ℂ}
    (ha : is_half_lattice_point L a) (hb : is_half_lattice_point L b) (hab : is_half_lattice_point L (a + b)) (z : ℂ) :
    0 ≤ meromorphicOrderAt (product_shifted_deriv_weierstrass_p L a b) z := by
  have hba : is_half_lattice_point L (b - a) := hb.sub_2 ha (by rwa [add_comm])
  have hm (w : ℂ) (hw : w ∈ L.lattice) :
      meromorphicOrderAt L.derivWeierstrassP w = ((-3 : ℤ) : WithTop ℤ) := (hD L w).1 hw
  rw [product_shifted_deriv_weierstrass_p_order_additive]
  by_cases h0 : z ∈ L.lattice
  · rw [hm z h0, deriv_weierstrass_p_order_one_at_lattice hD h0 ha rfl, deriv_weierstrass_p_order_one_at_lattice hD h0 hb rfl,
      deriv_weierstrass_p_order_one_at_lattice hD h0 hab rfl]
    norm_cast
  by_cases h1 : z + a ∈ L.lattice
  · rw [hm _ h1, deriv_weierstrass_p_order_one_at_lattice hD h1 ha.tag_negate (by ring : z = z + a + -a),
      deriv_weierstrass_p_order_one_at_lattice hD h1 hba (by ring : z + b = z + a + (b - a)),
      deriv_weierstrass_p_order_one_at_lattice hD h1 hb (by ring : z + (a + b) = z + a + b)]
    norm_cast
  by_cases h2 : z + b ∈ L.lattice
  · rw [hm _ h2, deriv_weierstrass_p_order_one_at_lattice hD h2 hb.tag_negate (by ring : z = z + b + -b),
      deriv_weierstrass_p_order_one_at_lattice hD h2 hba.tag_negate (by ring : z + a = z + b + -(b - a)),
      deriv_weierstrass_p_order_one_at_lattice hD h2 ha (by ring : z + (a + b) = z + b + a)]
    norm_cast
  by_cases h3 : z + (a + b) ∈ L.lattice
  · rw [hm _ h3, deriv_weierstrass_p_order_one_at_lattice hD h3 hab.tag_negate (by ring : z = z + (a + b) + -(a + b)),
      deriv_weierstrass_p_order_one_at_lattice hD h3 hb.tag_negate (by ring : z + a = z + (a + b) + -b),
      deriv_weierstrass_p_order_one_at_lattice hD h3 ha.tag_negate (by ring : z + b = z + (a + b) + -a)]
    norm_cast
  exact add_nonneg (add_nonneg (add_nonneg (deriv_weierstrass_p_order_nonneg hD h0) (deriv_weierstrass_p_order_nonneg hD h1))
    (deriv_weierstrass_p_order_nonneg hD h2)) (deriv_weierstrass_p_order_nonneg hD h3)

private theorem weierstrass_p_cubic_equation (hH : nonzero_discriminant_and_deriv_zeros) {t : ℂ} (ht : is_half_lattice_point L t) :
    4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ = 0 := by
  have h := L.derivWeierstrassP_sq t ht.1
  rw [((hH L).2 t ht.1).2 ht.2] at h
  linear_combination -h

private theorem weierstrassP_injective_mod_lattice (hF : weierstrass_p_surjectivity_and_fiber_structure) {s t : ℂ} (hs : is_half_lattice_point L s)
    (ht : is_half_lattice_point L t) (hst : s - t ∉ L.lattice) : L.weierstrassP s ≠ L.weierstrassP t := by
  intro h
  rcases (hF L).2 s hs.1 t ht.1 h with h | h
  · exact hst h
  · rw [show s - t = s + t - 2 * t by ring] at hst
    exact hst (sub_mem h ht.2)

private theorem deriv_weierstrass_p_limit_at_lattice (hH : nonzero_discriminant_and_deriv_zeros) (hP : weierstrass_derivatives_exist)
    {t : ℂ} (ht : is_half_lattice_point L t) :
    Tendsto (fun u ↦ L.derivWeierstrassP (u + t) / u) (𝓝[≠] 0)
      (𝓝 (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (hP L t ht.1).2).congr fun u ↦ ?_
  rw [((hH L).2 t ht.1).2 ht.2, sub_zero, smul_eq_mul, add_comm t u, div_eq_inv_mul]

private theorem product_shifted_deriv_weierstrass_p_limit_at_zero (hF : weierstrass_p_surjectivity_and_fiber_structure) (hH : nonzero_discriminant_and_deriv_zeros)
    (hP : weierstrass_derivatives_exist) (morphism_evaluation_at_points : weierstrass_laar_limits) {a b : ℂ} (ha : is_half_lattice_point L a)
    (hb : is_half_lattice_point L b) (hab : is_half_lattice_point L (a + b)) :
    Tendsto (product_shifted_deriv_weierstrass_p L a b) (𝓝[≠] 0) (𝓝 (weierstrass_discriminant_valuation_height_bounds_5 L)) := by
  have hΔ := weierstrass_p_deriv_identity (weierstrass_p_cubic_equation hH ha)
    (weierstrass_p_cubic_equation hH hb) (weierstrass_p_cubic_equation hH hab)
    (weierstrassP_injective_mod_lattice hF ha hb (by simpa using (hb.sub_2 ha (by rwa [add_comm])).tag_negate.1))
    (weierstrassP_injective_mod_lattice hF ha hab (by simpa using hb.tag_negate.1))
    (weierstrassP_injective_mod_lattice hF hb hab (by simpa using ha.tag_negate.1))
  have h := ((((morphism_evaluation_at_points L).2.mul (deriv_weierstrass_p_limit_at_lattice hH hP ha)).mul
    (deriv_weierstrass_p_limit_at_lattice hH hP hb)).mul (deriv_weierstrass_p_limit_at_lattice hH hP hab))
  rw [hΔ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [product_shifted_deriv_weierstrass_p]
  field_simp [Set.mem_compl_singleton_iff.1 hu]

theorem half_period_weierstrass_product_identity_valuation_height_bounds_5 : weierstrass_p_lattice_properties := by
  intro hF hH hP morphism_evaluation_at_points h_fderiv_dot hD L a b main_implication_one_holds_number_theoretic_transfer hb2 ha hb hab z hz
  have hA : is_half_lattice_point L a := ⟨ha, main_implication_one_holds_number_theoretic_transfer⟩
  have hB : is_half_lattice_point L b := ⟨hb, hb2⟩
  have hAB : is_half_lattice_point L (a + b) := ⟨hab, by rw [mul_add]; exact add_mem main_implication_one_holds_number_theoretic_transfer hb2⟩
  obtain ⟨c, hc⟩ := h_fderiv_dot L (product_shifted_deriv_weierstrass_p L a b) (fun _ ↦ 1)
    (product_shifted_deriv_weierstrass_p_meromorphic a b) (Meromorphic.const 1)
    (fun l hl w ↦ by
      simp only [product_shifted_deriv_weierstrass_p, add_right_comm w l, deriv_weierstrass_p_periodic hl])
    (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [meromorphicOrderAt_const])
    (fun w ↦ by
      simpa [meromorphicOrderAt_const] using
        product_shifted_deriv_weierstrass_p_order_nonneg hD hA hB hAB w)
  have hc' (w : ℂ) : Tendsto (product_shifted_deriv_weierstrass_p L a b) (𝓝[≠] w) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc w] with u hu
    simp [hu]
  have norm_nonneg_z : z ∉ L.lattice := fun h ↦ hz (by rw [two_mul]; exact add_mem h h)
  have hnot (t : ℂ) (ht : 2 * t ∈ L.lattice) : z + t ∉ L.lattice := fun h ↦ hz (by
    rw [show 2 * z = 2 * (z + t) - 2 * t by ring, two_mul (z + t)]
    exact sub_mem (add_mem h h) ht)
  have hcont (t : ℂ) (ht : 2 * t ∈ L.lattice) :
      ContinuousAt (fun u ↦ L.derivWeierstrassP (u + t)) z :=
    (L.analyticOnNhd_derivWeierstrassP _ (hnot t ht)).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const : ContinuousAt (· + t) z) rfl
  have hf : ContinuousAt (product_shifted_deriv_weierstrass_p L a b) z :=
    (((L.analyticOnNhd_derivWeierstrassP z norm_nonneg_z).continuousAt.mul (hcont a main_implication_one_holds_number_theoretic_transfer)).mul
      (hcont b hb2)).mul (hcont (a + b) hAB.2)
  have hcz : product_shifted_deriv_weierstrass_p L a b z = c :=
    tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (hc' z)
  have h_c_eq_disc_val_height : c = weierstrass_discriminant_valuation_height_bounds_5 L :=
    tendsto_nhds_unique (hc' 0) (product_shifted_deriv_weierstrass_p_limit_at_zero hF hH hP morphism_evaluation_at_points hA hB hAB)
  exact hcz.trans h_c_eq_disc_val_height

end valuation_height_bounds_4
