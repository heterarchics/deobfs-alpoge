module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal

namespace dual_product_monotonicity

theorem valuation_contraction_bound {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {s : ultrametric_data} {v : Valuation F ℝ≥0}
    (ratio_le_sum_cross : dual_place_compatibility s v) {G : Set F} {α : F ≃ₐ[dual_algebraic_closure_Q] F} {ρ : ℝ≥0} (product_triple_le : ρ < 1)
    (hG : ∀ a ∈ G, v a ≤ 1 ∧ v (α a - a) ≤ ρ)
    (lift_fraction_ring : ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure G, ∃ b ∈ Subring.closure G, v b = 1 ∧ x * b = a)
    (y : F) : v (α y - y) ≤ ρ * v y := by
  have ring : ∀ a ∈ Subring.closure G, v a ≤ 1 ∧ v (α a - a) ≤ ρ := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem x hx => exact hG x hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy =>
      refine ⟨v.map_add_le hx.1 hy.1, ?_⟩
      rw [map_add, show α x + α y - (x + y) = (α x - x) + (α y - y) by ring]
      exact v.map_add_le hx.2 hy.2
    | neg x _ hx =>
      refine ⟨by rw [Valuation.map_neg]; exact hx.1, ?_⟩
      rw [map_neg, show -α x - -x = -(α x - x) by ring, Valuation.map_neg]
      exact hx.2
    | mul x y _ _ hx hy =>
      have hαx : v (α x) ≤ 1 := by
        rw [show α x = x + (α x - x) by ring]
        exact v.map_add_le hx.1 (hx.2.trans product_triple_le.le)
      refine ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, ?_⟩
      rw [map_mul, show α x * α y - x * y = α x * (α y - y) + (α x - x) * y by ring]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' hαx hy.2
          _ = ρ := one_mul _
      · rw [map_mul]
        calc _ ≤ ρ * 1 := mul_le_mul' hx.2 hy.1
          _ = ρ := mul_one _
  have int : ∀ x, v x ≤ 1 → v (α x - x) ≤ ρ := fun x hx => by
    obtain ⟨a, ha, b, hb, vb, hxb⟩ := lift_fraction_ring x hx
    have addition_is_invariant := ring a ha
    have bool_flag_fin4 := ring b hb
    have h_v_alpha_b : v (α b) = 1 := by
      rw [show α b = b + (α b - b) by ring, v.map_add_eq_of_lt_left (by rw [vb]; exact bool_flag_fin4.2.trans_lt product_triple_le), vb]
    have key : (α x - x) * (α b * b) = (α a - a) * b - a * (α b - b) := by
      have : α x * α b = α a := by rw [← map_mul, hxb]
      linear_combination b * this - α b * hxb
    have : v ((α x - x) * (α b * b)) ≤ ρ := by
      rw [key]
      refine v.map_sub_le ?_ ?_
      · rw [map_mul, vb, mul_one]
        exact addition_is_invariant.2
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' addition_is_invariant.1 bool_flag_fin4.2
          _ = ρ := one_mul _
    rwa [map_mul, map_mul, h_v_alpha_b, vb, mul_one, mul_one] at this
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨K, π, hK, -, pi_ne_zero_3, -, hn⟩ := ratio_le_sum_cross.level {y}
  obtain ⟨n, hn⟩ := hn y (hK (by simp)) hy
  have element_family_pullback_morphism : v (algebraMap dual_algebraic_closure_Q F (π ^ (-n))) * v y = 1 := by
    rw [ratio_le_sum_cross.const, map_zpow₀, hn, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (s.v.ne_zero_iff.2 pi_ne_zero_3))]
  have h := int (algebraMap dual_algebraic_closure_Q F (π ^ (-n)) * y) (by rw [map_mul, element_family_pullback_morphism])
  rw [map_mul, AlgEquiv.commutes, ← mul_sub, map_mul] at h
  calc v (α y - y) = (v (algebraMap dual_algebraic_closure_Q F (π ^ (-n))) * v y) * v (α y - y) := by rw [element_family_pullback_morphism, one_mul]
    _ = v y * (v (algebraMap dual_algebraic_closure_Q F (π ^ (-n))) * v (α y - y)) := by ring
    _ ≤ v y * ρ := mul_le_mul' le_rfl h
    _ = ρ * v y := mul_comm _ _

theorem automorphism_trivial_on_common_field {F₁ F₂ F : Type} [Field F₁] [Field F₂] [Field F] [Algebra dual_algebraic_closure_Q F₁] [Algebra dual_algebraic_closure_Q F₂]
    [Algebra dual_algebraic_closure_Q F] {i₁ : F₁ →ₐ[dual_algebraic_closure_Q] F} {i₂ : F₂ →ₐ[dual_algebraic_closure_Q] F} (hP : dual_algebra_compatibility i₁ i₂) {α : F ≃ₐ[dual_algebraic_closure_Q] F}
    (h₁ : ∀ a, α (i₁ a) = i₁ a) (h₂ : ∀ a, α (i₂ a) = i₂ a) (y : F) : α y = y := by
  have e : Set.EqOn (α : F →+* F) (RingHom.id F) (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact h₂ a
    · exact h₁ a
  exact RingHom.eqOn_field_closure e (by rw [hP.2.2]; exact Subfield.mem_top y)

theorem supremum_product_bound {c N₁ N₂ R : ℝ≥0∞} (h : ∀ a < N₁, ∀ b < N₂, c * (a * b) ≤ R) : c * (N₁ * N₂) ≤ R := by
  rw [show c * (N₁ * N₂) = N₂ * (N₁ * c) by ring]
  refine ENNReal.mul_le_of_forall_lt fun b hb X hX => le_trans (mul_le_mul' le_rfl hX.le) ?_
  rw [show b * (N₁ * c) = N₁ * (c * b) by ring]
  refine ENNReal.mul_le_of_forall_lt fun a ha d hd => ?_
  calc a * d ≤ a * (c * b) := mul_le_mul' le_rfl hd.le
    _ = c * (a * b) := by ring
    _ ≤ R := h a ha b hb

theorem valuation_tower_bound {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} {s : ultrametric_data} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t) : (t : ℝ≥0∞) ≤ dual_supremum_level s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t => (t : ℝ≥0∞)) h)

end dual_product_monotonicity

open dual_product_monotonicity in
public theorem dual_main_theorem_dual_space_heights_5 : dual_implication_d := by
  intro hconst eventually_near_zero hlift h_intro_vars_3 E₁ F₁ _ _ _ _ _ _ E₂ F₂ _ _ _ _ _ _ F _ _ i₁ i₂ s l g φ₁ x₁ φ₂ x₂ σ₁ σ₂ σ τ y
    ζ hl d₁ d₂ hP h₁ h₂ h₃ h₄ hy hζ hrel
  have neg_vec_tau_bound := ((hconst s).2.2.2 l ζ hl hζ).1
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  have h_tau_ne_zero : τ y ≠ 0 := (map_ne_zero τ).2 hy
  have h_y_exists_3 : σ y ≠ 0 := (map_ne_zero σ).2 hy
  have ζ' : algebraMap dual_algebraic_closure_Q F ζ ≠ 1 := fun e => hζ1 ((algebraMap dual_algebraic_closure_Q F).injective (by rw [e, map_one]))
  have nonzero_condition : σ₁ ≠ 1 := fun e => by
    have fix := automorphism_trivial_on_common_field hP (α := σ) (fun a => by rw [h₁ a, e, AlgEquiv.one_apply]) h₂
    simp only [fix] at hrel
    have : (algebraMap dual_algebraic_closure_Q F ζ - 1) * (y * τ y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hy h_tau_ne_zero)))
  have h_psi_ne_zero : σ₂ ≠ 1 := fun e => by
    have fix := automorphism_trivial_on_common_field hP (α := τ) h₃ (fun a => by rw [h₄ a, e, AlgEquiv.one_apply])
    simp only [fix] at hrel
    have : (algebraMap dual_algebraic_closure_Q F ζ - 1) * (σ y * y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero h_y_exists_3 hy)))
  have bound : ∀ (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (t₂ ρ₁ ρ₂ : ℝ≥0), dual_place_compatibility s v₁ →
      dual_form_representable s v₂ (eval_2 dual_algebraic_closure_Q (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)) t₂ →
      ρ₁ < 1 → (∀ y, v₁ (σ₁ y - y) ≤ ρ₁ * v₁ y) → ρ₂ < 1 → (∀ y, v₂ (σ₂ y - y) ≤ ρ₂ * v₂ y) →
      s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    intro v₁ v₂ t₂ ρ₁ ρ₂ p₁ hn₂ h_intro_witness_2 c₁ h_c1 c₂
    obtain ⟨T, -, hT, -⟩ := ((eventually_near_zero F₂ s v₂ g).2 _ _ hn₂).1
    obtain ⟨v, ratio_le_sum_cross, hv₁, hv₂, fraction_surj⟩ := h_intro_vars_3 F₁ F₂ F i₁ i₂ s v₁ v₂ g T hP p₁ hT
    have hσ := valuation_contraction_bound ratio_le_sum_cross h_intro_witness_2 (α := σ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₁ b, ← map_sub, hv₁]
        exact (c₁ b).trans (mul_le_of_le_one_right' hb)
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₂ b, sub_self, map_zero]
        exact zero_le) fraction_surj
    have hτ := valuation_contraction_bound ratio_le_sum_cross h_c1 (α := τ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₃ b, sub_self, map_zero]
        exact zero_le
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₄ b, ← map_sub, hv₂]
        exact (c₂ b).trans (mul_le_of_le_one_right' hb)) fraction_surj
    have hu1 : v (τ y / y - 1) ≤ ρ₂ := by
      rw [show τ y / y - 1 = (τ y - y) / y by rw [sub_div, div_self hy], map_div₀,
        div_le_iff₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hy))]
      exact hτ y
    have valuation_one_iff_unit : v (τ y / y) = 1 := by
      rw [show τ y / y = 1 + (τ y / y - 1) by ring,
        v.map_add_eq_of_lt_left (by rw [map_one]; exact hu1.trans_lt h_c1), map_one]
    have h_sigma_property_3 : σ (τ y / y) = algebraMap dual_algebraic_closure_Q F ζ * (τ y / y) := by
      rw [map_div₀, div_eq_iff h_y_exists_3]
      field_simp
      linear_combination hrel
    have key : s.v (ζ - 1) ≤ ρ₁ * ρ₂ := by
      have h := hσ (τ y / y - 1)
      rw [map_sub σ, map_one σ, h_sigma_property_3, show algebraMap dual_algebraic_closure_Q F ζ * (τ y / y) - 1 - (τ y / y - 1) =
        algebraMap dual_algebraic_closure_Q F (ζ - 1) * (τ y / y) by rw [map_sub (algebraMap dual_algebraic_closure_Q F), map_one]; ring, map_mul, valuation_one_iff_unit, mul_one,
        ratio_le_sum_cross.const] at h
      exact h.trans (mul_le_mul' le_rfl hu1)
    rw [← neg_vec_tau_bound, ← mul_pow]
    exact pow_le_pow_left₀ zero_le key _
  refine supremum_product_bound fun a ha b hb => ?_
  lift a to ℝ≥0 using ha.ne_top
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v₁, t₁, ρ₁, hn₁, ht₁, hl₁, c₁⟩ := hlift E₁ F₁ s l g φ₁ x₁ σ₁ a hl d₁ nonzero_condition ha
  obtain ⟨v₂, t₂, ρ₂, hn₂, ht₂, hl₂, c₂⟩ := hlift E₂ F₂ s l g φ₂ x₂ σ₂ b hl d₂ h_psi_ne_zero hb
  have hρ : s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    rcases c₁ with rfl | ⟨h_intro_witness_2, c₁⟩
    · rwa [one_pow, one_mul]
    rcases c₂ with rfl | ⟨h_c1, c₂⟩
    · rwa [one_pow, mul_one]
    exact bound v₁ v₂ t₂ ρ₁ ρ₂ hn₁.1 hn₂ h_intro_witness_2 c₁ h_c1 c₂
  refine le_trans ?_ (mul_le_mul' (valuation_tower_bound hn₁) (valuation_tower_bound hn₂))
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  calc s.v l * (a * b) ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) * (a * b) := mul_le_mul' hρ le_rfl
    _ = (a * ρ₁ ^ (l - 1)) * (b * ρ₂ ^ (l - 1)) := by ring
    _ ≤ t₁ * t₂ := mul_le_mul' ht₁ ht₂

end bounded_height_framework_2.gaussian_theta_transformations.Dual
