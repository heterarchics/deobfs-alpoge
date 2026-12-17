import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private abbrev non_power_torsor (δ : Γ) : Type := {g : Γ // g ∉ Subgroup.zpowers δ}

private theorem cocycle_vanishes_at_identity_order_weight_and_properties (hC : weight_axioms W δ) : W 1 = 0 := by
  have h := hC.inv 1
  rw [inv_one] at h
  omega

private theorem pairing_antisymmetry_order_weight_and_properties (hC : weight_axioms W δ) (g h : Γ) : group_weight_difference W h g = -group_weight_difference W g h := by
  have h1 := hC.inv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold group_weight_difference
  omega

private theorem pairing_self_vanishes_order_weight_and_properties (hC : weight_axioms W δ) (g : Γ) : group_weight_difference W g g = 0 := by
  unfold group_weight_difference
  rw [inv_mul_cancel, cocycle_vanishes_at_identity_order_weight_and_properties hC]
  ring

private theorem cocycle_cocycle_identity (g h k : Γ) :
    group_weight_difference W g h + group_weight_difference W h k - group_weight_difference W g k = group_weight_difference W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold group_weight_difference
  rw [e]
  ring

private theorem non_power_element_ne_identity {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ 1 :=
  fun h => hg (h ▸ one_mem _)

private theorem non_power_element_ne_inverse_delta {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ δ⁻¹ :=
  fun h => hg (h ▸ inv_mem (Subgroup.mem_zpowers δ))

private theorem W_conjugation_invariance (hC : weight_axioms W δ) (g : Γ) : W (δ⁻¹ * g * δ) = W g := by
  by_cases h1 : g = 1
  · subst h1; simp
  by_cases h2 : g = δ⁻¹
  · subst h2; simp
  have ha := hC.least (g * δ) (fun h => h2 (eq_inv_of_mul_eq_one_left h))
    (fun h => h1 (by simpa using h))
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold group_weight_difference at ha hb
  rw [← mul_assoc] at ha
  omega

private theorem pairing_conjugation_invariance (hC : weight_axioms W δ) (g h : Γ) :
    group_weight_difference W (δ⁻¹ * g * δ) (δ⁻¹ * h * δ) = group_weight_difference W g h := by
  have e : (δ⁻¹ * g * δ)⁻¹ * (δ⁻¹ * h * δ) = δ⁻¹ * (g⁻¹ * h) * δ := by group
  unfold group_weight_difference
  rw [e, W_conjugation_invariance hC, W_conjugation_invariance hC, W_conjugation_invariance hC]

private theorem pairing_with_delta_equals_one (hC : weight_axioms W δ) {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    group_weight_difference W g (g * δ) = 1 := by
  have h1 := non_power_element_ne_identity hg
  have h2 := non_power_element_ne_inverse_delta hg
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold group_weight_difference at hb ⊢
  rw [← mul_assoc, inv_mul_cancel, one_mul]
  omega

private theorem conjugate_preserves_non_power {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ⁻¹ * g * δ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (inv_mem (Subgroup.mem_zpowers δ))).mp
    ((mul_mem_cancel_right (Subgroup.mem_zpowers δ)).mp h))

private theorem conjugate_by_delta_not_in_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ * g * δ⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.mem_zpowers δ)).mp
    ((mul_mem_cancel_right (inv_mem (Subgroup.mem_zpowers δ))).mp h))

private theorem delta_pow_mul_not_in_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    δ ^ n * g ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n)).mp h)

private theorem mul_delta_pow_inv_not_in_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    g * (δ ^ n)⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_right
    (inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n))).mp h)

private theorem strict_total_order_on_relation (hC : weight_axioms W δ) :
    IsStrictTotalOrder (non_power_torsor δ) (fun a b => group_weight_difference W a.1 b.1 = 1) where
  trichotomous a b hab hba := by
    by_contra kernel_nonzero
    rcases hC.unit a.1 b.1 (non_power_element_ne_identity a.2) (non_power_element_ne_identity b.2)
      (fun h => kernel_nonzero (Subtype.ext h)) with h | h
    · exact hab h
    · exact hba (by rw [pairing_antisymmetry_order_weight_and_properties hC, h]; rfl)
  irrefl a := by
    simp [pairing_self_vanishes_order_weight_and_properties hC]
  trans a b e hab hbe := by
    have hcyc := cocycle_cocycle_identity (W := W) a.1 b.1 e.1
    have hae : a.1 ≠ e.1 := by
      intro h
      rw [← h, pairing_antisymmetry_order_weight_and_properties hC] at hbe
      omega
    have hab' : a.1 ≠ b.1 := by
      intro h
      rw [← h, pairing_self_vanishes_order_weight_and_properties hC] at hab
      omega
    have h_b_e_scaling : b.1 ≠ e.1 := by
      intro h
      rw [← h, pairing_self_vanishes_order_weight_and_properties hC] at hbe
      omega
    have hu := hC.unit (a.1⁻¹ * b.1) (a.1⁻¹ * e.1)
      (fun h => hab' (inv_mul_eq_one.mp h)) (fun h => hae (inv_mul_eq_one.mp h))
      (fun h => h_b_e_scaling (mul_left_cancel h))
    have fatou_component := hC.unit a.1 e.1 (non_power_element_ne_identity a.2) (non_power_element_ne_identity e.2) hae
    omega

theorem order_prop_2_main_result : order_prop_2 := by
  intro witness_exists_3 Γ _ W δ hC
  classical
  have := strict_total_order_on_relation hC
  let _ : LinearOrder (non_power_torsor δ) := linearOrderOfSTO (fun a b => group_weight_difference W a.1 b.1 = 1)
  have hlt : ∀ a b : non_power_torsor δ, a < b ↔ group_weight_difference W a.1 b.1 = 1 := fun _ _ => Iff.rfl
  let z₀ : non_power_torsor δ → non_power_torsor δ := fun t => ⟨δ⁻¹ * t.1 * δ, conjugate_preserves_non_power t.2⟩
  have hz₀ : StrictMono z₀ := fun a b h => by
    rw [hlt] at h ⊢
    exact (pairing_conjugation_invariance hC a.1 b.1).trans h
  have hsurj : Function.Surjective z₀ := fun t =>
    ⟨⟨δ * t.1 * δ⁻¹, conjugate_by_delta_not_in_zpowers t.2⟩, Subtype.ext (by simp only [z₀]; group)⟩
  let z : non_power_torsor δ ≃o non_power_torsor δ := StrictMono.orderIsoOfSurjective z₀ hz₀ hsurj
  have h_gen_map_eq : ∀ t, (z t).1 = δ⁻¹ * t.1 * δ := fun _ => rfl
  have tower_growth_result : ∀ (n : ℕ) (t : non_power_torsor δ), ((⇑z)^[n] t).1 = (δ ^ n)⁻¹ * t.1 * δ ^ n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', h_gen_map_eq, ih, pow_succ]
      group
  have h_equiv : ∀ (x : non_power_torsor δ) (n : ℕ),
      (⟨x.1 * (δ ^ n)⁻¹, mul_delta_pow_inv_not_in_zpowers x.2 n⟩ : non_power_torsor δ) ≤ x := by
    intro x n
    induction n with
    | zero => exact le_of_eq (Subtype.ext (by simp))
    | succ n ih =>
      refine le_trans (le_of_lt ?_) ih
      rw [hlt]
      have e : x.1 * (δ ^ n)⁻¹ = x.1 * (δ ^ (n + 1))⁻¹ * δ := by rw [pow_succ]; group
      show group_weight_difference W (x.1 * (δ ^ (n + 1))⁻¹) (x.1 * (δ ^ n)⁻¹) = 1
      rw [e]
      exact pairing_with_delta_equals_one hC (mul_delta_pow_inv_not_in_zpowers x.2 (n + 1))
  have h_product_bound : ∀ s t : non_power_torsor δ, ∃ n : ℕ, t < (⇑z)^[n] s := by
    intro s t
    obtain ⟨n, hn⟩ := hC.integral_power_in_subalgebra t.1 t.2 s.1 s.2
    refine ⟨n, ?_⟩
    let v : non_power_torsor δ := ⟨δ ^ n * t.1, delta_pow_mul_not_in_zpowers t.2 n⟩
    let u : non_power_torsor δ := ⟨v.1 * (δ ^ n)⁻¹, mul_delta_pow_inv_not_in_zpowers v.2 n⟩
    have hus : u < s := lt_of_le_of_lt (h_equiv v n) ((hlt v s).mpr hn)
    have hu : (⇑z)^[n] u = t := Subtype.ext (by rw [tower_growth_result]; simp only [u, v]; group)
    rw [← hu]
    exact z.strictMono.iterate n hus
  obtain ⟨c, hc, hcz, hcg⟩ := witness_exists_3 (non_power_torsor δ) z h_product_bound
  refine ⟨c, hc, ?_, ?_⟩
  · intro s t t' ht
    have e : t' = z t := Subtype.ext (by rw [h_gen_map_eq, ht])
    rw [e, hcz]
  · intro φ h_phi_ne_zero_2 h_image_in_nhds s t s' t' hs ht
    have hmem : ∀ u : non_power_torsor δ, φ u.1 ∉ Subgroup.zpowers δ := by
      intro u h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      exact u.2 (Subgroup.mem_zpowers_iff.mpr ⟨k, φ.injective (by rw [map_zpow, h_phi_ne_zero_2, hk])⟩)
    let f : non_power_torsor δ → non_power_torsor δ := fun u => ⟨φ u.1, hmem u⟩
    have hf : StrictMono f := by
      intro a b h
      rw [hlt] at h ⊢
      show group_weight_difference W (φ a.1) (φ b.1) = 1
      unfold group_weight_difference at h ⊢
      rw [← map_inv, ← map_mul, h_image_in_nhds, h_image_in_nhds, h_image_in_nhds]
      exact h
    have hfz : ∀ u, f (z u) = z (f u) := by
      intro u
      apply Subtype.ext
      show φ (δ⁻¹ * u.1 * δ) = δ⁻¹ * φ u.1 * δ
      rw [map_mul, map_mul, map_inv, h_phi_ne_zero_2]
    rw [show s' = f s from Subtype.ext hs, show t' = f t from Subtype.ext ht]
    exact hcg f hf hfz s t

end bounded_height_framework.height_bound_conjectures_2.Order
