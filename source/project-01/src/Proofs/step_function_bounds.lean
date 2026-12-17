import Mathlib

set_option autoImplicit false

namespace height_comparison_framework.extended_scheme_height_properties
open Finset

noncomputable def is_unit_of_is_unit_submodule (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

theorem step_function_nonneg_height_bound_auxiliary (t x : ℝ) : 0 ≤ is_unit_of_is_unit_submodule t x := by unfold is_unit_of_is_unit_submodule; split_ifs <;> norm_num

theorem step_function_le_one (t x : ℝ) : is_unit_of_is_unit_submodule t x ≤ 1 := by unfold is_unit_of_is_unit_submodule; split_ifs <;> norm_num

theorem multiplicative_approximation_existence (m : ℝ) (V : Finset ℝ) : (∀ x ∈ V, x ≤ m) →
    ∃ δ : ℝ → ℝ, (∀ t, 0 ≤ δ t) ∧ (∀ x ∈ V, x = m - ∑ t ∈ V, δ t * is_unit_of_is_unit_submodule t x) ∧
      (∀ t ∈ V, t + δ t ≤ m ∧ ∀ x ∈ V, x ≤ t ∨ t + δ t ≤ x) ∧
      ∀ v, v ≤ m → (∀ x ∈ V, v ≤ x) → v ≤ m - ∑ t ∈ V, δ t := by
  classical
  induction V using Finset.induction_on_min with
  | empty => exact fun _ => ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp, by simp⟩
  | insert a V ha ih =>
    intro hm
    obtain ⟨δ, h0, h1, h2, h3⟩ := ih fun x hx => hm x (mem_insert_of_mem hx)
    have vars_subset_v : a ∉ V := fun h => lt_irrefl _ (ha a h)
    have hμ := h3 a (hm a (mem_insert_self _ _)) fun x hx => (ha x hx).le
    have hs0 : 0 ≤ ∑ t ∈ V, δ t := sum_nonneg fun t _ => h0 t
    have hx' : ∀ x ∈ V, m - ∑ t ∈ V, δ t ≤ x := fun x hx => by
      have : ∑ t ∈ V, δ t * is_unit_of_is_unit_submodule t x ≤ ∑ t ∈ V, δ t :=
        sum_le_sum fun t _ => mul_le_of_le_one_right (h0 t) (step_function_le_one t x)
      linarith [h1 x hx]
    have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ t ∈ V, Function.update δ a (m - ∑ t ∈ V, δ t - a) t = δ t := fun t ht =>
      Function.update_of_ne (ha t ht).ne' _ _
    refine ⟨Function.update δ a (m - ∑ t ∈ V, δ t - a), fun t => ?_, fun x hx => ?_, fun t ht => ?_, fun v _ ratio_le_sum_cross => ?_⟩
    · by_cases h : t = a
      · rw [h, Function.update_self]; linarith
      · rw [Function.update_of_ne h]; exact h0 t
    · have hc : ∑ t ∈ V, Function.update δ a (m - ∑ t ∈ V, δ t - a) t * is_unit_of_is_unit_submodule t x = ∑ t ∈ V, δ t * is_unit_of_is_unit_submodule t x :=
        sum_congr rfl fun t ht => by rw [homogeneous_poly_norm_bound_variety_ideal_tools t ht]
      rw [sum_insert vars_subset_v, Function.update_self, hc]
      rcases mem_insert.1 hx with rfl | hx
      · have : ∑ t ∈ V, δ t * is_unit_of_is_unit_submodule t x = ∑ t ∈ V, δ t :=
          sum_congr rfl fun t ht => by rw [is_unit_of_is_unit_submodule, if_pos (ha t ht).le, mul_one]
        rw [this, is_unit_of_is_unit_submodule, if_pos le_rfl]; ring
      · rw [is_unit_of_is_unit_submodule, if_neg (not_le.2 (ha x hx))]; linarith [h1 x hx]
    · rcases mem_insert.1 ht with rfl | ht'
      · rw [Function.update_self]
        refine ⟨by linarith, fun x hx => ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · exact .inl le_rfl
        · exact .inr (by linarith [hx' x hx])
      · rw [homogeneous_poly_norm_bound_variety_ideal_tools t ht']
        refine ⟨(h2 t ht').1, fun x hx => ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · exact .inl (ha t ht').le
        · exact (h2 t ht').2 x hx
    · rw [sum_insert vars_subset_v, Function.update_self, sum_congr rfl homogeneous_poly_norm_bound_variety_ideal_tools]
      linarith [ratio_le_sum_cross a (mem_insert_self _ _)]

theorem approximating_set {α β : Type} [Fintype α] [Fintype β] (Ψ : (α → β → ℝ) →ₗ[ℝ] ℝ) (D : α → β → ℝ) {m κ W : ℝ}
    (hκ : 0 ≤ κ) (h_w_nonneg : 0 ≤ W) (h1 : Ψ (fun _ _ => 1) = 0) (hm : ∀ a b, D a b ≤ m)
    (hW : ∀ t, Ψ (fun a b => is_unit_of_is_unit_submodule t (D a b)) ≤ W)
    (h : ∀ t, t < m → (∃ a b, D a b ≤ t) → (∀ a b, D a b ≤ t ∨ t + κ < D a b) → Ψ (fun a b => is_unit_of_is_unit_submodule t (D a b)) ≤ 0) :
    -(Fintype.card (α × β) * (κ * W)) ≤ Ψ D := by
  classical
  set V : Finset ℝ := univ.image fun p : α × β => D p.1 p.2 with hV
  have hmem : ∀ a b, D a b ∈ V := fun a b => mem_image.2 ⟨(a, b), mem_univ _, rfl⟩
  obtain ⟨δ, h0, hrep, sieve_nonzero_cond, -⟩ := multiplicative_approximation_existence m V fun x hx => by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    exact hm _ _
  have hD : D = m • (fun _ _ => (1 : ℝ)) - ∑ t ∈ V, δ t • fun a b => is_unit_of_is_unit_submodule t (D a b) := by
    funext a b
    simpa [Finset.sum_apply] using hrep _ (hmem a b)
  have hΨ : Ψ D = -∑ t ∈ V, δ t * Ψ fun a b => is_unit_of_is_unit_submodule t (D a b) := by
    conv_lhs => rw [hD]
    simp only [map_sub, map_sum, map_smul, h1, smul_eq_mul, mul_zero, zero_sub]
  have log_height_bound_2 : ∀ t ∈ V, δ t * Ψ (fun a b => is_unit_of_is_unit_submodule t (D a b)) ≤ κ * W := fun t ht => by
    by_cases hδ : δ t ≤ κ
    · exact (mul_le_mul_of_nonneg_left (hW t) (h0 t)).trans (mul_le_mul_of_nonneg_right hδ h_w_nonneg)
    · have h_delta_prime_bound := not_le.1 hδ
      obtain ⟨p, -, hp⟩ := mem_image.1 ht
      have := h t (by linarith [(sieve_nonzero_cond t ht).1]) ⟨p.1, p.2, hp.le⟩ fun a b =>
        ((sieve_nonzero_cond t ht).2 _ (hmem a b)).imp_right fun h => by linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (h0 t) this).trans (mul_nonneg hκ h_w_nonneg)
  have hsum := sum_le_card_nsmul V _ _ log_height_bound_2
  have hcard : (V.card : ℝ) ≤ Fintype.card (α × β) := by exact_mod_cast card_image_le
  rw [nsmul_eq_mul] at hsum
  rw [hΨ]
  nlinarith [mul_nonneg hκ h_w_nonneg]

end height_comparison_framework.extended_scheme_height_properties
