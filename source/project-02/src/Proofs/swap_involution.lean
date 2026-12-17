import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.generator_swap_laws.generator_involution_and_sym2_swap
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem gen_is_involution_order_weight_and_properties (i : Fin d) : gen i * gen i = (1 : Order.involution_group d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem gen_inverse_eq_gen (i : Fin d) : (gen i)⁻¹ = (gen i : Order.involution_group d) :=
  inv_eq_of_mul_eq_one_right (gen_is_involution_order_weight_and_properties i)

private theorem gen_involution (i : Fin d) (x : Order.involution_group d) : gen i * (gen i * x) = x := by
  rw [← mul_assoc, gen_is_involution_order_weight_and_properties, one_mul]

private theorem swap_of_mem {e : Sym2 V} {v : V} (h : v ∈ e) : rmk_dual e v ∈ e := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [rmk_dual, Sym2.lift_mk] at *
    rcases Sym2.mem_iff.1 h with rfl | rfl <;> simp

private theorem swap_of_not_mem {e : Sym2 V} {v : V} (h : v ∉ e) : rmk_dual e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [rmk_dual, Sym2.lift_mk, Sym2.mem_iff, not_or] at *
    exact swap_apply_of_ne_of_ne h.1 h.2

private theorem down_down_id (e : Sym2 V) (v : V) : rmk_dual e (rmk_dual e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [rmk_dual]

private theorem swap_mem_iff (e : Sym2 V) (v : V) : rmk_dual e v ∈ e ↔ v ∈ e :=
  ⟨fun h => down_down_id e v ▸ swap_of_mem h, swap_of_mem⟩

private theorem swap_self_inverse (e : Sym2 V) (v : V) : (rmk_dual e)⁻¹ v = rmk_dual e v := by
  rw [Perm.inv_eq_iff_eq, down_down_id]

private theorem sym2_map_apply_eq (e : Sym2 V) (σ : Perm V) (v : V) :
    rmk_dual (e.map σ) v = σ (rmk_dual e (σ⁻¹ v)) := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [rmk_dual, Sym2.map_mk, Sym2.lift_mk]
    rw [Equiv.swap_apply_apply]
    simp

omit [DecidableEq V] in
private theorem mem_sym2_map_iff (e : Sym2 V) (σ : Perm V) (v : V) : v ∈ e.map σ ↔ σ⁻¹ v ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, by simp⟩

variable [Fintype V]

private theorem coboundary_transform_with_correction (hW : cocycle_action_axioms) (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2))
    (φ : MulAut (Order.involution_group (d + 2))) (hφ : adjacent_transvection a b φ) (h1 : ε' b = ε a)
    (h2 : ε' a = (ε b).map (rmk_dual (ε a))) (c : V → Order.involution_group (d + 2))
    (hc : ∀ w, c w = if w ∈ ε b ∧ w ∉ ε a then gen b else 1) (g : Order.involution_group (d + 2))
    (hg : g ∈ sub_2 {a, b}) : ∀ v,
    transport_vertex ε' v (φ g) = transport_vertex ε v g ∧ minimal_poly_product ε' v (φ g) = (c v)⁻¹ * φ (minimal_poly_product ε v g) * c (transport_vertex ε v g) := by
  have d1 : ∀ e w, transport_vertex e w 1 = w := fun e w => (hW d V e w).2.1
  have l1 : ∀ e w, minimal_poly_product e w 1 = 1 := fun e w => (hW d V e w).2.2.1
  have dg : ∀ e w i, transport_vertex e w (gen i) = rmk_dual (e i) w := fun e w i => ((hW d V e w).2.2.2.1 i).1
  have neg_log : ∀ e w i, minimal_poly_product e w (gen i) = if w ∈ e i then gen i else 1 :=
    fun e w i => ((hW d V e w).2.2.2.1 i).2
  have half_rank : ∀ e w x y, transport_vertex e w (x * y) = transport_vertex e (transport_vertex e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).1
  have lm : ∀ e w x y, minimal_poly_product e w (x * y) = minimal_poly_product e w x * minimal_poly_product e (transport_vertex e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).2
  have hgen : ∀ i, i = a ∨ i = b → ∀ v, transport_vertex ε' v (φ (gen i)) = transport_vertex ε v (gen i) ∧
      minimal_poly_product ε' v (φ (gen i)) = (c v)⁻¹ * φ (minimal_poly_product ε v (gen i)) * c (transport_vertex ε v (gen i)) := by
    rintro i (rfl | rfl) v
    · rw [hφ.2.1, dg, dg, h1, neg_log, neg_log, h1]
      refine ⟨rfl, ?_⟩
      by_cases hA : v ∈ ε i
      · simp [hA, hc, swap_of_mem hA, hφ.2.1]
      · simp [hA, swap_of_not_mem hA]
    · rw [hφ.2.2.1]
      simp only [half_rank, lm, dg, neg_log, h1, h2, mem_sym2_map_iff, sym2_map_apply_eq, swap_self_inverse, down_down_id, swap_mem_iff]
      refine ⟨by trivial, ?_⟩
      by_cases hB : v ∈ ε i
      · have h_left_kernel := swap_of_mem hB
        by_cases hA : v ∈ ε a <;> by_cases hτ : rmk_dual (ε i) v ∈ ε a <;>
          simp [hA, hB, hτ, h_left_kernel, hc, hφ.2.2.1, gen_inverse_eq_gen, gen_involution, mul_assoc, gen_is_involution_order_weight_and_properties]
      · rw [swap_of_not_mem hB]
        by_cases hA : v ∈ ε a <;>
          simp [hA, hB, hc, gen_is_involution_order_weight_and_properties]
  unfold sub_2 at hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hgen i (by simpa using hi)
  | inv_mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [gen_inverse_eq_gen]
    exact hgen i (by simpa using hi)
  | one =>
    intro v
    simp [d1, l1]
  | mul x y _ _ ihx ihy =>
    intro v
    obtain ⟨moller_column_decomposition, l_ne_one⟩ := ihx v
    obtain ⟨modular_difference_expression_derivative, linear_le_tower⟩ := ihy (transport_vertex ε v x)
    rw [map_mul, half_rank, moller_column_decomposition, modular_difference_expression_derivative, half_rank, lm, moller_column_decomposition, l_ne_one, linear_le_tower, lm, map_mul]
    refine ⟨rfl, ?_⟩
    group

theorem coboundary_transform_explicit_correction (hW : cocycle_action_axioms) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2)) (φ : MulAut (Order.involution_group (d + 2)))
    (hφ : adjacent_transvection a b φ) (h1 : ε' b = ε a) (h2 : ε' a = (ε b).map (rmk_dual (ε a))) (v : V)
    (g : Order.involution_group (d + 2)) (hg : g ∈ sub_2 {a, b}) :
    transport_vertex ε' v (φ g) = transport_vertex ε v g ∧
      minimal_poly_product ε' v (φ g) = (if v ∈ ε b ∧ v ∉ ε a then gen b else 1)⁻¹ * φ (minimal_poly_product ε v g) *
        (if transport_vertex ε v g ∈ ε b ∧ transport_vertex ε v g ∉ ε a then gen b else 1) :=
  coboundary_transform_with_correction hW ε ε' a b φ hφ h1 h2 _ (fun _ => rfl) g hg v

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.generator_swap_laws.generator_involution_and_sym2_swap
