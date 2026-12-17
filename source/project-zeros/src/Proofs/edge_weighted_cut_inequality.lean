module

public import Proofs.flow_val_entropy_growth
import Auxiliary.pseudo_random_cut_rank_bound

@[expose] public section


open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction

theorem convexity_four_point_inequality {O : growth_class_entropy_decomposition_determinant_3} (h : ¬ is_ptolemaic_quadruple O) {V : Type} {F : valuation_class_entropy_decomposition_determinant_3 V} (hF : F.valuation_ordering_property O)
    (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hc
  exact h ⟨F.preimage_2 ![a, b, c, e], hF.preimage_2 _, by simpa using not_le.1 hc⟩

def edge_difference_linear_map {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V)
    (a : E → ℝ) (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem sum_indicator_partition {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop)
    [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem edge_weighted_sum_inequality {O : growth_class_entropy_decomposition_determinant_3} (h : ¬ is_ptolemaic_quadruple O) {V E E' : Type} [Fintype V] [Fintype E]
    [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : valuation_class_entropy_decomposition_determinant_3 V) (hF : F.valuation_ordering_property O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.false (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.false (en' e false)⟩
    simp
  have : Inhabited V := ⟨o⟩
  set G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2 with hG
  have key := cone_color_count.linear_functional_nonneg_on_metrics (edge_difference_linear_map en en' a a') (fun S => by
      simp only [edge_difference_linear_map, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_indicator_partition, sum_indicator_partition]
      exact sub_nonneg.2 (hc S)) _ G rfl
    (fun u v => by have := F.distance_triangle_inequality_entropy_valuation_growth u o v; rw [F.distance_symmetric_cone_color_count o v] at this; simp only [hG]; linarith)
    (fun u v => by simp only [hG, F.distance_symmetric_cone_color_count u v]; ring)
    (fun u v w => by
      rcases le_max_iff.1 (convexity_four_point_inequality h hF u v w o) with h1 | h1
      · exact (min_le_left _ _).trans (by simp only [hG]; linarith)
      · exact (min_le_right _ _).trans (by simp only [hG]; linarith))
  have hd : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [hG, valuation_class_entropy_decomposition_determinant_3.distance_self_zero_cone_color_count]
    ring
  rw [hd] at key
  simpa [edge_difference_linear_map, sub_nonneg] using key

end entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction
