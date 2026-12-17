module

public import Proofs.entropy_valuation_growth
import Auxiliary.cut_rank_doubling

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction

theorem geodesic_four_point_inequality {O : growth_class_entropy_decomposition_determinant_2} (h : ¬ has_four_point_property O) {V : Type} {F : valuation_class_entropy_decomposition_determinant_2 V} (hF : F.valuation_data_structure_bounded_ackermann_dependence_framework O) (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hlt
  refine h ⟨F.reindex_T ![a, b, c, e], valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.reindex_T hF _, ?_⟩
  simpa using hlt

def cut_linear_form {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ)
    (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem indicator_sum_restriction {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop) [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem cut_dominance_implies_distance_bound {O : growth_class_entropy_decomposition_determinant_2} (h : ¬ has_four_point_property O) {V E E' : Type} [Fintype V] [Fintype E] [Fintype E']
    (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : valuation_class_entropy_decomposition_determinant_2 V) (hF : F.valuation_data_structure_bounded_ackermann_dependence_framework O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.elim (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.elim (en' e false)⟩
    simp
  let _ : Inhabited V := ⟨o⟩
  let G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2
  have hG : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [G, F.d_self_eq_zero]
    ring
  have key := cone_color_count.triangle_inequality_preserved_by_linear_functional (cut_linear_form en en' a a') (fun S => ?_) _ G rfl (fun u v => ?_) (fun u v => ?_)
    fun u v w => ?_
  · rw [hG] at key
    exact sub_nonneg.1 key
  · have := hc S
    rw [← indicator_sum_restriction, ← indicator_sum_restriction] at this
    convert sub_nonneg.2 this using 1
    simp only [cut_linear_form, LinearMap.coe_mk, AddHom.coe_mk]
  · have := F.d_triangle_ineq u o v
    rw [F.d_symm o v] at this
    simp only [G]
    linarith
  · simp only [G, F.d_symm u v]
    ring
  · rcases le_max_iff.1 (geodesic_four_point_inequality h hF u v w o) with q | q
    · exact (min_le_left ..).trans (by simp only [G]; linarith)
    · exact (min_le_right ..).trans (by simp only [G]; linarith)

end entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction
