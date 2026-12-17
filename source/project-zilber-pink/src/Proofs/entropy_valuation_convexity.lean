module

public import Proofs.convexity_distance
import Proofs.tensor_coupling_relation
import Proofs.weighted_entropy_extension

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem approximation_data_structure_inner_product_convergence.val_inequality_implies_integral [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_3 V, F.val (approx_of_leq_R S id) ≤ F.val (approx_of_leq_R T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      approximation_data_structure_inner_product_convergence (nat_poly_bound_growth_bound_predicates n S) (proj_second_component (of_finset_x (A := Fin J) univ) (nat_poly_bound_growth_bound_predicates n T)) := by
  exact main_implication_framework.eventually_subexponential_relation h0 h hη

namespace valuation_class_entropy_decomposition_determinant_3
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P)

theorem existence_of_dominating_function_entropy_valuation_growth {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (σ : Ω → Z → P) :
    ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), G.preimage_2 Sum.inl = F ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.preimage_2 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact main_implication_framework.exists_gaussian_extension F σ hw1
  · exact main_implication_framework.exists_extension_with_probability_weights F σ hw hw1

theorem bounded_div_instance (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧
      F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (approx_of_leq_R T m) ≤ (1 - r) * F.val (approx_of_leq_R T y) + r * F.val (approx_of_leq_R T y') := by
  obtain ⟨G, wronskian_valuation_bounds, hG⟩ := F.existence_of_dominating_function_entropy_valuation_growth (Z := V) (fun b => cond b r (1 - r))
    (Bool.forall_bool.mpr ⟨sub_nonneg.mpr hr.2, hr.1⟩) (by simp) fun b => cond b y' y
  have hi : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← wronskian_valuation_bounds]; simp
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := hG (approx_of_leq_R (of_finset_x (A := Bool) (univ : Finset (Fin 2))) ![a, b])
    simp only [Fintype.sum_bool, cond_true, cond_false] at this
    rw [← pullback_distance_simp, ← pullback_distance_simp]
    simp only [d, g, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h1 := hd (.inl (y v)) (.inr v)
    have h2 := hd (.inr v) (.inl (y' v))
    have h3 := G.distance_triangle_inequality_entropy_valuation_growth (.inl (y v)) (.inr v) (.inl (y' v))
    simp only [Sum.elim_inl, Sum.elim_inr, id, F.distance_self_zero_cone_color_count, mul_zero, add_zero, zero_add, hi]
      at h1 h2 h3
    have c := G.small_nats_distinct_mod_p_private (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr
      (by rw [hi]; linarith) (by rw [hi]; linarith) (.inl (m v))
    rw [hi, hi, hi, F.distance_symmetric_cone_color_count (y' v), (h v).1, (h v).2] at c
    have c0 : G.d (.inr v) (.inl (m v)) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm c0 (sq_nonneg _))
  have hm := G.multi_vertex_update_bound T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  simp only [Function.comp_apply, hz, mul_zero, sum_const_zero, add_zero] at hm
  have hb := hG (approx_of_leq_R T Sum.inr)
  simp only [Fintype.sum_bool, cond_true, cond_false, map_val_valuation, Sum.elim_comp_inr] at hb
  have e : F.val (approx_of_leq_R T m) = G.val (approx_of_leq_R T (Sum.inl ∘ m)) := by rw [← wronskian_valuation_bounds]; rfl
  linarith

end valuation_class_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
