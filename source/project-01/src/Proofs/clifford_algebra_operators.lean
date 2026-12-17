import Proofs.spectral_sl2_analytic_2
import Proofs.smooth_bilinear_determinant

set_option autoImplicit false

noncomputable section

open Complex
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace scaled_convexity_bound
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

theorem is_unit_of_is_unit_submodule {P : V → Prop} (h0 : P G.quadratic_form_gamma_determinant) (z : P 0) (ad : ∀ u v, P u → P v → P (u + v)) (sum_is_type_fn : ∀ (c : ℂ) u, P u → P (c • u))
    (he : ∀ ξ u, P u → P (G.e ξ u)) (u : V) : P u :=
  (G.cyc ⟨⟨⟨{u | P u}, fun {a b} => ad a b⟩, z⟩, fun c {a} => sum_is_type_fn c a⟩ h0 he).ge Submodule.mem_top

theorem upper_tail_sup (A : E n →L[ℝ] E n) (ξ : E n →L[ℝ] ℂ) (u : V) : G.Γ A (G.e ξ u) = G.e (ξ ∘L A) (G.Γ A u) :=
  DFunLike.congr_fun (G.h_gamma_equivariant A ξ) u

theorem i_e_anticommutation (ξ : E n →L[ℝ] ℂ) (X : E n) (u : V) : G.i X (G.e ξ u) = ξ X • u - G.e ξ (G.i X u) :=
  eq_sub_of_add_eq' (DFunLike.congr_fun (G.block_index_injection ξ X) u)

theorem e_anticommutation (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (G.e_anticommutation ξ ζ) u)

theorem ext {S T : V →L[ℂ] V} (h0 : S G.quadratic_form_gamma_determinant = T G.quadratic_form_gamma_determinant) (he : ∀ ξ u, S u = T u → S (G.e ξ u) = T (G.e ξ u)) : S = T :=
  ContinuousLinearMap.ext (is_unit_of_is_unit_submodule G (P := fun u => S u = T u) h0 ((map_zero S).trans (map_zero T).symm)
    (fun u v (a : S u = T u) (b : S v = T v) => show S (u + v) = T (u + v) by rw [map_add, map_add, a, b])
    (fun c u (a : S u = T u) => show S (c • u) = T (c • u) by rw [map_smul, map_smul, a]) he)

theorem gamma_i_cross_relation (A : E n →L[ℝ] E n) (X : E n) : G.Γ A * G.i (A X) = G.i X * G.Γ A := by
  refine ext G ?_ fun ξ u h => ?_
  · rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, G.gamma_det_eq, G.gamma_det_vanishes, G.gamma_det_vanishes, map_zero]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [i_e_anticommutation, map_sub, map_smul, upper_tail_sup, upper_tail_sup, i_e_anticommutation, h]
    rfl

def eval_option_pl_u {m : ℕ} (ξ : Fin m → E n →L[ℝ] ℂ) : V := (List.ofFn fun j => G.e (ξ j)).prod G.quadratic_form_gamma_determinant

theorem wedge_product_empty (ξ : Fin 0 → E n →L[ℝ] ℂ) : eval_option_pl_u G ξ = G.quadratic_form_gamma_determinant := by
  rw [eval_option_pl_u, List.ofFn_zero]
  rfl

theorem wedge_product_succ {m : ℕ} (ξ : Fin (m + 1) → E n →L[ℝ] ℂ) : eval_option_pl_u G ξ = G.e (ξ 0) (eval_option_pl_u G fun j => ξ j.succ) := by
  rw [eval_option_pl_u, List.ofFn_succ]
  rfl

theorem derivation_map_index_eq (A : E n →L[ℝ] E n) (m : ℕ) : ∀ ξ : Fin m → E n →L[ℝ] ℂ, G.Γ A (eval_option_pl_u G ξ) = eval_option_pl_u G fun j => ξ j ∘L A := by
  induction m with
  | zero => exact fun ξ => by rw [wedge_product_empty, wedge_product_empty, G.gamma_det_eq]
  | succ m ih => exact fun ξ => by rw [wedge_product_succ, wedge_product_succ, upper_tail_sup, ih]

theorem wedge_product_linear_combination_determinant {m : ℕ} (ξ ζ : Fin m → E n →L[ℝ] ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (h : ∀ j, ζ j = ∑ k, C j k • ξ k) :
    eval_option_pl_u G ζ = C.det • eval_option_pl_u G ξ := by
  rw [show ζ = _ from funext h]
  exact DFunLike.congr_fun (alternant_sum G.e.toLinearMap (fun x => (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1
    ((two_smul ℂ _).trans (G.e_anticommutation x x))) ξ C) G.quadratic_form_gamma_determinant

theorem every_element_in_wedge_span (u : V) : u ∈ Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = eval_option_pl_u G ξ} := by
  refine (G.cyc (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = eval_option_pl_u G ξ})
    (Submodule.subset_span ⟨0, 0, (wedge_product_empty G _).symm⟩) fun ζ v ratio_le_sum_cross => ?_).ge Submodule.mem_top
  have le : Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = eval_option_pl_u G ξ} ≤
      (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = eval_option_pl_u G ξ}).comap (G.e ζ).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨m, ξ, rfl⟩
      exact Submodule.subset_span ⟨m + 1, Fin.cons ζ ξ, (wedge_product_succ G (Fin.cons ζ ξ)).symm⟩)
  exact le ratio_le_sum_cross

theorem quadratic_form_gamma_determinant (A : E n →L[ℝ] E n) (v : V) : G.q G.quadratic_form_gamma_determinant (G.Γ A v) = (A.det : ℝ) * G.q G.quadratic_form_gamma_determinant v := by
  obtain ⟨m, X, η, h1, h2, h3⟩ := global_map (E n)
  have num : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), ∑ k, G.e (η k) (G.i (X k) (eval_option_pl_u G ξ)) = (r : ℂ) • eval_option_pl_u G ξ := fun r => by
    induction r with
    | zero => exact fun ξ => by simp [wedge_product_empty, G.gamma_det_vanishes]
    | succ r ih =>
      intro ξ
      have a : ∀ u, ∑ k, ξ 0 (X k) • G.e (η k) u = G.e (ξ 0) u := fun u => by
        conv_rhs => rw [h2 (ξ 0)]
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [wedge_product_succ]
      simp only [i_e_anticommutation, map_sub, map_smul, fun k => e_anticommutation G (η k) (ξ 0), sub_neg_eq_add, Finset.sum_add_distrib]
      rw [a, ← map_sum, ih, map_smul, Nat.cast_succ, add_smul, one_smul, add_comm]
  have low : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), r ≠ m → G.q G.quadratic_form_gamma_determinant (eval_option_pl_u G ξ) = 0 := fun r ξ ne => by
    have a := congrArg (G.q G.quadratic_form_gamma_determinant) (num r ξ)
    have b : ∀ k u, G.q G.quadratic_form_gamma_determinant (G.e (η k) (G.i (X k) u)) = G.q G.quadratic_form_gamma_determinant u := fun k u => by
      have c := G.adjusted_quadratic_form (X k) G.quadratic_form_gamma_determinant (G.e (η k) u)
      rw [G.gamma_det_vanishes, map_zero, ContinuousLinearMap.zero_apply, i_e_anticommutation, h1, one_smul, map_sub] at c
      exact (sub_eq_zero.1 c.symm).symm
    simp only [map_sum, b, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at a
    exact (mul_eq_mul_right_iff.1 a).resolve_left fun e => ne (Nat.cast_injective e).symm
  refine LinearMap.eqOn_span (f := (G.q G.quadratic_form_gamma_determinant).toLinearMap ∘ₗ (G.Γ A).toLinearMap)
    (g := ((A.det : ℝ) : ℂ) • (G.q G.quadratic_form_gamma_determinant).toLinearMap) ?_ (every_element_in_wedge_span G v)
  rintro _ ⟨r, ξ, rfl⟩
  change G.q G.quadratic_form_gamma_determinant (G.Γ A (eval_option_pl_u G ξ)) = (A.det : ℝ) * G.q G.quadratic_form_gamma_determinant (eval_option_pl_u G ξ)
  rw [derivation_map_index_eq]
  by_cases e : r = m
  · subst e
    rw [wedge_product_linear_combination_determinant G η _ (Matrix.of fun j k => ξ j (A (X k))) fun j => h2 _, wedge_product_linear_combination_determinant G η ξ (Matrix.of fun j k => ξ j (X k)) fun j => h2 _,
      h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [low r _ e, low r _ e, mul_zero]

theorem computable_pair_computable_function_closure_5_2 (A : E n →L[ℝ] E n) (u : V) : ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v := by
  refine is_unit_of_is_unit_submodule G (P := fun u => ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) (fun v => ?_) (fun v => ?_)
    (fun u u' a b v => ?_) (fun c u a v => ?_) (fun ξ u a v => ?_) u
  · rw [G.gamma_det_eq, quadratic_form_gamma_determinant]
  · simp
  · simp only [map_add, ContinuousLinearMap.add_apply, a v, b v, mul_add]
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, a, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  · rw [upper_tail_sup, G.root_of_unity_map, G.root_of_unity_map, ← a, upper_tail_sup]
    rfl

end scaled_convexity_bound

open scaled_convexity_bound in
theorem complex_structure_implies_gamma_properties : complex_structure_axioms → Gamma_properties := by
  intro loc_additive n V _ _ _ G
  refine ⟨ext G (G.gamma_det_eq _) fun ξ u h => ?_, fun A B => ext G ?_ fun ξ u h => ?_, mollified_smooth _ fun u => ?_, gamma_i_cross_relation G, computable_pair_computable_function_closure_5_2 G,
    fun A hA => ⟨(derivation_map_index_eq G A n eval_composed_with_w_is_zero).trans (wedge_product_linear_combination_determinant G eval_composed_with_w_is_zero _ _ fun j => ContinuousLinearMap.ext fun w => ?_), ((loc_additive n).1 A hA).1,
      fun w => ?_, fun B g _ => (((loc_additive n).1 A hA).2.2.2.2.2 g).1 B⟩⟩
  · rw [upper_tail_sup, h]
    rfl
  · rw [ContinuousLinearMap.mul_apply, G.gamma_det_eq, G.gamma_det_eq, G.gamma_det_eq]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [upper_tail_sup, upper_tail_sup, upper_tail_sup, h]
    rfl
  · refine is_unit_of_is_unit_submodule G (P := fun u => ContDiff ℝ ∞ fun A => G.Γ A u) ?_ ?_ (fun u v a b => ?_) (fun c u a => ?_) (fun ξ u a => ?_) u
    · simp only [G.gamma_det_eq]
      exact contDiff_const
    · simp only [map_zero]
      exact contDiff_const
    · simp only [map_add]
      exact a.add b
    · simp only [map_smul]
      exact a.const_smul c
    · simp only [upper_tail_sup]
      exact hensel_derivative_val_one_factorization G.e ξ _ a
  · rw [ContinuousLinearMap.comp_apply, ((loc_additive n).1 A hA).2.1, ContinuousLinearMap.sum_apply]
    rfl
  · rw [clifford_module_structure.term_inv, clifford_module_structure.term_inv, ← hA, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, gamma_i_cross_relation, gamma_i_cross_relation]

end ideal_saturation_main_theorems.spectral_sl2_analytic
