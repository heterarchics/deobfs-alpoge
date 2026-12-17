import Proofs.matrix_lattice_reduction
import Proofs.mv_polynomial_l1_norm

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

namespace cubic_lower_bound

variable {F : Type} [Field F]

theorem aeval_split_sum_elim {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x P = aeval (Sum.elim c x) P := by
  rw [ring_hom_from_pq, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst_composition {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst_commute_jacobian_degree_bounds {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_R {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = ring_hom_from_pq c x (pderiv (Sum.inr l) q) := by
  rw [pderiv_subst_commute_jacobian_degree_bounds, aeval_subst_composition, aeval_split_sum_elim]

theorem cramer_rule_ring_hom {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]

theorem degree_bound_ite_constant {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    bounded_height_number_field_conditions g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r)

def rho_def : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def unit_vector_injection (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem lift_relations_satisfy {g : ℕ} (hS : 𝓛.size_bound_class g) (a l : σ ⊕ Fin r) :
    bounded_height_number_field_conditions (2 * g) (rho_def 𝓛 a l) := by
  rcases a with j | i
  · exact degree_bound_ite_constant _ _
  · exact polynomial_l1_norm_height.degree_pderiv (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem eval_sigma_component_satisfies_target (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    bounded_height_number_field_conditions (2 * g) (unit_vector_injection 𝓛 i a) := by
  rcases a with j | i'
  · exact degree_bound_ite_constant _ _
  · simpa [unit_vector_injection] using degree_bound_ite_constant (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem kernel_triviality_of_matrix (h_extra_37 : tale_point_data 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((ring_hom_from_pq c x).mapMatrix (rho_def 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [rho_def, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => ring_hom_from_pq c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with left_kernel_of_one_minus_eps
  have det_bound_divisibility : J.det ≠ 0 := by
    have h := h_extra_37.h_det_ne_zero_14
    rw [det_ratio_def, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [left_kernel_of_one_minus_eps, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [aeval_pderiv_R]
  have ratio_le_sum_cross : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, rho_def,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [left_kernel_of_one_minus_eps, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility ratio_le_sum_cross
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem determinant_nonzero_aeval_subst_cramer_jacobian (h_extra_37 : tale_point_data 𝓛 c x V A) : ring_hom_from_pq c x (rho_def 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (kernel_triviality_of_matrix h_extra_37 u hu)

theorem matrix_mulVec_V_identity (h_extra_37 : tale_point_data 𝓛 c x V A) (i : σ) :
    ((ring_hom_from_pq c x).mapMatrix (rho_def 𝓛)).mulVec (V i) = ring_hom_from_pq c x ∘ unit_vector_injection 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, rho_def, unit_vector_injection, apply_ite, h_extra_37.dual i j]
  · simpa [Matrix.mulVec, dotProduct, rho_def, unit_vector_injection] using h_extra_37.tangent i i'

end cubic_lower_bound

open cubic_lower_bound in
theorem holds_iterative_lattice_bound : cubic_lower_bound := by
  intro F _ _ s r g 𝓛 c x V A hS hg h_extra_37 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((rho_def 𝓛).updateCol l (unit_vector_injection 𝓛 a)).det, (rho_def 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hsize (polynomial_l1_norm_height.height_matrix_det_bound _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact eval_sigma_component_satisfies_target 𝓛 g a i
    · exact lift_relations_satisfy 𝓛 hS i j
  · exact polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hsize
      (polynomial_l1_norm_height.height_matrix_det_bound _ fun i j => lift_relations_satisfy 𝓛 hS i j)
  · rw [← aeval_split_sum_elim]
    exact determinant_nonzero_aeval_subst_cramer_jacobian h_extra_37
  · rw [← aeval_split_sum_elim, ← aeval_split_sum_elim]
    exact cramer_rule_ring_hom _ _ _ _ (matrix_mulVec_V_identity h_extra_37 a) l

end bounded_height_framework_2.witt_vector_valuation_filtration
