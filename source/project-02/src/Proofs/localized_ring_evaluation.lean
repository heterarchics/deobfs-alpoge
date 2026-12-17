module
public import Proofs.bounded_subring_height
public import Proofs.bivariate_poly_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Polynomial
open scoped Polynomial.Bivariate

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

def eval_ring_hom_linear_recurrence_and_polynomial_bounds (x y : ∀ o, K o) (o : Ω) : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y] →+* K o :=
  (aevalAeval (x o) (y o) : (F o)[X][Y] →ₐ[F o] K o).toRingHom.comp
    (mapRingHom (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)))

theorem eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds (x y : ∀ o, K o) (o : Ω) (P : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]) :
    eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o P = aevalAeval (x o) (y o) (P.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))) := rfl

variable (F H) in
def localized_ring_of_ratios (x y : ∀ o, K o) : Subring (∀ o, K o) where
  carrier := {w | ∃ P Q : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y], ∀ o,
    eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o Q ≠ 0 ∧ w o * eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o Q = eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o P}
  zero_mem' := ⟨0, 1, fun o => by simp⟩
  one_mem' := ⟨1, 1, fun o => by simp⟩
  neg_mem' := fun ⟨P, Q, h⟩ => ⟨-P, Q, fun o => ⟨(h o).1, by simp [(h o).2]⟩⟩
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * P', Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * Q' + P' * Q, Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_add, map_mul, map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.add_apply]; ring⟩⟩

namespace localized_ring_of_ratios

variable {x y : ∀ o, K o}

theorem mem_R_iff_zero {w : ∀ o, K o} : w ∈ localized_ring_of_ratios F H x y ↔ ∃ P Q : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y], ∀ o,
    eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o Q ≠ 0 ∧ w o * eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o Q = eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o P := Iff.rfl

@[simp] theorem eval_double_C_of_constant (o : Ω) (c : bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o (C (C c)) = algebraMap (F o) (K o) (c.1 o) := by
  simp [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds]

@[simp] theorem eval_C_X (o : Ω) : eval_ring_hom_linear_recurrence_and_polynomial_bounds (F := F) (H := H) x y o (C X) = x o := by
  simp [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds]

@[simp] theorem eval_X_localized_ring_evaluation (o : Ω) : eval_ring_hom_linear_recurrence_and_polynomial_bounds (F := F) (H := H) x y o X = y o := by
  simp [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds]

private def indicator_constant (p : Ω → Prop) [DecidablePred p] : bounded_subring_linear_recurrence_and_polynomial_bounds F H :=
  ⟨fun o => if p o then 1 else 0, bounded_subring_linear_recurrence_and_polynomial_bounds.select_bounded (fun _ : Unit => 1) fun o => by
    by_cases h : p o <;> simp [h]⟩

private theorem eval_double_C_indicator (p : Ω → Prop) [DecidablePred p] (o : Ω) :
    eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o (C (C (indicator_constant (F := F) (H := H) p))) = if p o then 1 else 0 := by
  by_cases h : p o <;> simp [indicator_constant, h]

private theorem ring_hom_image_in_subring_localized_ring_evaluation {R A : Type*} [Ring R] [CommRing A] (S : Subring R) (f : A[X] →+* R)
    (hC : ∀ a, f (C a) ∈ S) (hX : f X ∈ S) (p : A[X]) : f p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX

theorem eval_poly_in_ring (P : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]) : (fun o => eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o P) ∈ localized_ring_of_ratios F H x y :=
  ⟨P, 1, fun o => by simp⟩

theorem constant_function_in_set (c : bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    (fun o => algebraMap (F o) (K o) (c.1 o)) ∈ localized_ring_of_ratios F H x y := by
  simpa using eval_poly_in_ring (x := x) (y := y) (C (C c))

private theorem indicator_in_ring (p : Ω → Prop) [DecidablePred p] :
    (fun o => if p o then (1 : K o) else 0) ∈ localized_ring_of_ratios F H x y := by
  convert eval_poly_in_ring (x := x) (y := y) (C (C (indicator_constant (F := F) (H := H) p))) using 1
  exact funext fun o => (eval_double_C_indicator p o).symm

theorem scalar_closure_of_R (c : bounded_subring_linear_recurrence_and_polynomial_bounds F H) {w : ∀ o, K o} (hw : w ∈ localized_ring_of_ratios F H x y) :
    (fun o => c.1 o • w o) ∈ localized_ring_of_ratios F H x y := by
  convert mul_mem (constant_function_in_set c) hw using 1
  exact funext fun o => Algebra.smul_def _ _

theorem x_in_ring : x ∈ localized_ring_of_ratios F H x y := by
  simpa using eval_poly_in_ring (F := F) (H := H) (x := x) (y := y) (C X)

theorem y_in_ring_localized_ring_evaluation : y ∈ localized_ring_of_ratios F H x y := by
  simpa using eval_poly_in_ring (F := F) (H := H) (x := x) (y := y) X

theorem inverse_in_R {w : ∀ o, K o} (hw : w ∈ localized_ring_of_ratios F H x y) :
    (fun o => (w o)⁻¹) ∈ localized_ring_of_ratios F H x y := by
  classical
  obtain ⟨P, Q, h⟩ := hw
  set e := C (C (indicator_constant (F := F) (H := H) fun o => w o = 0))
  refine ⟨(1 - e) * Q, P + e, fun o => ?_⟩
  have he : eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o e = if w o = 0 then 1 else 0 := eval_double_C_indicator _ o
  have hP := (h o).2
  by_cases hwo : w o = 0
  · have h_proj_orth : eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o P = 0 := by rw [← hP, hwo, zero_mul]
    simp [he, hwo, h_proj_orth]
  · have h_proj_orth : eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o P ≠ 0 := hP ▸ mul_ne_zero hwo (h o).1
    simp only [map_add, map_mul, map_sub, map_one, he, hwo, ↓reduceIte, sub_zero, add_zero, one_mul]
    exact ⟨h_proj_orth, by rw [← hP, ← mul_assoc, inv_mul_cancel₀ hwo, one_mul]⟩

theorem division_in_ring {w w' : ∀ o, K o} (hw : w ∈ localized_ring_of_ratios F H x y) (hw' : w' ∈ localized_ring_of_ratios F H x y) :
    (fun o => w o / w' o) ∈ localized_ring_of_ratios F H x y := by
  convert mul_mem hw (inverse_in_R hw') using 1
  exact funext fun o => div_eq_mul_inv _ _

theorem eval_two_var_in_ring {u v : ∀ o, K o} (hu : u ∈ localized_ring_of_ratios F H x y) (frame_derivative_formula : v ∈ localized_ring_of_ratios F H x y)
    (P : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]) : (fun o => eval_ring_hom_linear_recurrence_and_polynomial_bounds u v o P) ∈ localized_ring_of_ratios F H x y := by
  let f : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y] →+* ∀ o, K o := RingHom.pi fun o => eval_ring_hom_linear_recurrence_and_polynomial_bounds u v o
  refine ring_hom_image_in_subring_localized_ring_evaluation _ f (fun p => ring_hom_image_in_subring_localized_ring_evaluation _ (f.comp C) (fun c => ?_) ?_ p) ?_ P
  · show (fun o => eval_ring_hom_linear_recurrence_and_polynomial_bounds u v o (C (C c))) ∈ _
    simpa using constant_function_in_set (x := x) (y := y) c
  · show (fun o => eval_ring_hom_linear_recurrence_and_polynomial_bounds u v o (C X)) ∈ _
    simpa using hu
  · show (fun o => eval_ring_hom_linear_recurrence_and_polynomial_bounds u v o X) ∈ _
    simpa using frame_derivative_formula

theorem ring_le_generated_ring {u v : ∀ o, K o} (hu : u ∈ localized_ring_of_ratios F H x y) (frame_derivative_formula : v ∈ localized_ring_of_ratios F H x y) :
    localized_ring_of_ratios F H u v ≤ localized_ring_of_ratios F H x y := by
  rintro w ⟨P, Q, h⟩
  have hw : w = fun o => eval_ring_hom_linear_recurrence_and_polynomial_bounds u v o P / eval_ring_hom_linear_recurrence_and_polynomial_bounds u v o Q :=
    funext fun o => eq_div_of_mul_eq (h o).1 (h o).2
  rw [hw]
  exact division_in_ring (eval_two_var_in_ring hu frame_derivative_formula P) (eval_two_var_in_ring hu frame_derivative_formula Q)

theorem choice_function_in_family {α : Type*} [Finite α] (w : α → ∀ o, K o) (hw : ∀ a, w a ∈ localized_ring_of_ratios F H x y)
    (c : Ω → α) : (fun o => w (c o) o) ∈ localized_ring_of_ratios F H x y := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  have h : (fun o => w (c o) o) = ∑ a, (fun o => if c o = a then (1 : K o) else 0) * w a := by
    funext o
    simp [Finset.sum_apply, ite_mul]
  rw [h]
  exact sum_mem fun a _ => mul_mem (indicator_in_ring fun o => c o = a) (hw a)

theorem existence_of_common_denominator {α : Type*} [Finite α] (w : α → ∀ o, K o)
    (hw : ∀ a, w a ∈ localized_ring_of_ratios F H x y) :
    ∃ (P : α → (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]) (Q : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]), ∀ o,
      eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o Q ≠ 0 ∧ ∀ a, w a o * eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o Q = eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o (P a) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  choose P Q h using fun a => mem_R_iff_zero.mp (hw a)
  refine ⟨fun a => P a * ∏ b ∈ Finset.univ.erase a, Q b, ∏ b, Q b, fun o =>
    ⟨by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun b _ => (h b o).1, fun a => ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← (h a o).2,
    ← Finset.mul_prod_erase Finset.univ (fun b => eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o (Q b)) (Finset.mem_univ a), mul_assoc]

end localized_ring_of_ratios

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
