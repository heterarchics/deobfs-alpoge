import Proofs.polynomial_degree_bounds_7

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K
open Finset tower_exp_and_integral_bounds Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [derivation_basis_structure K α] [derivation_basis_structure K β] [derivation_basis_structure K γ] [derivation_basis_structure K δ] [derivation_basis_structure K E]

namespace transcendental_witness
open Complex
variable {α : Type} [derivation_basis_structure ℝ α] {f : α → ℂ} {g g' : α → ℝ} [h : transcendental_witness ℝ s f i]
instance replace_form : transcendental_witness ℝ s (fun a => (f a).re) i := ⟨h.c, co h.h (0 : Fin 2)⟩
instance proj_first_component : transcendental_witness ℝ s (fun a => (f a).im) i := ⟨h.c, co h.h (1 : Fin 2)⟩
omit h in
theorem commutation_under_fixed_and_killed [h : transcendental_witness ℝ s g i] [h' : transcendental_witness ℝ s g' j] : transcendental_witness ℝ s (fun a => (⟨g a, g' a⟩ : ℂ)) (max i j) :=
  ⟨h.up.c, ofFn_truncation (Fin.forall_fin_two.2 ⟨h.up.h, h'.up.h⟩)⟩
omit h in
instance real_to_complex_h_lder_semi_continuity [h : transcendental_witness ℝ s g i] : transcendental_witness ℝ s (fun a => (g a : ℂ)) i := have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.c⟩; (commutation_under_fixed_and_killed (g' := fun _ => 0)).up
instance sl2_weight_integer : transcendental_witness ℝ s (fun a => star (f a)) (i + 1) := (commutation_under_fixed_and_killed (g := fun a => (f a).re) (g' := fun a => -(f a).im)).up
instance matrix_conjugate : transcendental_witness ℝ s (fun a => starRingEnd ℂ (f a)) (i + 1) := sl2_weight_integer
instance norm_sq_of_bounded_degree : transcendental_witness ℝ s (fun a => normSq (f a)) (i + 2) :=
  (add (h := mul (h := replace_form) (h' := replace_form)) (h' := mul (h := proj_first_component) (h' := proj_first_component))).up.congr_pred fun _ => normSq_apply _
instance (priority := 1100) p_adic_norm_formula : transcendental_witness ℝ s (fun a => ‖f a‖ ^ 2) (i + 2) := norm_sq_of_bounded_degree.congr_pred fun _ => (normSq_eq_norm_sq _).symm
omit h
instance constant_real_part_h_lder : transcendental_witness ℝ s Complex.re 0 := replace_form (h := id')
instance im_zero_is_lipschitz : transcendental_witness ℝ s Complex.im 0 := proj_first_component (h := id')
instance ofReal_zero_is_lipschitz : transcendental_witness ℝ s ofReal 0 := real_to_complex_h_lder_semi_continuity (h := id')
instance star_one_is_lipschitz : transcendental_witness ℝ s (star : ℂ → ℂ) 1 := sl2_weight_integer (h := id')
variable [Fintype σ] [Fintype τ]
instance star_comp_lipschitz_succ {f : α → σ → ℂ} [h : strong_transcendental_witness ℝ s f i] : transcendental_witness ℝ s (fun a => star (f a)) (i + 1) :=
  ⟨h.p.up.c, fun y => (sl2_weight_integer (h := primrec_fst_of_tuple (h := h.p))).h y.2⟩
instance matrix_entry_bound_conjTranspose {f : α → Matrix σ τ ℂ} [h : transcendental_witness ℝ s f i] : transcendental_witness ℝ s (fun a => (f a)ᴴ) (i + 1) :=
  of_entries h.up.c fun x y => sl2_weight_integer (h := h.matrix_eq_entrywise y x)
instance : smul_degree_class ℝ ℂ ℝ := ⟨fun h h' => (mul (h := real_to_complex_h_lder_semi_continuity (h := h)) (h' := h')).up.congr_pred fun _ => real_smul⟩
theorem construct_H_from_e {β : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] [derivation_basis_structure ℝ β] [compatible_complex_real_algebra_structure α] [compatible_complex_real_algebra_structure β] {f : α → β} (h : transcendental_witness ℂ s f i) [sc_reaches_class s (to_lex_ordering ℝ α) j] : transcendental_witness ℝ s f (max i j + 1) :=
  iterate_99 (count_in_set s _ _) (P.construct_H_from_e (s.f_preserves_bound _) h.up.c (count_in_set s _ _) h.up.h)
end transcendental_witness

end fast_growing_bounds_algebraic.K
