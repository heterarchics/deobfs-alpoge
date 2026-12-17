import Proofs.diophantine_approximation_data
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
open Projectivization (mk)
def linear_map_preserves_reduction (t : Fin 2 → dual_algebraic_closure_Q) : hermitian_complex_structure dual_algebraic_closure_Q 1 := C (t 1) * X 0 - C (t 0) * X 1
theorem linear_form_is_homogeneous_one_hilbert_function_linear_forms (t) : (linear_map_preserves_reduction t).IsHomogeneous 1 := ((isHomogeneous_X _ _).C_mul _).sub ((isHomogeneous_X _ _).C_mul _)
theorem int_matrix_intertwining_iff {t u : Fin 2 → dual_algebraic_closure_Q} (h : t ≠ 0) (k : u ≠ 0) : eval u (linear_map_preserves_reduction t) = 0 ↔ mk dual_algebraic_closure_Q u k = mk dual_algebraic_closure_Q t h := by
  rw [Projectivization.mk_eq_mk_iff']
  simp only [linear_map_preserves_reduction, map_sub, map_mul, eval_C, eval_X, sub_eq_zero]
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => by simp [← e]; ring⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨u i / t i, funext fun j => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hi).2 ?_)⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, (mul_comm _ _).trans (e.trans (mul_comm _ _)), (mul_comm _ _).trans (e.symm.trans (mul_comm _ _)), rfl]
theorem linear_form_no_common_nonzero_root {t u : Fin 2 → dual_algebraic_closure_Q} (h : t ≠ 0) : ¬ singular_point_of_G (linear_map_preserves_reduction t) u := fun d => h (funext fun i => by
  have a := d.2 0
  have b := d.2 1
  fin_cases i <;> simp_all [linear_map_preserves_reduction])
theorem from_blocks_mul {A B : hermitian_complex_structure dual_algebraic_closure_Q 1} {t} : singular_point_of_G (A * B) t ↔ singular_point_of_G A t ∨ singular_point_of_G B t ∨ eval t A = 0 ∧ eval t B = 0 := by
  by_cases a : eval t A = 0 <;> by_cases b : eval t B = 0 <;> simp [singular_point_of_G, pderiv_mul, a, b]
theorem vanishing_invariant_under_scaling {G : hermitian_complex_structure dual_algebraic_closure_Q 1} {d : ℕ} (h : G.IsHomogeneous d) {c : dual_algebraic_closure_Q} (c0 : c ≠ 0) {t} : singular_point_of_G G (c • t) ↔ singular_point_of_G G t := by
  simp only [singular_point_of_G, eval_smul_homogeneous_height_chain_conjectures h, fun i => eval_smul_homogeneous_height_chain_conjectures (h.pderiv (i := i)), mul_eq_zero, pow_eq_zero_iff', c0, false_and, false_or]
def toD {N e : ℕ} (Ψ : height_chain_conjectures.homogeneous_injective_system dual_algebraic_closure_Q N e) (e0 : 0 < e) : E291425.homogeneous_injective_system dual_algebraic_closure_Q N :=
  ⟨Ψ.F, e, e0, Ψ.hom, fun _ h => by_contra fun n => Ψ.eval_map_nonzero n (funext h)⟩
theorem vanishing_of_constant_times_polynomial {c : dual_algebraic_closure_Q} (h : c ≠ 0) {G : hermitian_complex_structure dual_algebraic_closure_Q 1} {t} : singular_point_of_G (C c * G) t ↔ singular_point_of_G G t := by simp [singular_point_of_G, pderiv_C_mul, h]

end height_chain_conjectures.approximation_germ_main.U
