module
public import Proofs.nondegenerate_form_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_homogeneous_smul_matrix_quadratic_forms {σ : Type} [Fintype σ] {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous δ) (c : F) (v : σ → F) : eval (c • v) p = c ^ δ * eval v p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← total_coeff_degree, hw]
  ring

private theorem dependent_pair_proportional {u v : Fin 2 → F} (hu : u ≠ 0) (h : differential_resultant_numerator u v = 0) :
    ∃ c : F, v = c • u := by
  unfold differential_resultant_numerator at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> simp [h0, h1])
    have cons_le_sum_pairs : v 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i <;> simp [cons_le_sum_pairs, h0, h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · show v 1 = v 0 / u 0 * u 1
      field_simp
      linear_combination h

namespace homogeneous_form_data

variable (f : homogeneous_form_data F δ)

private theorem lift_smul_form_lift_and_degenerate_orbits (c : F) (x : Fin 2 → F) : f.lift (c • x) = c ^ δ • f.lift x := by
  funext e
  simp [lift, eval_homogeneous_smul_matrix_quadratic_forms (f.homogeneous e)]

private theorem lift_nonzero_on_nonzero {x : Fin 2 → F} (hx : x ≠ 0) : f.lift x ≠ 0 := by
  intro h
  apply hx
  have hz := f.coprime (fun i => algebraMap F (AlgebraicClosure F) (x i)) fun e => by
    have he := congrFun h e
    simp only [lift, Pi.zero_apply] at he
    have hc := eval₂_comp_left (algebraMap F (AlgebraicClosure F)) (RingHom.id F) x (f.form e)
    rw [RingHom.comp_id] at hc
    rw [aeval_eq_eval₂Hom, coe_eval₂Hom]
    calc _ = algebraMap F (AlgebraicClosure F) (eval x (f.form e)) := hc.symm
      _ = 0 := by rw [he, map_zero]
  funext i
  have := congrFun hz i
  simpa using this

private theorem lift_preserves_bilinear_vanishing {u v : Fin 2 → F} (hu : u ≠ 0) (h : differential_resultant_numerator u v = 0) :
    differential_resultant_numerator (f.lift u) (f.lift v) = 0 := by
  obtain ⟨c, rfl⟩ := dependent_pair_proportional hu h
  rw [lift_smul_form_lift_and_degenerate_orbits]
  simp only [differential_resultant_numerator, Pi.smul_apply, smul_eq_mul]
  ring

private theorem iterate_lift_nonzero {x : Fin 2 → F} (hx : x ≠ 0) (n : ℕ) : f.lift^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact f.lift_nonzero_on_nonzero ih

end homogeneous_form_data

theorem nondegenerate_lift_preservation_proof : nondegenerate_lift_preservation := by
  intro F _ δ f x ⟨hx, i, j, hij, h⟩
  refine ⟨f.lift_nonzero_on_nonzero hx, i, j, hij, ?_⟩
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    Function.iterate_succ_apply']
  exact f.lift_preserves_bilinear_vanishing (f.iterate_lift_nonzero hx i) h

end bounded_height_framework.height_conjectures_and_cross_ratio
