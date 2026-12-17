module
public import Proofs.height_scaling_subfield
public import Proofs.homogeneous_eval_smul

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

namespace coercion_compat_lift

variable {F : Type} [Field F] [CharZero F] {E : IntermediateField ℚ F}

private theorem eval_map_algebraMap_commutes_coercion_compat_lift (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    ((eval x p : E) : F) = eval (fun i => (x i : F)) (p.map (algebraMap E F)) := by
  change algebraMap E F (eval x p) = _
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem coercion_compat (u w : Fin 2 → E) :
    differential_resultant_numerator (fun i => (u i : F)) (fun i => (w i : F)) = ((differential_resultant_numerator u w : E) : F) := by
  simp [differential_resultant_numerator]

omit [CharZero F] in
private theorem pairing_scaling_bilinear (a b : F) (u w : Fin 2 → F) :
    differential_resultant_numerator (a • u) (b • w) = a * b * differential_resultant_numerator u w := by
  simp only [differential_resultant_numerator, Pi.smul_apply, smul_eq_mul]
  ring

private theorem lift_map_scalar_compat {δ : ℕ} {f : homogeneous_form_data F δ} {h : homogeneous_form_data E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (x : Fin 2 → E) :
    (fun i => (h.lift x i : F)) = c • f.lift (fun i => (x i : F)) := by
  funext e
  simp only [homogeneous_form_data.lift, Pi.smul_apply, smul_eq_mul]
  rw [eval_map_algebraMap_commutes_coercion_compat_lift, hf e, eval_mul, eval_C]

private theorem lift_iterate_scalar_compat {δ : ℕ} {f : homogeneous_form_data F δ} {h : homogeneous_form_data E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (hc : c ≠ 0) (x : Fin 2 → E) :
    ∀ n : ℕ, ∃ a : F, a ≠ 0 ∧
      (fun i => ((h.lift^[n] x) i : F)) = a • f.lift^[n] (fun i => (x i : F))
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨a, ha, hx⟩ := lift_iterate_scalar_compat hf hc x n
    refine ⟨c * a ^ δ, mul_ne_zero hc (pow_ne_zero _ ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lift_map_scalar_compat hf, hx,
      lift_homogeneous_result F δ f a, smul_smul]

private theorem coercion_nonzero_iff (x : Fin 2 → E) : (fun i => (x i : F)) ≠ 0 ↔ x ≠ 0 := by
  refine not_congr ⟨fun h0 => funext fun i => ?_, fun h0 => ?_⟩
  · simpa using congrFun h0 i
  · funext i
    simp [h0]

end coercion_compat_lift

theorem main_theorem_height_conjectures_and_cross_ratio : coercion_compat_lift := by
  intro F _ _ E δ f h c hc hf x
  unfold homogeneous_form_data.has_degenerate_orbit
  rw [coercion_compat_lift.coercion_nonzero_iff]
  refine and_congr_right' (exists_congr fun i => exists_congr fun j => and_congr_right' ?_)
  obtain ⟨a, ha, hi⟩ := coercion_compat_lift.lift_iterate_scalar_compat hf hc x i
  obtain ⟨b, hb, hj⟩ := coercion_compat_lift.lift_iterate_scalar_compat hf hc x j
  have key := coercion_compat_lift.pairing_scaling_bilinear a b (f.lift^[i] fun k => (x k : F))
    (f.lift^[j] fun k => (x k : F))
  rw [← hi, ← hj, coercion_compat_lift.coercion_compat] at key
  have hE : ((differential_resultant_numerator (h.lift^[i] x) (h.lift^[j] x) : E) : F) = 0 ↔
      differential_resultant_numerator (h.lift^[i] x) (h.lift^[j] x) = 0 := by simp
  rw [← hE, key]
  simp [ha, hb]

end bounded_height_framework.height_conjectures_and_cross_ratio
