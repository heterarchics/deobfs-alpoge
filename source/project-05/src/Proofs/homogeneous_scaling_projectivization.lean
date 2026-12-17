module

public import Proofs.nondegenerate_form_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_homogeneous_smul_matrix_quadratic_forms {p : MvPolynomial (Fin 2) F} {m : ℕ} (hp : p.IsHomogeneous m)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ m * eval x p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← total_coeff_degree, hw]
  ring

private theorem pairing_scaling_bilinear (a b : F) (x y : Fin 2 → F) : differential_resultant_numerator (a • x) (b • y) = a * b * differential_resultant_numerator x y := by
  simp only [differential_resultant_numerator, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vector_decomposition_second_coord {v : Fin 2 → F} (h : v 1 ≠ 0) : v = v 1 • ![v 0 / v 1, 1] := by
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h]

private theorem fin2_vec_eq_smul_of_second_zero {v : Fin 2 → F} (h : v 1 = 0) : v = v 0 • ![1, 0] := by
  funext i
  fin_cases i <;> simp [h]

namespace homogeneous_form_data

private theorem lift_smul_form_lift_and_degenerate_orbits (f : homogeneous_form_data F δ) (a : F) (x : Fin 2 → F) : f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [lift, Pi.smul_apply, smul_eq_mul]
  exact eval_homogeneous_smul_matrix_quadratic_forms (f.homogeneous e) a x

private theorem iterate_lift_smul (f : homogeneous_form_data F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ δ ^ n • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, lift_smul_form_lift_and_degenerate_orbits, ← pow_mul, pow_succ]

private theorem nonvanishing_of_smul (f : homogeneous_form_data F δ) {a : F} {x : Fin 2 → F} (h : f.has_degenerate_orbit (a • x)) :
    f.has_degenerate_orbit x := by
  obtain ⟨hx, i, j, hij, hb⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero_smul _ _)
  refine ⟨fun h0 => hx (by simp [h0]), i, j, hij, ?_⟩
  rw [iterate_lift_smul, iterate_lift_smul, pairing_scaling_bilinear] at hb
  simpa [ha] using hb

end homogeneous_form_data

open Classical in
private def affine_coord (P : Projectivization F (Fin 2 → F)) : Option F :=
  if P.rep 1 = 0 then none else some (P.rep 0 / P.rep 1)

private theorem projectivization_to_slope_injective : Function.Injective (affine_coord (F := F)) := by
  intro P Q h
  unfold affine_coord at h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  split_ifs at h with hP hQ hQ
  · have h_log_height_nonneg_2 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by rw [fin2_vec_eq_smul_of_second_zero hQ, h0, zero_smul])
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    calc (P.rep 0 / Q.rep 0) • Q.rep = (P.rep 0 / Q.rep 0) • Q.rep 0 • ![1, 0] := by
          rw [← fin2_vec_eq_smul_of_second_zero hQ]
      _ = P.rep 0 • ![1, 0] := by rw [smul_smul, div_mul_cancel₀ _ h_log_height_nonneg_2]
      _ = P.rep := (fin2_vec_eq_smul_of_second_zero hP).symm
  · refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    calc (P.rep 1 / Q.rep 1) • Q.rep = (P.rep 1 / Q.rep 1) • Q.rep 1 • ![Q.rep 0 / Q.rep 1, 1] := by
          rw [← vector_decomposition_second_coord hQ]
      _ = P.rep 1 • ![P.rep 0 / P.rep 1, 1] := by rw [smul_smul, div_mul_cancel₀ _ hQ, Option.some.inj h]
      _ = P.rep := (vector_decomposition_second_coord hP).symm

theorem bounded_nondegenerate_root_count_height_conjectures_and_cross_ratio_3 : bounded_nondegenerate_root_count_height_conjectures_and_cross_ratio_2 := by
  intro F _ δ f S B hS hB
  have h_zero_locus_prop : affine_coord '' {P : Projectivization F (Fin 2 → F) | f.has_degenerate_orbit P.rep} ⊆
      insert none (Option.some '' S) := by
    rintro _ ⟨P, hP, rfl⟩
    unfold affine_coord
    split_ifs with h
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨_, hS ?_, rfl⟩
      rw [Set.mem_ofPred_eq, vector_decomposition_second_coord h] at hP
      exact f.nonvanishing_of_smul hP
  unfold homogeneous_form_data.bounded_degenerate_points
  calc _ = (affine_coord '' {P : Projectivization F (Fin 2 → F) | f.has_degenerate_orbit P.rep}).encard :=
        (projectivization_to_slope_injective.encard_image _).symm
    _ ≤ (insert none (Option.some '' S)).encard := Set.encard_le_encard h_zero_locus_prop
    _ ≤ (Option.some '' S).encard + 1 := Set.encard_insert_le _ _
    _ = S.encard + 1 := by rw [(Option.some_injective F).encard_image]
    _ ≤ B + 1 := by gcongr
    _ = ((B + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end bounded_height_framework.height_conjectures_and_cross_ratio
