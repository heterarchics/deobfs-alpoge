module
public import Proofs.modular_form_quotient

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma pairing_det_scaling_2x2 (a b X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_trace_product_adjugate (a * X * b) (a * Y * b) = a.det * b.det * matrix_trace_product_adjugate X Y := by
  simp only [matrix_trace_product_adjugate, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma det_triple_product_2x2 (a b X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (a * X * b).det = a.det * b.det * X.det := by
  rw [det_mul, det_mul]; ring

private lemma adjugate_pairing_invariance_2x2 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrix_trace_product_adjugate X.adjugate Y.adjugate = matrix_trace_product_adjugate X Y := by
  simp only [matrix_trace_product_adjugate, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma adjugate_det_2x2 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : X.adjugate.det = X.det := by
  rw [det_adjugate]; simp

omit [Fact p.Prime] in
private lemma adjugate_involutive_2x2 : Function.Involutive (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate) := by
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

private lemma bijective_conjugation_by_gl2 (a b : GL (Fin 2) (ZMod p)) :
    Function.Bijective (fun Y : Matrix (Fin 2) (Fin 2) (ZMod p) => (a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  refine ⟨fun Y Z h => ?_, fun Y => ⟨((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)), ?_⟩⟩
  · have := congrArg (fun W => ((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * W * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) h
    simpa [mul_assoc] using this
  · simp [mul_assoc]

theorem coefficient_structure_def.invariant_under_conjugation_valuation_height_bounds_5_3 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : coefficient_structure_def F A c) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    coefficient_structure_def (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) A (fun m X => c m ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [det_triple_product_2x2, hab, one_mul]

private lemma conjugation_commutes (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    fourier_transform_on_matrices f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) = fourier_transform_on_matrices (fun Y => f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) X := by
  unfold fourier_transform_on_matrices
  congr 1
  refine (Fintype.sum_bijective _ (bijective_conjugation_by_gl2 a b) _ _ fun Y => ?_).symm
  rw [pairing_det_scaling_2x2, hab, one_mul]

private lemma adjugate_commutes (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    fourier_transform_on_matrices f X.adjugate = fourier_transform_on_matrices (fun Y => f Y.adjugate) X := by
  unfold fourier_transform_on_matrices
  congr 1
  refine (Fintype.sum_bijective _ adjugate_involutive_2x2.bijective _ _ fun Y => ?_).symm
  rw [adjugate_pairing_invariance_2x2]

theorem rational_weak_modular_form.invariant_under_conjugation_valuation_height_bounds_5_3 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : rational_weak_modular_form F)
    (a b : GL (Fin 2) (ZMod p)) (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    rational_weak_modular_form (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.invariant_under_conjugation_valuation_height_bounds_5_3 a b hab⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.invariant_under_conjugation_valuation_height_bounds_5_3 a b hab,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (conjugation_commutes (fun Y => F Y τ) a b hab X)

theorem coefficient_structure_def.invariant_under_adjugate_valuation_height_bounds_5_3 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : coefficient_structure_def F A c) :
    coefficient_structure_def (fun X => F X.adjugate) A (fun m X => c m X.adjugate) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF X.adjugate
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [adjugate_det_2x2]

theorem rational_weak_modular_form.invariant_under_adjugate_valuation_height_bounds_5_3 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : rational_weak_modular_form F) :
    rational_weak_modular_form (fun X => F X.adjugate) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.invariant_under_adjugate_valuation_height_bounds_5_3⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.invariant_under_adjugate_valuation_height_bounds_5_3,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (adjugate_commutes (fun Y => F Y τ) X)

end valuation_height_bounds_4
