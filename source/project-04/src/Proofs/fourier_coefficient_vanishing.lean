module
public import Proofs.rational_modular_forms
import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem q_expansion_zero_implies_coefficients_zero {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam (p : ℝ) τ ^ n) 0) : a = 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : cuspFunction (p : ℝ) (0 : ℍ → ℂ) = 0 := by
    funext z
    simp only [cuspFunction, Function.Periodic.cuspFunction, Pi.zero_apply]
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Function.update_self]
      exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
    · rw [Function.update_of_ne hz]
      rfl
  have han : AnalyticAt ℂ (cuspFunction (p : ℝ) (0 : ℍ → ℂ)) 0 := by
    rw [h0]
    exact analyticAt_const
  have H := hasFPowerSeriesOnBall_cuspFunction (f := (0 : ℍ → ℂ)) (c := a) hp han
    (by simpa [smul_eq_mul] using h)
  rw [h0] at H
  have H0 := H.hasFPowerSeriesAt.eq_zero
  funext m
  have hm := congr_arg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff m) H0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
  exact hm.trans (by simp [FormalMultilinearSeries.coeff])

private theorem matrix_coefficient_vanishing_condition.qexpansion_shift_dedekind_eta {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : matrix_coefficient_vanishing_condition F A c) (B : ℕ) :
    matrix_coefficient_vanishing_condition F (A + B) c := by
  intro X
  obtain ⟨⟨hd, hs⟩, ideal_restriction_norm_bound, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m hm => ideal_restriction_norm_bound m (by push_cast at hm; omega), hcong⟩
  set q := Function.Periodic.qParam (p : ℝ) τ
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ideal_restriction_norm_bound _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  have h2 : HasSum (fun n : ℕ => c (((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ (n + B))
      (q ^ (A + B) * F X τ - ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i) := by
    rw [hz, sub_zero]
    convert (hs τ).mul_left (q ^ B) using 1
    · funext n
      have e : ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A := by push_cast; ring
      rw [e, pow_add]
      ring
    · ring
  exact (hasSum_nat_add_iff' B).mp h2

theorem matrix_coefficient_vanishing_condition.coefficient_function_unique {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A A' : ℕ} {c c' : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (h : matrix_coefficient_vanishing_condition F A c) (h' : matrix_coefficient_vanishing_condition F A' c') : c = c' := by
  have e1 := h.qexpansion_shift_dedekind_eta A'
  have e2 := h'.qexpansion_shift_dedekind_eta A
  rw [Nat.add_comm A' A] at e2
  funext m X
  obtain ⟨⟨-, hs⟩, ideal_restriction_norm_bound, -⟩ := e1 X
  obtain ⟨⟨-, hs'⟩, low_bound_apply, -⟩ := e2 X
  have hd : (fun k : ℕ => c ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X - c' ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X) = 0 :=
    q_expansion_zero_implies_coefficients_zero fun τ => by
      simpa [sub_mul] using (hs τ).sub (hs' τ)
  by_cases hm : m < -((A + A' : ℕ) : ℤ)
  · rw [ideal_restriction_norm_bound m hm, low_bound_apply m hm]
  · have := congr_fun hd (m + ((A + A' : ℕ) : ℤ)).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
    exact sub_eq_zero.mp this

private theorem fourier_transform_additive_on_matrices (f g : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    fourier_transform_on_matrices (fun Y => f Y + g Y) X = fourier_transform_on_matrices f X + fourier_transform_on_matrices g X := by
  simp only [fourier_transform_on_matrices, mul_add, Finset.sum_add_distrib]

private theorem scalar_mul_valuation_height_bounds_5_3 (a : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    fourier_transform_on_matrices (fun Y => a * f Y) X = a * fourier_transform_on_matrices f X := by
  simp only [fourier_transform_on_matrices, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

private theorem zero_valuation_height_bounds_5 :
    matrix_coefficient_vanishing_condition (p := p) (fun _ _ => 0) 0 (fun _ _ => 0) := fun _ =>
  ⟨⟨mdifferentiable_const, fun τ => by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem matrix_coefficient_vanishing_condition.add {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : matrix_coefficient_vanishing_condition F A c)
    (hG : matrix_coefficient_vanishing_condition G A d) :
    matrix_coefficient_vanishing_condition (fun X τ => F X τ + G X τ) A (fun m X => c m X + d m X) := by
  intro X
  obtain ⟨⟨spectrum_map_composition_2, zmod_two_2⟩, ext_2, coord_projection_conv⟩ := hF X
  obtain ⟨⟨wronskian_valuation_bounds_2, term_tkluxt⟩, field_descent_to_valuation, h_implication_2⟩ := hG X
  refine ⟨⟨spectrum_map_composition_2.add wronskian_valuation_bounds_2, fun τ => ?_⟩, fun m hm => by simp [ext_2 m hm, field_descent_to_valuation m hm],
    fun m hm => by simp [coord_projection_conv m hm, h_implication_2 m hm]⟩
  simpa [add_mul, mul_add] using (zmod_two_2 τ).add (term_tkluxt τ)

private theorem matrix_coefficient_vanishing_condition.add_levels {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A B : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : matrix_coefficient_vanishing_condition F A c)
    (hG : matrix_coefficient_vanishing_condition G B d) :
    matrix_coefficient_vanishing_condition (fun X τ => F X τ + G X τ) (A + B) (fun m X => c m X + d m X) := by
  have hG' := hG.qexpansion_shift_dedekind_eta A
  rw [Nat.add_comm] at hG'
  exact (hF.qexpansion_shift_dedekind_eta B).add hG'

private theorem matrix_coefficient_vanishing_condition.qexpansion_smul {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : matrix_coefficient_vanishing_condition F A c) (a : ℂ) :
    matrix_coefficient_vanishing_condition (fun X τ => a * F X τ) A (fun m X => a * c m X) := by
  intro X
  obtain ⟨⟨spectrum_map_composition_2, zmod_two_2⟩, ext_2, coord_projection_conv⟩ := hF X
  refine ⟨⟨mdifferentiable_const.mul spectrum_map_composition_2, fun τ => ?_⟩, fun m hm => by simp [ext_2 m hm],
    fun m hm => by simp [coord_projection_conv m hm]⟩
  simpa [mul_assoc, mul_left_comm] using (zmod_two_2 τ).mul_left a

private theorem exists_modular_f_with_zero_period :
    ∃ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, rational_weak_modular_form F ∧ negative_index_coefficient_relation F 0 :=
  ⟨fun _ _ => 0, ⟨⟨⟨0, _, zero_valuation_height_bounds_5⟩, fun X τ => by simp [fourier_transform_on_matrices]⟩,
    0, 1, _, one_pos, zero_valuation_height_bounds_5, fun _ _ => ⟨0, by simp⟩⟩,
    0, _, zero_valuation_height_bounds_5, fun _ _ => by simp⟩

private theorem period_data_additive {P P' : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, rational_weak_modular_form F ∧ negative_index_coefficient_relation F P)
    (hP' : ∃ F, rational_weak_modular_form F ∧ negative_index_coefficient_relation F P') :
    ∃ F, rational_weak_modular_form F ∧ negative_index_coefficient_relation F (P + P') := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  obtain ⟨F', ⟨⟨⟨A', c', hc'⟩, hS'⟩, B', d', e', hd', coroot_commutes_with_other_e, e_lt_d⟩, C', f', hf', h_exists_6⟩ := hP'
  refine ⟨fun X τ => F X τ + F' X τ, ⟨⟨⟨_, _, hc.add_levels hc'⟩, fun X τ => ?_⟩,
    B + B', d * d', _, Nat.mul_pos hd hd', he.add_levels coroot_commutes_with_other_e, fun m X => ?_⟩,
    _, _, hf.add_levels hf', fun m X => ?_⟩
  · show F X (ModularGroup.S • τ) + F' X (ModularGroup.S • τ) =
      fourier_transform_on_matrices (fun Y => F Y τ + F' Y τ) X
    rw [hS, hS', fourier_transform_additive_on_matrices]
  · obtain ⟨z, hz⟩ := hed m X
    obtain ⟨z', hz'⟩ := e_lt_d m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    refine ⟨z * d' + z' * d, ?_⟩
    rw [hz, hz']
    push_cast
    field_simp
  · simp [hfP m X, h_exists_6 m X]

private theorem period_data_rational_scalar (r : ℚ) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, rational_weak_modular_form F ∧ negative_index_coefficient_relation F P) :
    ∃ F, rational_weak_modular_form F ∧ negative_index_coefficient_relation F (r • P) := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  refine ⟨fun X τ => (r : ℂ) * F X τ, ⟨⟨⟨_, _, hc.qexpansion_smul (r : ℂ)⟩, fun X τ => ?_⟩,
    B, d * r.den, _, Nat.mul_pos hd r.den_pos, he.qexpansion_smul (r : ℂ), fun m X => ?_⟩,
    _, _, hf.qexpansion_smul (r : ℂ), fun m X => ?_⟩
  · show (r : ℂ) * F X (ModularGroup.S • τ) = fourier_transform_on_matrices (fun Y => (r : ℂ) * F Y τ) X
    rw [hS, scalar_mul_valuation_height_bounds_5_3]
  · obtain ⟨z, hz⟩ := hed m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    refine ⟨r.num * z, ?_⟩
    rw [hz, Rat.cast_def]
    push_cast
    field_simp
  · simp [hfP m X]

theorem mem_iff_realizable_period {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} :
    P ∈ weak_form_relation_submodule p ↔ ∃ F, rational_weak_modular_form F ∧ negative_index_coefficient_relation F P := by
  refine ⟨fun hP => ?_, fun hP => Submodule.subset_span hP⟩
  induction hP using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact exists_modular_f_with_zero_period
  | add x y _ _ hx hy => exact period_data_additive hx hy
  | smul r x _ hx => exact period_data_rational_scalar r hx

end valuation_height_bounds_4
