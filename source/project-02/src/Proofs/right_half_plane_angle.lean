import Mathlib

open Complex Filter Topology Set

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.right_half_plane_rotation

def right_half_plane (u : ℂ) : Prop := 0 < u.re ∨ (u.re = 0 ∧ 0 < u.im)

private def cos_sin_positive (ψ : ℝ) : Prop := 0 < Real.cos ψ ∨ (Real.cos ψ = 0 ∧ 0 < Real.sin ψ)

theorem negate_right_half_plane {u : ℂ} (hu : u ≠ 0) : right_half_plane (-u) ↔ ¬right_half_plane u := by
  unfold right_half_plane
  simp only [neg_re, neg_im, neg_pos, neg_eq_zero]
  constructor
  · rintro (h | ⟨h0, h⟩) (h' | ⟨k_nonneg, h'⟩) <;> linarith
  · intro h
    rcases lt_trichotomy u.re 0 with hr | hr | hr
    · exact Or.inl hr
    · refine Or.inr ⟨hr, ?_⟩
      rcases lt_trichotomy u.im 0 with hi | hi | hi
      · exact hi
      · exact absurd (Complex.ext hr hi) hu
      · exact absurd (Or.inr ⟨hr, hi⟩) h
    · exact absurd (Or.inl hr) h

private theorem exp_mul_right_half_plane_iff_angle {v : ℂ} (frame_derivative_formula : v ≠ 0) (t : ℝ) :
    right_half_plane (exp (t * I) * v) ↔ cos_sin_positive (t + arg v) := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 frame_derivative_formula
  have he : exp (t * I) * v = (‖v‖ : ℂ) * exp (((t + arg v : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [he]
  unfold right_half_plane cos_sin_positive
  simp only [re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    mul_pos_iff_of_pos_left hr, mul_eq_zero, hr.ne', false_or]

private theorem cos_sin_periodic (ψ : ℝ) (n : ℤ) :
    cos_sin_positive (ψ - n * (2 * Real.pi)) ↔ cos_sin_positive ψ := by
  simp only [cos_sin_positive, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

private theorem cos_sin_positive_iff_le_pi_half {ψ : ℝ} (h1 : -(Real.pi / 2) < ψ) (h2 : ψ ≤ Real.pi + Real.pi / 2) :
    cos_sin_positive ψ ↔ ψ ≤ Real.pi / 2 := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rcases h2.lt_or_eq with h2 | h2
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt hlt h2
      rcases h with h | ⟨h, _⟩ <;> linarith
    · subst h2
      have hc : Real.cos (Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two]; simp
      have hs : Real.sin (Real.pi + Real.pi / 2) = -1 := by
        rw [Real.sin_add_pi_div_two]; simp
      rcases h with h | ⟨_, h⟩ <;> linarith
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.cos_pos_of_mem_Ioo ⟨h1, h⟩)
    · subst h
      exact Or.inr ⟨Real.cos_pi_div_two, by rw [Real.sin_pi_div_two]; exact one_pos⟩

private theorem exists_shift_into_interval (ψ : ℝ) :
    ∃ n : ℤ, -(Real.pi / 2) < ψ - n * (2 * Real.pi) ∧ ψ - n * (2 * Real.pi) ≤ Real.pi + Real.pi / 2 := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-(Real.pi / 2)) ψ
  rw [← self_sub_toIocDiv_mul] at h
  exact ⟨_, h.1, by linarith [h.2]⟩

theorem half_plane_monotone_transition {v : ℂ} (frame_derivative_formula : v ≠ 0) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hca : c ≤ a + Real.pi) (ha : right_half_plane (exp (a * I) * v)) (hb : ¬right_half_plane (exp (b * I) * v)) :
    ¬right_half_plane (exp (c * I) * v) := by
  rw [exp_mul_right_half_plane_iff_angle frame_derivative_formula] at ha hb ⊢
  obtain ⟨n, h1, h2⟩ := exists_shift_into_interval (a + arg v)
  have ha' := (cos_sin_periodic (a + arg v) n).2 ha
  rw [cos_sin_positive_iff_le_pi_half h1 h2] at ha'
  have hb' : ¬cos_sin_positive (b + arg v - n * (2 * Real.pi)) := fun h =>
    hb ((cos_sin_periodic (b + arg v) n).1 h)
  rw [cos_sin_positive_iff_le_pi_half (ψ := b + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hb'
  intro hc
  have hc' := (cos_sin_periodic (c + arg v) n).2 hc
  rw [cos_sin_positive_iff_le_pi_half (ψ := c + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hc'
  exact hb' (by linarith)

theorem half_plane_locally_constant (v : ℂ) (a : ℝ) :
    ∀ᶠ b : ℝ in 𝓝[≤] a, (right_half_plane (exp (b * I) * v) ↔ right_half_plane (exp (a * I) * v)) := by
  rcases eq_or_ne v 0 with rfl | frame_derivative_formula
  · exact Eventually.of_forall fun _ => by simp only [mul_zero]
  obtain ⟨n, h1, h2⟩ := exists_shift_into_interval (a + arg v)
  have log_bound_2 : ∀ ε : ℝ, 0 < ε → ε ≤ a + arg v - n * (2 * Real.pi) + Real.pi / 2 →
      (Real.pi / 2 < a + arg v - n * (2 * Real.pi) → ε ≤ a + arg v - n * (2 * Real.pi) - Real.pi / 2) →
      ∀ᶠ b : ℝ in 𝓝[≤] a, (right_half_plane (exp (b * I) * v) ↔ right_half_plane (exp (a * I) * v)) := by
    intro ε hε epsilon_minus_one_mem hε2
    filter_upwards [Ioc_mem_nhdsLE (show a - ε < a by linarith)] with b hb
    rw [exp_mul_right_half_plane_iff_angle frame_derivative_formula, exp_mul_right_half_plane_iff_angle frame_derivative_formula, ← cos_sin_periodic (b + arg v) n,
      ← cos_sin_periodic (a + arg v) n, cos_sin_positive_iff_le_pi_half h1 h2,
      cos_sin_positive_iff_le_pi_half (ψ := b + arg v - n * (2 * Real.pi)) (by linarith [hb.1]) (by linarith [hb.2])]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      linarith [hε2 h', hb.1]
    · intro h
      linarith [hb.2]
  by_cases hψ : a + arg v - n * (2 * Real.pi) ≤ Real.pi / 2
  · exact log_bound_2 _ (by linarith) le_rfl (fun h => absurd hψ (not_le.2 h))
  · push Not at hψ
    exact log_bound_2 _ (by linarith) (by linarith [Real.pi_pos]) (fun _ => le_rfl)

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.right_half_plane_rotation
