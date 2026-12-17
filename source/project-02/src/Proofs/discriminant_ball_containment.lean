module

public import Proofs.norm_height_bound_steps

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_monomial_system (discr_log_bound_height_bound_monomial_system)
open Fintype (card)

private theorem unit_lower_bound (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [discr_log_bound_height_bound_monomial_system] using Real.log_nonneg h

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {q : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g q)
    (hg : g ≤ g') : bounded_height_number_field_structure g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem holds_at_explicit_bound {σ : Type} (q : MvPolynomial σ ℤ) :
    bounded_height_number_field_structure (q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) q :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le⟩

private theorem monotone_ball_containment_transcendence_2 {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι}
    {β : φ → ι} {k k' : ℕ} (h : p_adic_independence_condition_linear_recurrence_and_polynomial_bounds I z β k) (hk : k ≤ k') : p_adic_independence_condition_linear_recurrence_and_polynomial_bounds I z β k' := by
  intro p _ hp x₀ hx₀ hβ
  obtain ⟨R, hR, kernel_nonzero, heq⟩ := h p (hk.trans_lt hp) x₀ hx₀ hβ
  refine ⟨R, fun f => ?_, kernel_nonzero, heq⟩
  have hle : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k' :=
    restrictSupport_mono _ fun a (ha : _ ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
  exact hle (hR f)

theorem module_holds_ball_containment_transcendence : final_conclusion_ball_containment_transcendence := by
  intro _ G hG h_intro_var_48 ι ζ φ _ _ _ I z β k hk d δ hδ C
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  have hsize : ∀ q ∈ S, q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs ≤
      S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs :=
    fun q hq => Finset.le_sup
      (f := fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) hq
  set g := card ι + card ζ + card φ + k + d + ⌈C / δ⌉₊ + 1 +
    S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have g_plus_two_le_error : C ≤ g * g * δ := by
    have h1 : C / δ ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C / δ⌉₊ ≤ g))
    calc C = C / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ g * δ := by gcongr
      _ ≤ g * g * δ := by gcongr; nlinarith
  have h_min_spec : (0 : ℝ) < G g := by
    exact_mod_cast (pow_pos (by omega) _).trans_le (hG.2 g)
  have hρ : (0 : ℝ) < g * δ / G g := by positivity
  refine ⟨g * δ / G g, hρ, fun F _ _ hd J t a b hD hI hh hβ hw frame_derivative_formula => ?_⟩
  have left_kernel_of_one_minus_eps : 0 ≤ J := (pos_of_mul_pos_right ((unit_lower_bound F).trans hD |>.trans_lt' one_pos) hρ.le).le
  have h_deformation : Ideal.span (S : Set (MvPolynomial ι ℤ)) = I := hS
  have h_approx_bound_16 : ∀ l, ht (t l) ≤ g * (g * δ * J) := fun l =>
    (hh l).trans (by nlinarith [mul_le_mul_of_nonneg_right g_plus_two_le_error left_kernel_of_one_minus_eps])
  have key := h_intro_var_48 ι ζ φ S z β g (by omega)
    (fun q hq => poly_degree_monotone_algebraic_independence_bounding (holds_at_explicit_bound q) ((hsize q hq).trans (by omega)))
    (h_deformation ▸ monotone_ball_containment_transcendence_2 hk (by omega)) F (by rw [hd]; omega) (g * δ * J) t a b
    (by rw [mul_comm (G g : ℝ), ← le_div_iff₀ h_min_spec]; convert hD using 1; ring)
    (fun q hq => hI q (h_deformation ▸ Ideal.subset_span hq)) (fun f i => h_approx_bound_16 _)
    (fun f => ⟨hβ f, h_approx_bound_16 _⟩) hw (fun v i => ?_)
  · rw [mul_assoc] at key
    exact lt_of_mul_lt_mul_left key (by positivity)
  · rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero, mul_zero]
      positivity
    · have := (Real.log_le_iff_le_exp hpos).2 (frame_derivative_formula v i)
      calc (G g : ℝ) * Real.log (v (t (z (a v) i))) ≤ G g * (g * δ / G g * J) := by gcongr
        _ = g * δ * J := by field_simp

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
