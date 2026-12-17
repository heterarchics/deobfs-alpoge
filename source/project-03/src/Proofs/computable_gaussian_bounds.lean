module
public import Proofs.gaussian_theta_degree_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

private lemma Cone.bounded_size_condition.mono' {𝒞 : Cone} {s N : ℕ} (h : 𝒞.bounded_size_condition s) (hsN : s ≤ N) :
    𝒞.bounded_size_condition N := by
  have morphism_evaluation_at_points : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨coeff_invert_map, q, h_deformation, hcard, h_subspace_bound, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_separation_5⟩ := h
  refine ⟨coeff_invert_map, q, h_deformation, hcard.trans hsN,
    fun G hG => ⟨(h_subspace_bound G hG).1.trans hsN, fun a => ((h_subspace_bound G hG).2 a).trans morphism_evaluation_at_points⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans morphism_evaluation_at_points⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans morphism_evaluation_at_points⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans morphism_evaluation_at_points⟩,
    fun α i => ⟨(h_separation_5 α i).1.trans hsN, fun a => ((h_separation_5 α i).2 a).trans morphism_evaluation_at_points⟩⟩

private lemma nat_real_cast_identity (g : ℕ) (hg : 2 ≤ g) :
    ((g * dimension_formula_g g - 2 : ℕ) : ℝ) = (g : ℝ) * dimension_formula_g g - 2 := by
  have h2 : 2 ≤ g * dimension_formula_g g := by
    have : 1 ≤ dimension_formula_g g := by unfold dimension_formula_g; omega
    nlinarith
  push_cast [h2]
  ring

private lemma dimension_formula_computable : Computable dimension_formula_g := by
  have h : Primrec (fun g : ℕ => g * (g + 1) / 2 + 1 + 2 * (g + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id Primrec.succ) (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
  exact h.to_comp

private def mk_size_bound_instance (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ) (g M d : ℕ) : ℕ :=
  s g M + g + (g * dimension_formula_g g - 2) + b g M + p₀ g M (F (s g M) * d)

private lemma each_nat_leq_sum (A B E P Q : ℕ) :
    A ≤ A + B + E + P + Q ∧ B ≤ A + B + E + P + Q ∧ E ≤ A + B + E + P + Q ∧
      P ≤ A + B + E + P + Q ∧ Q ≤ A + B + E + P + Q := by
  omega

private lemma computable_composition_gaussian_theta_transformations {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ} {F : ℕ → ℕ}
    (hs : Computable₂ s) (hb : Computable₂ b)
    (hp₀ : Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2)) (hF : Computable F)
    {α : Type} [Primcodable α] {g M d : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hd : Computable d) :
    Computable (fun a => mk_size_bound_instance s b p₀ F (g a) (M a) (d a)) := by
  have bound_add_diophantine_approximation_bounds_7 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hsub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have hsg : Computable (fun a => s (g a) (M a)) := hs.comp hg hM
  have hD : Computable (fun a => F (s (g a) (M a)) * d a) := hmul.comp (hF.comp hsg) hd
  have hp : Computable (fun a => p₀ (g a) (M a) (F (s (g a) (M a)) * d a)) :=
    hp₀.comp (hg.pair (hM.pair hD))
  have he : Computable (fun a => g a * dimension_formula_g (g a) - 2) :=
    hsub.comp (hmul.comp hg (dimension_formula_computable.comp hg)) (Computable.const 2)
  exact bound_add_diophantine_approximation_bounds_7.comp (bound_add_diophantine_approximation_bounds_7.comp (bound_add_diophantine_approximation_bounds_7.comp (bound_add_diophantine_approximation_bounds_7.comp hsg hg) he) (hb.comp hg hM)) hp

theorem main_result_119 : conjecture_f := by
  rintro ⟨M₀, s, b, p₀, h_continuous_bound, hs, hb, hp₀, hθ⟩ ⟨algebraic_height_bounds_3, hCs, hS⟩ ⟨F, hF, hA⟩ hR
  refine ⟨M₀, fun g n M d => d * algebraic_height_bounds_3 (mk_size_bound_instance s b p₀ F g M d) (F (s g M) * d) n, h_continuous_bound, ?_, ?_⟩
  · have hg : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := Computable.fst
    have hn : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    have hM : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hd : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
    have hN := computable_composition_gaussian_theta_transformations hs hb hp₀ hF hg hM hd
    have hD : Computable (fun x : ℕ × ℕ × ℕ × ℕ => F (s x.1 x.2.2.1) * x.2.2.2) :=
      hmul.comp (hF.comp (hs.comp hg hM)) hd
    exact hmul.comp hd (hCs.comp (hN.pair (hD.pair hn)))
  intro g hg
  obtain ⟨hpos, sum_in_module⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, height_product_bound, hsize, h_witness_15⟩ := sum_in_module M hM hdvd
  have hg0 : 0 < g := by omega
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨decomp_result, h_second_component, value, c, hc, complex_sign_to_zmod2⟩ := height_product_bound.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_sign_zmod2_2⟩ := complex_sign_to_zmod2 τ hτ
  have h_extra_43 : ∃ f, extended_frame_determinant M τ f ≠ 0 := by
    refine ⟨h_second_component f₀, fun h => hf₀ ?_⟩
    rw [h_sign_zmod2_2 f₀, h, mul_zero]
  have hy' : proportional_to_embedding (i.comp (algebraMap L L')) (theta_series_zero_linear_term M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', theta_equiv, phi_equiv_frame, y'', κ, hi'', total_coeff_degree, hκ, hy0, hrel, hΔ, hW⟩ :=
    hA 𝒞 g M (s g M) height_product_bound hsize τ hτ h_extra_43 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨h_decomposed, mul_le_scaled_5⟩ := hw
  have ne_zero_2 : h_decomposed ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := h_extra_43
    exact hf (by rw [mul_le_scaled_5]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.cone_combined_map (y ∘ theta_equiv) y'') (𝒞.W f) with hw₁
  have h_normalized_height_eq : normalized_log_height_gaussian_theta_transformations_3 L w₁ = normalized_log_height_gaussian_theta_transformations_3 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i phi_equiv_frame w₁ w (κ * h_decomposed) hi'' (mul_ne_zero hκ ne_zero_2) ?_
    intro f
    rw [hw₁, hW f, mul_le_scaled_5]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have finrank_pos_6 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have h_aux_3 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have h_deriv_degree_le : finrank ℚ L'' ≤ F (s g M) * d := by
    rw [h_aux_3, mul_comm (F (s g M))]
    exact Nat.mul_le_mul_left _ total_coeff_degree
  have height_of_finite_family_nonneg : y ∘ theta_equiv ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (theta_equiv.symm a)
    simpa using this
  obtain ⟨h1, h2, h3, h4, h5⟩ := each_nat_leq_sum (s g M) g (g * dimension_formula_g g - 2) (b g M)
    (p₀ g M (F (s g M) * d))
  have hB := hS 𝒞 g (g * dimension_formula_g g - 2) (b g M) (mk_size_bound_instance s b p₀ F g M d) (p₀ g M)
    (hsize.mono' h1) hg0 h2 h3 h4 h_witness_15 (F (s g M) * d) n h5 L L'' h_deriv_degree_le (y ∘ theta_equiv) y'' hrel hΔ height_of_finite_family_nonneg
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (algebraic_height_bounds_3 (mk_size_bound_instance s b p₀ F g M d) (F (s g M) * d) n : ℝ) with hK
  have normalized_log_height : normalized_log_height_gaussian_theta_transformations_3 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * normalized_log_height_gaussian_theta_transformations_3 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_finrank_pos_8 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [normalized_log_height, h_aux_3]
    push_cast
    field_simp
  rw [← h_normalized_height_eq, key]
  change _ ≤ _ + ((d * algebraic_height_bounds_3 (mk_size_bound_instance s b p₀ F g M d) (F (s g M) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB finrank_pos_6.le
  have exp_nilpotent_intertiner : (d : ℝ) * ((((g * dimension_formula_g g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * dimension_formula_g g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [exp_nilpotent_intertiner, nat_real_cast_identity g hg] at hB'
  linarith

end bounded_height_framework.gaussian_theta_transformations
