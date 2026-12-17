import Proofs.covering_structure_spectral

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem main_implication_chain_spectral_sl2_analytic_6 : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic → root_function_equivalence_preservation := by
  intro _ pl n a Z₀ Z Γ₀ Γ Φ p₀ p
  have two : ∀ Γ₀' Γ', nonvanishing_det_condition a Z₀ Γ₀' → nonvanishing_det_condition a Z Γ' → equivalence_with_jacobian_condition a Γ₀' Γ' Φ → equivalence_with_jacobian_condition a Γ₀ Γ Φ := by
    rintro Γ₀' Γ' q₀ q ⟨ρ, h⟩
    have lc : IsLocallyConstant fun x => (Γ (Φ x) / Γ' (Φ x) * (Γ₀' x / Γ₀ x)) ^ (a⁻¹ : ℂ) :=
      (IsLocallyConstant.comp₂ (((pl n a Z Γ' q).2 Γ p).comp_continuous Φ.continuous) ((pl n a Z₀ Γ₀ p₀).2 Γ₀' q₀) fun u v => (u * v) ^ (a⁻¹ : ℂ) :)
    refine ⟨fun x => (Γ (Φ x) / Γ' (Φ x) * (Γ₀' x / Γ₀ x)) ^ (a⁻¹ : ℂ) * ρ x, fun x => ?_⟩
    obtain ⟨e, c₀, c, h₀, h₁, m₀, m, bound_card_product_function_space⟩ := h x
    refine ⟨?_, c₀, c, h₀, h₁, m₀, m, (lc.continuous.continuousAt.mul bound_card_product_function_space).congr (.of_forall fun y => ?_)⟩
    · have z := (p₀.2 x).1
      have z' := (q.2 (Φ x)).1
      rw [mul_pow, Complex.cpow_nat_inv_pow _ p.1.ne']
      calc _ = Γ (Φ x) / Γ' (Φ x) * (ρ x ^ a * Γ₀' x) := by field_simp
        _ = _ := by rw [e, div_mul_cancel₀ _ z']
    · simp only [Pi.mul_apply]
      ring
  refine ⟨fun b => ?_, two⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Z₀.M → ℂ, ∀ x, δ x = (to_matrix (toP (lift_2 Φ (chartAt (E n) (Φ x))) (lift_2 Φ (chartAt (E n) (Φ x)) x))).det := ⟨_, fun _ => rfl⟩
  have ms : ∀ (c : refined_local_solution_data n Z.M) x, x ∈ (lift_2 Φ c).source ↔ Φ x ∈ c.source := fun c x => by simp [lift_2]
  have nz : ∀ (c : refined_local_solution_data n Z₀.M) x, complex_differentiable_chart c → x ∈ c.source → (to_matrix (toP c (c x))).det ≠ 0 := fun c x h m z =>
    ((pl n a Z₀ Γ₀ p₀).1 c x h m).2.1 (by rw [det_power_times_gamma, z, zero_pow p.1.ne', zero_mul])
  have δ0 : ∀ x, δ x ≠ 0 := fun x => (hδ x).trans_ne (nz _ x (b _) ((ms _ x).2 (mem_chart_source _ _)))
  have key : ∀ (c : refined_local_solution_data n Z.M) x, complex_differentiable_chart (lift_2 Φ c) → x ∈ (lift_2 Φ c).source → (to_matrix (toP (lift_2 Φ c) (lift_2 Φ c x))).det = δ x * (to_matrix (toP c (c (Φ x)))).det := fun c x h m => by
    have e : (lift_2 Φ (chartAt (E n) (Φ x)) ∘ (lift_2 Φ c).symm : E n → E n) = chartAt (E n) (Φ x) ∘ c.symm := funext fun y => by simp [lift_2]
    have e' : sqrt_eight_lambda_eta (lift_2 Φ c) (lift_2 Φ (chartAt (E n) (Φ x))) (lift_2 Φ c x) = toP c (c (Φ x)) := by
      rw [toP, c.left_inv ((ms c x).1 m), sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, e]
      rfl
    rw [(((pl n a Z₀ Γ₀ p₀).1 _ x h m).2.2.1 _ (b (Φ x)) ((ms _ x).2 (mem_chart_source _ _))).1, ← hδ, e']
  refine two (fun x => Γ (Φ x) / δ x ^ a) Γ ⟨p.1, fun x => ⟨div_ne_zero (p.2 _).1 (pow_ne_zero _ (δ0 x)), _, b (Φ x), (ms _ x).2 (mem_chart_source _ _), ?_⟩⟩ p
    ⟨δ, fun x => ⟨mul_div_cancel₀ _ (pow_ne_zero _ (δ0 x)), _, _, b (Φ x), Z.c_prime_is_valid (Φ x), (ms _ x).2 (mem_chart_source _ _), mem_chart_source _ _, ?_⟩⟩
  · have h := b (Φ x)
    have ho := ((pl n a Z Γ p).1 _ (Φ x) (Z.c_prime_is_valid (Φ x)) (mem_chart_source _ _)).1
    have m := (ms _ x).2 (mem_chart_source (E n) (Φ x))
    generalize chartAt (E n) (Φ x) = c at h ho m
    have e : ∀ᶠ y in 𝓝 (lift_2 Φ c x), det_power_times_gamma a (fun x => Γ (Φ x) / δ x ^ a) (lift_2 Φ c) y = det_power_times_gamma a Γ c y :=
      mem_of_superset ((lift_2 Φ c).open_target.mem_nhds ((lift_2 Φ c).map_source m)) fun y w => by
        obtain ⟨x', m', rfl⟩ := (lift_2 Φ c).surjOn w
        have z := pow_ne_zero a (δ0 x')
        show det_power_times_gamma a _ (lift_2 Φ c) (lift_2 Φ c x') = det_power_times_gamma a Γ c (c (Φ x'))
        rw [det_power_times_gamma, det_power_times_gamma, key c x' h m', (lift_2 Φ c).left_inv m', c.left_inv ((ms c x').1 m'), mul_pow]
        field_simp
    exact (e.eventually_nhds.and ho).mono fun y w => w.2.congr_of_eventuallyEq w.1
  refine (continuousAt_const (y := (1 : ℂ))).congr (mem_of_superset ((lift_2 Φ _).open_source.mem_nhds ((ms _ x).2 (mem_chart_source (E n) (Φ x)))) fun y w => ?_)
  exact ((div_eq_one_iff_eq (nz _ y (b _) w)).2 ((mul_comm _ _).trans (key _ y (b _) w).symm)).symm
end ideal_saturation_main_theorems.spectral_sl2_analytic
