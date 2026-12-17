import Proofs.integral_closure_transcendence

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V valuation_structure_existence
open scoped Classical

theorem generate_property_implies_good_prime (h : has_generate_property) : existence_of_good_prime := by
  intro K L _ _ _ _ _ _ W hW m Q d hQ hg hd
  obtain ⟨C, hC⟩ := existence_of_witness_for_nonzero_derivation hd
  obtain ⟨_, ν, hν⟩ := mono_submodule_stabilizes h hW hQ hg
  obtain ⟨_, ν, hν, ht⟩ := strengthen_existence_with h hW ν hν
  obtain ⟨f, η, H⟩ := construct_main_structure h hW hd hC ν hν ht
  obtain ⟨e, ind, sp, red, he⟩ := h.lattice K L W hW f H.sqrt_eight_lambda_eta (bounded_element_submodule (2 • (monomial_weight K f)⁻)) inferInstance
  have H' : ∀ b : Bool, existence_data_structure W Q d C (if b then f⁻¹ else f) (if b then η * f ^ 2 else η) := by
    rintro (_ | _)
    exacts [H, H.one_inv_x h hW hd hC]
  choose s hs block_to_move_alt using fun b => (H' b).rational_function h hW hd hC
  let Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m := ⟨_, fun i => η * e i, f, η, s⟩
  have h0 : ∀ y, span_over_subring W.toSubring Δ.e y ↔ y ∈ bounded_element_submodule (16 • (C + ∑ j, scaled_y0 (Q j))) ∧ ∀ V ∈ relevant_valuations_set W f, y / η ∈ V.V := by
    intro y
    obtain ⟨y, rfl⟩ : ∃ x, y = η * x := ⟨y / η, (mul_div_cancel₀ _ H.ne).symm⟩
    rw [H.mem_R_iff_zero, mul_div_cancel_left₀ _ H.ne, ← he]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    simp only [Δ, ← mul_smul_comm, ← Finset.mul_sum, mul_right_inj' H.ne]
  have h1 : ∀ b y, span_over_subring W.toSubring Δ.e y ↔ y ∈ bounded_element_submodule (16 • (C + ∑ j, scaled_y0 (Q j))) ∧
      ∀ V ∈ relevant_valuations_set W (Δ.φ b), y / Δ.u b ∈ V.V := by
    rintro (_ | _) y
    · exact h0 y
    · rw [h0]
      change _ ↔ _ ∧ ∀ V ∈ relevant_valuations_set W f⁻¹, y / (η * f ^ 2) ∈ V.V
      rw [(h.closure K L W hW f H.sqrt_eight_lambda_eta).2.2.1]
      refine and_congr_right fun _ => forall₂_congr fun V hV => ?_
      simp only [← V.V.valuation_le_one_iff, map_div₀, map_mul, map_pow, valuation_eq_one_of_integral_unit hV, one_pow, mul_one]
  have ring : ∀ b, Δ.ring W.toSubring b = integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b) := fun b => (H' b).ring_eq_localization h hW (h1 b)
  have int : ∀ b i, Δ.e i / Δ.u b ∈ integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b) := fun b i => (ring b).le (mem_gen_of_mem_set ⟨i, rfl⟩)
  have partial_diag_product : ∀ i, Δ.e i / Δ.η = e i := fun i => mul_div_cancel_left₀ _ H.ne
  refine ⟨Δ, H.sqrt_eight_lambda_eta, ind.map' (LinearMap.mulLeft K η) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ H.ne)),
    fun C' hC' => ?_, fun b => ⟨(h1 b _).2 ⟨?_, fun V _ => ?_⟩, (ring b).ge (gen_le _ _ (mem_gen_of_mem_set rfl))⟩, int,
    fun b => normal_form h hW (H' b).sqrt_eight_lambda_eta (ring b), fun b c hc => ?_, fun b => ?_, fun b => ?_, ?_⟩
  · obtain rfl : C' = C := Finsupp.ext fun P => (hC' P).trans (hC P).symm
    change Submodule.span K (Set.range (LinearMap.mulLeft K η ∘ e)) = _
    rw [Set.range_comp, Submodule.span_image, sp]
    ext y
    exact ⟨fun ⟨x, hx, c⟩ => c ▸ (H.mem_R_iff_zero x).2 hx, fun c => ⟨y / η, (H.mem_R_iff_zero _).1
      (by rwa [mul_div_cancel₀ _ H.ne]), mul_div_cancel₀ _ H.ne⟩⟩
  · refine (mem_divisor_module_iff (H' b).ne).2 ?_
    rw [(H' b).div]
    exact nsmul_nonneg (negPart_nonneg _) 2
  · rw [div_self (a := Δ.u b) (H' b).ne]; exact one_mem _
  · obtain ⟨c₁, c₂, c₃, c₄⟩ := hs b c hc
    have c₀ : c.φ = Δ.φ b := c₁
    exact ⟨c₀, c₃, (ring b).ge (c₀ ▸ c₂.1), fun i => c₂.2.1 (c₀ ▸ int b i), c₄⟩
  · rw [ring]; exact block_to_move_alt b
  · obtain ⟨β, p, i, a, a', a'', -⟩ := (h.frame K L W hW (Δ.φ b) (H' b).sqrt_eight_lambda_eta).2.2
    exact ⟨β, p, i, fun j => (ring b).ge (a j), a', a''⟩
  · simp only [ring, partial_diag_product]
    exact global_map h hW H.sqrt_eight_lambda_eta (fun i => partial_diag_product i ▸ int false i) red

end bounded_height_framework.filter_structure_shift_lift_convexity
