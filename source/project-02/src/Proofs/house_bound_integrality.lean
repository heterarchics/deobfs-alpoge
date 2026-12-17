import Proofs.minkowski_house_bound_2

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_neg_eq_algebraic_number_theory_minkowski (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem house_sub_triangle (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← house_neg_eq_algebraic_number_theory_minkowski z]
  exact house_add_le x (-z)

private theorem integral_trace_condition_identity : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem lattice_membership_add {x z : F} (hx : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) x)
    (hz : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) z) : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem integrality_sub {x z : F} (hx : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) x)
    (hz : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) z) : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem integrality_smul {x : F} (hx : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def integral_span_ideal (y : F) : Ideal (𝓞 F) where
  carrier := {t | integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact lattice_membership_add ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact integral_trace_condition_identity
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact integrality_smul ht c

theorem house_bound_implies_ideal_approximation_algebraic_number_theory_minkowski_2 : house_bound_implies_ideal_approximation_algebraic_number_theory_minkowski_3 := by
  intro ideal_restriction_norm_bound F _ _ g R ε hR hε radius_bound
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ h_complexity_nn, integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) h_complexity_nn ∧ house ((s₀ : F) * g - h_complexity_nn) ≤ ε
  · obtain ⟨s₀, hs₀, h_witness_12, h_complexity_nn, h_nonneg_16, h_hex_last⟩ := hex
    have s_ne_zero_2 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨h_complexity_nn / s₀, integral_span_ideal (h_complexity_nn / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ integral_span_ideal (h_complexity_nn / (s₀ : F)) := by
        change integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (h_complexity_nn / s₀))
        rwa [mul_div_cancel₀ _ s_ne_zero_2]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s h_rs_bound ⟨η, hη, h_eta_witness⟩
      have v_le_bound_expr : (s : F) * h_complexity_nn = (s₀ : F) * η := by
        by_contra kernel_nonzero
        have hd : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((s : F) * h_complexity_nn - (s₀ : F) * η) :=
          integrality_sub (integrality_smul h_nonneg_16 s) (integrality_smul hη s₀)
        have hrw : (s : F) * h_complexity_nn - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - h_complexity_nn) := by ring
        have h_j_bound_5 : house ((s : F) * h_complexity_nn - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - h_complexity_nn)) := house_sub_triangle _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - h_complexity_nn) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul h_witness_12 h_eta_witness (house_nonneg _) hR)
                  (mul_le_mul h_rs_bound h_hex_last (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have h_det_norm_lower_bound := ideal_restriction_norm_bound F _ hd (sub_ne_zero.mpr kernel_nonzero)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (h_complexity_nn / s₀) = η := by
        rw [mul_div_assoc', v_le_bound_expr, mul_div_cancel_left₀ _ s_ne_zero_2]
      refine ⟨?_, ?_⟩
      · change integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((s : F) * (h_complexity_nn / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact h_eta_witness
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact integral_trace_condition_identity
    · rintro s h_rs_bound ⟨η, hη, h_eta_witness⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, h_rs_bound, η, hη, h_eta_witness⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end bounded_height_framework.algebraic_number_theory_minkowski
