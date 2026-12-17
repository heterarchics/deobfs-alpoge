import Proofs.integral_trace_approximation
import Proofs.minkowski_lattice_bound
import Mathlib

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_neg_algebraic_number_theory_minkowski (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem house_sub_triangle (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← house_neg_algebraic_number_theory_minkowski z]
  exact house_add_le x (-z)

private theorem integral_trace_condition_identity : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem lattice_membership_add {x z : F} (hx : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) x)
    (hz : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) z) : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem integrality_sub {x z : F} (hx : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) x)
    (hz : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) z) : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem integrality_smul {x : F} (hx : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def integral_span_ideal (y : F) : Ideal (𝓞 F) where
  carrier := {t | integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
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
      ∃ h_complexity_nn, integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) h_complexity_nn ∧ house ((s₀ : F) * g - h_complexity_nn) ≤ ε
  · obtain ⟨s₀, hs₀, h_witness_5, h_complexity_nn, h_nonneg_7, h_hex_last⟩ := hex
    have s_ne_zero : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨h_complexity_nn / s₀, integral_span_ideal (h_complexity_nn / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ integral_span_ideal (h_complexity_nn / (s₀ : F)) := by
        change integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (h_complexity_nn / s₀))
        rwa [mul_div_cancel₀ _ s_ne_zero]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s h_rs_bound ⟨η, hη, h_eta_witness⟩
      have v_le_bound_expr : (s : F) * h_complexity_nn = (s₀ : F) * η := by
        by_contra kernel_nonzero
        have hd : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) ((s : F) * h_complexity_nn - (s₀ : F) * η) :=
          integrality_sub (integrality_smul h_nonneg_7 s) (integrality_smul hη s₀)
        have hrw : (s : F) * h_complexity_nn - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - h_complexity_nn) := by ring
        have h_j_bound_2 : house ((s : F) * h_complexity_nn - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - h_complexity_nn)) := house_sub_triangle _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - h_complexity_nn) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul h_witness_5 h_eta_witness (house_nonneg _) hR)
                  (mul_le_mul h_rs_bound h_hex_last (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have h_det_norm_lower_bound := ideal_restriction_norm_bound F _ hd (sub_ne_zero.mpr kernel_nonzero)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (h_complexity_nn / s₀) = η := by
        rw [mul_div_assoc', v_le_bound_expr, mul_div_cancel_left₀ _ s_ne_zero]
      refine ⟨?_, ?_⟩
      · change integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) ((s : F) * (h_complexity_nn / s₀))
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

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module nonZeroDivisors

private lemma integral_element_in_dual_fractional_ideal {F : Type} [Field F] [NumberField F] {x : F}
    (hx : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) x) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := FractionalIdeal.mem_one_iff _ |>.mp ha
  obtain ⟨m, hm⟩ := hx b
  exact ⟨m, by simpa [Algebra.traceForm_apply] using hm.symm⟩

private lemma norm_discriminant_lower_bound {F : Type} [Field F] [NumberField F] {x : F}
    (hx : integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) x) (hx0 : x ≠ 0) :
    1 ≤ |Algebra.norm ℚ x| * ((discr F).natAbs : ℚ) := by
  set 𝔡 := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have h_bound_8 : 𝔡 ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hD : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = 𝔡⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x *
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [hD, ← mul_inv_cancel₀ h_bound_8]
    gcongr
    exact FractionalIdeal.spanSingleton_le_iff_mem.mpr (integral_element_in_dual_fractional_ideal hx)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have j_squared_eq_neg_one : J ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot, eq_comm, mul_eq_zero,
      FractionalIdeal.spanSingleton_eq_zero_iff, FractionalIdeal.coeIdeal_eq_zero] at left_kernel_of_one_minus_eps
    exact left_kernel_of_one_minus_eps.elim hx0 (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  have hnorm := congrArg FractionalIdeal.absNorm left_kernel_of_one_minus_eps
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)] at hnorm
  rw [← hnorm]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
    ⟨J, mem_nonZeroDivisors_of_ne_zero j_squared_eq_neg_one⟩)

private lemma norm_le_house_power_degree {F : Type} [Field F] [NumberField F] (x : F) :
    |(Algebra.norm ℚ x : ℝ)| ≤ house x ^ finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have h := norm_norm_le_norm_mul_house_pow x σ
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  calc ‖Algebra.norm ℚ x‖ ≤ ‖σ x‖ * house x ^ (finrank ℚ F - 1) := h
    _ ≤ house x * house x ^ (finrank ℚ F - 1) := by
        gcongr
        · exact pow_nonneg (house_nonneg x) _
        · exact norm_embedding_le_house x σ
    _ = house x ^ finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem house_bound_from_embedding : house_bound_from_integral_trace_condition := by
  intro F _ _ x hx hx0
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (discr_ne_zero F)
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| * |(discr F : ℝ)| := by
    have := norm_discriminant_lower_bound hx hx0
    rw [Nat.cast_natAbs] at this
    exact_mod_cast this
  have house_pow_le_pow_house : |(discr F : ℝ)|⁻¹ ≤ house x ^ finrank ℚ F :=
    ((inv_le_iff_one_le_mul₀ hD).mpr h1).trans (norm_le_house_power_degree x)
  have hh : 0 < house x := by
    rcases (house_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow finrank_pos.ne'] at house_pow_le_pow_house
      exact absurd house_pow_le_pow_house (not_le.mpr (inv_pos.mpr hD))
  have nonvanishing_log_representation := Real.log_le_log (inv_pos.mpr hD) house_pow_le_pow_house
  rw [Real.log_inv, Real.log_pow] at nonvanishing_log_representation
  rw [← Real.exp_log hh, Real.exp_le_exp, normalized_log_discriminant_algebraic_number_theory_minkowski, ← neg_div, div_le_iff₀ hd]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski

end

namespace bounded_height_framework.algebraic_number_theory_minkowski

open Matrix Submodule
open scoped InnerProductSpace

private lemma inner_product_as_dot_product {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (g : Fin N → ℝ) :
    ⟪y, WithLp.toLp 2 g⟫_ℝ = ∑ j, y j * g j := by
  simp [PiLp.inner_apply, mul_comm]

private lemma integer_span_preserved_under_embedding {N n : ℕ} (b : Fin n → Fin N → ℤ) (k : Fin N → ℤ)
    (hk : k ∈ span ℤ (Set.range b)) :
    WithLp.toLp 2 (fun j => (k j : ℝ)) ∈
      span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))) := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hk
  have h : WithLp.toLp 2 (fun j => (((∑ i, c i • b i) j : ℤ) : ℝ)) =
      ∑ i, c i • WithLp.toLp 2 (fun j => (b i j : ℝ)) := by
    ext j
    simp [Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

private lemma kernel_vector_is_zero (hD : rational_functional_integer_representative_algebraic_number_theory_minkowski_3) (hR : real_row_space_decomposition_algebraic_number_theory_minkowski_3)
    {d N n : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) (b : Fin n → Fin N → ℤ)
    (bm_def : ∀ i, M.mulVec (b i) = 0)
    (h_in_span_2 : ∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ span ℤ (Set.range b))
    (h_ceil_bound_3 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      x ∈ span ℝ (Set.range fun i j => (b i j : ℝ)))
    (ε : ℝ)
    (H : ∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) →
      ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0)
    (y : EuclideanSpace ℝ (Fin N))
    (hy : y ∈ span ℝ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))))
    (h_matrix_identity_2 : integer_pairing_with_lattice (span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ)))) y)
    (h_j_bound_2 : ‖y‖ < ε) : y = 0 := by
  have hint : ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m := by
    intro k hk
    obtain ⟨m, hm⟩ := h_matrix_identity_2 _ (integer_span_preserved_under_embedding b k (h_in_span_2 k hk))
    exact ⟨m, by rw [← hm, inner_product_as_dot_product]⟩
  obtain ⟨ξ, hξ⟩ := hD d N M (fun j => y j) hint
  have hb : ∀ i, ∑ j, ((ξ j : ℝ) - y j) * (b i j : ℝ) = 0 := by
    intro i
    have h := hξ (b i) (bm_def i)
    simp only [sub_mul, Finset.sum_sub_distrib, h]
    push_cast
    ring
  have h_trace_zero : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      ∑ j, ((ξ j : ℝ) - y j) * x j = 0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 (h_ceil_bound_3 x hx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (t i * ·) (hb i)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨c, hc⟩ := hR d N M _ h_trace_zero
  have xi_ne_zero := H ξ c fun j => by
    rw [← hc j, sub_sub_cancel]
    exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y j)).trans h_j_bound_2.le
  have hyb : ∀ i, ⟪y, WithLp.toLp 2 (fun j => (b i j : ℝ))⟫_ℝ = 0 := by
    intro i
    rw [inner_product_as_dot_product, hξ (b i) (bm_def i)]
    have h := xi_ne_zero (b i) (bm_def i)
    simp only [dotProduct] at h
    exact_mod_cast h
  obtain ⟨s, hs⟩ := (mem_span_range_iff_exists_fun ℝ).1 hy
  have h_eval_pair : ⟪y, y⟫_ℝ = 0 := by
    nth_rewrite 2 [← hs]
    simp [inner_sum, inner_smul_right, hyb]
  exact inner_self_eq_zero.1 h_eval_pair

theorem combined_kernel_implies_integer_approximation : combined_kernel_implication := by
  intro hB hD hR d N M ε hε H x hx
  obtain ⟨n, b, hli, bm_def, h_in_span_2, h_ceil_bound_3⟩ := hB d N M
  set factorial_bound_le : Fin n → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))
    with h_b_le_e
  have h_lin_indep_2 : LinearIndependent ℝ factorial_bound_le :=
    hli.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have hρ : ∀ y ∈ span ℝ (Set.range factorial_bound_le), y ≠ 0 →
      integer_pairing_with_lattice (span ℤ (Set.range factorial_bound_le)) y → 1 ≤ (1 / ε) * ‖y‖ := by
    intro y hy hy0 h_matrix_identity_2
    rw [one_div, inv_mul_eq_div, one_le_div hε]
    by_contra hlt
    exact hy0 (kernel_vector_is_zero hD hR M b bm_def h_in_span_2 h_ceil_bound_3 ε H y hy h_matrix_identity_2 (not_le.1 hlt))
  have hmem : WithLp.toLp 2 x ∈ span ℝ (Set.range factorial_bound_le) := by
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℝ).1 (h_ceil_bound_3 x hx)
    refine (mem_span_range_iff_exists_fun ℝ).2 ⟨t, ?_⟩
    rw [← ht]
    ext j
    simp [h_b_le_e, Finset.sum_apply]
  obtain ⟨u, hu, hxu⟩ := lattice_approximation_full_span factorial_bound_le h_lin_indep_2 (1 / ε) hρ _ hmem
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hu
  have hnN : n ≤ N := by simpa using h_lin_indep_2.fintype_card_le_finrank
  refine ⟨∑ i, c i • b i, ?_, fun j => ?_⟩
  · rw [mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, bm_def i, smul_zero]
  · have hj : x j - (((∑ i, c i • b i) j : ℤ) : ℝ) = (WithLp.toLp 2 x - u) j := by
      rw [← hc]
      simp [h_b_le_e, Finset.sum_apply]
    have hsq : √(n : ℝ) ≤ N := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.pow_le_pow_left hnN 2 |>.trans' (Nat.le_self_pow two_ne_zero n)
    have n_le_n : (n : ℝ) ≤ N := by exact_mod_cast hnN
    rw [hj]
    calc |(WithLp.toLp 2 x - u) j| = ‖(WithLp.toLp 2 x - u) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.toLp 2 x - u‖ := PiLp.norm_apply_le _ j
      _ ≤ n * √n * (1 / ε) / 2 := hxu
      _ ≤ N * N * (1 / ε) / 2 := by gcongr
      _ ≤ (N : ℝ) ^ 2 / ε := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / ε := by positivity
        rw [show (N : ℝ) * N * (1 / ε) / 2 = (N : ℝ) ^ 2 / ε / 2 by ring]
        linarith

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski

open Matrix

theorem integer_matrix_decomposition {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) :
    ∃ (r : ℕ) (w : Fin r → Fin N → ℤ) (ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)),
      LinearIndependent ℝ (fun l i => ((M.mulVec (w l)) i : ℝ)) ∧
      (∀ z, M.mulVec (ρ z) = 0) ∧ (∀ k, M.mulVec k = 0 → ρ k = k) ∧
      ∀ z, ∃ a : Fin r → ℤ, z = ρ z + ∑ l, a l • w l := by
  classical
  let f : (Fin N → ℤ) →ₗ[ℤ] (Fin d → ℤ) := M.mulVecLin
  obtain ⟨r, U⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) (LinearMap.range f)
  choose w hw using fun l => LinearMap.mem_range.1 (U l).2
  let ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ) := LinearMap.id -
    Fintype.linearCombination ℤ w ∘ₗ U.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hρ : ∀ z, ρ z = z - ∑ l, U.equivFun (f.rangeRestrict z) l • w l := by
    intro z
    simp only [ρ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Fintype.linearCombination_apply]
  refine ⟨r, w, ρ, ?_, fun z => ?_, fun k hk => ?_, fun z => ⟨_, (sub_add_cancel z _).symm.trans
    (congrArg (· + _) (hρ z).symm)⟩⟩
  · have hU : LinearIndependent ℤ (fun l => ((U l : LinearMap.range f) : Fin d → ℤ)) :=
      U.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hU
    convert h using 1
    funext l i
    simp [← hw l, f]
  · have h := U.sum_equivFun (f.rangeRestrict z)
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    change f (ρ z) = 0
    rw [hρ, map_sub, map_sum]
    simp only [map_zsmul, hw]
    rw [h']
    exact sub_self _
  · have h0 : f.rangeRestrict k = 0 := Subtype.ext hk
    rw [hρ, h0]
    simp

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski

open Matrix

theorem integer_kernel_basis_exists_algebraic_number_theory_minkowski_2 : integer_kernel_basis_exists_algebraic_number_theory_minkowski_3 := by
  classical
  intro d N M
  obtain ⟨r, w, ρ, hwi, h_power_eq, -, h_frobenius_defect_eq⟩ := integer_matrix_decomposition M
  let K : Submodule ℤ (Fin N → ℤ) := LinearMap.ker M.mulVecLin
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin N)) K
  set bv : Fin n → Fin N → ℤ := fun i => (B i : Fin N → ℤ) with hbv
  have hBK : ∀ i, M.mulVec (bv i) = 0 := fun i => LinearMap.mem_ker.1 (B i).2
  have h_length_bound_3 : ∀ k : Fin N → ℤ, M.mulVec k = 0 →
      ∃ c : Fin n → ℤ, ∑ i, c i • bv i = k := by
    intro k hk
    refine ⟨B.equivFun ⟨k, LinearMap.mem_ker.2 hk⟩, ?_⟩
    have h := congrArg Subtype.val (B.sum_equivFun ⟨k, LinearMap.mem_ker.2 hk⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  refine ⟨n, bv, ?_, hBK, fun k hk => ?_, fun x hx => ?_⟩
  · have hB : LinearIndependent ℤ bv :=
      B.linearIndependent.map' K.subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hB
    convert h using 1
    funext i j
    simp
  · obtain ⟨c, hc⟩ := h_length_bound_3 k hk
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, hc⟩
  · have hunit : ∀ j, ∃ (c : Fin n → ℤ) (a : Fin r → ℤ), ∀ m,
        (((Pi.single j 1 : Fin N → ℤ) m : ℤ) : ℝ) =
          ∑ i, (c i : ℝ) * (bv i m : ℝ) + ∑ l, (a l : ℝ) * (w l m : ℝ) := by
      intro j
      obtain ⟨a, ha⟩ := h_frobenius_defect_eq (Pi.single j 1)
      obtain ⟨c, hc⟩ := h_length_bound_3 _ (h_power_eq (Pi.single j 1))
      refine ⟨c, a, fun m => ?_⟩
      have h := congrFun ha m
      rw [← hc] at h
      rw [h]
      simp [Finset.sum_apply]
    choose c a hca using hunit
    set α : Fin n → ℝ := fun i => ∑ j, x j * c j i with hα
    set β : Fin r → ℝ := fun l => ∑ j, x j * a j l with h_degree_bound_16
    have hx' : ∀ m, x m = ∑ i, α i * (bv i m : ℝ) + ∑ l, β l * (w l m : ℝ) := by
      intro m
      calc x m = ∑ j, x j * (((Pi.single j 1 : Fin N → ℤ) m : ℤ) : ℝ) := by
            simp [Pi.single_apply]
        _ = ∑ j, x j * (∑ i, (c j i : ℝ) * (bv i m : ℝ) + ∑ l, (a j l : ℝ) * (w l m : ℝ)) := by
            simp_rw [hca]
        _ = ∑ i, α i * (bv i m : ℝ) + ∑ l, β l * (w l m : ℝ) := by
            simp only [hα, h_degree_bound_16, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> rw [Finset.sum_comm] <;>
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hβ : β = 0 := by
      have h0 : ∑ l, β l • (fun p => ((M.mulVec (w l)) p : ℝ)) = 0 := by
        funext p
        have d_pow_d_pos : ∀ i, ∑ m, (M p m : ℝ) * (bv i m : ℝ) = 0 := by
          intro i
          have h := congrFun (hBK i) p
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
          exact_mod_cast h
        have hxp := hx p
        simp_rw [hx', mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hxp
        rw [Finset.sum_comm] at hxp
        have h1 : ∑ i, ∑ m, (M p m : ℝ) * (α i * (bv i m : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← mul_zero (α i), ← d_pow_d_pos i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, zero_add, Finset.sum_comm] at hxp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
          dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        rw [← hxp]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      exact funext (Fintype.linearIndependent_iff.1 hwi β h0)
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨α, ?_⟩
    funext m
    rw [hx' m, hβ]
    simp [Finset.sum_apply]

end bounded_height_framework.algebraic_number_theory_minkowski
