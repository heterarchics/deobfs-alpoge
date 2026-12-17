module
public import Proofs.frame_coefficient_extraction
public import Proofs.factorial_scaled_frame_membership
public import Proofs.schneider_lakserman_estimate

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace frame_indexing_data

variable {S : frame_indexing_data F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {f : Fin m → K}

theorem schneider_lakserman_main_estimate (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D)
    (homogeneous_submodule_as_span : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.closure_system_sublattice E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.closure_system_sublattice E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) {s : K} (hs : s ∈ E)
    (h : ∀ c ∈ S.spectrum_to_set l, ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D,
      l.valuation F ((S.frame c).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k f γ i s) ≤ 1) :
    ((n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1)) • s ∈ S.valuation_ideal_span E k l := by
  set U : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with hU
  have hfE : ∀ a, f a ∈ E := fun a => homogeneous_submodule_as_span ▸ Submodule.subset_span ⟨a, rfl⟩
  have n0_ne_zero : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
  have h_val_le_one_2 : l.valuation F (N₀ : F) ≤ 1 := by simpa using l.valuation_le_one (N₀ : 𝓞 F)
  have key : ∀ t : ℕ, r ^ (t + 1) • U • s ∈ S.valuation_ideal_span E k l → r ^ t • U • s ∈ S.valuation_ideal_span E k l := by
    intro t h1
    rw [show r ^ t • U • s = r⁻¹ • r ^ (t + 1) • U • s by
      rw [smul_smul r⁻¹, pow_succ', inv_mul_cancel_left₀ hr0]]
    obtain ⟨fourier_parity, hint⟩ := local_integrality_iff.1 h1
    obtain ⟨x, hx, hxs⟩ := bounded_coefficient_representation_schneider_lakserman_estimate homogeneous_submodule_as_span hf hN h1
    refine local_integrality_iff.2 ⟨E.smul_mem _ fourier_parity, fun c hc => ?_⟩
    have hu := hint c hc
    rw [map_smul]
    refine Frame.frame_valuation_membership_criterion hu hr0 hr.le (hE.degree_le c) fun j hj => ?_
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (hj.trans_le (hE.degree_le c))
    have hw : (S.frame c).frame_condition_D D ((S.frame c).triv k s) := hE.isBounded c s hs
    have hg : ∀ a, (S.frame c).frame_condition_D D ((S.frame c).triv k (f a)) := fun a => hE.isBounded c _ (hfE a)
    have e1 : (S.frame c).triv k (r ^ (t + 1) • U • s) = (r ^ (t + 1) * U) • (S.frame c).triv k s := by
      rw [map_smul, map_smul, smul_smul]
    have hX : (S.frame c).triv k (∑ a, x a • f a) = (N₀ : F) • (S.frame c).triv k (r ^ (t + 1) • U • s) := by
      rw [← hxs, map_smul]
    have x_le_shift : (S.frame c).is_integral_over_adjoin ((S.frame c).triv k (∑ a, x a • f a)) := by
      rw [hX]; exact IsIntegral.smul _ (Frame.integral_extension_element_satisfies_bounded_holomorphic hu)
    have house_pow_le_pow_house : (S.frame c).triv k (r ^ (t + 1) • U • s) ^ (j + 1) = (((N₀ : F) ^ j)⁻¹ * (r ^ (t + 1) * U)) •
        ((S.frame c).triv k s * (S.frame c).triv k (∑ a, x a • f a) ^ j) := by
      rw [hX, e1]
      simp only [_root_.smul_pow, mul_smul_comm, smul_smul, ← pow_succ']
      congr 1
      field_simp
      ring
    rw [house_pow_le_pow_house, Frame.poly_map_smul (IsIntegral.mul hw.1 (IsIntegral.pow x_le_shift j)), smul_smul]
    intro i
    rw [Polynomial.coeff_smul, smul_eq_mul]
    have hfac : ((j + q + 1).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hc' : (((j + q + 1).factorial : F) * r ^ (j + q + 1))⁻¹ * (((N₀ : F) ^ j)⁻¹ * (r ^ (t + 1) * U)) =
        r ^ t * (N₀ : F) ^ q := by
      rw [hU, show j + q + 1 - 1 = j + q by omega]
      field_simp
      ring
    rw [hc', map_mul, map_mul, map_pow, map_pow]
    refine mul_le_one' (mul_le_one' (pow_le_one' hr.le _) (pow_le_one' h_val_le_one_2 _)) ?_
    obtain ⟨γ, hγ, h_deg⟩ := Frame.frame_coeff_expansion (fun a => (hg a).1) hw.1 x j i
    rw [h_deg]
    refine Valuation.map_sum_le _ fun τ _ => ?_
    rw [map_mul, map_prod]
    refine mul_le_one' (Finset.prod_le_one fun b _ => hx _) ?_
    by_cases hi : i ≤ (j + q + 1) * D
    · exact h c hc (γ τ) (by rw [hγ τ]; omega) i hi
    · rw [Frame.frame_map_vanishes_beyond_degree (n := j + q + 1) hg hw (by rw [hγ τ]; omega) (not_le.1 hi), map_zero]
      exact zero_le
  obtain ⟨t, ht⟩ := valuation_power_membership_schneider_lakserman_estimate homogeneous_submodule_as_span hf hr (E.smul_mem U hs)
  induction t with
  | zero => simpa using ht
  | succ t ih => exact ih (key t ht)

end frame_indexing_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
