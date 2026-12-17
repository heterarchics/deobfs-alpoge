module
public import Proofs.dual_height_implication
public import Proofs.kaehler_differential_span

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain smooth_frame_approximation_height_bounds valuation_extension_kahler_2

public theorem public_main_result_valuation_independence_main_theorems_2 : single_implication_to_approximation_property := by
  intro K₀ L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g s w O T v theta_series_eq hch scaled_transcendence_basis hvc cut
  classical
  have h_val_psi_iff : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => (cut x).symm
  obtain ⟨hfin, homogeneous_poly_norm_bound_variety_ideal_tools⟩ := K₀.error_term_basic_properties L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_snd_eq_zero : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : dual_algebraic_closure_Q), (S : Set F) ⊆ K₁ ∧
      algebraMap dual_algebraic_closure_Q F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → kaehler_differential_spanned v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* dual_algebraic_closure_Q := algebraMap L₁ dual_algebraic_closure_Q
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, cubic_diophantine_bound_for_helper_fn⟩ := homogeneous_poly_norm_bound_variety_ideal_tools L₁ b a' hab
    obtain ⟨ψ', h_psi_prop_2, diophantine_bound_2, hrange⟩ := cubic_diophantine_bound_for_helper_fn K' hK'
    obtain ⟨w', hw'⟩ := pos_def_implies_exists_K s a'
    letI : Algebra L L₁ := b.toAlgebra
    have h_covering_5 : compatible_valuations w w' := compatible_height_one_primes_in_number_field_extension hab theta_series_eq hw'
    have nat_abs_bound : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, diophantine_bound_2]
    have h_minimal_norm_2 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, h_psi_prop_2.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, h_intro_var_37, fraction_surj⟩ := formally_smooth_valuation.formally_smooth_dual_instance L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' h_covering_5
      (fun x => by rw [Valuation.comap_apply, nat_abs_bound]; exact h_val_psi_iff x)
      (fun c => by rw [Valuation.comap_apply, h_minimal_norm_2]; exact hw' c)
    rw [Valuation.comap_apply, h_minimal_norm_2] at hr1
    simp only [Valuation.comap_apply, h_minimal_norm_2] at h_intro_var_37
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := h_intro_var_37 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [h_minimal_norm_2, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | quadratic_form_real_part_nonnegativity
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n quadratic_form_real_part_nonnegativity] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ kaehler_differential_spanned v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, diophantine_bound_2]
        exact ⟨(h_val_psi_iff o).2 ho, kaehler_differential_transfer_algebra nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hch (fun z hz => (h_val_psi_iff z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, h_psi_prop_2.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), kaehler_differential_algebraMap_spanned v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have h_range_eq : Set.range a' = (L₁ : Set dual_algebraic_closure_Q) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, h_range_eq]
      exact hS
    · rw [← RingHom.comp_apply, h_psi_prop_2.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact h_intro_var_37 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz⟩ := fraction_surj y hx1
      simp only [Valuation.comap_apply] at hvt
      have height_of_finite_family_nonneg : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have log_height_division_bound : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz, map_mul, mul_inv_cancel_right₀ height_of_finite_family_nonneg]
      rw [log_height_division_bound]
      exact (hA z hz).2.mul ((hA t ht).2.inv_2 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨⟨hvc, fun S => ?_⟩, ⟨((K₀.dual_ring_homomorphism_compatibility_statement L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g 1 T).1).1 scaled_transcendence_basis, fun i => (h_val_psi_iff _).2 (hch.mem i),
    fun f hf => ?_⟩⟩
  · obtain ⟨K₁, π, hS, hπ, pi_ne_zero_2, h_level_bound_2, h_intro_var_37, -⟩ := h_snd_eq_zero S
    exact ⟨K₁, π, hS, hπ, pi_ne_zero_2, h_level_bound_2, h_intro_var_37⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := h_snd_eq_zero {f}
    exact hfr f (hS (by simp)) hf

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
