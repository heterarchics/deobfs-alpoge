import Proofs.subalgebra_extension_existence

noncomputable section

open NumberField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

theorem main_result_67 : theorem_chain_2 := by
  intro h_iterated_exp_prop h_intro_31 F E _ _ _ _ g m A v w ι μ η hg hm hr_intro frame_derivative_formula hdisc intertwining_structured_decomposition_partition_3 hint
  obtain ⟨Ψ, J, y, z, h_extra_95, hchain, complex_sign_to_zmod2, h_lift_preserves_pair⟩ := h_iterated_exp_prop F E g A w.1 ι μ hg hr_intro hdisc
  obtain ⟨B, O, hB, h_subset_13, hnorm, homogeneous_poly_deriv_at_zero, nonvanishing_log_representation⟩ := h_intro_31 E w
  obtain ⟨-, -, -, -, hy_witness, h_witness_141, hint'⟩ := h_lift_preserves_pair
  have h_choose_7 : y ∈ B := (hB y).2 ⟨1, hy_witness⟩
  have h_indexed_eq : z ∈ B := (hB z).2 ⟨1, h_witness_141⟩
  have filter_le_atTop_delta_kernel_encoding : Algebra.adjoin E {y} ≤ B := Algebra.adjoin_le (by simpa using h_choose_7)
  have adjoin_le_b : Algebra.adjoin E {y, z} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact h_choose_7
    · exact h_indexed_eq)
  have h_multi_eq : ∀ a : A, ι a ∈ B := by
    intro a
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι a) (Algebra.subset_adjoin ⟨a, rfl⟩)
    refine hnorm (ι a) ?_ ⟨c, filter_le_atTop_delta_kernel_encoding hc, hc0, adjoin_le_b hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion filter_le_atTop_delta_kernel_encoding).toRingHom (RingHom.id _) rfl hi
  have h_filter_map : ∀ a : F, Ψ (algebraMap F F⸨X⸩ a) = HahnSeries.C (algebraMap F E a) := by
    intro a
    have h1 := h_extra_95 ⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩
    have h2 : (⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩ : A) = algebraMap F A a := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have hahn_series_coeff : ∀ (e : E) (n : ℤ), (HahnSeries.C e : E⸨X⸩).coeff n = if n = 0 then e else 0 := by
    intro e n
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have h_comap_bound : ∀ a, algebraMap F F⸨X⸩ a ∈ O.comap Ψ ↔ v a ≤ 1 := by
    intro a
    rw [ValuationSubring.mem_comap, h_filter_map, ← frame_derivative_formula a]
    have hCB : (HahnSeries.C (algebraMap F E a) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E a), fun n => ?_⟩
      simp only [Set.mem_ofPred_eq, hahn_series_coeff]
      split_ifs
      · exact le_rfl
      · simp
    rw [h_subset_13 _ hCB]
    constructor
    · intro h
      simpa [hahn_series_coeff] using h 0
    · intro h n
      simp only [Set.mem_ofPred_eq, hahn_series_coeff]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) h_comap_bound
  have h_psi_in_closure : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro a ha
      show Ψ a ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show a = ((⟨a, ha⟩ : A) : F⸨X⸩) from rfl, h_extra_95]
      exact Subfield.subset_closure (h_multi_eq _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have h_ratio_in_o_2 : Ψ q * J ∈ O := by
    have h := nonvanishing_log_representation (Ψ u) (h_psi_in_closure u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
  have h_span_eq_2 : ∀ x ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1),
      Ψ x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, h_extra_95]
      exact homogeneous_poly_deriv_at_zero _ (h_multi_eq _)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact B.add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, h_extra_95]
      exact B.mul_mem (h_multi_eq a) hx
  have theta_in_nonunits : Ψ η * J ^ m ∈ B := h_span_eq_2 η intertwining_structured_decomposition_partition_3.2
  have h_prime_ideal : Ψ η * J ^ m ∈ O := by
    by_cases zero_character_bounded_denominator : q = 0
    · have h0 : (O.comap Ψ).valuation η = 0 := by
        apply le_antisymm _ zero_le
        simpa [zero_character_bounded_denominator, zero_pow hm.ne'] using hle
      rw [Valuation.zero_iff] at h0
      simp [h0]
    · have h_val_pos : (O.comap Ψ).valuation q ^ m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 zero_character_bounded_denominator)
      have gauss_valuation_on_polynomials : η / q ^ m ∈ O.comap Ψ := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
        exact (div_le_one₀ (zero_lt_iff.2 h_val_pos)).2 hle
      rw [ValuationSubring.mem_comap] at gauss_valuation_on_polynomials
      have psi_eval_product : Ψ q ≠ 0 := (map_ne_zero Ψ).2 zero_character_bounded_denominator
      have heq : Ψ η * J ^ m = Ψ (η / q ^ m) * (Ψ q * J) ^ m := by
        rw [map_div₀, map_pow, mul_pow]
        field_simp
      rw [heq]
      exact mul_mem gauss_valuation_on_polynomials (pow_mem h_ratio_in_o_2 m)
  have hW := (h_subset_13 _ theta_in_nonunits).1 h_prime_ideal 0
  rw [(complex_sign_to_zmod2 m η intertwining_structured_decomposition_partition_3.1).2] at hW
  exact hW

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
