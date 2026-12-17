import Proofs.algebraic_integer_height_bound

noncomputable section

open NumberField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle differential_operator_structure

private theorem algebraMap_polynomial_coeff {E : Type} [Field E] (e : E) (k : ℤ) :
    (algebraMap E E⸨X⸩ e).coeff k = if k = 0 then e else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    Algebra.algebraMap_self_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem main_implication_chain_1_result : main_implication_chain_finite_place := by
  intro h_iterated_exp_prop h_intro_31 hInv option_ext_witt_vector F E _ _ _ _ g n m A χ v w ι μ η hg hm hr_intro frame_derivative_formula hdisc intertwining_structured_decomposition_partition_3 hint
  obtain ⟨ball_weighted_finsupp, y, a, N, intertwining_witness, hy_witness, a_not_mem_w, h_eval_lift_zero⟩ := option_ext_witt_vector F E g n m A χ w.1 ι μ η hdisc intertwining_structured_decomposition_partition_3
  obtain ⟨Ψ, J, y₀, z₀, h_extra_95, hchain, complex_sign_to_zmod2, h_lift_preserves_pair⟩ := h_iterated_exp_prop F E g A w.1 ι μ hg hr_intro ball_weighted_finsupp
  obtain ⟨B, O, hB, h_subset_13, hnorm, homogeneous_poly_deriv_at_zero, nonvanishing_log_representation⟩ := h_intro_31 E w
  obtain ⟨-, -, -, -, hint_prime, h_obtained_component_2, hint'⟩ := h_lift_preserves_pair
  have h_choose_7 : y₀ ∈ B := (hB y₀).2 ⟨1, hint_prime⟩
  have h_indexed_eq : z₀ ∈ B := (hB z₀).2 ⟨1, h_obtained_component_2⟩
  have filter_le_atTop_delta_kernel_encoding : Algebra.adjoin E {y₀} ≤ B := Algebra.adjoin_le (by simpa using h_choose_7)
  have adjoin_le_b : Algebra.adjoin E {y₀, z₀} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact h_choose_7
    · exact h_indexed_eq)
  have h_multi_eq : ∀ b : A, ι b ∈ B := by
    intro b
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι b) (Algebra.subset_adjoin ⟨b, rfl⟩)
    refine hnorm (ι b) ?_ ⟨c, filter_le_atTop_delta_kernel_encoding hc, hc0, adjoin_le_b hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion filter_le_atTop_delta_kernel_encoding).toRingHom (RingHom.id _) rfl hi
  have hadj : Algebra.adjoin E (Set.range ι) ≤ B := Algebra.adjoin_le (by
    rintro _ ⟨b, rfl⟩
    exact h_multi_eq b)
  let S : Subring E :=
    { carrier := {b | w b ≤ 1}
      mul_mem' := fun {x z} hx hz => by
        show w (x * z) ≤ 1
        rw [map_mul]
        exact (mul_le_mul hx hz (by positivity) zero_le_one).trans_eq (one_mul 1)
      one_mem' := by simp
      add_mem' := fun {x z} hx hz => (w.add_le x z).trans (max_le hx hz)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simpa using hx }
  have hfac : ∀ i, leading_term_at_k (2 * g) (y - algebraMap E E⸨X⸩ (a i)) ∧ bounded_support_step S (y - algebraMap E E⸨X⸩ (a i)) := by
    intro i
    refine ⟨⟨?_, fun k hk => ?_⟩, fun k => ?_⟩
    · have hk : (-((2 * g : ℕ) : ℤ)) ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, algebraMap_polynomial_coeff,        intertwining_witness.1]
      simp only [hk, ite_false, sub_zero]
    · have hk' : k ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, algebraMap_polynomial_coeff, intertwining_witness.2 k hk]
      simp only [hk', ite_false, sub_zero]
    · rw [HahnSeries.coeff_sub, algebraMap_polynomial_coeff]
      refine S.sub_mem (hy_witness k) ?_
      split_ifs
      · exact a_not_mem_w i
      · exact S.zero_mem
  set P := ∏ i, (y - algebraMap E E⸨X⸩ (a i)) with hP
  have hP0 : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ h => ?_
    have h1 := (hfac i).1.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  have h_inv_eq_product : P⁻¹ ∈ B := by
    rw [hP, ← Finset.prod_inv_distrib]
    refine Subalgebra.prod_mem B fun i _ => (hB _).2 ⟨1, ?_⟩
    exact hInv E S (2 * g) _ (hfac i).1 (hfac i).2
  have h_span_eq_2 : ∀ x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1)), x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, h_extra_95]
      exact homogeneous_poly_deriv_at_zero _ (h_multi_eq _)
    | zero => simp
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact B.add_mem hx hz
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact B.mul_mem (hadj c.2) hx
  have theta_in_nonunits : Ψ η * J ^ m ∈ B := by
    have h := h_span_eq_2 _ (h_eval_lift_zero Ψ h_extra_95)
    have heq : Ψ η * J ^ m = P⁻¹ ^ N * (P ^ N * Ψ η * J ^ m) := by
      rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hP0), one_mul]
    rw [heq]
    exact B.mul_mem (B.pow_mem h_inv_eq_product N) h
  have h_filter_map : ∀ c : F, Ψ (algebraMap F F⸨X⸩ c) = HahnSeries.C (algebraMap F E c) := by
    intro c
    have h1 := h_extra_95 ⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c⟩
    have h2 : (⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c⟩ : A) = algebraMap F A c := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have hahn_series_coeff : ∀ (e : E) (k : ℤ), (HahnSeries.C e : E⸨X⸩).coeff k = if k = 0 then e else 0 := by
    intro e k
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have h_comap_bound : ∀ c, algebraMap F F⸨X⸩ c ∈ O.comap Ψ ↔ v c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, h_filter_map, ← frame_derivative_formula c]
    have hCB : (HahnSeries.C (algebraMap F E c) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E c), fun k => ?_⟩
      simp only [Set.mem_ofPred_eq, hahn_series_coeff]
      split_ifs
      · exact le_rfl
      · simp
    rw [h_subset_13 _ hCB]
    constructor
    · intro h
      simpa [hahn_series_coeff] using h 0
    · intro h k
      simp only [Set.mem_ofPred_eq, hahn_series_coeff]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) h_comap_bound
  have h_psi_in_closure : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro b hb
      show Ψ b ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show b = ((⟨b, hb⟩ : A) : F⸨X⸩) from rfl, h_extra_95]
      exact Subfield.subset_closure (h_multi_eq _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have h_ratio_in_o_2 : Ψ q * J ∈ O := by
    have h := nonvanishing_log_representation (Ψ u) (h_psi_in_closure u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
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

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
