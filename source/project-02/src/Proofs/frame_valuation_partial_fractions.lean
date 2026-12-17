import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val.frame_valuation_partial_fractions

open reduced_basis_valuation
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]

theorem valuation_sum_zero (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) (f : K) (U : Finset (valuation_subring_data_reduced_basis_valuation k K))
    (hU : ∀ P ∉ U, X.residue_map_abbrev P f = 0) : ∑ P ∈ U, X.residue_map_abbrev P f = 0 := by
  obtain ⟨S, hS0, hS⟩ := hC.residue_sum_zero_2 k K X f
  have h1 : ∑ P ∈ U, X.residue_map_abbrev P f = ∑ P ∈ U ∪ S, X.residue_map_abbrev P f :=
    Finset.sum_subset Finset.subset_union_left fun P _ h_product_bound_4 => hU P h_product_bound_4
  have h2 : ∑ P ∈ S, X.residue_map_abbrev P f = ∑ P ∈ U ∪ S, X.residue_map_abbrev P f :=
    Finset.sum_subset Finset.subset_union_right fun P _ h_weighted_homog_sum => hS0 P h_weighted_homog_sum
  rw [h1, ← h2, hS]

theorem valuation_neg_twice_K (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (P : valuation_subring_data_reduced_basis_valuation k K) :
    P.upper_tail_sup (-(2 * X.K P)) η := by
  have h := (hC.valuation_ring_membership k K _ η).mp hη P
  simpa using h

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem transcendental_minus_constant_nonzero {x : K} (hx : Transcendental k x) (c : k) : x - algebraMap k K c ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h ▸ isAlgebraic_algebraMap c)

variable (X : Frame k K) {s : ℕ} (b : Fin s → k)

def fiber_of_p (c : k) : Set (valuation_subring_data_reduced_basis_valuation k K) := {y | y.upper_tail_sup 1 (X.x - algebraMap k K c)}

theorem valuation_vanishes_outside_poles (hC : conjecture_bundle_reduced_basis_valuation) (hO : l_function_analytic) (hb : tower_solution X b) {η : K} (hη : η ∈ X.R 2 0)
    (P : valuation_subring_data_reduced_basis_valuation k K) (hP : ∀ i, P ∉ fiber_of_p X (b i)) : X.residue_map_abbrev P η = 0 := by
  obtain ⟨-, -, -, -, add_order_eq_n⟩ := hO k K X s b hb
  apply hC.frame_vanishing_2 k K X P η
  have hg := valuation_neg_twice_K hC X hη P
  by_cases h0 : P.upper_tail_sup 0 X.x
  · have h1 := P.val_reduction_step hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hK := ((add_order_eq_n P).2 _ h1).2.2.2.1 hc
    rw [hK] at hg ⊢
    simpa using hg
  · have hK := ((add_order_eq_n P).1 h0).1
    rw [hK] at hg ⊢
    exact P.val_mono_valuation_algebraic_properties_3 (by norm_num) hg

theorem valuation_vanishes_outside_poles_shifted (hC : conjecture_bundle_reduced_basis_valuation) (hO : l_function_analytic) (hb : tower_solution X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (P : valuation_subring_data_reduced_basis_valuation k K) (hPc : P ∉ fiber_of_p X c) (hP : ∀ i, P ∉ fiber_of_p X (b i)) :
    X.residue_map_abbrev P (η / (X.x - algebraMap k K c)) = 0 := by
  obtain ⟨pred_trace, -, -, -, add_order_eq_n⟩ := hO k K X s b hb
  have hx := transcendental_minus_constant_nonzero pred_trace c
  apply hC.frame_vanishing_2 k K X P
  have hg := valuation_neg_twice_K hC X hη P
  rw [div_eq_mul_inv]
  by_cases h0 : P.upper_tail_sup 0 X.x
  · have h1 := P.val_reduction_step hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have kernel_nonzero : c ≠ P.val X.x := by
      rintro rfl
      exact hPc h1
    have hK := ((add_order_eq_n P).2 _ h1).2.2.2.1 hc
    have hz := ((add_order_eq_n P).2 _ h1).2.2.2.2 c kernel_nonzero
    have hi := P.integral_inv_of_unit_residue hC hx hz
    rw [hK] at hg ⊢
    have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hg hi
    simpa using this
  · obtain ⟨hK, hz⟩ := (add_order_eq_n P).1 h0
    have hi : P.upper_tail_sup 1 (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hx, hz c]; rfl)
    rw [hK] at hg ⊢
    exact P.val_mono_valuation_algebraic_properties_3 (by norm_num) (P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hg hi)

theorem partial_fraction_eval_at_root (hC : conjecture_bundle_reduced_basis_valuation) (hO : l_function_analytic) (hb : tower_solution X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (i : Fin s) (hci : c ≠ b i) (P : valuation_subring_data_reduced_basis_valuation k K) (hP : P ∈ fiber_of_p X (b i)) :
    X.residue_map_abbrev P (η / (X.x - algebraMap k K c)) = X.residue_map_abbrev P η / (b i - c) := by
  obtain ⟨pred_trace, -, -, -, add_order_eq_n⟩ := hO k K X s b hb
  have hx := transcendental_minus_constant_nonzero pred_trace c
  have hxd := transcendental_minus_constant_nonzero pred_trace (b i)
  have hdc : b i - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
  have hcd : c - b i ≠ 0 := sub_ne_zero.mpr hci
  set g : K := (X.x - algebraMap k K c)⁻¹ * algebraMap k K (c - b i)⁻¹ with g_def_2
  have heq : η / (X.x - algebraMap k K c) =
      algebraMap k K (b i - c)⁻¹ * η + η * (X.x - algebraMap k K (b i)) * g := by
    have h_dist_bound_2 : algebraMap k K (b i) - algebraMap k K c ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hdc
    have h_mul_le_mul_3 : algebraMap k K c - algebraMap k K (b i) ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hcd
    rw [g_def_2, map_inv₀, map_inv₀, map_sub, map_sub]
    field_simp
    ring
  have hP' : P.upper_tail_sup 1 (X.x - algebraMap k K (b i)) := hP
  have hspec := (add_order_eq_n P).2 _ hP'
  have hK := hspec.2.2.1
  have hz := hspec.2.2.2.2 c hci
  have hg0 : P.upper_tail_sup 0 g := by
    have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.integral_inv_of_unit_residue hC hx hz) (P.zero_algebraMap hC.trivial_on_base (c - b i)⁻¹)
    rw [zero_add] at this
    exact this
  have hd : P.upper_tail_sup (X.K P + 1) (X.x - algebraMap k K (b i)) := Or.inr (by rw [hK]; omega)
  have hreg : X.residue_map_abbrev P (η * (X.x - algebraMap k K (b i)) * g) = 0 := by
    apply hC.frame_vanishing_2 k K X P
    have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (valuation_neg_twice_K hC X hη P) hd) hg0
    exact P.val_mono_valuation_algebraic_properties_3 (by omega) this
  have bound_add_diophantine_approximation_bounds_7 := (hC.h_frame_map_linearity k K X P (algebraMap k K (b i - c)⁻¹ * η)
    (η * (X.x - algebraMap k K (b i)) * g) 0).1
  have aeval_scaling_homogeneous_norm_and_integral_dependence := (hC.h_frame_map_linearity k K X P η 0 (b i - c)⁻¹).2
  rw [heq, bound_add_diophantine_approximation_bounds_7, hreg, aeval_scaling_homogeneous_norm_and_integral_dependence, add_zero, div_eq_inv_mul]

theorem partial_fraction_eval_at_nonroot (hC : conjecture_bundle_reduced_basis_valuation) (hO : l_function_analytic) (hb : tower_solution X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (hc : c ∉ Set.range b) (P : valuation_subring_data_reduced_basis_valuation k K) (hP : P ∈ fiber_of_p X c) :
    X.residue_map_abbrev P (η / (X.x - algebraMap k K c)) = P.val η := by
  obtain ⟨pred_trace, -, -, -, add_order_eq_n⟩ := hO k K X s b hb
  have hx := transcendental_minus_constant_nonzero pred_trace c
  have hP' : P.upper_tail_sup 1 (X.x - algebraMap k K c) := hP
  have hspec := (add_order_eq_n P).2 _ hP'
  have hK0 := hspec.2.2.2.1 hc
  have hz : P.to_fin_conversion (X.x - algebraMap k K c) = 1 := by
    have := hspec.2.2.1
    omega
  have hD : X.D (X.x - algebraMap k K c) = 1 := by
    rw [map_sub, X.hD, Derivation.map_algebraMap, sub_zero]
  have independent_on_Z : P.upper_tail_sup (-(X.K P) - 1) (η / (X.x - algebraMap k K c)) := by
    have hg := valuation_neg_twice_K hC X hη P
    have hi : P.upper_tail_sup (-1) (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hx, hz])
    rw [hK0] at hg ⊢
    rw [div_eq_mul_inv]
    have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hg hi
    simpa using this
  rw [hC.frame_eval_formula k K X P _ _ hz independent_on_Z, hD, div_one, div_mul_cancel₀ _ hx]

end bounded_height_framework.scheme_height_bounds.Val.frame_valuation_partial_fractions
