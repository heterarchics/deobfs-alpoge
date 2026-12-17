module
public import Proofs.residue_field_derivations

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.residue_field_derivations
open Polynomial
open scoped NNReal

namespace residue_subalgebra

variable {F : Type} [Field F] {v : Valuation F ℝ≥0}

private lemma valuation_trunc_eq_zero_iff_strict_lt {x : F} (hx : v x ≤ 1) : residue_map_dual_number_valuation v x hx = 0 ↔ v x < 1 := by
  unfold residue_map_dual_number_valuation
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma residue_mul_residue_subalgebra {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x * y) ≤ 1) :
    residue_map_dual_number_valuation v (x * y) hxy = residue_map_dual_number_valuation v x hx * residue_map_dual_number_valuation v y hy :=
  map_mul (IsLocalRing.residue v.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private lemma residue_congr {x y : F} (e : x = y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    residue_map_dual_number_valuation v x hx = residue_map_dual_number_valuation v y hy := by
  subst e; rfl

private def support_constraint (v : Valuation F ℝ≥0) (K : Subfield (short_element_data v)) : Subring F :=
  (K.toSubring.comap (IsLocalRing.residue v.valuationSubring)).map v.valuationSubring.subtype

private lemma mem_residue_subalgebra_iff {K : Subfield (short_element_data v)} {x : F} (hx : v x ≤ 1) :
    x ∈ support_constraint v K ↔ residue_map_dual_number_valuation v x hx ∈ K := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

variable [Algebra dual_algebraic_closure_Q F]

private lemma algebraMap_mem_V_iff_mem_O (h_intro_10 : dual_valuation_prime_power_structure) {s : ultrametric_data} (intertwining_structured_decomposition_partition_3 : dual_place_compatibility s v) (K : Subfield (short_element_data v))
    (hK : ∀ y : short_element_data v, y ^ s.p ∈ K) (c : dual_algebraic_closure_Q) (hc : s.v c ≤ 1) : algebraMap dual_algebraic_closure_Q F c ∈ support_constraint v K := by
  have hc' : v (algebraMap dual_algebraic_closure_Q F c) ≤ 1 := by rw [intertwining_structured_decomposition_partition_3.const]; exact hc
  rw [mem_residue_subalgebra_iff hc']
  obtain ⟨n, hn, hlt⟩ := (h_intro_10 s).2.1 c hc
  have h0 : IsLocalRing.residue v.valuationSubring
      ((⟨algebraMap dual_algebraic_closure_Q F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap dual_algebraic_closure_Q F c, hc'⟩) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have e1 : (((⟨algebraMap dual_algebraic_closure_Q F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap dual_algebraic_closure_Q F c, hc'⟩ :
        v.valuationSubring) : F) = algebraMap dual_algebraic_closure_Q F (c ^ s.p ^ n - c) := by
      rw [map_sub, map_pow]; rfl
    rw [e1, intertwining_structured_decomposition_partition_3.const]
    exact hlt
  rw [map_sub, map_pow, sub_eq_zero] at h0
  have e : residue_map_dual_number_valuation v (algebraMap dual_algebraic_closure_Q F c) hc' = residue_map_dual_number_valuation v (algebraMap dual_algebraic_closure_Q F c) hc' ^ s.p ^ n := h0.symm
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, pow_mul]
  exact hK _

private lemma aeval_t_in_adjoin_t (h_intro_10 : dual_valuation_prime_power_structure) {s : ultrametric_data} (intertwining_structured_decomposition_partition_3 : dual_place_compatibility s v) {K : Subfield (short_element_data v)}
    (hK : ∀ y : short_element_data v, y ^ s.p ∈ K) {g : ℕ} (T : Fin g → F) (hT : ∀ i, T i ∈ support_constraint v K)
    (P : MvPolynomial (Fin g) dual_algebraic_closure_Q) (hP : ∀ d, s.v (P.coeff d) ≤ 1) : MvPolynomial.aeval T P ∈ support_constraint v K := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  exact mul_mem (algebraMap_mem_V_iff_mem_O h_intro_10 intertwining_structured_decomposition_partition_3 K hK _ (hP d)) (Subring.prod_mem _ fun i _ => pow_mem (hT i) _)

private lemma ghost_is_polynomial_aeval (s : ultrametric_data) {g : ℕ} {T : Fin g → F} {y : F} (hy : y ∈ Subring.closure (Set.range T)) :
    ∃ P : MvPolynomial (Fin g) dual_algebraic_closure_Q, (∀ d, s.v (P.coeff d) ≤ 1) ∧ MvPolynomial.aeval T P = y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.aeval_X _ _⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  | zero => exact ⟨0, fun d => by simp, map_zero _⟩
  | one => exact ⟨1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact s.v.map_add_le (hP d) (hQ d), map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨-P, fun d => by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact hP d, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, map_mul _ _ _⟩
    rw [MvPolynomial.coeff_mul]
    exact s.v.map_sum_le fun p _ => by rw [map_mul]; exact mul_le_one' (hP _) (hQ _)

private lemma subfield_closure_in_residue_subalgebra (h_intro_10 : dual_valuation_prime_power_structure) {s : ultrametric_data} (intertwining_structured_decomposition_partition_3 : dual_place_compatibility s v) {K : Subfield (short_element_data v)}
    (hK : ∀ y : short_element_data v, y ^ s.p ∈ K) {g : ℕ} {T : Fin g → F} (hT : ∀ i, T i ∈ support_constraint v K)
    (hG : valuation_subring_condition_Frame s.v v T) {y : F} (hy : y ∈ Subfield.closure (Set.range T)) (boolean_component_weight : v y ≤ 1) :
    y ∈ support_constraint v K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  obtain ⟨P, -, rfl⟩ := ghost_is_polynomial_aeval s ha
  obtain ⟨Q, -, rfl⟩ := ghost_is_polynomial_aeval s hb
  by_cases h0 : MvPolynomial.aeval T Q = 0
  · rw [h0, div_zero]
    exact zero_mem _
  have h_log_height_nonneg_2 : Q ≠ 0 := fun h => h0 (by rw [h, map_zero])
  obtain ⟨d₀, hd₀, hmax⟩ := Q.support.exists_max_image (fun d => s.v (Q.coeff d))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_log_height_nonneg_2))
  have hc : Q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hle : ∀ d, s.v (Q.coeff d) ≤ s.v (Q.coeff d₀) := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have complex_sign_to_zmod2 : ∀ R : MvPolynomial (Fin g) dual_algebraic_closure_Q, MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * R) =
      algebraMap dual_algebraic_closure_Q F (Q.coeff d₀)⁻¹ * MvPolynomial.aeval T R := fun R => by
    rw [map_mul, MvPolynomial.aeval_C]
  have hQ' : ∀ d, s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d) ≤ 1 := fun d => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_eq_div]
    exact div_le_one_of_le₀ (hle d) (zero_le)
  have h_q_exists_5 : v (MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q)) = 1 := by
    rw [hG]
    apply le_antisymm (Finset.sup_le fun d _ => hQ' d)
    have h_d0_nonneg : d₀ ∈ (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hc) hc
    refine le_trans (le_of_eq ?_)
      (Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d)) h_d0_nonneg)
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have hy' : MvPolynomial.aeval T P / MvPolynomial.aeval T Q =
      MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * P) /
        MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q) := by
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (inv_ne_zero hc))]
  rw [hy'] at boolean_component_weight ⊢
  set P' := MvPolynomial.C (Q.coeff d₀)⁻¹ * P
  set Q' := MvPolynomial.C (Q.coeff d₀)⁻¹ * Q
  have h_aeval_ne_zero_9 : MvPolynomial.aeval T Q' ≠ 0 := fun h => by
    rw [h, map_zero] at h_q_exists_5
    exact zero_ne_one h_q_exists_5
  have h_matrix_identity : v (MvPolynomial.aeval T P') ≤ 1 := by
    rw [← div_mul_cancel₀ (MvPolynomial.aeval T P') h_aeval_ne_zero_9, map_mul, h_q_exists_5, mul_one]
    exact boolean_component_weight
  have hP' : ∀ d, s.v (P'.coeff d) ≤ 1 := fun d => by
    by_cases hd : d ∈ P'.support
    · rw [hG] at h_matrix_identity
      exact le_trans (Finset.le_sup (f := fun d => s.v (P'.coeff d)) hd) h_matrix_identity
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have seq_E2_toM := aeval_t_in_adjoin_t h_intro_10 intertwining_structured_decomposition_partition_3 hK T hT P' hP'
  have seq_E4_toM := aeval_t_in_adjoin_t h_intro_10 intertwining_structured_decomposition_partition_3 hK T hT Q' hQ'
  have h_q_plus_one_bound : v (MvPolynomial.aeval T Q') ≤ 1 := h_q_exists_5.le
  rw [mem_residue_subalgebra_iff h_matrix_identity] at seq_E2_toM
  rw [mem_residue_subalgebra_iff h_q_plus_one_bound] at seq_E4_toM
  rw [mem_residue_subalgebra_iff boolean_component_weight]
  have hr : residue_map_dual_number_valuation v (MvPolynomial.aeval T Q') h_q_plus_one_bound ≠ 0 := by
    rw [Ne, valuation_trunc_eq_zero_iff_strict_lt, h_q_exists_5]
    exact lt_irrefl 1
  have hm := residue_mul_residue_subalgebra boolean_component_weight h_q_plus_one_bound (by rw [div_mul_cancel₀ _ h_aeval_ne_zero_9]; exact h_matrix_identity)
  rw [residue_congr (div_mul_cancel₀ _ h_aeval_ne_zero_9) _ h_matrix_identity] at hm
  rw [eq_div_of_mul_eq hr hm.symm]
  exact div_mem seq_E2_toM seq_E4_toM

end residue_subalgebra

open residue_subalgebra in
public theorem residue_field_generated_by_pth_powers_and_frame_residue_field_derivations_3 : residue_subalgebra := by
  intro h_intro_10 F _ _ s v g T h
  classical
  set K := Subfield.closure (Set.range (fun y : short_element_data v => y ^ s.p) ∪
    Set.range fun i => residue_map_dual_number_valuation v (T i) (h.frame.mem i)) with h_k_def_2
  have hK : ∀ y : short_element_data v, y ^ s.p ∈ K := fun y => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  have hT : ∀ i, T i ∈ support_constraint v K := fun i =>
    (mem_residue_subalgebra_iff (h.frame.mem i)).2 (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (short_element_data v) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    have h1 : v ((s.p : ℕ) : F) < 1 := by
      rw [← map_natCast (algebraMap dual_algebraic_closure_Q F), h.place.const]
      exact s.lt
    have h2 : ((s.p : ℕ) : short_element_data v) = residue_map_dual_number_valuation v ((s.p : ℕ) : F) h1.le := by
      rw [← map_natCast (IsLocalRing.residue v.valuationSubring)]
      rfl
    rw [h2, valuation_trunc_eq_zero_iff_strict_lt]
    exact h1
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  have hx' : v x ≤ 1 := hx
  change residue_map_dual_number_valuation v x hx' ∈ K
  obtain ⟨q, hq, q_pair, sep_poly_prop⟩ := h.coordinate_field_transcendental_separable x hx'
  obtain ⟨q_maps_into_valuation_subring, h_ratio_in_o⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hq n).2⟩, rfl⟩ :
      q ∈ Polynomial.lifts v.valuationSubring.subtype)
  have h_deg : ∀ n, IsLocalRing.residue v.valuationSubring (q_maps_into_valuation_subring.coeff n) ∈ K := fun n => by
    have e0 := congrArg (fun p => Polynomial.coeff p n) h_ratio_in_o
    simp only [Polynomial.coeff_map] at e0
    have e : q_maps_into_valuation_subring.coeff n = ⟨q.coeff n, (hq n).2⟩ := Subtype.ext e0
    have value_group_of_poly := subfield_closure_in_residue_subalgebra h_intro_10 h.place hK hT h.gauss_norm (hq n).1 (hq n).2
    rw [mem_residue_subalgebra_iff (hq n).2] at value_group_of_poly
    rw [e]
    exact value_group_of_poly
  obtain ⟨h_integral_5, h_q_eval_y_in_k⟩ := (Polynomial.mem_lifts _).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h_deg n⟩, by rw [Polynomial.coeff_map]; rfl⟩ :
      q_maps_into_valuation_subring.map (IsLocalRing.residue v.valuationSubring) ∈ Polynomial.lifts (algebraMap K (short_element_data v)))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r : (v.valuationSubring)[X],
      ((r.eval (⟨x, hx'⟩ : v.valuationSubring) : v.valuationSubring) : F) =
        (r.map v.valuationSubring.subtype).eval x := fun r => by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom v.valuationSubring.subtype (⟨x, hx'⟩ : v.valuationSubring)).symm
  set weighted_assignment_eval := residue_map_dual_number_valuation v x hx' with hxb
  have h_aeval_zero_3 : Polynomial.aeval weighted_assignment_eval h_integral_5 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_q_eval_y_in_k, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) q_maps_into_valuation_subring = 0
    rw [Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, homogeneous_form_eval_diophantine_approximation_main_2, h_ratio_in_o]
    exact q_pair
  have homogeneous_poly_deriv_at_zero : Polynomial.aeval weighted_assignment_eval (Polynomial.derivative h_integral_5) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, h_q_eval_y_in_k,
      Polynomial.derivative_map, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) (Polynomial.derivative q_maps_into_valuation_subring) ≠ 0
    rw [Polynomial.eval₂_hom, Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, homogeneous_form_eval_diophantine_approximation_main_2,
      ← Polynomial.derivative_map, h_ratio_in_o, sep_poly_prop]
    exact lt_irrefl 1
  have hint : IsIntegral K weighted_assignment_eval := ⟨Polynomial.X ^ s.p - Polynomial.C ⟨weighted_assignment_eval ^ s.p, hK weighted_assignment_eval⟩,
    Polynomial.monic_X_pow_sub_C _ s.prime.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      rfl⟩
  have hsep : IsSeparable K weighted_assignment_eval := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    obtain ⟨r, hr⟩ := minpoly.dvd K weighted_assignment_eval h_aeval_zero_3
    apply homogeneous_poly_deriv_at_zero
    rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have hpc : weighted_assignment_eval ∈ perfectClosure K (short_element_data v) :=
    (mem_perfectClosure_iff_pow_mem s.p).2 ⟨1, by rw [pow_one]; exact ⟨⟨weighted_assignment_eval ^ s.p, hK weighted_assignment_eval⟩, rfl⟩⟩
  have hmem : weighted_assignment_eval ∈ separableClosure K (short_element_data v) ⊓ perfectClosure K (short_element_data v) :=
    ⟨mem_separableClosure_iff.2 hsep, hpc⟩
  rw [separableClosure_inf_perfectClosure] at hmem
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hk]
  exact k.2

end bounded_height_framework.gaussian_theta_transformations.Dual.residue_field_derivations
