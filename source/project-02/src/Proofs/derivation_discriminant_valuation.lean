import Proofs.valuation_subring_trace

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
open valuation_derivation_degree.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L] {m : ℕ}

omit [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem derivation_chain_rule_discriminant_resultant_valuation_subring (c : reduction_problem_data K L m) (d : Derivation K L L) (H : K[X][Y]) :
    ∃ α ∈ c.ring ⊤, d (c.val H) = α * d c.φ + c.val (derivative H) * d c.z := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨α, hα, e⟩ := hp
    obtain ⟨β, hβ, e'⟩ := hq
    refine ⟨α + β, add_mem hα hβ, ?_⟩
    simp only [reduction_problem_data.val, map_add] at e e' ⊢
    rw [e, e']
    ring
  | monomial n a =>
    have frame_derivative_formula : ∀ (k : ℕ) (b : K[X]), c.val (monomial k b) = aeval c.φ b * c.z ^ k := fun k b => by
      simp [val_one_eq]
    refine ⟨aeval c.φ (derivative a) * c.z ^ n, mul_mem (aeval_in_span (by simp) fun _ => trivial)
      (pow_mem (mem_gen_of_mem_set (by simp)) _), ?_⟩
    rw [derivative_monomial, frame_derivative_formula, frame_derivative_formula, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem derivation_quotient_in_ring_discriminant_resultant_valuation_subring (c : reduction_problem_data K L m) (d : Derivation K L L) (hφ : d c.φ ≠ 0) (hG : c.val c.G = 0)
    (h_min_spec : c.val (derivative c.G) ≠ 0) (h_last_component_5 : (c.val (derivative c.G))⁻¹ ∈ c.ring ⊤) :
    ∀ y ∈ c.ring ⊤, d y / d c.φ ∈ c.ring ⊤ := by
  have hz : d c.z / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := derivation_chain_rule_discriminant_resultant_valuation_subring c d c.G
    rw [hG, map_zero] at e
    have : d c.z / d c.φ = -(α * (c.val (derivative c.G))⁻¹) := by
      field_simp
      linear_combination -e
    rw [this]
    exact neg_mem (mul_mem hα h_last_component_5)
  have frame_derivative_formula : d (c.val c.h) / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := derivation_chain_rule_discriminant_resultant_valuation_subring c d c.h
    rw [e, add_div, mul_div_cancel_right₀ _ hφ, mul_div_assoc]
    exact add_mem hα (mul_mem (val_poly_in_subring c fun _ _ => trivial) hz)
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | rfl | rfl | rfl
    · rw [Derivation.map_algebraMap, zero_div]
      exact zero_mem _
    · rw [div_self hφ]
      exact one_mem _
    · exact hz
    · rw [Derivation.leibniz_inv, smul_eq_mul, mul_div_assoc]
      exact mul_mem (neg_mem (pow_mem (mem_gen_of_mem_set (by simp)) _)) frame_derivative_formula
  | zero => rw [map_zero, zero_div]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero, zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, neg_div]; exact neg_mem hx
  | mul x y interleave_sequences_transcendental_element_existence my hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
    exact add_mem (mul_mem interleave_sequences_transcendental_element_existence hy) (mul_mem my hx)

theorem transcendental_polar_exists (h : has_property_valuation_ring_axioms_5) {f : L} (hf : Transcendental K f) (P : place_type_measure_minkowski_constructions K L) (hP : P.1 f ≤ 1) :
    ∃ w ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f, P.to_fin_conversion w = 1 := by
  classical
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨R, hR⟩ := exists_place_over_prime (k := K) (t := f⁻¹) (fun e => hf (IsAlgebraic.inv_iff.1 e)) 0
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 pair_zero_eq_encode_decode_state))] at hR
  have kernel_nonzero : ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f ≤ 1 → Q ≠ R := fun Q hQ e => hR.not_ge (e ▸ hQ)
  let D : ℤ → valuation_finsupp_type K L := fun n => Finsupp.single R (2 * (genus_2 K L : ℤ) + 2) + Finsupp.single P (-n)
  have total_coeff_degree : ∀ n, (D n).degree = 2 * (genus_2 K L : ℤ) + 2 - n := fun n => by
    simp only [D, map_add, Finsupp.degree_single]
    ring
  have hP' : ∀ n, D n P = -n := fun n => by simp [D, (kernel_nonzero P hP).symm]
  have hQ' : ∀ n Q, Q ≠ P → D n Q = D 1 Q := fun n Q hQ => by simp [D, Finsupp.single_apply, hQ.symm]
  have h_log_height_nonneg_2 : ∀ Q, Q ≠ R → D 1 Q ≤ 0 := fun Q hQ => by
    simp only [D, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hQ.symm]
    split_ifs <;> simp
  have h1 := (h.construct_jacket_instance K L).1 (D 1) (by rw [total_coeff_degree]; omega)
  have h2 := (h.construct_jacket_instance K L).1 (D 2) (by rw [total_coeff_degree]; omega)
  rw [total_coeff_degree] at h1 h2
  have hle : bounded_element_submodule (D 2) ≤ bounded_element_submodule (D 1) := frame_rank_monotone fun Q => by
    by_cases e : Q = P
    · rw [e, hP', hP']; norm_num
    · rw [hQ' 2 Q e]
  have hlt : bounded_element_submodule (D 2) < bounded_element_submodule (D 1) := lt_of_le_of_ne hle fun e => by
    have : bounded_dimension (D 2) = bounded_dimension (D 1) := by rw [bounded_dimension, bounded_dimension, e]
    omega
  obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt hlt
  have kronecker_delta_index : w ≠ 0 := fun e => hw' (e ▸ zero_mem _)
  rw [mem_bounded_iff_valuation_lower_bound kronecker_delta_index] at hw hw'
  refine ⟨w, ((h.closure K L ⊤ (fun _ => trivial) f hf).2.2.2.1 w).2 fun Q hQ => ?_, ?_⟩
  · have := hw Q
    have := h_log_height_nonneg_2 Q (kernel_nonzero Q hQ)
    exact (Q.valuation_le_one_implies_int_val_nonneg w).1 (by omega)
  · have a := hw P
    rw [hP'] at a
    by_contra c
    refine hw' fun Q => ?_
    by_cases e : Q = P
    · rw [e, hP']; omega
    · rw [hQ' 2 Q e]; exact hw Q

end bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
