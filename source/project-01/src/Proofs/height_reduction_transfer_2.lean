import Proofs.irreducibility_framework
import Proofs.valuation_diophantine_transfer
set_option autoImplicit false

open MvPolynomial NumberField derivation_frame_existence

namespace ideal_saturation_main_theorems
namespace diophantine_height_transfer
open derivation_frame_existence.completion_lipschitz_norm_bounds complex_direction_in_slice

attribute [local irreducible] column_degree_d_exponent_finset reconstruct_from_coefficients_ideal_saturation_main_theorems matrix_substitution_polynomial

theorem sqrt_2 (pointwise_subset_of_family_eq : polynomial_action_properties) (gg : fraction_ring_transfer) {s N n d a b : ℕ} {K : Type} [Field K] [CharZero K]
    (x : column_degree_d_exponent_finset s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (alg_closed_val_extension_root : ¬ good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems x)) :
    ∃ u : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : column_degree_d_exponent_finset s N d → F),
      (∀ P : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems y) := by
  let f : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →+* K := (aeval x : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K (reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => Ideal.Quotient.mk _ (X α))
    ((pointwise_subset_of_family_eq s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ mv_poly_zero_coeff y h ne p => alg_closed_val_extension_root ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne (by
    rw [coeff_lift_surjective]
    exact (congrArg (fun t : column_degree_d_exponent_finset s N d → F => good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [coeff_lift_surjective] at r
  exact (congrArg (fun t : column_degree_d_exponent_finset s N d → K => good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem double_commutator_map {K ι : Type} [Field K] [CharZero K] {p : ℕ} {x : ι → K} (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (τ : Fin p → K) :
    ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ ∀ a, aeval x (w a) = aeval x u * τ a := by
  have h : ∀ a, ∃ P Q : MvPolynomial ι ℚ, aeval x Q ≠ 0 ∧ aeval x P = aeval x Q * τ a := fun a => by
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x (τ a)).1 (top.ge trivial)
    by_cases z : aeval x Q = 0
    · exact ⟨0, 1, by simp, by rw [e, z, div_zero, mul_zero, map_zero]⟩
    · exact ⟨P, Q, z, by rw [e, mul_div_cancel₀ _ z]⟩
  choose P Q q0 e using h
  refine ⟨∏ a, Q a, fun a => P a * ∏ i ∈ Finset.univ.erase a, Q i, ?_, fun a => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => q0 a
  · rw [← Finset.mul_prod_erase _ Q (Finset.mem_univ a), map_mul, map_mul, e, mul_right_comm]

theorem has_transition (sh : height_bound_properties_derivation_frame_existence) {F : Type} [Field F] [NumberField F] {S : ℝ} (S1 : 1 ≤ S) {y : F} (h : size_bound_class S y) :
    Height.logHeight₁ y ≤ 3 * Module.finrank ℚ F * Real.log S := by
  obtain ⟨⟨b, index_three, weight_function_for_triple, i⟩, c⟩ := h
  have S0 : S ≠ 0 := (zero_lt_one.trans_le S1).ne'
  have n : ∀ ι : F →+* ℂ, ‖ι (b : F)‖ ≤ S := fun ι => by rwa [map_natCast, Complex.norm_natCast]
  have h1 := (sh F b).2.1 S S1 ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (b : ℤ)), n⟩
  have h2 := (sh F (b * y)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (n ι) (c ι) (norm_nonneg _) (zero_le_one.trans S1)⟩
  have h3 := Height.logHeight₁_mul_le (b : F)⁻¹ (b * y)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 index_three.ne'), Height.logHeight₁_inv] at h3
  rw [Real.log_mul S0 S0] at h2
  linarith

theorem valuation_subring_not_mem_iff {T b : ℕ} {H : ℝ} (H1 : 1 ≤ H) : 1 ≤ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ∧ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ^ b ≤ H := by
  have l := Real.log_nonneg H1
  refine ⟨Real.one_le_exp (by positivity), ?_⟩
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (zero_lt_one.trans_le H1), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

end diophantine_height_transfer
open complex_direction_in_slice derivation_frame_existence.completion_lipschitz_norm_bounds

theorem main_composition_height_reduction : auxiliary_data_spectral_sl2_analytic → prop_valuation_transfer_condition → division_height_bound → main_height_reduction_statement := by
  intro o fb coefficient_true_branch s N n d a b r J a0 index_three
  have pointwise_subset_of_family_eq := o.matrix_substitution_polynomial
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, gt_implies_trivial_gt⟩ := elim pointwise_subset_of_family_eq o.nullstellensatz_exists s N (N - (n + 1)) d
  obtain ⟨c, hc⟩ := o.finite_prime_ideal_witness (column_degree_d_exponent_finset s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → ramification_condition_ramification_uniformization (N - (n + 1)) d O (reconstruct_from_coefficients_ideal_saturation_main_theorems y)) → ∃ c₀ ≤ c, ∀ H : ℝ, 1 ≤ H →
      (∀ α, size_bound_class (H ^ J c₀) ((reconstruct_from_coefficients_ideal_saturation_main_theorems y).coeff α)) → exists_field_extension_with_height_bound c₀ (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c * H) (reconstruct_from_coefficients_ideal_saturation_main_theorems y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨c₀, integral_operator_analytic, h⟩ := h hr M M0 p go
      refine ⟨c₀, integral_operator_analytic.trans le, fun H H1 sz => ?_⟩
      obtain ⟨L, _, _, _, γ, l, z⟩ := h H H1 sz
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l, fun α => equiv_fin_to_finsupp (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (zero_le_one.trans H1)) (z α)⟩) (by
    intro K _ _ x top
    by_cases one_point_to_k : good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems x)
    swap
    · obtain ⟨u, u0, h⟩ := diophantine_height_transfer.sqrt_2 pointwise_subset_of_family_eq o.fraction_ring_transfer_2 x top one_point_to_k
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuation_one_iff_unit]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, mem_2 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, π, g, ind, pair_zero_eq_eq, al, fr⟩ := fb s N n d a b K (reconstruct_from_coefficients_ideal_saturation_main_theorems x) _ a0 index_three one_point_to_k ((Set.toFinite _).image _) fun T u O o v => ⟨reconstruct_from_coefficients_ideal_saturation_main_theorems x, 1,
      (gt_implies_trivial_gt K O x).2 ((tt O o).1 ⟨T, u, v⟩), (pointwise_subset_of_family_eq s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw⟩ := diophantine_height_transfer.double_commutator_map top τ
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := o.eval_poly_ring_hom s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = Fintype.card (column_degree_d_exponent_finset s N d) * (3 * r * J b') := ⟨_, rfl⟩
    obtain ⟨u', a', primrec_snd_unpair, h1⟩ := coefficient_true_branch K _ q p m x ψ τ π top ind pair_zero_eq_eq (fun O o => by simpa only [tt O o] using fr O o) u₀ w r (T * b') hw
    obtain ⟨c, h_ceil_bound_5, h3⟩ := le_of_le_default a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 primrec_snd_unpair) u0, fun F _ _ y h ne hr M M0 _ go => ⟨b', h_ceil_bound_5, fun H H1 sz => ?_⟩⟩
    rw [map_mul, map_mul] at ne
    obtain ⟨H', H2, l1, sum_type_cardinality_bound⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨e1, e2⟩ := diophantine_height_transfer.valuation_subring_not_mem_iff (T := T) (b := b') H1
    have sum_is_type_fn : ∑ i, Height.logHeight₁ (y i) ≤ T * Real.log H := by
      refine (Finset.sum_le_card_nsmul _ _ (3 * r * Real.log (H ^ J b')) fun i _ => ?_).trans (le_of_eq ?_)
      · have := diophantine_height_transfer.has_transition o.height_bound_14 (one_le_pow₀ H1) (sz i.1)
        rwa [((pointwise_subset_of_family_eq s N F 0).2.2.2.2.1 d y).2 i, hr] at this
      · rw [hT, Real.log_pow, nsmul_eq_mul, Finset.card_univ]
        push_cast
        ring
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y _ hr (one_le_mul_of_one_le_of_one_le H2 e1) h
      (by rw [map_mul]; exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne)) fun j => equiv_fin_to_finsupp (by
        have k := (h1 F y M hr M0 h (by rw [map_mul]; exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne))
          (fun O v => (gt_implies_trivial_gt F O y).1 (go O v)) j).trans (add_le_add le_rfl (div_le_div_of_nonneg_right sum_is_type_fn (by positivity)))
        have pair_two_eq_add := l1 _ (sub_le_iff_le_add.2 k)
        rwa [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at pair_two_eq_add) (o.height_bound_14 F _).1
    refine ⟨L, _, ‹_›, _, g', rk, fun α => equiv_fin_to_finsupp ?_ (z' α)⟩
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul sum_type_cardinality_bound e2 (by positivity) (by positivity))
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : column_degree_d_exponent_finset s N d → K, reconstruct_from_coefficients_ideal_saturation_main_theorems y = F := ⟨_, ((pointwise_subset_of_family_eq s N K F).2.2.2.1 d p.additive_map_vanishes_on_closure).2.2.2⟩
  exact hc K y hr M M0 p go
end ideal_saturation_main_theorems
