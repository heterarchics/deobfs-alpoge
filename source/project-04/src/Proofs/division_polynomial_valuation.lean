import Mathlib
import Proofs.weierstrass_localization
import Proofs.rational_function_eval
import Proofs.iterated_derivation_exponential
import Proofs.formally_etale_derivations
import Proofs.valuation_derivation_existence
import Proofs.localization_lift_construction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.L.valuation_subring_approximation_3

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem sum_over_zmultiples_as_finite_sum {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type] {M : Type} [AddCommMonoid M]
    (l : product_finite_type) (T : (augmented_label l).toAffine.Point) (N : ℕ) (hN : addOrderOf T = N) (hN1 : 0 < N)
    (G : (augmented_label l).toAffine.Point → M) :
    ∑ᶠ S ∈ nonzero_points_set l (AddSubgroup.zmultiples T), G S = ∑ i ∈ Finset.Ioo 0 N, G (i • T) := by
  have hT : IsOfFinAddOrder T := by rw [← addOrderOf_pos_iff]; omega
  rw [← finsum_mem_coe_finset]
  symm
  apply finsum_mem_eq_of_bijOn (fun i : ℕ => i • T)
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
      refine ⟨AddSubgroup.nsmul_mem_zmultiples T i, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro h0
      have := addOrderOf_le_of_nsmul_eq_zero hi.1 h0
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
      exact nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
        (by simp only [Set.mem_Iio]; omega) hij
    · rintro S ⟨hS, hS0⟩
      rw [SetLike.mem_coe, hT.mem_zmultiples_iff_mem_range_addOrderOf] at hS
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      simp only [Finset.mem_range] at hi
      refine ⟨Nat.pos_of_ne_zero fun h0 => hS0 ?_, by omega⟩
      simp [h0]
  · intro i _; rfl

theorem ring_hom_commutes_with_inverse {A E : Type} [CommRing A] [Field E] (α : A →+* E) {u : A} (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, U.inv_mul, map_one])

theorem derivative_of_cubic_polynomial {R : Type} [CommRing R] (l u : R) :
    (derivative (cubic_polynomial_derivation_existence_localization l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [cubic_polynomial_derivation_existence_localization, derivative_mul, derivative_X, derivative_sub, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

theorem cubic_polynomial_eval_localization_derivation_construction {R : Type} [CommRing R] (l u : R) : (cubic_polynomial_derivation_existence_localization l).eval u = u * (u - 1) * (u - l) := by
  simp [cubic_polynomial_derivation_existence_localization]

section section_ctx

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 parameter_y_at_least_one : L} {hx : x1 ∈ O} {hy : parameter_y_at_least_one ∈ O}

theorem division_polynomial_x_coordinate_formula {E : Type} [Field E] [CharZero E] [DecidableEq E]
    (α : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* E) (N : ℕ) (hN1 : 0 < N)
    (hu2 : IsUnit (2 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) (hu3 : IsUnit (3 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy))
    (h_is_unit_4 : IsUnit (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy))
    (hul : IsUnit (lambda_slope O x1 parameter_y_at_least_one hx hy)) (h_unit_slope_minus_one : IsUnit (lambda_slope O x1 parameter_y_at_least_one hx hy - 1))
    (x y : E) (h : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular x y)
    (add_order_eq_n : addOrderOf (Point.some x y h) = N)
    (hX : ∀ i, 0 < i → i < N → X_sub_C_ne_zero_2 (i • Point.some x y h) = α (point_recursion O x1 parameter_y_at_least_one hx hy i).1)
    (i : Fin 5) :
    α (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i) =
      tuple_l_a_P_Q_R (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) i := by
  have h_base_change : to_fin_conversion (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = N := by rw [to_fin_conversion, Nat.card_zmultiples, add_order_eq_n]
  have hsx : sum_x_coords (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 := by
    rw [sum_x_coords, sum_over_zmultiples_as_finite_sum _ _ N add_order_eq_n hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2]
  have height_eq_one_when_in_ring : sum_deriv_f_eval (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (3 * α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 ^ 2 -
      2 * (1 + α (lambda_slope O x1 parameter_y_at_least_one hx hy)) * α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 + α (lambda_slope O x1 parameter_y_at_least_one hx hy)) := by
    rw [sum_deriv_f_eval, sum_over_zmultiples_as_finite_sum _ _ N add_order_eq_n hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2, elliptic_torsion_conjecture.V.ratfunc_eval_subgroup.derivative_f_eval]
  have algebraic_integral_closure_valuation_characterization : sum_2f_plus_x_deriv (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (2 * (α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 *
      (α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 - 1) * (α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 - α (lambda_slope O x1 parameter_y_at_least_one hx hy))) +
      α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 * (3 * α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 ^ 2 -
      2 * (1 + α (lambda_slope O x1 parameter_y_at_least_one hx hy)) * α (point_recursion O x1 parameter_y_at_least_one hx hy j).1 + α (lambda_slope O x1 parameter_y_at_least_one hx hy))) := by
    rw [sum_2f_plus_x_deriv, sum_over_zmultiples_as_finite_sum _ _ N add_order_eq_n hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj
      rw [hX j hj.1 hj.2, elliptic_torsion_conjecture.V.ratfunc_eval_subgroup.derivative_f_eval, elliptic_torsion_conjecture.V.ratfunc_eval_subgroup.f_eval]
  have h_exp_lower_bound : IsUnit (27 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) := by
    have := hu3.pow 3; norm_num at this; exact this
  have h_sub_ne_zero : IsUnit (9 * (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) ^ 2) := by
    have := (hu3.pow 2).mul (h_is_unit_4.pow 2)
    rwa [show (3 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) ^ 2 = 9 by norm_num] at this
  have e2 : α 2 = 2 := map_ofNat α 2
  have eval_rename_sum_inr_eq_aeval_map : α 3 = 3 := map_ofNat α 3
  have bounded_rational_projection_with_lifting_main_implication_chains : α 4 = 4 := map_ofNat α 4
  have main_implication_chain_main_implication_chains_2 : α 5 = 5 := map_ofNat α 5
  have h_weight_2 : α 7 = 7 := map_ofNat α 7
  have bilinear_vanishing_main_implication : α 9 = 9 := map_ofNat α 9
  have alpha_maps_27 : α 27 = 27 := map_ofNat α 27
  have h2n : IsUnit (2 * (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) ^ 3) := hu2.mul (h_is_unit_4.pow 3)
  have hll : IsUnit (2 * lambda_slope O x1 parameter_y_at_least_one hx hy * (lambda_slope O x1 parameter_y_at_least_one hx hy - 1)) := (hu2.mul hul).mul h_unit_slope_minus_one
  fin_cases i <;>
    simp [construct_fin5_tuple, tuple_l_a_P_Q_R, P, p, Q, R, a, a_le_t_minus_invR_times_J_t_eq_one, hsx, height_eq_one_when_in_ring, algebraic_integral_closure_valuation_characterization, h_base_change, derivative_eval_2, derivative_of_cubic_polynomial, cubic_polynomial_eval_localization_derivation_construction,
      ring_hom_commutes_with_inverse α hu3, ring_hom_commutes_with_inverse α h_is_unit_4, ring_hom_commutes_with_inverse α h_exp_lower_bound, ring_hom_commutes_with_inverse α h_sub_ne_zero, ring_hom_commutes_with_inverse α h2n,
      ring_hom_commutes_with_inverse α hll, div_eq_mul_inv, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, main_implication_chain_main_implication_chains_2, h_weight_2, bilinear_vanishing_main_implication, alpha_maps_27]

end section_ctx


section Val

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

abbrev valuation_subring_def_valuation_subring_approximation_5 : ValuationSubring F := (w.valuation F).valuationSubring

theorem core_norm_eq_one_iff_valuation_eq_one (x : F) : Core.adic_abv_on_spectrum w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.adic_abv_on_spectrum, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))

theorem core_norm_lt_one_iff_valuation_lt_one (x : F) : Core.adic_abv_on_spectrum w x < 1 ↔ w.valuation F x < 1 := by
  rw [Core.adic_abv_on_spectrum, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
  exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem core_norm_le_one_iff_valuation_le_one (x : F) : Core.adic_abv_on_spectrum w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.adic_abv_on_spectrum, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem valuation_subring_val_eq_one_iff_core_norm_eq_one (x : F) : (valuation_subring_def_valuation_subring_approximation_5 w).valuation x = 1 ↔ Core.adic_abv_on_spectrum w x = 1 := by
  rw [core_norm_eq_one_iff_valuation_eq_one, ((w.valuation F).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one]

theorem unit_of_core_norm_eq_one (u : valuation_subring_def_valuation_subring_approximation_5 w) (h : Core.adic_abv_on_spectrum w (u : F) = 1) : IsUnit u :=
  (ValuationSubring.valuation_eq_one_iff _ u).2 ((valuation_subring_val_eq_one_iff_core_norm_eq_one w _).2 h)

theorem valuation_mul_one_implies_each_one {a b : F} (h : Core.adic_abv_on_spectrum w (a * b) = 1) (ha : Core.adic_abv_on_spectrum w a ≤ 1)
    (hb : Core.adic_abv_on_spectrum w b ≤ 1) : Core.adic_abv_on_spectrum w a = 1 := by
  simp only [Core.adic_abv_on_spectrum, map_mul] at h ha hb ⊢
  have h0 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg a
  have h1 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg b
  nlinarith

def valuation_ideal_valuation_subring_approximation_5 (i : ℕ) : Ideal (valuation_subring_def_valuation_subring_approximation_5 w) where
  carrier := {a | w.valuation F (a : F) ≤ WithZero.exp (-(i : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact le_trans (Valuation.map_add _ _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [show ((c * a : valuation_subring_def_valuation_subring_approximation_5 w) : F) = (c : F) * a from rfl, map_mul]
    exact le_trans (mul_le_of_le_one_left' c.2) ha

theorem maximal_ideal_in_valuation_ideal_one {a : valuation_subring_def_valuation_subring_approximation_5 w} (ha : a ∈ IsLocalRing.maximalIdeal (valuation_subring_def_valuation_subring_approximation_5 w)) : a ∈ valuation_ideal_valuation_subring_approximation_5 w 1 := by
  have h := (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 ha
  show w.valuation F (a : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, Nat.cast_one, neg_add_cancel, WithZero.exp_zero]

theorem valuation_ideal_mul_valuation_subring_approximation_5 {i : ℕ} (hi : 1 ≤ i) {a b : valuation_subring_def_valuation_subring_approximation_5 w} (ha : a ∈ valuation_ideal_valuation_subring_approximation_5 w i) (hb : b ∈ valuation_ideal_valuation_subring_approximation_5 w i) :
    a * b ∈ valuation_ideal_valuation_subring_approximation_5 w (i + 1) := by
  show w.valuation F ((a * b : valuation_subring_def_valuation_subring_approximation_5 w) : F) ≤ _
  rw [show ((a * b : valuation_subring_def_valuation_subring_approximation_5 w) : F) = (a : F) * b from rfl, map_mul]
  refine le_trans (mul_le_mul' ha hb) ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  push_cast; omega

theorem valuation_ideal_contained_in_power (t : valuation_subring_def_valuation_subring_approximation_5 w) (ht : (t : F) ≠ 0) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ valuation_ideal_valuation_subring_approximation_5 w n, a ∈ Ideal.span {t ^ k} := by
  have fatou_component : w.valuation F (t : F) ≠ 0 := by simpa using ht
  refine ⟨(-((k : ℤ) * WithZero.log (w.valuation F (t : F)))).toNat + 1, by omega, fun a ha => ?_⟩
  have ha' : w.valuation F (a : F) ≤ w.valuation F ((t : F) ^ k) := by
    refine le_trans ha ?_
    rw [map_pow, ← WithZero.exp_log fatou_component, ← WithZero.exp_nsmul, WithZero.exp_log fatou_component,
      WithZero.exp_le_exp, nsmul_eq_mul]
    have := Int.self_le_toNat (-((k : ℤ) * WithZero.log (w.valuation F (t : F))))
    omega
  have main_approximation_existence_e7_padic_matrix_and_dense_action : ((t : F) ^ k) ≠ 0 := pow_ne_zero _ ht
  have hmem : (a : F) / (t : F) ^ k ∈ valuation_subring_def_valuation_subring_approximation_5 w := by
    show w.valuation F _ ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using main_approximation_existence_e7_padic_matrix_and_dense_action))).2 ha'
  refine (Ideal.mem_span_singleton').2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show (a : F) / (t : F) ^ k * ((t ^ k : valuation_subring_def_valuation_subring_approximation_5 w) : F) = a
  rw [show ((t ^ k : valuation_subring_def_valuation_subring_approximation_5 w) : F) = (t : F) ^ k from rfl]
  field_simp

end Val

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 parameter_y_at_least_one : L} {hx : x1 ∈ O} {hy : parameter_y_at_least_one ∈ O}

theorem reduction_commutes_with_algebra_map_on_polynomials (p : MvPolynomial (Fin 2) O) :
    lift_to_O O x1 parameter_y_at_least_one hx hy (algebraMap _ _ p) = eval_ring_hom_derivation_existence_localization O x1 parameter_y_at_least_one hx hy p :=
  IsLocalization.lift_eq _ _

theorem algebra_map_factors_through_constant (c : O) : algebraMap O (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (MvPolynomial.C c) := rfl

theorem reduction_of_algebra_map_is_identity (c : O) : lift_to_O O x1 parameter_y_at_least_one hx hy (algebraMap O _ c) = c := by
  rw [algebra_map_factors_through_constant, reduction_commutes_with_algebra_map_on_polynomials]; simp [eval_ring_hom_derivation_existence_localization]

theorem unit_of_reduction_is_unit (b : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (hb : IsUnit (lift_to_O O x1 parameter_y_at_least_one hx hy b)) : IsUnit b := by
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl b
  have hs : IsUnit (algebraMap _ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (s : MvPolynomial (Fin 2) O)) :=
    IsLocalization.map_units _ s
  have hp : p ∈ (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl := by
    intro hmem
    have hu : IsUnit (eval_ring_hom_derivation_existence_localization O x1 parameter_y_at_least_one hx hy p) := by
      rw [← reduction_commutes_with_algebra_map_on_polynomials, ← hps, map_mul]; exact hb.mul (hs.map _)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (RingHom.mem_ker.1 hmem)
  have hpu := IsLocalization.map_units (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (⟨p, hp⟩ : (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl)
  exact isUnit_of_mul_isUnit_left (show IsUnit (b * _) by rw [hps]; exact hpu)

theorem localization_induction_principle (Q : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (x_coord O x1 parameter_y_at_least_one hx hy)) (hY : Q (y_coord O x1 parameter_y_at_least_one hx hy))
    (bound_add_diophantine_approximation_bounds_7 : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (log_height_division_bound : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebra_map_factors_through_constant]; exact hC c
    | add p q hp hq => rw [map_add]; exact bound_add_diophantine_approximation_bounds_7 _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl b
  exact log_height_division_bound b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem derivation_inverse_unit {A : Type} [CommRing A] (d : Derivation ℤ A A) {u : A} (hu : IsUnit u)
    (hd : d u = 0) : d (Ring.inverse u) = 0 := by
  have h1 : d (u * Ring.inverse u) = 0 := by
    rw [Ring.mul_inverse_cancel u hu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at h1
  exact hu.mul_right_eq_zero.1 h1

theorem borel_step {S : Type} [CommRing S] (h_gamma_lt h_intro_79 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* S) (J J' : Ideal S)
    (h_period_domain_exists : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, h_gamma_lt b - h_intro_79 b ∈ J)
    (hO : ∀ c : O, h_gamma_lt (algebraMap O _ c) = h_intro_79 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy))
    (d1_vanishes : derivation_vanishes_on_base_derivation_existence_localization (O := O) d1) (h_d2_vanishes : derivation_vanishes_on_base_derivation_existence_localization (O := O) d2)
    (h1x : d1 (x_coord O x1 parameter_y_at_least_one hx hy) = 2 * y_coord O x1 parameter_y_at_least_one hx hy)
    (one_sub_y_ne_zero : d1 (y_coord O x1 parameter_y_at_least_one hx hy) = derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy))
    (h_d2_x_zero : d2 (x_coord O x1 parameter_y_at_least_one hx hy) = 0) (h_two_y_is_unit : d2 (y_coord O x1 parameter_y_at_least_one hx hy) = 1)
    (hy2 : IsUnit (2 * y_coord O x1 parameter_y_at_least_one hx hy)) (l hh : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (hl : h_gamma_lt l = h_intro_79 l)
    (h1l : d1 l = 0) (h_pow_ne_zero : IsUnit (d2 l)) (h_shifted_eval : h_gamma_lt hh = h_intro_79 hh) (is_unit_d1 : IsUnit (d1 hh)) :
    ∀ b, h_gamma_lt b - h_intro_79 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = h_intro_79 (Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)) *
      (h_gamma_lt (x_coord O x1 parameter_y_at_least_one hx hy) - h_intro_79 (x_coord O x1 parameter_y_at_least_one hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, fatou_component⟩ : ∃ v, v = (h_gamma_lt (y_coord O x1 parameter_y_at_least_one hx hy) - h_intro_79 (y_coord O x1 parameter_y_at_least_one hx hy)) -
      h_intro_79 (derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, h_gamma_lt b - h_intro_79 b - h_intro_79 (d1 b) * u - h_intro_79 (d2 b) * v ∈ J' := by
    refine localization_induction_principle _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, d1_vanishes c, h_d2_vanishes c]; simp
    · have h2 : h_intro_79 (2 * y_coord O x1 parameter_y_at_least_one hx hy) * h_intro_79 (Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : h_gamma_lt (x_coord O x1 parameter_y_at_least_one hx hy) - h_intro_79 (x_coord O x1 parameter_y_at_least_one hx hy) - h_intro_79 (d1 (x_coord O x1 parameter_y_at_least_one hx hy)) * u -
          h_intro_79 (d2 (x_coord O x1 parameter_y_at_least_one hx hy)) * v = 0 := by
        rw [h1x, h_d2_x_zero, map_zero, hu]
        linear_combination (-(h_gamma_lt (x_coord O x1 parameter_y_at_least_one hx hy) - h_intro_79 (x_coord O x1 parameter_y_at_least_one hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : h_gamma_lt (y_coord O x1 parameter_y_at_least_one hx hy) - h_intro_79 (y_coord O x1 parameter_y_at_least_one hx hy) - h_intro_79 (d1 (y_coord O x1 parameter_y_at_least_one hx hy)) * u -
          h_intro_79 (d2 (y_coord O x1 parameter_y_at_least_one hx hy)) * v = 0 := by
        rw [one_sub_y_ne_zero, h_two_y_is_unit, map_one, fatou_component]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : h_gamma_lt (a + b) - h_intro_79 (a + b) - h_intro_79 (d1 (a + b)) * u - h_intro_79 (d2 (a + b)) * v =
          (h_gamma_lt a - h_intro_79 a - h_intro_79 (d1 a) * u - h_intro_79 (d2 a) * v) +
            (h_gamma_lt b - h_intro_79 b - h_intro_79 (d1 b) * u - h_intro_79 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : h_gamma_lt (a * b) - h_intro_79 (a * b) - h_intro_79 (d1 (a * b)) * u - h_intro_79 (d2 (a * b)) * v =
          h_intro_79 a * (h_gamma_lt b - h_intro_79 b - h_intro_79 (d1 b) * u - h_intro_79 (d2 b) * v) +
            h_intro_79 b * (h_gamma_lt a - h_intro_79 a - h_intro_79 (d1 a) * u - h_intro_79 (d2 a) * v) +
            (h_gamma_lt a - h_intro_79 a) * (h_gamma_lt b - h_intro_79 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (h_period_domain_exists _ _ (hδ a) (hδ b))
    · intro a s hs h_s_q_le_eta h_intro_55
      have e : h_intro_79 s * (h_gamma_lt a - h_intro_79 a - h_intro_79 (d1 a) * u - h_intro_79 (d2 a) * v) =
          (h_gamma_lt (a * s) - h_intro_79 (a * s) - h_intro_79 (d1 (a * s)) * u - h_intro_79 (d2 (a * s)) * v) -
            h_intro_79 a * (h_gamma_lt s - h_intro_79 s - h_intro_79 (d1 s) * u - h_intro_79 (d2 s) * v) -
            (h_gamma_lt a - h_intro_79 a) * (h_gamma_lt s - h_intro_79 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map h_intro_79), e]
      exact J'.sub_mem (J'.sub_mem h_intro_55 (J'.mul_mem_left _ h_s_q_le_eta)) (h_period_domain_exists _ _ (hδ a) (hδ s))
  have h_vec_mul_zero : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (h_pow_ne_zero.map h_intro_79)).1 h
  have u_in_recurrence : u ∈ J' := by
    have h := hE hh
    rw [h_shifted_eval, sub_self, zero_sub] at h
    have e : h_intro_79 (d1 hh) * u = -(-(h_intro_79 (d1 hh) * u) - h_intro_79 (d2 hh) * v) - h_intro_79 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (is_unit_d1.map h_intro_79)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ h_vec_mul_zero)
  intro b
  have e : h_gamma_lt b - h_intro_79 b = (h_gamma_lt b - h_intro_79 b - h_intro_79 (d1 b) * u - h_intro_79 (d2 b) * v) + h_intro_79 (d1 b) * u +
      h_intro_79 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ u_in_recurrence)) (J'.mul_mem_left _ h_vec_mul_zero)

end Ring

section Sums

theorem taylor_expansion_zero_deriv {A O : Type} [CommRing A] [CommRing O] (derivative_extension_analytic : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : derivative_extension_analytic b = 0) :
    ∑ j ∈ Finset.range (k + 1), α ((⇑derivative_extension_analytic)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) = α b := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hb, elliptic_torsion_conjecture.G.iterated_derivation_exponential.iterated_derivative_vanishing_derivation_aeval_transfer, map_zero, zero_mul, zero_mul]]
  simp

theorem taylor_expansion_unit_deriv {A O : Type} [CommRing A] [CommRing O] (derivative_extension_analytic : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : derivative_extension_analytic b = 1) :
    ∑ j ∈ Finset.range (k + 2), α ((⇑derivative_extension_analytic)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) =
      α b + t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb,
      Derivation.map_one_eq_zero, elliptic_torsion_conjecture.G.iterated_derivation_exponential.iterated_derivative_vanishing_derivation_aeval_transfer, map_zero, zero_mul, zero_mul]]
  simp [hb]
  ring

theorem point_some_eq_of_eq {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {x y x' y' : E}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (ex : x = x') (eval_mv_poly_map : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst ex; subst eval_mv_poly_map; rfl

end Sums

section approx_mod_integer

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem main_approximation_theorem_valuation_subring_approximation_5 {x1 parameter_y_at_least_one : F} {hx : x1 ∈ valuation_subring_def_valuation_subring_approximation_5 w} {hy : parameter_y_at_least_one ∈ valuation_subring_def_valuation_subring_approximation_5 w} (N k : ℕ) (from_membership : 1 ≤ k)
    (β : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy →+* valuation_subring_def_valuation_subring_approximation_5 w)
    (derivative_extension_analytic d1 vanishing_on_invertible_R_matrices : Derivation ℤ (localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy))
    (h_flat_case_cond : valuation_subring_def_valuation_subring_approximation_5 w) (height_of_finite_family_nonneg : (h_flat_case_cond : F) ≠ 0) (htm : h_flat_case_cond ∈ IsLocalRing.maximalIdeal (valuation_subring_def_valuation_subring_approximation_5 w))
    (t_in_o : h_flat_case_cond = β (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) - lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy))
    (ψ : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy →+* valuation_subring_def_valuation_subring_approximation_5 w ⧸ Ideal.span {h_flat_case_cond ^ k})
    (hψ : ∀ b, ψ b = Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy ((⇑derivative_extension_analytic)^[j] b) * h_flat_case_cond ^ j * Ring.inverse (j.factorial : valuation_subring_def_valuation_subring_approximation_5 w)))
    (iterated_exp_result : ∀ b, β b - lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy b ∈ IsLocalRing.maximalIdeal (valuation_subring_def_valuation_subring_approximation_5 w))
    (h_beta_fixes : ∀ c : valuation_subring_def_valuation_subring_approximation_5 w, β (algebraMap (valuation_subring_def_valuation_subring_approximation_5 w) _ c) = c) (h_beta_maps_to_zero : β (x_minus_base (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N) = 0)
    (closed_under_d : derivation_vanishes_on_base_derivation_existence_localization (O := valuation_subring_def_valuation_subring_approximation_5 w) derivative_extension_analytic) (h_analytic_4 : derivative_extension_analytic (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = 1)
    (h_deriv_zero : derivative_extension_analytic (x_minus_base (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N) = 0)
    (lift_to_o_zero : lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy (x_minus_base (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N) = 0)
    (d1_vanishes : derivation_vanishes_on_base_derivation_existence_localization (O := valuation_subring_def_valuation_subring_approximation_5 w) d1) (h1x : d1 (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = 2 * y_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)
    (one_sub_y_ne_zero : d1 (y_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = derivative_eval_2 (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy))
    (h1l : d1 (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = 0) (is_unit_d1 : IsUnit (d1 (x_minus_base (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N)))
    (derivation_vanishes : derivation_vanishes_on_base_derivation_existence_localization (O := valuation_subring_def_valuation_subring_approximation_5 w) vanishing_on_invertible_R_matrices) (h_vanishes_4 : vanishing_on_invertible_R_matrices (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = 0)
    (h_vanishing_eq_one : vanishing_on_invertible_R_matrices (y_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = 1) (h_pow_ne_zero : IsUnit (vanishing_on_invertible_R_matrices (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)))
    (hy2 : IsUnit (2 * y_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)) (b : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) :
    β b - ∑ j ∈ Finset.range k, lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy ((⇑derivative_extension_analytic)^[j] b) * h_flat_case_cond ^ j *
      Ring.inverse (j.factorial : valuation_subring_def_valuation_subring_approximation_5 w) ∈ Ideal.span {h_flat_case_cond ^ k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbase : ∀ b, (Ideal.Quotient.mk (Ideal.span {h_flat_case_cond ^ (k' + 1)})).comp β b - ψ b ∈ (valuation_ideal_valuation_subring_approximation_5 w 1).map (Ideal.Quotient.mk (Ideal.span {h_flat_case_cond ^ (k' + 1)})) := by
    intro b
    rw [RingHom.comp_apply, hψ, ← map_sub]
    apply Ideal.mem_map_of_mem
    apply maximal_ideal_in_valuation_ideal_one
    rw [Finset.sum_range_succ']
    have hs : ∑ j ∈ Finset.range k', lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy ((⇑derivative_extension_analytic)^[j + 1] b) * h_flat_case_cond ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : valuation_subring_def_valuation_subring_approximation_5 w) ∈ IsLocalRing.maximalIdeal (valuation_subring_def_valuation_subring_approximation_5 w) :=
      Ideal.sum_mem _ fun j _ => by
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htm))
    have e : β b - (∑ j ∈ Finset.range k', lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy ((⇑derivative_extension_analytic)^[j + 1] b) * h_flat_case_cond ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : valuation_subring_def_valuation_subring_approximation_5 w) + lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy ((⇑derivative_extension_analytic)^[0] b) * h_flat_case_cond ^ 0 *
        Ring.inverse ((0 : ℕ).factorial : valuation_subring_def_valuation_subring_approximation_5 w)) = (β b - lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy b) -
        ∑ j ∈ Finset.range k', lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy ((⇑derivative_extension_analytic)^[j + 1] b) * h_flat_case_cond ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : valuation_subring_def_valuation_subring_approximation_5 w) := by
      simp; ring
    rw [e]; exact Ideal.sub_mem _ (iterated_exp_result b) hs
  have cubic_diophantine_bound_for_helper_fn : ∀ i, 1 ≤ i → ∀ b, (Ideal.Quotient.mk (Ideal.span {h_flat_case_cond ^ (k' + 1)})).comp β b - ψ b ∈
      (valuation_ideal_valuation_subring_approximation_5 w i).map (Ideal.Quotient.mk (Ideal.span {h_flat_case_cond ^ (k' + 1)})) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      refine borel_step ((Ideal.Quotient.mk (Ideal.span {h_flat_case_cond ^ (k' + 1)})).comp β) ψ _ _ ?_ ih ?_ d1 vanishing_on_invertible_R_matrices d1_vanishes derivation_vanishes h1x one_sub_y_ne_zero h_vanishes_4 h_vanishing_eq_one
        hy2 (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) (x_minus_base (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N) ?_ h1l h_pow_ne_zero ?_ is_unit_d1
      · intro a c ha hc
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
        obtain ⟨c', hc', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ (valuation_ideal_mul_valuation_subring_approximation_5 w hi ha' hc')
      · intro c
        rw [RingHom.comp_apply, h_beta_fixes, hψ, taylor_expansion_zero_deriv _ _ _ _ _ (closed_under_d c), reduction_of_algebra_map_is_identity]
      · rw [RingHom.comp_apply, hψ]
        refine Ideal.Quotient.eq.2 ?_
        rcases k' with _ | k''
        · simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, pow_zero,
            Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, mul_one, ← t_in_o]
          exact Ideal.subset_span (by simp)
        · rw [taylor_expansion_unit_deriv _ _ _ _ _ h_analytic_4, show β (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) - (lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) + h_flat_case_cond) = 0 by rw [t_in_o]; ring]
          exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, hψ, h_beta_maps_to_zero, taylor_expansion_zero_deriv _ _ _ _ _ h_deriv_zero, lift_to_o_zero]
  obtain ⟨n, hn1, hn⟩ := valuation_ideal_contained_in_power w h_flat_case_cond height_of_finite_family_nonneg (k' + 1)
  obtain ⟨a, ha, hae⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (cubic_diophantine_bound_for_helper_fn n hn1 b)
  have h0 : (Ideal.Quotient.mk (Ideal.span {h_flat_case_cond ^ (k' + 1)})) (β b) - ψ b = 0 := by
    rw [← RingHom.comp_apply (Ideal.Quotient.mk (Ideal.span {h_flat_case_cond ^ (k' + 1)})) β, ← hae]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hn a ha)
  rw [hψ, ← map_sub] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end approx_mod_integer

end

end elliptic_torsion_conjecture.L.valuation_subring_approximation_3

namespace elliptic_torsion_conjecture.L

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.L.valuation_subring_approximation_3 NumberField IsDedekindDomain

theorem derivation_existence_uniqueness_symplectic (h_main_7 : main_existence_statement_derivation_existence_localization) (deriv_existence : derivation_existence_statement) (derivation_uniqueness_psd : derivation_uniqueness_and_power_series) : gram_determinant_bounds := by
  intro F _ _ _ w N k le_E_j x1 parameter_y_at_least_one l' h_measure_of_cell h_nonsingular h h' prime_ideal_div_tools add_order_eq_n h_base_change h_submodule_map_zero h_decomp_7 hwk wl_pos h_intro_var_29 h_final_3
    kernel_nonzero_app hdx hdy kernel_nonzero
  have hle : ∀ n : ℕ, Core.adic_abv_on_spectrum w (n : F) ≤ 1 := fun n =>
    NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n
  have h_two_pow_bound : Core.adic_abv_on_spectrum w 2 ≤ 1 := by
    have := hle 2; rwa [Nat.cast_ofNat] at this
  have h2 : Core.adic_abv_on_spectrum w 2 = 1 := valuation_mul_one_implies_each_one w h_submodule_map_zero h_two_pow_bound (hle N)
  have hN1 : Core.adic_abv_on_spectrum w (N : F) = 1 := valuation_mul_one_implies_each_one w (by rwa [mul_comm] at h_submodule_map_zero) (hle N) h_two_pow_bound
  have h_formally_rational_3 : valuation_conditions_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) le_E_j N := ⟨(valuation_subring_val_eq_one_iff_core_norm_eq_one w _).2 h_submodule_map_zero, (valuation_subring_val_eq_one_iff_core_norm_eq_one w _).2 h_decomp_7,
    (valuation_subring_val_eq_one_iff_core_norm_eq_one w _).2 wl_pos, (valuation_subring_val_eq_one_iff_core_norm_eq_one w _).2 h_intro_var_29⟩
  obtain ⟨hx, hy, -, -, hy2, -, hxx, h_last_bound_2, hmul⟩ := h_main_7 F le_E_j x1 parameter_y_at_least_one h N (valuation_subring_def_valuation_subring_approximation_5 w) prime_ideal_div_tools add_order_eq_n h_formally_rational_3
  obtain ⟨d1, d1_vanishes, h1x, one_sub_y_ne_zero, h1l, -, lift_to_o_zero, -, is_unit_d1⟩ :=
    deriv_existence F le_E_j x1 parameter_y_at_least_one h N (valuation_subring_def_valuation_subring_approximation_5 w) prime_ideal_div_tools add_order_eq_n h_formally_rational_3 hx hy
  obtain ⟨⟨derivative_extension_analytic, closed_under_d, h_analytic_4, h_deriv_zero⟩, hΦ⟩ := derivation_uniqueness_psd F le_E_j x1 parameter_y_at_least_one h N (valuation_subring_def_valuation_subring_approximation_5 w) prime_ideal_div_tools add_order_eq_n h_formally_rational_3 hx hy
  obtain ⟨-, -, -, -, -, h_deg⟩ := hΦ derivative_extension_analytic closed_under_d h_analytic_4 h_deriv_zero
  have hc : ∀ (i : Fin 5) (j : ℕ),
      ((lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy ((⇑derivative_extension_analytic)^[j] (construct_fin5_tuple (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N i)) : valuation_subring_def_valuation_subring_approximation_5 w) : F) =
        MvPolynomial.aeval (tuple_l_a_P_Q_R le_E_j (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) := by
    intro i j
    have e := congrArg (PowerSeries.coeff j) (h_deg i)
    simp only [elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations, PowerSeries.coeff_mk, RingHom.comp_apply] at e
    exact smul_right_injective F (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))) e
  have h_degree_bound_15 : h_measure_of_cell - x1 ∈ valuation_subring_def_valuation_subring_approximation_5 w := le_of_lt ((core_norm_lt_one_iff_valuation_lt_one w _).1 hdx)
  have h_renamed : h_nonsingular - parameter_y_at_least_one ∈ valuation_subring_def_valuation_subring_approximation_5 w := le_of_lt ((core_norm_lt_one_iff_valuation_lt_one w _).1 hdy)
  have hx' : h_measure_of_cell ∈ valuation_subring_def_valuation_subring_approximation_5 w := by simpa using (valuation_subring_def_valuation_subring_approximation_5 w).add_mem _ _ hx h_degree_bound_15
  have hy' : h_nonsingular ∈ valuation_subring_def_valuation_subring_approximation_5 w := by simpa using (valuation_subring_def_valuation_subring_approximation_5 w).add_mem _ _ hy h_renamed
  have h_deriv_on_ratfunc : (⟨h_measure_of_cell, hx'⟩ : valuation_subring_def_valuation_subring_approximation_5 w) - ⟨x1, hx⟩ ∈ IsLocalRing.maximalIdeal (valuation_subring_def_valuation_subring_approximation_5 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((core_norm_lt_one_iff_valuation_lt_one w _).1 hdx)
  have monomial_degree_lt : (⟨h_nonsingular, hy'⟩ : valuation_subring_def_valuation_subring_approximation_5 w) - ⟨parameter_y_at_least_one, hy⟩ ∈ IsLocalRing.maximalIdeal (valuation_subring_def_valuation_subring_approximation_5 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((core_norm_lt_one_iff_valuation_lt_one w _).1 hdy)
  have hres : (IsLocalRing.residue (valuation_subring_def_valuation_subring_approximation_5 w)).comp (eval_ring_hom_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) h_measure_of_cell h_nonsingular hx' hy') =
      (IsLocalRing.residue (valuation_subring_def_valuation_subring_approximation_5 w)).comp (eval_ring_hom_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [eval_ring_hom_derivation_existence_localization]) (fun i => ?_)
    fin_cases i
    · simp only [RingHom.comp_apply, eval_ring_hom_derivation_existence_localization, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 h_deriv_on_ratfunc
    · simp only [RingHom.comp_apply, eval_ring_hom_derivation_existence_localization, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 monomial_degree_lt
  obtain ⟨β, hβ⟩ : ∃ β : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy →+* valuation_subring_def_valuation_subring_approximation_5 w,
      ∀ p, β (algebraMap _ _ p) = eval_ring_hom_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) h_measure_of_cell h_nonsingular hx' hy' p :=
    ⟨IsLocalization.lift (M := (prime_ideal (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy).primeCompl)
      (g := eval_ring_hom_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) h_measure_of_cell h_nonsingular hx' hy') fun u =>
        (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 (by
          exact (RingHom.congr_fun hres u).symm.trans h0)),
     fun p => IsLocalization.lift_eq _ _⟩
  have h_beta_fixes : ∀ c : valuation_subring_def_valuation_subring_approximation_5 w, β (algebraMap (valuation_subring_def_valuation_subring_approximation_5 w) _ c) = c := fun c => by
    rw [algebra_map_factors_through_constant, hβ]; simp [eval_ring_hom_derivation_existence_localization]
  have h_mv_eval_eq : β (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = ⟨h_measure_of_cell, hx'⟩ := by rw [x_coord, hβ]; simp [eval_ring_hom_derivation_existence_localization]
  have h_beta_y_coord_eq : β (y_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = ⟨h_nonsingular, hy'⟩ := by rw [y_coord, hβ]; simp [eval_ring_hom_derivation_existence_localization]
  have iterated_exp_result : ∀ b, β b - lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy b ∈ IsLocalRing.maximalIdeal (valuation_subring_def_valuation_subring_approximation_5 w) := by
    have e : (IsLocalRing.residue (valuation_subring_def_valuation_subring_approximation_5 w)).comp β =
        (IsLocalRing.residue (valuation_subring_def_valuation_subring_approximation_5 w)).comp (lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) := by
      refine IsLocalization.ringHom_ext (prime_ideal (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy).primeCompl (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hβ, reduction_commutes_with_algebra_map_on_polynomials]
      exact RingHom.congr_fun hres p
    intro b; exact Ideal.Quotient.eq.1 (RingHom.congr_fun e b)
  obtain ⟨α, hα⟩ : ∃ α : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy →+* F, α = (algebraMap (valuation_subring_def_valuation_subring_approximation_5 w) F).comp β :=
    ⟨_, rfl⟩
  have h_log_bound_9 : ∀ b, α b = (β b : F) := fun b => by rw [hα]; rfl
  have hαx : α (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = h_measure_of_cell := by rw [h_log_bound_9, h_mv_eval_eq]
  have alpha_y_coord_eq : α (y_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = h_nonsingular := by rw [h_log_bound_9, h_beta_y_coord_eq]
  have hxx' : h_measure_of_cell * (h_measure_of_cell - 1) ≠ 0 := by
    have := (hxx.map α).ne_zero
    rwa [map_mul, map_sub, map_one, hαx] at this
  have h_alpha_eq : α (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = l' := by
    have e : α (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = h_measure_of_cell - h_nonsingular ^ 2 * (h_measure_of_cell * (h_measure_of_cell - 1))⁻¹ := by
      rw [lambda_slope, map_sub, map_mul, map_pow, ring_hom_commutes_with_inverse α hxx, map_mul, map_sub, map_one, hαx, alpha_y_coord_eq]
    have heq := h'.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one] at heq
    have h_sq_eq_product : h_nonsingular ^ 2 = h_measure_of_cell * (h_measure_of_cell - 1) * (h_measure_of_cell - l') := by linear_combination heq
    rw [e, h_sq_eq_product, mul_comm (h_measure_of_cell * (h_measure_of_cell - 1)) (h_measure_of_cell - l'), mul_assoc, mul_inv_cancel₀ hxx', mul_one]
    ring
  subst h_alpha_eq
  have span_adjoin_property : ∀ i, 0 < i → i < N → ∃ hi : (augmented_label (α (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular
      (α (point_recursion (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy i).1) (α (point_recursion (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy i).2),
      Point.some _ _ hi = i • Point.some h_measure_of_cell h_nonsingular h' := by
    intro i kernel_preservation_bounded_height_polynomials_and_eigenform_exi epsilon_bound_v2
    obtain ⟨h1, hi, e⟩ := hmul F α i kernel_preservation_bounded_height_polynomials_and_eigenform_exi epsilon_bound_v2
    exact ⟨hi, by rw [e, point_some_eq_of_eq h1 h' hαx alpha_y_coord_eq]⟩
  have h_not_in_ideal_4 : ∀ i, 0 < i → i < N →
      X_sub_C_ne_zero_2 (i • Point.some h_measure_of_cell h_nonsingular h') = α (point_recursion (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy i).1 := by
    intro i kernel_preservation_bounded_height_polynomials_and_eigenform_exi epsilon_bound_v2; obtain ⟨hi, e⟩ := span_adjoin_property i kernel_preservation_bounded_height_polynomials_and_eigenform_exi epsilon_bound_v2; rw [← e]; rfl
  have forall_b_finsupp : ∀ b : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy,
      Core.adic_abv_on_spectrum w (algebraMap (valuation_subring_def_valuation_subring_approximation_5 w) F (lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy b)) = 1 → IsUnit b :=
    fun b hb => unit_of_reduction_is_unit b (unit_of_core_norm_eq_one w _ hb)
  have hu2 : IsUnit (2 : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) :=
    forall_b_finsupp _ (by rw [map_ofNat, map_ofNat]; exact h2)
  have hu3 : IsUnit (3 : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) :=
    forall_b_finsupp _ (by rw [map_ofNat, map_ofNat]; exact h_decomp_7)
  have h_is_unit_4 : IsUnit (N : localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) :=
    forall_b_finsupp _ (by rw [map_natCast, map_natCast]; exact hN1)
  have hul : IsUnit (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) :=
    forall_b_finsupp _ (by rw [ValuationSubring.algebraMap_apply, h_last_bound_2]; exact wl_pos)
  have h_unit_slope_minus_one : IsUnit (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy - 1) := forall_b_finsupp _ (by
    rw [map_sub, map_one, map_sub, map_one, ValuationSubring.algebraMap_apply, h_last_bound_2]
    have e := (NumberField.HeightOneSpectrum.adicAbv F w).map_sub (1 : F) le_E_j
    show NumberField.HeightOneSpectrum.adicAbv F w (le_E_j - 1) = 1
    rw [← e]; exact h_intro_var_29)
  have h_x_coordinate := division_polynomial_x_coordinate_formula α N (by omega) hu2 hu3 h_is_unit_4 hul h_unit_slope_minus_one h_measure_of_cell h_nonsingular h' h_base_change h_not_in_ideal_4
  have h_alpha_eq_zero : α (x_minus_base (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N) = 0 := by
    obtain ⟨hi, e⟩ := span_adjoin_property (N - 1) (by omega) (by omega)
    have hneg : (N - 1) • Point.some h_measure_of_cell h_nonsingular h' = -Point.some h_measure_of_cell h_nonsingular h' := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← h_base_change, addOrderOf_nsmul_eq_zero]
    rw [hneg, Point.neg_some] at e
    have ex := (Point.some.inj e).1
    rw [x_minus_base, map_sub, ex, hαx, sub_self]
  have h_beta_maps_to_zero : β (x_minus_base (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N) = 0 := Subtype.ext (by rw [← h_log_bound_9, h_alpha_eq_zero]; rfl)
  obtain ⟨h_flat_case_cond, t_in_o⟩ : ∃ h_flat_case_cond : valuation_subring_def_valuation_subring_approximation_5 w, h_flat_case_cond = β (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) -
      lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) := ⟨_, rfl⟩
  have htF : (h_flat_case_cond : F) = α (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) - le_E_j := by rw [t_in_o, ← h_last_bound_2, h_log_bound_9]; rfl
  have htm : h_flat_case_cond ∈ IsLocalRing.maximalIdeal (valuation_subring_def_valuation_subring_approximation_5 w) := t_in_o ▸ iterated_exp_result _
  have height_of_finite_family_nonneg : (h_flat_case_cond : F) ≠ 0 := by rw [htF]; exact sub_ne_zero.2 kernel_nonzero
  have hk : IsUnit (k.factorial : valuation_subring_def_valuation_subring_approximation_5 w) := unit_of_core_norm_eq_one w _ (by
    rw [show ((k.factorial : valuation_subring_def_valuation_subring_approximation_5 w) : F) = (k.factorial : F) from
      map_natCast (algebraMap (valuation_subring_def_valuation_subring_approximation_5 w) F) _]; exact hwk)
  obtain ⟨ψ, hψ⟩ := elliptic_torsion_conjecture.G.taylor_expansion_mod_t_power_result (localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) (valuation_subring_def_valuation_subring_approximation_5 w) derivative_extension_analytic (lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)
    h_flat_case_cond k hk
  obtain ⟨vanishing_on_invertible_R_matrices, hdy, -⟩ := elliptic_torsion_conjecture.G.derivation_extension_localization_result ℤ (MvPolynomial (Fin 2) (valuation_subring_def_valuation_subring_approximation_5 w)) (localization_at_prime_derivation_existence_localization (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)
    (prime_ideal (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy).primeCompl ((MvPolynomial.pderiv 1).restrictScalars ℤ)
  have h_vanishes_4 : vanishing_on_invertible_R_matrices (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = 0 := by rw [x_coord, hdy]; simp
  have h_vanishing_eq_one : vanishing_on_invertible_R_matrices (y_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = 1 := by rw [y_coord, hdy]; simp
  have derivation_vanishes : derivation_vanishes_on_base_derivation_existence_localization (O := valuation_subring_def_valuation_subring_approximation_5 w) vanishing_on_invertible_R_matrices := fun c => by rw [algebra_map_factors_through_constant, hdy]; simp
  have h_pow_ne_zero : IsUnit (vanishing_on_invertible_R_matrices (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)) := by
    have hinv : vanishing_on_invertible_R_matrices (Ring.inverse (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy * (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy - 1))) = 0 :=
      derivation_inverse_unit vanishing_on_invertible_R_matrices hxx (by
        rw [Derivation.leibniz, map_sub, h_vanishes_4, Derivation.map_one_eq_zero]; simp)
    have e : vanishing_on_invertible_R_matrices (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy) = -(2 * y_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy *
        Ring.inverse (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy * (x_coord (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy - 1))) := by
      rw [lambda_slope, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hinv, h_vanishes_4, h_vanishing_eq_one]; simp; ring
    rw [e]; exact (hy2.mul (isUnit_ringInverse.2 hxx)).neg
  have hcong : ∀ b, β b - ∑ j ∈ Finset.range k, lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy ((⇑derivative_extension_analytic)^[j] b) * h_flat_case_cond ^ j *
      Ring.inverse (j.factorial : valuation_subring_def_valuation_subring_approximation_5 w) ∈ Ideal.span {h_flat_case_cond ^ k} := by
    rcases Nat.eq_zero_or_pos k with transition_matrix_existence | from_membership
    · subst transition_matrix_existence; intro b; simp
    exact main_approximation_theorem_valuation_subring_approximation_5 w N k from_membership β derivative_extension_analytic d1 vanishing_on_invertible_R_matrices h_flat_case_cond height_of_finite_family_nonneg htm t_in_o ψ hψ iterated_exp_result h_beta_fixes h_beta_maps_to_zero closed_under_d h_analytic_4 h_deriv_zero lift_to_o_zero
      d1_vanishes h1x one_sub_y_ne_zero h1l (unit_of_reduction_is_unit _ is_unit_d1) derivation_vanishes h_vanishes_4 h_vanishing_eq_one h_pow_ne_zero hy2
  have tuple_l_eq : ∀ i, tuple_l_a_P_Q_R le_E_j (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)) i =
      ((lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy (construct_fin5_tuple (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N i) : valuation_subring_def_valuation_subring_approximation_5 w) : F) := by
    intro i; have e := hc i 0
    simp only [Function.iterate_zero, id, MvPolynomial.aeval_X] at e; exact e.symm
  have h_tuple_eq_2 : ∀ i, tuple_l_a_P_Q_R (α (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some h_measure_of_cell h_nonsingular h')) i =
      ((β (construct_fin5_tuple (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N i) : valuation_subring_def_valuation_subring_approximation_5 w) : F) := fun i => by rw [← h_x_coordinate, h_log_bound_9]
  have zero_character_bounded_denominator : tuple_l_a_P_Q_R (α (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some h_measure_of_cell h_nonsingular h')) 0 -
      tuple_l_a_P_Q_R le_E_j (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)) 0 = (h_flat_case_cond : F) := by
    rw [htF]; simp [tuple_l_a_P_Q_R]
  unfold Core.graded_valuation_witt_vectors
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i _ => ?_⟩
  · rw [tuple_l_eq]; exact (lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy _).2
  · rw [h_tuple_eq_2]; exact (β _).2
  · rw [zero_character_bounded_denominator]
    exact (core_norm_lt_one_iff_valuation_lt_one w _).2 ((Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 htm)
  · rw [zero_character_bounded_denominator]
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hcong (construct_fin5_tuple (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N i))
    have h_circle_avg : algebraMap (valuation_subring_def_valuation_subring_approximation_5 w) F (∑ j ∈ Finset.range k, lift_to_O (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy
        ((⇑derivative_extension_analytic)^[j] (construct_fin5_tuple (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy N i)) * h_flat_case_cond ^ j * Ring.inverse (j.factorial : valuation_subring_def_valuation_subring_approximation_5 w)) =
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (tuple_l_a_P_Q_R le_E_j (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (h_flat_case_cond : F) ^ j / (j.factorial : F) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_pow,
        ring_hom_commutes_with_inverse _ (elliptic_torsion_conjecture.G.iterated_derivation_exponential.factorial_isUnit_of_le hk (by simp at hj; omega)), map_natCast,
        div_eq_mul_inv, ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, hc i j]
    have e : tuple_l_a_P_Q_R (α (lambda_slope (valuation_subring_def_valuation_subring_approximation_5 w) x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some h_measure_of_cell h_nonsingular h')) i -
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (tuple_l_a_P_Q_R le_E_j (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (h_flat_case_cond : F) ^ j / (j.factorial : F) =
        (c : F) * (h_flat_case_cond : F) ^ k := by
      rw [h_tuple_eq_2, ← h_circle_avg]
      have := congrArg (algebraMap (valuation_subring_def_valuation_subring_approximation_5 w) F) hc'
      rw [map_mul, map_pow, map_sub] at this
      simp only [ValuationSubring.algebraMap_apply] at this ⊢
      rw [← this]
    rw [e]
    simp only [Core.adic_abv_on_spectrum, map_mul, map_pow]
    have from_membership : NumberField.HeightOneSpectrum.adicAbv F w (k.factorial : F) = 1 := hwk
    have hc1 : NumberField.HeightOneSpectrum.adicAbv F w (c : F) ≤ 1 := (core_norm_le_one_iff_valuation_le_one w _).2 c.2
    rw [from_membership, one_mul]
    exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc1

theorem helper_lemma : elliptic_torsion_conjecture.L.gram_determinant_bounds := derivation_existence_uniqueness_symplectic main_existence_statement_under_valuation_conditions derivation_existence_with_boundary_conditions main_result_unconditional_wrapper

end elliptic_torsion_conjecture.L
