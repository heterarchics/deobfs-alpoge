import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace coefficient_convolution

def coeff_extension (Q : ℂ[X]) (n : ℤ) : ℂ := if 0 ≤ n then Q.coeff n.toNat else 0

def sig (p Z : ℂ⸨X⸩) (n : ℤ) : ℂ := -(Z * p ^ (-n - 1)).coeff (-1)

def conv (P : ℂ[X]) (R : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * R (n - i)

lemma coeff_extension_injective {P Q : ℂ[X]} (h : coeff_extension P = coeff_extension Q) : P = Q := by
  ext n
  have := congrFun h n
  simpa [coeff_extension] using this

lemma coeff_extension_negative_zero (Q : ℂ[X]) {n : ℤ} (h : n < 0) : coeff_extension Q n = 0 := by
  simp [coeff_extension, not_le.mpr h]

lemma coeff_extension_above_degree_zero (Q : ℂ[X]) {n : ℤ} (h : (Q.natDegree : ℤ) < n) : coeff_extension Q n = 0 := by
  unfold coeff_extension
  split_ifs with h0
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt; omega
  · rfl

lemma coeff_extension_additive {ι : Type} (s : Finset ι) (P : ι → ℂ[X]) :
    coeff_extension (∑ i ∈ s, P i) = ∑ i ∈ s, coeff_extension (P i) := by
  funext n
  simp only [coeff_extension, Finset.sum_apply]
  split_ifs <;> simp [Polynomial.finsetSum_coeff]

lemma convolution_product_coefficient (P Q : ℂ[X]) : conv P (coeff_extension Q) = coeff_extension (P * Q) := by
  funext n
  unfold conv
  rcases lt_or_ge n 0 with hn | hn
  · rw [coeff_extension_negative_zero _ hn]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_extension_negative_zero _ (by omega), mul_zero]
  · lift n to ℕ using hn
    have hP : P * Q = (∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i) * Q := by
      rw [← Polynomial.as_sum_range_C_mul_X_pow P]
    simp only [coeff_extension, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [hP, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · congr 2; omega
    · omega
    · omega
    · simp

lemma conv_sub (P : ℂ[X]) (R S : ℤ → ℂ) : conv P (R - S) = conv P R - conv P S := by
  funext n
  simp [conv, mul_sub, Finset.sum_sub_distrib]

lemma conv_zero_seq (P : ℂ[X]) : conv P 0 = 0 := by
  funext n
  simp [conv]

lemma conv_eq_zero_imp_eq_zero {D : ℂ[X]} (hD : D ≠ 0) {S : ℤ → ℂ} (N : ℤ) (hS : ∀ n, N ≤ n → S n = 0)
    (h : conv D S = 0) : S = 0 := by
  classical
  by_contra kernel_nonzero
  have hex : ∃ m, S m ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact kernel_nonzero (funext h')
  obtain ⟨M, hM, h_comap_ideal⟩ := Int.exists_greatest_of_bdd (P := fun m => S m ≠ 0)
    ⟨N, fun m hm => by
      by_contra hlt
      push_neg at hlt
      exact hm (hS m hlt.le)⟩ hex
  have hc := congrFun h (M + D.natDegree)
  unfold conv at hc
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, add_sub_cancel_right] at hc
  · exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD) hM hc
  · intro i hi
    rw [Finset.mem_range] at hi
    have : S (M + D.natDegree - i) = 0 := by
      by_contra hc'
      have := h_comap_ideal _ hc'
      omega
    rw [this, mul_zero]

lemma exists_poly_from_finitely_supported_seq (R : ℤ → ℂ) (N : ℕ) (h1 : ∀ n < 0, R n = 0) (h2 : ∀ n : ℤ, N ≤ n → R n = 0) :
    ∃ Q : ℂ[X], coeff_extension Q = R := by
  classical
  refine ⟨∑ i ∈ Finset.range N, C (R i) * X ^ i, funext fun n => ?_⟩
  unfold coeff_extension
  split_ifs with hn
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · congr; omega
    · rw [Finset.mem_range] at h
      exact (h2 n (by omega)).symm
  · exact (h1 n (by omega)).symm

lemma has_pole_order_neg {j : ℕ} {y : ℂ⸨X⸩} (h : leading_term_at_k j y) : y ≠ 0 ∧ y.order = -(j : ℤ) := by
  have kernel_nonzero : y ≠ 0 := by
    intro h0
    have := h.1
    rw [h0] at this
    simp at this
  refine ⟨kernel_nonzero, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push_neg at hlt
  have hl := HahnSeries.leadingCoeff_ne_zero.mpr kernel_nonzero
  rw [HahnSeries.leadingCoeff_eq] at hl
  exact hl (h.2 _ hlt)

lemma order_pow_coefficient_convolution {x : ℂ⸨X⸩} (hx : x ≠ 0) (m : ℤ) : (x ^ m).order = m * x.order := by
  have key : ∀ n : ℕ, (x ^ n).order = n * x.order := fun n => by
    simp [HahnSeries.order_pow, nsmul_eq_mul]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using key n
  · rw [zpow_neg, zpow_natCast]
    have hp : x ^ n ≠ 0 := pow_ne_zero _ hx
    have h1 := HahnSeries.order_mul hp (inv_ne_zero hp)
    rw [mul_inv_cancel₀ hp, HahnSeries.order_one, key n] at h1
    push_cast
    linarith

section
variable {p : ℂ⸨X⸩}

lemma sig_p_sub (Z W : ℂ⸨X⸩) : sig p (Z - W) = sig p Z - sig p W := by
  funext n
  simp [sig, sub_mul, HahnSeries.coeff_sub]
  ring

lemma sig_p_finset_sum {ι : Type} (s : Finset ι) (Z : ι → ℂ⸨X⸩) :
    sig p (∑ i ∈ s, Z i) = ∑ i ∈ s, sig p (Z i) := by
  funext n
  simp [sig, Finset.sum_mul, HahnSeries.coeff_sum, Finset.sum_apply]

lemma coeff_algebraMap_mul (c : ℂ) (Z : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * Z).coeff n = c * Z.coeff n := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

lemma sig_p_algebraMap_mul (c : ℂ) (W : ℂ⸨X⸩) (n : ℤ) :
    sig p (algebraMap ℂ ℂ⸨X⸩ c * W) n = c * sig p W n := by
  unfold sig
  rw [mul_assoc, coeff_algebraMap_mul]
  ring

lemma sig_p_mul_pow_shift (hp : p ≠ 0) (i : ℕ) (Z : ℂ⸨X⸩) (n : ℤ) :
    sig p (p ^ i * Z) n = sig p Z (n - i) := by
  unfold sig
  rw [mul_comm (p ^ i) Z, mul_assoc, ← zpow_natCast, ← zpow_add₀ hp]
  congr 4
  ring

lemma sig_p_aeval_mul (hp : p ≠ 0) (P : ℂ[X]) (Z : ℂ⸨X⸩) : sig p (aeval p P * Z) = conv P (sig p Z) := by
  funext n
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, sig_p_finset_sum, Finset.sum_apply]
  unfold conv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_assoc, sig_p_algebraMap_mul, sig_p_mul_pow_shift hp]

lemma sig_p_eventually_zero {k : ℕ} (hp : p ≠ 0) (hk : 0 < k) (add_order_eq_n : p.order = -(k : ℤ)) (Z : ℂ⸨X⸩) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → sig p Z n = 0 := by
  by_cases morphism_evaluation_at_points : Z = 0
  · exact ⟨0, fun n _ => by simp [sig, morphism_evaluation_at_points]⟩
  refine ⟨(-Z.order).toNat, fun n hn => ?_⟩
  unfold sig
  rw [neg_eq_zero]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul morphism_evaluation_at_points (zpow_ne_zero _ hp), order_pow_coefficient_convolution hp, add_order_eq_n]
  have from_membership : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h0 : -Z.order ≤ n := by omega
  have h1 : 0 ≤ n := by omega
  have : (n + 1) * 1 ≤ (n + 1) * (k : ℤ) := mul_le_mul_of_nonneg_left from_membership (by omega)
  nlinarith

lemma sig_p_neg_coeff_zero {A : Subalgebra ℂ ℂ⸨X⸩} {ω : ℂ⸨X⸩} (h_44 : p ∈ A)
    (hω : ∀ y ∈ A, (y * ω).coeff (-1) = 0) {y : ℂ⸨X⸩} (hy : y ∈ A) {n : ℤ} (hn : n < 0) :
    sig p (y * ω) n = 0 := by
  unfold sig
  obtain ⟨t, ht⟩ : ∃ t : ℕ, -n - 1 = t := ⟨(-n - 1).toNat, by omega⟩
  rw [ht, zpow_natCast, neg_eq_zero, mul_right_comm]
  exact hω _ (A.mul_mem hy (A.pow_mem h_44 t))

end

lemma approximation_poly_eq {P Q : ℂ[X]} (h : ∀ᶠ T in cofinite, P.eval T = Q.eval T) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have := (Filter.eventually_cofinite.mp h).infinite_compl
  simpa [Set.compl_setOf] using this

lemma ncard_eq_k_cofinite (fl : discriminant_and_separability) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : order_gap_property A γ)
    (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) :
    ∀ᶠ T in cofinite, (adjoin_element_of_sequence φ T).ncard = k := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := fl A γ k φ f hA hk hφ hf
  obtain ⟨hsep, cubic_diophantine_bound_for_helper_fn⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hT => ?_
  obtain ⟨-, total_coeff_degree, hbij⟩ := cubic_diophantine_bound_for_helper_fn T
  rw [(hbij hT).ncard_eq, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Polynomial.card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), total_coeff_degree]

lemma trace (tr : polynomial_interpolation_coefficient) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : order_gap_property A γ)
    (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) (y : A) :
    ∃ Q : ℂ[X], (∀ T, (adjoin_element_of_sequence φ T).ncard = k → ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y = Q.eval T) ∧
      sig φ.1 (y.1 * shift_deriv φ.1) = coeff_extension Q := by
  obtain ⟨Q, h1, h2⟩ := tr A γ k φ f y hA hk hφ hf
  refine ⟨Q, h1, funext fun n => ?_⟩
  simp only [sig, coeff_extension, h2 n]
  split_ifs <;> simp

lemma laurent_coefficient_vanishing {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (product_gaussian_measure : subalgebra_genus_properties) (hA : order_gap_property A γ) (hk : 0 < k)
    {p : ℂ⸨X⸩} (hp : leading_term_at_k k p) (w : ℂ⸨X⸩)
    (h : ∀ y ∈ A, ∀ m : ℤ, (w * y * p ^ m).coeff (-1) = 0) : w = 0 := by
  by_contra hw
  obtain ⟨hp0, hpo⟩ := has_pole_order_neg hp
  set o := w.order with ho
  set M : ℕ := o.natAbs + 2 * γ with hM
  have from_membership : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have habs : (o.natAbs : ℤ) = |o| := Int.natCast_natAbs o
  have h_base_change_neg : -|o| ≤ o := neg_abs_le o
  have combined_geometry_hyp : (M : ℤ) = |o| + 2 * γ := by rw [hM]; push_cast; ring
  have omega1_relation : (0 : ℤ) ≤ M := by positivity
  have hMk : (M : ℤ) ≤ k * M := by nlinarith
  have hj : 0 ≤ 1 + o + k * M := by nlinarith [abs_nonneg o]
  have hj2 : ((2 * γ : ℕ) : ℤ) ≤ 1 + o + k * M := by push_cast; nlinarith [abs_nonneg o]
  obtain ⟨y, hyA, hy⟩ := (product_gaussian_measure.2 A γ hA).1 (1 + o + k * M).toNat (by omega)
  obtain ⟨hy0, hyo⟩ := has_pole_order_neg hy
  have zero_character_bounded_denominator : p ^ (-(M : ℤ)) ≠ 0 := zpow_ne_zero _ hp0
  have hu0 : y * p ^ (-(M : ℤ)) ≠ 0 := mul_ne_zero hy0 zero_character_bounded_denominator
  have add_order_eq_n : w.order + (y * p ^ (-(M : ℤ))).order = -1 := by
    rw [HahnSeries.order_mul hy0 zero_character_bounded_denominator, order_pow_coefficient_convolution hp0, hyo, hpo, Int.toNat_of_nonneg hj]
    ring
  have hc := HahnSeries.coeff_mul_order_add_order w (y * p ^ (-(M : ℤ)))
  rw [add_order_eq_n, ← mul_assoc, h y hyA _] at hc
  exact mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hw)
    (HahnSeries.leadingCoeff_ne_zero.mpr hu0) hc.symm

lemma h_vanishes_on_U : conditional_result_statement := by
  intro e tr A γ k φ f ω hA hk hφ hf
  classical
  obtain ⟨phi_bound, field_membership⟩ := has_pole_order_neg hφ
  have homogeneous_form_eval_diophantine_approximation_main_2 := ncard_eq_k_cofinite e.disc_and_sep hA hk hφ hf
  have hφA : φ.1 ∈ A := φ.2
  refine ⟨fun hω => ⟨?_, ?_⟩, ?_⟩
  · intro D hD
    obtain ⟨b, c, hb, hc, gram_det_result⟩ := hD
    have hD0 : D ≠ 0 := by
      obtain ⟨⟨D₀, ⟨h_d0_pair, h_eventually_2⟩, -⟩, -, h3, -⟩ := e.monic_discriminant A γ k φ f hA hk hφ hf
      obtain ⟨c', hc', h'⟩ := h3 D₀ b h_eventually_2 hb
      intro hDz
      have h0 : C c' * D₀ = 0 := approximation_poly_eq ((gram_det_result.and homogeneous_form_eval_diophantine_approximation_main_2).mono fun T hT => by
        rw [eval_mul, eval_C, ← h' T hT.2, hT.1, hDz]
        simp)
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc' (Polynomial.C_eq_zero.mp h)
      · exact h_d0_pair.ne_zero h
    choose local_approx_transfer h_periodicity_2 h_periodic_data using fun y : A => trace tr hA hk hφ hf y
    let G : Matrix (Fin k) (Fin k) ℂ[X] := Matrix.of fun i i' => local_approx_transfer (b i * b i')
    have det_bound_divisibility : G.det = C c * D := approximation_poly_eq ((gram_det_result.and homogeneous_form_eval_diophantine_approximation_main_2).mono fun T hT => by
      rw [eval_mul, eval_C, ← hT.1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      unfold vandermonde_moment_matrix
      congr 1
      ext i i'
      simp only [G, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom]
      rw [← h_periodicity_2 _ T hT.2]
      simp_rw [map_mul])
    have frame_derivative_formula : ∀ i, ∃ V : ℂ[X], coeff_extension V = sig φ.1 ((b i).1 * ω) := fun i => by
      obtain ⟨N, hN⟩ := sig_p_eventually_zero phi_bound hk field_membership ((b i).1 * ω)
      exact exists_poly_from_finitely_supported_seq _ N (fun n hn => sig_p_neg_coeff_zero hφA hω (b i).2 hn) hN
    choose v frame_derivative_formula using frame_derivative_formula
    let p : Fin k → ℂ[X] := C c⁻¹ • Matrix.vecMul v G.adjugate
    have h_left_inverse : ∀ i, ∑ i', p i' * G i' i = D * v i := by
      intro i
      have h1 : Matrix.vecMul p G = D • v := by
        simp only [p, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, det_bound_divisibility,
          Matrix.vecMul_smul, Matrix.vecMul_one, smul_smul]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      have := congrFun h1 i
      simpa [Matrix.vecMul, dotProduct] using this
    refine ⟨∑ i, aeval φ (p i) * b i, hD0, ?_⟩
    have ha : ((∑ i, aeval φ (p i) * b i : A) : ℂ⸨X⸩) = ∑ i, aeval φ.1 (p i) * (b i).1 := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    rw [ha, Polynomial.aeval_subalgebra_coe, ← sub_eq_zero]
    set w := (∑ i, aeval φ.1 (p i) * (b i).1) * shift_deriv φ.1 - aeval φ.1 D * ω with hw
    have hwb : ∀ i, sig φ.1 (w * (b i).1) = 0 := by
      intro i
      have e1 : w * (b i).1 = ∑ i', aeval φ.1 (p i') * ((b i' * b i).1 * shift_deriv φ.1)
          - aeval φ.1 D * ((b i).1 * ω) := by
        rw [hw, sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Subalgebra.coe_mul]
          ring
        · ring
      have e2 : ∀ i', sig φ.1 (aeval φ.1 (p i') * ((b i' * b i).1 * shift_deriv φ.1)) =
          coeff_extension (p i' * G i' i) := by
        intro i'
        rw [sig_p_aeval_mul phi_bound, h_periodic_data, convolution_product_coefficient]
        try rfl
      rw [e1, sig_p_sub, sig_p_finset_sum, Finset.sum_congr rfl fun i' _ => e2 i', ← coeff_extension_additive, h_left_inverse,
        sig_p_aeval_mul phi_bound, ← frame_derivative_formula i, convolution_product_coefficient, sub_self]
    apply laurent_coefficient_vanishing e.subalgebra_genus_properties_2 hA hk hφ
    intro y hy m
    obtain ⟨q, hq, -⟩ := hb ⟨y, hy⟩
    have hy' : y = ∑ j, aeval φ.1 (q j) * (b j).1 := by
      have := congrArg Subtype.val hq
      rw [AddSubmonoidClass.coe_finsetSum] at this
      refine Eq.trans this ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    have hs : sig φ.1 (w * y) = 0 := by
      rw [hy', Finset.mul_sum, sig_p_finset_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [show w * (aeval φ.1 (q j) * (b j).1) = aeval φ.1 (q j) * (w * (b j).1) by ring,
        sig_p_aeval_mul phi_bound, hwb j, conv_zero_seq]
    have h2 := congrFun hs (-m - 1)
    simp only [sig, Pi.zero_apply, neg_eq_zero] at h2
    rwa [show -(-m - 1) - 1 = m by ring] at h2
  · rintro a D y ⟨hD0, hrep⟩
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (y * a)
    obtain ⟨N, hN⟩ := sig_p_eventually_zero phi_bound hk field_membership (y.1 * ω)
    obtain ⟨Q, hQ⟩ := exists_poly_from_finitely_supported_seq (sig φ.1 (y.1 * ω)) N (fun n hn => sig_p_neg_coeff_zero hφA hω y.2 hn) hN
    have e1 : (y * a).1 * shift_deriv φ.1 = aeval φ.1 D * (y.1 * ω) := by
      rw [Subalgebra.coe_mul, mul_assoc, hrep]
      ring
    have p_eq_dq : P = D * Q := coeff_extension_injective (by rw [← hP2, e1, sig_p_aeval_mul phi_bound, ← hQ, convolution_product_coefficient])
    refine ⟨Q, ?_, ?_⟩
    · have h0 := congrFun hQ 0
      simp only [coeff_extension, le_refl, if_true, sig] at h0
      rw [div_eq_mul_inv, ← zpow_neg_one]
      simpa using h0
    · refine homogeneous_form_eval_diophantine_approximation_main_2.mono fun T hT => ?_
      rw [← eval_mul, ← p_eq_dq, ← hP1 T hT]
      simp_rw [map_mul]
  · rintro a D ⟨hD0, hrep⟩ hy_2 y hy
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨Q, hQ⟩ := hy_2 ⟨y, hy⟩
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (⟨y, hy⟩ * a)
    have p_eq_dq : P = D * Q := approximation_poly_eq ((homogeneous_form_eval_diophantine_approximation_main_2.and hQ).mono fun T hT => by
      rw [eval_mul, ← hT.2, ← hP1 T hT.1]
      simp_rw [map_mul])
    have e1 : ((⟨y, hy⟩ * a : A) : ℂ⸨X⸩) * shift_deriv φ.1 = aeval φ.1 D * (y * ω) := by
      show y * a.1 * shift_deriv φ.1 = _
      rw [mul_assoc, hrep]
      ring
    obtain ⟨N, hN⟩ := sig_p_eventually_zero phi_bound hk field_membership (y * ω)
    have hz : sig φ.1 (y * ω) - coeff_extension Q = 0 := by
      apply conv_eq_zero_imp_eq_zero hD0 (max (N : ℤ) ((Q.natDegree : ℤ) + 1))
      · intro n hn
        simp only [Pi.sub_apply]
        rw [hN n (by omega), coeff_extension_above_degree_zero Q (by omega), sub_zero]
      · rw [conv_sub, ← sig_p_aeval_mul phi_bound, ← e1, hP2, convolution_product_coefficient, p_eq_dq, sub_self]
    have h1 := congrFun hz (-1)
    simp only [Pi.sub_apply, Pi.zero_apply, coeff_extension_negative_zero Q (show (-1 : ℤ) < 0 by norm_num), sub_zero,
      sig] at h1
    simpa using h1

end coefficient_convolution


theorem coefficient_convolution : conditional_result_statement := by
  exact bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.coefficient_convolution.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
