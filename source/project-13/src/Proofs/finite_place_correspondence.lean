import Proofs.ramification_valuation_bounds
import Proofs.nonarchimedean_valuation_lemmas

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField IsDedekindDomain NNReal

namespace place_extension_ramification

private lemma to_nnreal_power_compatibility {e e' : ℝ≥0} (he : e ≠ 0) (coroot_commutes_with_other_e : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal coroot_commutes_with_other_e x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx,
        ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def finite_place_under (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma is_special_scaling (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) =
        FinitePlace.mk (finite_place_under Q) z ^ m := by
  have : Q.asIdeal.LiesOver (finite_place_under (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (finite_place_under (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(finite_place_under (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        Q.asIdeal
      (finite_place_under (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero rational_in_zmultiples_implies_zero), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (finite_place_under (A := A) Q) Q z, map_pow,
    to_nnreal_power_compatibility (HeightOneSpectrum.absNorm_ne_zero (finite_place_under (A := A) Q)) _ rational_in_zmultiples_implies_zero
        (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma finite_place_power_injective (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end place_extension_ramification

open place_extension_ramification in
theorem finite_place_correspondence_holds : place_extension_ramification := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => finite_place_power_injective w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := is_special_scaling (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (finite_place_under W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end bounded_height_framework.field_jacobian_criterion_main

end

namespace bounded_height_framework.field_jacobian_criterion_main

open NumberField IsDedekindDomain

namespace small_prime_at_place

theorem finite_place_of_nat_eval {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]

theorem residue_characteristic_bounded_by_abs_norm {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q

end small_prime_at_place

open small_prime_at_place in
theorem residue_characteristic_property : small_prime_at_place := by
  intro F _ _ P
  obtain ⟨q, hq, h_prod_mem, hmem, hle⟩ := residue_characteristic_bounded_by_abs_norm P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [finite_place_of_nat_eval]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr h_prod_mem
  · rw [finite_place_of_nat_eval]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)

end bounded_height_framework.field_jacobian_criterion_main

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

namespace finite_place_exponential_bound

theorem nat_cast_submodule_le_one {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) :
    P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem finite_place_nonzero_product_eq_one {F : Type} [Field F] [NumberField F] (h_prob : finite_place_value_bounds)
    (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(h_prob F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast,
      zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')

theorem finite_place_bound_exp {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_prob : finite_place_value_bounds) (algebra_map_injective : small_prime_at_place) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
          (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (local_height_contribution_field_jacobian_criterion_main_3 d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, h_pow_bound_2, -, h_rat_between⟩ := algebra_map_injective F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with card_def_2
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) h_rat_between
  set E : ℝ := Real.exp (e P * Real.log N) with h_e_def
  have h_b_le_e : P (algebraMap k F π) * E = 1 := by
    rw [h_e_def, ← he]; exact finite_place_nonzero_product_eq_one h_prob P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, h_b_le_e, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have h_q_in_omega_set : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have H_product_rule : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (nat_cast_submodule_le_one P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq h_q_in_omega_set h_pow_bound_2
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have reduce_polynomial_identity_to_S : P (y * algebraMap k F π) * N ≤ P 1 :=
        (h_prob F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at reduce_polynomial_identity_to_S
      have h_sq_bound_2 : Real.exp (local_height_contribution_field_jacobian_criterion_main_3 d x₀ e P) = E * N⁻¹ := by
        simp only [local_height_contribution_field_jacobian_criterion_main_3, h, hc, and_self, ite_true]
        rw [← card_def_2, h_e_def, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [h_sq_bound_2, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) =
                  P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right reduce_polynomial_identity_to_S (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have h_sq_bound_2 : local_height_contribution_field_jacobian_criterion_main_3 d x₀ e P = e P * Real.log N := by
        simp only [local_height_contribution_field_jacobian_criterion_main_3, h, hc, ite_true, ite_false]; ring
      rw [h_sq_bound_2, ← h_e_def, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (nat_cast_submodule_le_one P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have h_num_ne_zero : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have h_sq_bound_2 : Real.exp (local_height_contribution_field_jacobian_criterion_main_3 d x₀ e P) =
        E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [local_height_contribution_field_jacobian_criterion_main_3, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h_num_ne_zero,
        Real.exp_log hpos, ← card_def_2, h_e_def]
      ring
    rw [hmax] at hA
    rw [h_sq_bound_2, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end finite_place_exponential_bound

open finite_place_exponential_bound in
theorem main_result_24 : finite_place_exponential_bound := by
  intro theta_in_nonunits h_prob algebra_map_injective h_k h_tau hTS h_finrank_le_s k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (theta_in_nonunits k F (algebraMap k F)).1
  choose π hπ using (theta_in_nonunits k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : place_order_realization_field_jacobian_criterion_main_3 k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := h_finrank_le_s k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, local_height_contribution_field_jacobian_criterion_main_3 d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := h_tau k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' effective_transfer_hyp h_intro_b hc hsym
    have hw' : w' = w P := (theta_in_nonunits k F (algebraMap k F)).2.1 P w' (w P) effective_transfer_hyp (hw P)
    subst hw'
    have pi_ne_zero_2 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := h_k k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P)
        (hπ (w P)) h_intro_b hc hsym
    exact finite_place_bound_exp h_prob algebra_map_injective d x₀ (ratio_mod_p x₀ u) e P (π (w P)) ((map_ne_zero _).2 pi_ne_zero_2) rfl hA hB

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField Module bounded_height_framework.One

private theorem smul_eq_mul_field_jacobian_criterion_main_2 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : ratio_mod_p x₀ (π • u) = algebraMap k F π * ratio_mod_p x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [ratio_mod_p]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem smul_eq_mul_field_jacobian_criterion_main_3 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k)
    (f : MvPolynomial (Fin d) ℚ) :
    partial_derivative_log_ratio t (π • u) f = π * partial_derivative_log_ratio t u f := by
  simp only [partial_derivative_log_ratio, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem vanishes_on_zero_aeval {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k)
    (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : partial_derivative_log_ratio t u f = 0 := by
  simp only [partial_derivative_log_ratio, h, div_zero]

private theorem finite_place_is_nonarchimedean_field_jacobian_criterion_main_3 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem finite_place_int_le_one_field_jacobian_criterion_main {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (finite_place_is_nonarchimedean_field_jacobian_criterion_main_3 v)

theorem main_result_13 : subchain_one_dependencies := by
  intro hSB h_prob k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 h_lies_over_2 hπ h_intro_b hc hint
  obtain ⟨m, hm, sup_tangent_det_pos⟩ := h_lies_over_2
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have valuation_bound_submodule_2 : 0 < N := zero_lt_one.trans hN1
  have h_p_nonneg : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have h_weight_nonneg : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have group_action_jet_smoothness : P (ratio_mod_p x₀ u) * P (algebraMap k F π) = P (ratio_mod_p x₀ (π • u)) := by
    rw [smul_eq_mul_field_jacobian_criterion_main_2, map_mul, mul_comm]
  by_cases pi_ne_zero_2 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [pi_ne_zero_2]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (h_p_nonneg _) (h_p_nonneg _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have h_w_eq_inv : w π = N⁻¹ := by
    rw [(h_prob k w).1 π pi_ne_zero_2, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := h_intro_b π
  have hbound : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [smul_eq_mul_field_jacobian_criterion_main_3, sup_tangent_det_pos]
    refine pow_le_one₀ (h_weight_nonneg _) ?_
    by_cases ha : MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f = 0
    · simp [vanishes_on_zero_aeval _ _ _ ha]
    have h := hint f hf ha
    set L := partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (finite_place_int_le_one_field_jacobian_criterion_main          w o) (h_weight_nonneg _) valuation_bound_submodule_2.le
            _ = N := mul_one N
    rw [map_mul, h_w_eq_inv]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 valuation_bound_submodule_2.le)
      _ = 1 := inv_mul_cancel₀ valuation_bound_submodule_2.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ
      (Or.inl (finite_place_is_nonarchimedean_field_jacobian_criterion_main_3 P)) hbound
  refine ⟨by rw [group_action_jet_smoothness]; exact h1, fun q hq h_q_in_omega_set h_pow_bound_2 => ?_⟩
  obtain ⟨h_abs_bound, h2b⟩ := h2 q hq h_q_in_omega_set h_pow_bound_2
  refine ⟨by rw [group_action_jet_smoothness]; exact h_abs_bound, fun hx => ?_⟩
  rw [group_action_jet_smoothness]
  have factorial_eq_one_x : P (d.factorial : F) = 1 :=
    bounded_height_framework.field_jacobian_criterion_main.nonarchimedean_coprime_valuation_result F P.1 q d.factorial hq (finite_place_is_nonarchimedean_field_jacobian_criterion_main_3 P) h_pow_bound_2
      (by rw [hq.dvd_factorial, not_le]; exact h_q_in_omega_set)
  have h_factorial_eq_one : w (d.factorial : k) = 1 := by
    have h := sup_tangent_det_pos (d.factorial : k)
    rw [map_natCast, factorial_eq_one_x] at h
    exact (pow_eq_one_iff_of_nonneg (h_weight_nonneg _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [sup_tangent_det_pos, map_mul, h_w_eq_inv]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 valuation_bound_submodule_2.le) (h_weight_nonneg _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 valuation_bound_submodule_2.le)
      _ = 1 := inv_mul_cancel₀ valuation_bound_submodule_2.ne'
  intro f hf ha
  have add_order_eq_n : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f) =
      order w (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f) := by
    have kernel_nonzero : (d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have boolean_component_weight := (h_prob k w).1 _ kernel_nonzero
    rw [map_mul, map_pow, h_factorial_eq_one, one_pow, one_mul, (h_prob k w).1 _ ha] at boolean_component_weight
    have := zpow_right_injective₀ valuation_bound_submodule_2 hN1.ne' boolean_component_weight
    omega
  refine ⟨order w (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [sup_tangent_det_pos, (h_prob k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [smul_eq_mul_field_jacobian_criterion_main_3, sup_tangent_det_pos, show π * partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f) : k) =
            π * (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f) : k)) by
          rw [add_order_eq_n]; ring,
      map_mul, h_w_eq_inv]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 valuation_bound_submodule_2.le) (h_weight_nonneg _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 valuation_bound_submodule_2.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end bounded_height_framework.field_jacobian_criterion_main

end
