module
public import Proofs.auxiliary_data_specialization
public import Proofs.bounded_model_framework

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.bounded_model_framework

namespace polynomial_eval_integrality_bounds

theorem eval_commutes_ring_hom {γ ι S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (c : γ → ℤ) (x : ι → S)
    (F : MvPolynomial (γ ⊕ ι) ℤ) : φ (mv_eval_with_integer_and_ring_vars c x F) = mv_eval_with_integer_and_ring_vars c (fun i => φ (x i)) F := by
  simp only [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem mv_polynomial_eval_commute_cast {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    mv_eval_with_integer_and_ring_vars c (fun i => (t i : K)) F = ((mv_eval_with_integer_and_ring_vars c t F : ℚ) : K) := by
  have h := eval_commutes_ring_hom (Rat.castHom K) c t F
  simp only [Rat.coe_castHom] at h
  exact h.symm

theorem polynomial_eval_commute_map {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (y : K) :
    eval_mod_p c (fun i => (t i : K)) y P = (P.map (mv_eval_with_integer_and_ring_vars c t)).eval₂ (Rat.castHom K) y := by
  rw [eval_mod_p, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => by simp only [RingHom.comp_apply, Rat.coe_castHom]; exact mv_polynomial_eval_commute_cast c t F

theorem mv_polynomial_eval_bound_polynomial_eval_integrality_bounds {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℝ) {V : ℝ} (hV : 1 ≤ V) (hx : ∀ i, |x i| ≤ V)
    {g : ℕ} (hg : F.totalDegree ≤ g) :
    |eval₂ (Int.castRingHom ℝ) x F| ≤ (∑ a ∈ F.support, ((F.coeff a).natAbs : ℝ)) * V ^ g := by
  rw [MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  have h1 : |(Int.castRingHom ℝ) (F.coeff a)| = ((F.coeff a).natAbs : ℝ) := by
    simp only [eq_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  calc ∏ i ∈ a.support, |x i ^ a i| ≤ ∏ i ∈ a.support, V ^ a i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = V ^ ∑ i ∈ a.support, a i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ V ^ g := pow_le_pow_right₀ hV hle

theorem scaled_mv_polynomial_eval_is_integer {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℚ) (d : ℕ)
    (hx : ∀ i, ∃ z : ℤ, (d : ℚ) * x i = z) {g : ℕ} (hg : F.totalDegree ≤ g) :
    ∃ z : ℤ, (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F = z := by
  suffices h : (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F ∈ (Int.castRingHom ℚ).range by
    obtain ⟨z, hz⟩ := RingHom.mem_range.1 h
    exact ⟨z, by rw [← hz]; simp⟩
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Subring.sum_mem _ fun a ha => ?_
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  have key : (d : ℚ) ^ g * ((Int.castRingHom ℚ) (F.coeff a) * ∏ i ∈ a.support, x i ^ a i) =
      (F.coeff a : ℚ) * (d : ℚ) ^ (g - ∑ i ∈ a.support, a i) * ∏ i ∈ a.support, ((d : ℚ) * x i) ^ a i := by
    rw [Finset.prod_congr rfl fun i _ => mul_pow (d : ℚ) (x i) (a i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    simp only [eq_intCast]
    ring
  rw [key]
  refine Subring.mul_mem _ (Subring.mul_mem _ (RingHom.mem_range.2 ⟨F.coeff a, by simp⟩)
    (Subring.pow_mem _ (RingHom.mem_range.2 ⟨(d : ℤ), by simp⟩) _)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  obtain ⟨z, hz⟩ := hx i
  exact RingHom.mem_range.2 ⟨z, by simp [hz]⟩

theorem scaled_root_is_integral_polynomial_eval_integrality_bounds {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) (hP : P.Monic) (D : ℕ)
    (hD : ∀ j < P.natDegree, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (h_threshold_pos : P.eval₂ (Rat.castHom L) ϑ = 0) : IsIntegral ℤ ((D : L) * ϑ) := by
  have hlift : Polynomial.scaleRoots P (D : ℚ) ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy j P.natDegree with hj | hj | hj
    · obtain ⟨z, hz⟩ := hD j hj
      obtain ⟨m, hm⟩ : ∃ m, P.natDegree - j = m + 1 := ⟨P.natDegree - j - 1, by omega⟩
      refine ⟨z * (D : ℤ) ^ m, ?_⟩
      rw [hm, pow_succ]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [← hz]
      ring
    · subst hj
      rw [Polynomial.coeff_natDegree, hP.leadingCoeff]
      exact ⟨1, by simp⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      exact ⟨0, by simp⟩
  obtain ⟨Q, hQ, -, h_witness_exists_2⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff _).2 hP)
  refine ⟨Q, h_witness_exists_2, ?_⟩
  have h1 : algebraMap ℤ L = (Rat.castHom L).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  rw [h1, ← Polynomial.eval₂_map, hQ]
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := P) (Rat.castHom L) ϑ (D : ℚ)
  rw [h_threshold_pos, mul_zero] at h2
  have h3 : (Rat.castHom L) (D : ℚ) = (D : L) := by simp
  rwa [h3] at h2

theorem scaled_eval_is_integral {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) {b : ℕ}
    (hP : P.natDegree ≤ b) (D : ℕ) (hc : ∀ j, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (h_threshold_pos : IsIntegral ℤ ((D : L) * ϑ)) : IsIntegral ℤ ((D : L) ^ (b + 1) * P.eval₂ (Rat.castHom L) ϑ) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have h_j_eq_comp : j ≤ b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hP
  obtain ⟨z, hz⟩ := hc j
  have hz' : (D : L) * (P.coeff j : L) = (z : L) := by
    have := congrArg (fun q : ℚ => (q : L)) hz
    push_cast at this
    exact this
  have key : (D : L) ^ (b + 1) * ((Rat.castHom L) (P.coeff j) * ϑ ^ j) =
      (z : L) * (D : L) ^ (b - j) * ((D : L) * ϑ) ^ j := by
    rw [← hz', mul_pow]
    conv_lhs => rw [show b + 1 = 1 + (b - j) + j by omega, pow_add, pow_add]
    simp only [Rat.coe_castHom]
    ring
  rw [key]
  have hzI : IsIntegral ℤ (z : L) := by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L z))
  have h_mem_ideal_2 : IsIntegral ℤ (D : L) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (D : ℤ)))
  exact (hzI.mul (h_mem_ideal_2.pow _)).mul (h_threshold_pos.pow _)

theorem complex_root_norm_bound (P : Polynomial ℚ) (hP : P.Monic) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j < P.natDegree, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ) (hθ : P.eval₂ (Rat.castHom ℂ) θ = 0) :
    ‖θ‖ ≤ M + 1 := by
  have hQ : (P.map (Rat.castHom ℂ)).Monic := hP.map _
  have bounded_integral_power_and_root : (P.map (Rat.castHom ℂ)).IsRoot θ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hθ
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hQ.ne_zero bounded_integral_power_and_root
  have hsup : (Finset.range (P.map (Rat.castHom ℂ)).natDegree).sup (fun j => ‖(P.map (Rat.castHom ℂ)).coeff j‖₊) ≤
      M.toNNReal := by
    refine Finset.sup_le fun j hj => ?_
    rw [hP.natDegree_map, Finset.mem_range] at hj
    rw [Real.le_toNNReal_iff_coe_le hM, coe_nnnorm, Polynomial.coeff_map, Rat.coe_castHom, Complex.norm_ratCast]
    exact hc j hj
  have hb : Polynomial.cauchyBound (P.map (Rat.castHom ℂ)) ≤ M.toNNReal + 1 := by
    unfold Polynomial.cauchyBound
    rw [hQ.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hsup le_rfl
  have h2 := NNReal.coe_lt_coe.2 (h.trans_le hb)
  push_cast [Real.coe_toNNReal _ hM] at h2
  exact h2.le

theorem polynomial_eval_magnitude_bound (P : Polynomial ℚ) {M R : ℝ} (hR : 1 ≤ R) (hc : ∀ j, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ)
    (hθ : ‖θ‖ ≤ R) : ‖P.eval₂ (Rat.castHom ℂ) θ‖ ≤ (P.natDegree + 1) * (M * R ^ P.natDegree) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have log_height_bound : ∀ i ∈ Finset.range (P.natDegree + 1),
      ‖(Rat.castHom ℂ) (P.coeff i) * θ ^ i‖ ≤ M * R ^ P.natDegree := by
    intro i hi
    rw [norm_mul, norm_pow, Rat.coe_castHom, Complex.norm_ratCast]
    have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul (hc i) ((pow_le_pow_left₀ (norm_nonneg _) hθ i).trans (pow_le_pow_right₀ hR hi'))
      (by positivity) ((abs_nonneg _).trans (hc i))
  refine (Finset.sum_le_sum log_height_bound).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem exp_bound_from {x : ℤ} {J : ℝ} (h : negation_vector x ≤ J) : |(x : ℝ)| ≤ Real.exp J := by
  simp only [negation_vector] at h
  have hpos : (0 : ℝ) < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 h)

theorem log_height_bound_abs_and_den {q : ℚ} {B : ℝ} (h : Height.logHeight₁ q ≤ B) :
    |(q : ℝ)| ≤ Real.exp B ∧ (q.den : ℝ) ≤ Real.exp B := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le q.den_pos (le_max_right _ _))
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  rw [Nat.cast_max, max_le_iff] at hmax
  refine ⟨le_trans ?_ hmax.1, hmax.2⟩
  rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.2 q.den_pos)

end polynomial_eval_integrality_bounds

open polynomial_eval_integrality_bounds

def auxiliary_polynomial_b (b : ℕ) : ℕ :=
  (b * b * b + (b + b * b) + b * b * b * b) + (b + ((b + b * b) + (b + b * b + 1) * b) + b * b * b)

theorem main_integrality_and_height_bound {γ Φ B : Type} {s : ℕ} (𝓜 : generating_tuple_data γ s Φ B) {k b : ℕ} (hk : 0 < k) (diophantine_approximation_property_holds_integral_extension_auto : k ≤ b)
    (quadratic_form_bound_by_rank : s ≤ b) (hdl : bounded_height_number_field_structure b 𝓜.dl) (hW : poly_of_mv_poly_bounded_bounded_model_framework b 𝓜.W) (slope_eq_lambda : ∀ f, poly_of_mv_poly_bounded_bounded_model_framework b (𝓜.el f))
    {J : ℝ} {κ : γ → ℤ} {t : Fin s → ℚ} {L : Type} [Field L] [NumberField L] {ϑ : L} (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hκ : ∀ g, negation_vector (κ g) ≤ J) (ht : ∀ i, Height.logHeight₁ (t i) ≤ k * J) (h_is_unit_4 : mv_eval_with_integer_and_ring_vars κ t 𝓜.dl ≠ 0)
    (h_threshold_pos : eval_mod_p κ (fun i => (t i : L)) ϑ 𝓜.W = 0) :
    ∃ v : ℤ, v ≠ 0 ∧ negation_vector v ≤ auxiliary_polynomial_b b * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (auxiliary_polynomial_b b * J) := by
  have implies_euclidean_plane : 2 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have fourier_parity : 1 ≤ Real.exp J := by linarith
  have kappa_algebra_map_eq : ∀ g, |((κ g : ℤ) : ℝ)| ≤ Real.exp J ^ b := fun g =>
    (exp_bound_from (hκ g)).trans (le_self_pow₀ fourier_parity (by omega))
  have product_valuation_bound_relation_valuation_construction : ∀ i, |((t i : ℚ) : ℝ)| ≤ Real.exp J ^ b ∧ ((t i).den : ℝ) ≤ Real.exp J ^ k := by
    intro i
    have h := log_height_bound_abs_and_den (ht i)
    rw [Real.exp_nat_mul] at h
    exact ⟨h.1.trans (pow_le_pow_right₀ fourier_parity diophantine_approximation_property_holds_integral_extension_auto), h.2⟩
  have hx : ∀ v, |Sum.elim (fun g => ((κ g : ℤ) : ℝ)) (fun i => ((t i : ℚ) : ℝ)) v| ≤ Real.exp J ^ b := by
    rintro (g | i)
    · exact kappa_algebra_map_eq g
    · exact (product_valuation_bound_relation_valuation_construction i).1
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, bounded_height_number_field_structure b F →
      |((mv_eval_with_integer_and_ring_vars κ t F : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := by
    intro F hF
    rw [← mv_polynomial_eval_commute_cast]
    simp only [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom]
    refine (mv_polynomial_eval_bound_polynomial_eval_integrality_bounds F _ (one_le_pow₀ fourier_parity) hx hF.1).trans ?_
    rw [pow_add, ← pow_mul]
    gcongr
    have h2 : ((∑ a ∈ F.support, (F.coeff a).natAbs : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 hF.2
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) implies_euclidean_plane b)
  set state_type_bounded_approximation_arrays : ℕ := ∏ i, (t i).den with h_den_prod
  have h_prod_ne_zero : state_type_bounded_approximation_arrays ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (t i).den_nz
  have h_det_nonzero : (state_type_bounded_approximation_arrays : ℝ) ≤ Real.exp J ^ (b * b) := by
    rw [h_den_prod, Nat.cast_prod]
    calc ∏ i, ((t i).den : ℝ) ≤ ∏ _i : Fin s, Real.exp J ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (product_valuation_bound_relation_valuation_construction i).2
      _ = Real.exp J ^ (k * s) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ Real.exp J ^ (b * b) := pow_le_pow_right₀ fourier_parity (Nat.mul_le_mul diophantine_approximation_property_holds_integral_extension_auto quadratic_form_bound_by_rank)
  have hxq : ∀ v, ∃ z : ℤ, (state_type_bounded_approximation_arrays : ℚ) * Sum.elim (fun g => ((κ g : ℤ) : ℚ)) t v = z := by
    rintro (g | i)
    · exact ⟨state_type_bounded_approximation_arrays * κ g, by push_cast; rfl⟩
    · obtain ⟨r, hr⟩ : (t i).den ∣ state_type_bounded_approximation_arrays := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨r * (t i).num, ?_⟩
      simp only [Sum.elim_inr]
      rw [hr]
      push_cast
      rw [← Rat.mul_den_eq_num (t i)]
      ring
  have h_closed_range : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, F.totalDegree ≤ b →
      ∃ z : ℤ, ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℚ) * mv_eval_with_integer_and_ring_vars κ t F = z := by
    intro F hF
    obtain ⟨z, hz⟩ := scaled_mv_polynomial_eval_is_integer F _ state_type_bounded_approximation_arrays hxq hF
    exact ⟨z, by push_cast; simpa [mv_eval_with_integer_and_ring_vars] using hz⟩
  have hD : ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℝ) ≤ Real.exp J ^ (b * b * b) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_det_nonzero b
  obtain ⟨z, hz⟩ := h_closed_range 𝓜.dl hdl.1
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    have hD0 : ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ h_prod_ne_zero)
    exact mul_ne_zero hD0 h_is_unit_4 (by simpa using hz)
  have h_coord : (z : ℝ) = ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℝ) * ((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this ⊢
    linarith
  have coordinate_satisfies_H : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs norm_nonneg_z
  have hzb : |(z : ℝ)| ≤ Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b) := by
    rw [h_coord, abs_mul, Nat.abs_cast]
    exact mul_le_mul hD (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ hdl) (abs_nonneg _) (by positivity)
  have h_monic_mapped : (𝓜.W.map (mv_eval_with_integer_and_ring_vars κ t)).Monic := 𝓜.monic.1.map _
  have h_eval_split_def : (𝓜.W.map (mv_eval_with_integer_and_ring_vars κ t)).eval₂ (Rat.castHom L) ϑ = 0 := by rw [← polynomial_eval_commute_map]; exact h_threshold_pos
  have h_deg : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), poly_of_mv_poly_bounded_bounded_model_framework b P → ∀ j,
      |(((P.map (mv_eval_with_integer_and_ring_vars κ t)).coeff j : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (hP.2 j)
  have h_bounded_univariate : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), poly_of_mv_poly_bounded_bounded_model_framework b P → ∀ j,
      ∃ z : ℤ, ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℚ) * (P.map (mv_eval_with_integer_and_ring_vars κ t)).coeff j = z := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact h_closed_range _ (hP.2 j).1
  have h_integral_product_2 : IsIntegral ℤ (((state_type_bounded_approximation_arrays ^ b : ℕ) : L) * ϑ) :=
    scaled_root_is_integral_polynomial_eval_integrality_bounds _ h_monic_mapped _ (fun j _ => h_bounded_univariate _ hW j) ϑ h_eval_split_def
  have mv_eval_nonzero : ((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 h_is_unit_4
  have complex_sign_to_zmod2 : ∀ a, 𝓜.val κ t ϑ a =
      ((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)).eval₂ (Rat.castHom L) ϑ / ((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : L) := fun a => by
    simp only [generating_tuple_data.val]
    rw [polynomial_eval_commute_map, mv_polynomial_eval_commute_cast]
  set v : ℤ := z * ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℤ) ^ b with h_composed_bound
  have cons_le_sum_pairs : v ≠ 0 := mul_ne_zero norm_nonneg_z (pow_ne_zero _ (by exact_mod_cast pow_ne_zero _ h_prod_ne_zero))
  have hvb : |(v : ℝ)| ≤ Real.exp J ^ auxiliary_polynomial_b b := by
    rw [h_composed_bound]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (state_type_bounded_approximation_arrays : ℝ) ^ b)]
    have hD' : ((state_type_bounded_approximation_arrays : ℝ) ^ b) ≤ Real.exp J ^ (b * b * b) := by exact_mod_cast hD
    calc |(z : ℝ)| * ((state_type_bounded_approximation_arrays : ℝ) ^ b) ^ b ≤
          (Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b)) * (Real.exp J ^ (b * b * b)) ^ b := by
          gcongr
      _ = Real.exp J ^ (b * b * b + (b + b * b) + b * b * b * b) := by ring
      _ ≤ Real.exp J ^ auxiliary_polynomial_b b := pow_le_pow_right₀ fourier_parity (by unfold auxiliary_polynomial_b; exact Nat.le_add_right _ _)
  refine ⟨v, cons_le_sum_pairs, ?_, fun a => ⟨?_, fun τ => ?_⟩⟩
  ·
    simp only [negation_vector]
    have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs cons_le_sum_pairs
    rw [max_eq_right h1]
    calc Real.log |(v : ℝ)| ≤ Real.log (Real.exp J ^ auxiliary_polynomial_b b) := Real.log_le_log (by linarith) hvb
      _ = auxiliary_polynomial_b b * J := by rw [Real.log_pow, Real.log_exp]
  ·
    have heq : (v : L) * 𝓜.val κ t ϑ a =
        ((state_type_bounded_approximation_arrays ^ b : ℕ) : L) ^ (b + 1) * ((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)).eval₂ (Rat.castHom L) ϑ := by
      have z_not_in_lattice : (z : L) = ((state_type_bounded_approximation_arrays ^ b : ℕ) : L) * ((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : L) := by
        have := congrArg (fun q : ℚ => (q : L)) hz
        push_cast at this ⊢
        exact this.symm
      rw [complex_sign_to_zmod2, h_composed_bound]
      push_cast
      push_cast at z_not_in_lattice
      rw [z_not_in_lattice]
      field_simp
      ring
    rw [heq]
    exact scaled_eval_is_integral _ ((Polynomial.natDegree_map_le).trans (slope_eq_lambda a).1) _ (h_bounded_univariate _ (slope_eq_lambda a)) ϑ h_integral_product_2
  ·
    have hτ : τ.comp (Rat.castHom L) = Rat.castHom ℂ := RingHom.ext_rat _ _
    have hθ : (𝓜.W.map (mv_eval_with_integer_and_ring_vars κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ) = 0 := by
      have := congrArg τ h_eval_split_def
      rw [Polynomial.hom_eval₂, map_zero, hτ] at this
      exact this
    have hM : (0 : ℝ) ≤ Real.exp J ^ (b + b * b) := by positivity
    have hM1 : (1 : ℝ) ≤ Real.exp J ^ (b + b * b) := one_le_pow₀ fourier_parity
    have theta_shift_ne_zero := complex_root_norm_bound _ h_monic_mapped hM (fun j _ => h_deg _ hW j) (τ ϑ) hθ
    have hR : Real.exp J ^ (b + b * b) + 1 ≤ Real.exp J ^ (b + b * b + 1) := by
      rw [pow_succ]
      nlinarith
    have total_coeff_degree : ((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)).natDegree ≤ b := (Polynomial.natDegree_map_le).trans (slope_eq_lambda a).1
    have h_poly_growth := polynomial_eval_magnitude_bound ((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)) (by linarith) (h_deg _ (slope_eq_lambda a)) (τ ϑ) theta_shift_ne_zero
    have hb1 : ((b : ℝ) + 1) ≤ Real.exp J ^ b := by
      have h2b : ((b + 1 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self
      push_cast at h2b
      exact h2b.trans (pow_le_pow_left₀ (by norm_num) implies_euclidean_plane b)
    set polynomial_growth_closure : ℝ := Real.exp J ^ b * (Real.exp J ^ (b + b * b) * (Real.exp J ^ (b + b * b + 1)) ^ b) with rho_def_2
    have hPb : ‖((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ polynomial_growth_closure := by
      refine h_poly_growth.trans ?_
      have moller_column_decomposition : (((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)).natDegree : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)).natDegree : ℝ) ≤ b := by exact_mod_cast total_coeff_degree
        linarith
      have h_weights_transform : (Real.exp J ^ (b + b * b) + 1) ^ ((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)).natDegree ≤
          (Real.exp J ^ (b + b * b + 1)) ^ b :=
        (pow_le_pow_right₀ (by linarith) total_coeff_degree).trans (pow_le_pow_left₀ (by positivity) hR b)
      rw [rho_def_2]
      gcongr
      exact moller_column_decomposition.trans hb1
    have h_norm_rat_cast : ‖(((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : ℂ))‖ = |((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : ℝ)| := Complex.norm_ratCast _
    have h_abs_pos : 0 < |((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 h_is_unit_4)
    have abs_z_eq_product : |(z : ℝ)| = ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℝ) * |((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : ℝ)| := by
      rw [h_coord, abs_mul, Nat.abs_cast]
    rw [complex_sign_to_zmod2, map_div₀, Polynomial.hom_eval₂, hτ, map_ratCast, norm_div, h_norm_rat_cast, div_le_iff₀ h_abs_pos,
      Real.exp_nat_mul]
    have h_rho_nonneg : 0 ≤ polynomial_growth_closure := by positivity
    calc ‖((𝓜.el a).map (mv_eval_with_integer_and_ring_vars κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ polynomial_growth_closure := hPb
      _ ≤ polynomial_growth_closure * |(z : ℝ)| := le_mul_of_one_le_right h_rho_nonneg coordinate_satisfies_H
      _ = (polynomial_growth_closure * ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℝ)) * |((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : ℝ)| := by rw [abs_z_eq_product]; ring
      _ ≤ Real.exp J ^ auxiliary_polynomial_b b * |((mv_eval_with_integer_and_ring_vars κ t 𝓜.dl : ℚ) : ℝ)| := by
        gcongr
        calc polynomial_growth_closure * ((state_type_bounded_approximation_arrays ^ b : ℕ) : ℝ) ≤ polynomial_growth_closure * Real.exp J ^ (b * b * b) := by gcongr
          _ = Real.exp J ^ (b + ((b + b * b) + (b + b * b + 1) * b) + b * b                * b) := by rw [rho_def_2]; ring
          _ ≤ Real.exp J ^ auxiliary_polynomial_b b := pow_le_pow_right₀ fourier_parity (by unfold               auxiliary_polynomial_b; exact Nat.le_add_left _ _)

theorem height_bound_with_integrality_witt_coefficient_bounds_3 : divisibility_height_bounds_2 := by
  intro γ Φ B _ _ s 𝓜 k hk
  obtain ⟨b, hsk, hdl, hW, slope_eq_lambda⟩ := ((Filter.eventually_ge_atTop (s + k)).and ((eventually_property_holds_for_polynomials 𝓜.dl).and
    ((poly_of_mv_poly_eventually_bounded 𝓜.W).and (Filter.eventually_all.2 fun f => poly_of_mv_poly_eventually_bounded (𝓜.el f))))).exists
  refine ⟨auxiliary_polynomial_b b, 1, fun J κ t L _ _ ϑ left_kernel_of_one_minus_eps hκ _ ht h_is_unit_4 h_threshold_pos => ?_⟩
  exact main_integrality_and_height_bound 𝓜 hk (by omega) (by omega) hdl hW slope_eq_lambda (by exact_mod_cast left_kernel_of_one_minus_eps) hκ ht h_is_unit_4 h_threshold_pos

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
