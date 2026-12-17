module
public import Proofs.log_height_bound_main
public import Proofs.fast_growing_iterate_bounds
public import Proofs.height_bound_homogeneous_systems

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound_2
open MvPolynomial bounded_height_framework_2.V.primcodable_structure NumberField Height Module Fintype

namespace root_height_tower_bound

theorem multivariate_to_univariate_reduction {τ : Type} [IsEmpty τ] {e : ℕ} {H : MvPolynomial (Option τ) ℤ} (hH : H ≠ 0)
    (hb : bounded_height_number_field_conditions e H) : ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ e ∧ (∀ k, |p.coeff k| ≤ 2 ^ e) ∧
      ∀ {K : Type} [CommRing K] (t : Option τ → K), aeval t H = Polynomial.aeval (t none) p := by
  classical
  have hs : ∀ s : Option τ →₀ ℕ, s = Finsupp.single none (s none) := by
    intro s
    refine Finsupp.ext fun o => ?_
    cases o with
    | none => simp
    | some t => exact isEmptyElim t
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ k, e < k → H.coeff (Finsupp.single none k) = 0 := by
    intro k hk
    by_contra kernel_nonzero
    have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr kernel_nonzero)
    rw [Finsupp.sum_single_index rfl] at h
    have := hb.1
    omega
  have hbound : ∀ s, (H.coeff s).natAbs ≤ 2 ^ e := by
    intro s
    by_cases h_exp_bound_17 : s ∈ H.support
    · exact le_trans (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) h_exp_bound_17) hb.2
    · have : H.coeff s = 0 := by simpa [MvPolynomial.mem_support_iff] using h_exp_bound_17
      simp [this]
  set p : Polynomial ℤ := ∑ k ∈ Finset.range (e + 1),
    Polynomial.monomial k (H.coeff (Finsupp.single none k)) with hp
  have hcoeff : ∀ k, p.coeff k = H.coeff (Finsupp.single none k) := by
    intro k
    rw [hp, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact (house_zero_eq_zero_house_function_and_theta_polynomials k (by omega)).symm
  have h_apply_14 : H = ∑ k ∈ Finset.range (e + 1),
      MvPolynomial.monomial (Finsupp.single none k) (H.coeff (Finsupp.single none k)) := by
    ext s
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [hs s]
    simp only [(Finsupp.single_injective _).eq_iff, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact house_zero_eq_zero_house_function_and_theta_polynomials _ (by omega)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hH
    ext s
    rw [hs s, ← hcoeff, h0]
    simp
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff]
    exact house_zero_eq_zero_house_function_and_theta_polynomials k (by exact_mod_cast hk)
  · intro k
    rw [hcoeff, Int.abs_eq_natAbs]
    exact_mod_cast hbound _
  · intro K _ t
    conv_lhs => rw [h_apply_14]
    rw [hp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.aeval_monomial, Polynomial.aeval_monomial, Finsupp.prod_single_index (by simp)]

theorem root_absolute_value_bound_root_height_tower_bound {L : Type} [Field L] [CharZero L] {e : ℕ} {q : Polynomial ℤ}
    (hq : q ≠ 0) (total_coeff_degree : q.natDegree ≤ e) (hcoeff : ∀ k, |q.coeff k| ≤ 2 ^ e) {a : L}
    (ha : Polynomial.aeval a q = 0) (v : AbsoluteValue L ℝ) :
    v ((q.leadingCoeff : L) * a) ≤ 1 + e * 2 ^ (e * e) ∧
      (IsNonarchimedean v → v ((q.leadingCoeff : L) * a) ≤ 1) := by
  set n := q.natDegree
  set c := q.leadingCoeff
  have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have derivation_valuation_transfer_from_hypotheses : q.coeff n = c := Polynomial.coeff_natDegree
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero h0
    have h1 : ((q.coeff 0 : ℤ) : L) = 0 := by
      have h2 := ha
      rw [hconst, Polynomial.aeval_C] at h2
      simpa using h2
    apply hc0
    rw [← derivation_valuation_transfer_from_hypotheses, h0]
    exact_mod_cast h1
  set b : ℕ → L := fun j => ((q.coeff j * c ^ (n - 1 - j) : ℤ) : L) with hb
  have hrel : ((c : L) * a) ^ n + ∑ j ∈ Finset.range n, b j * ((c : L) * a) ^ j = 0 := by
    have h := ha
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at h
    simp only [zsmul_eq_mul] at h
    have e1 : ((c : L) * a) ^ n = (c : L) ^ (n - 1) * ((q.coeff n : L) * a ^ n) := by
      rw [derivation_valuation_transfer_from_hypotheses, mul_pow, show (c : L) ^ n = (c : L) ^ (n - 1) * c by rw [← pow_succ]; congr 1; omega]
      ring
    have e2 : ∀ j ∈ Finset.range n, b j * ((c : L) * a) ^ j = (c : L) ^ (n - 1) * ((q.coeff j : L) * a ^ j) := by
      intro j hj
      have hj := Finset.mem_range.mp hj
      have phi_preserves_sum_condition : (c : L) ^ (n - 1) = (c : L) ^ (n - 1 - j) * (c : L) ^ j := by
        rw [← pow_add]
        congr 1
        omega
      simp only [hb]
      push_cast
      rw [phi_preserves_sum_condition, mul_pow]
      ring
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, e1]
    linear_combination (c : L) ^ (n - 1) * h
  have h_in_span_5 : ∀ j < n, |q.coeff j * c ^ (n - 1 - j)| ≤ 2 ^ (e * e) := by
    intro j hj
    rw [abs_mul, abs_pow]
    have hc' : |c| ≤ 2 ^ e := by rw [← derivation_valuation_transfer_from_hypotheses]; exact hcoeff _
    calc |q.coeff j| * |c| ^ (n - 1 - j) ≤ 2 ^ e * (2 ^ e) ^ (n - 1 - j) := by
          gcongr
          exact hcoeff j
      _ = (2 ^ e) ^ (n - 1 - j + 1) := by ring
      _ ≤ (2 ^ e) ^ e := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
      _ = 2 ^ (e * e) := by rw [← pow_mul]
  have hA : ∀ j < n, v (b j) ≤ (2 : ℝ) ^ (e * e) * 1 ^ (n - j) := by
    intro j hj
    rw [one_pow, mul_one]
    refine (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.absolute_value_integer_bound_number_field_approximation_and_witt_vectors v _).trans ?_
    rw [← Int.cast_abs]
    exact_mod_cast h_in_span_5 j hj
  refine ⟨?_, fun ratio_le_sum_cross => ?_⟩
  · have h := (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.root_bound_absolute_value v (by positivity) zero_le_one hA hrel).1
    refine h.trans ?_
    rw [mul_one]
    have : (n : ℝ) ≤ e := by exact_mod_cast total_coeff_degree
    gcongr
  · have hB : ∀ j < n, v (b j) ≤ 1 * 1 ^ (n - j) := by
      intro j _
      rw [one_pow, mul_one]
      exact ratio_le_sum_cross.apply_intCast_le_one (by simp) v.map_one (fun a ↦ v.map_neg a)
    have h := (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.root_bound_absolute_value v zero_le_one zero_le_one hB hrel).2 ratio_le_sum_cross
    simpa using h

open AdmissibleAbsValues in
theorem mul_height_bound_root_height_tower_bound {L ι : Type} [Field L] [CharZero L] [AdmissibleAbsValues L] [Fintype ι] {e : ℕ}
    (hι : Fintype.card ι ≤ e) (x : ι → L) (p : ι → Polynomial ℤ) (hp0 : ∀ l, p l ≠ 0)
    (total_coeff_degree : ∀ l, (p l).natDegree ≤ e) (hcoeff : ∀ l k, |(p l).coeff k| ≤ 2 ^ e)
    (bounded_integral_power_and_root : ∀ l, Polynomial.aeval (x l) (p l) = 0) :
    mulHeight x ≤ ((2 : ℝ) ^ (e * e) * (1 + e * 2 ^ (e * e))) ^ totalWeight L := by
  classical
  set c : ι → L := fun l => (((p l).leadingCoeff : ℤ) : L) with h_c_def_4
  have hc0 : ∀ l, c l ≠ 0 := fun l => by
    simpa [h_c_def_4] using Polynomial.leadingCoeff_ne_zero.mpr (hp0 l)
  set N : L := ∏ l, c l with hN
  have valuation_bound_submodule : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hc0 l
  have hsplit : ∀ l, (N • x) l = (∏ l' ∈ Finset.univ.erase l, c l') * (c l * x l) := by
    intro l
    rw [Pi.smul_apply, smul_eq_mul, hN, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
    ring
  have h_s_c_ne_zero : ∀ (v : AbsoluteValue L ℝ) l, v (c l) ≤ 2 ^ e := by
    intro v l
    refine (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.absolute_value_integer_bound_number_field_approximation_and_witt_vectors v _).trans ?_
    rw [← Int.cast_abs, Polynomial.leadingCoeff]
    exact_mod_cast hcoeff l _
  have h_aeval_zero_14 := fun v l => root_absolute_value_bound_root_height_tower_bound (hp0 l) (total_coeff_degree l) (hcoeff l) (bounded_integral_power_and_root l) v
  have hD : (1 : ℝ) ≤ 2 ^ (e * e) * (1 + e * 2 ^ (e * e)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_right (by positivity))
  have h := bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.mulHeight_bound_by_weighted_sup (K := L) (y := N • x) (w := fun _ : Unit => (1 : L))
    (T := 0) (Function.ne_iff.mpr ⟨(), one_ne_zero⟩) hD ?_ ?_
  · rwa [mulHeight_smul_eq_mulHeight x valuation_bound_submodule, pow_zero, mul_one] at h
  · intro v l
    rw [pow_zero, mul_one, hsplit, map_mul, map_prod]
    gcongr
    · calc ∏ l' ∈ Finset.univ.erase l, v (c l') ≤ ∏ _l' ∈ Finset.univ.erase l, (2 : ℝ) ^ e :=
            Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l' _ => h_s_c_ne_zero v l'
        _ = (2 ^ e) ^ (Finset.univ.erase l).card := Finset.prod_const _
        _ ≤ (2 ^ e) ^ e := pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
            ((Finset.card_erase_le).trans (by simpa using hι))
        _ = 2 ^ (e * e) := by rw [← pow_mul]
    · exact (h_aeval_zero_14 v l).1
  · intro v ratio_le_sum_cross l
    rw [pow_zero, hsplit, map_mul, map_prod]
    refine mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun l' _ => ?_) (v.nonneg _)
      ((h_aeval_zero_14 v l).2 ratio_le_sum_cross)
    simp only [h_c_def_4]
    exact ratio_le_sum_cross.apply_intCast_le_one (by simp) v.map_one (fun a ↦ v.map_neg a)

theorem iterated_bound_estimation {G : ℕ → ℕ} (hG : good_basis_data G) (e : ℕ) :
    2 ^ (e * e) * (1 + e * 2 ^ (e * e)) ≤ G^[9] e := by
  have h0 : e ≤ G^[0] e := le_rfl
  have h1 : e * e ≤ G^[1] e := hG.valuation_mul_mono h0 h0
  have h2 : 2 ^ (e * e) ≤ G^[2] e := hG.two_pow_le_V_pow h1
  have h3 : e * 2 ^ (e * e) ≤ G^[3] e := hG.valuation_mul_mono (hG.up h0 (by norm_num)) h2
  have h4 : 1 + e * 2 ^ (e * e) ≤ G^[4] e :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (le_trans (by norm_num) (hG.thousand_le_double_iterate e)) (by norm_num)) h3
  have h5 : 2 ^ (e * e) * (1 + e * 2 ^ (e * e)) ≤ G^[5] e := hG.valuation_mul_mono (hG.up h2 (by norm_num)) h4
  exact hG.up h5 (by norm_num)

end root_height_tower_bound

open root_height_tower_bound AdmissibleAbsValues in
public theorem main_result_160 : root_height_tower_bound := by
  intro G hG _ e E ι F _ _ _ w x hτ weighted_monomial_function homogeneous_submodule_as_span
  classical
  haveI := hτ
  have bounded_integral_power_and_root : ∀ l, ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ e ∧ (∀ k, |p.coeff k| ≤ 2 ^ e) ∧
      Polynomial.aeval (x l) p = 0 := by
    intro l
    obtain ⟨H, h_alg_indep_apply, h_second_component_25, split_factor⟩ := weighted_monomial_function.2.2 l
    obtain ⟨p, hp0, hpd, hpc, hpe⟩ := multivariate_to_univariate_reduction h_alg_indep_apply h_second_component_25
    refine ⟨p, hp0, hpd, hpc, ?_⟩
    let f : Option E.τ → ι := fun o => o.elim l fun t => isEmptyElim t
    have h1 : aeval w (rename f H) = 0 := by
      have hwf : w ∘ f = fun o => o.elim (w l) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact isEmptyElim t
      rw [aeval_rename, hwf]
      exact split_factor
    have h2 := homogeneous_submodule_as_span _ h1
    rw [aeval_rename, hpe] at h2
    simpa [f] using h2
  choose p hp0 hpd hpc hpr using bounded_integral_power_and_root
  have hH := mul_height_bound_root_height_tower_bound weighted_monomial_function.2.1 x p hp0 hpd hpc hpr
  have hD : (0 : ℝ) < 2 ^ (e * e) * (1 + e * 2 ^ (e * e)) := by positivity
  have hC : (2 : ℝ) ^ (e * e) * (1 + e * 2 ^ (e * e)) ≤ (G^[9] e : ℝ) := by
    exact_mod_cast iterated_bound_estimation hG e
  rw [logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight x)
      ≤ Real.log (((2 : ℝ) ^ (e * e) * (1 + e * 2 ^ (e * e))) ^ totalWeight F) :=
        Real.log_le_log (mulHeight_pos x) hH
    _ = finrank ℚ F * Real.log ((2 : ℝ) ^ (e * e) * (1 + e * 2 ^ (e * e))) := by
        rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
    _ ≤ finrank ℚ F * (G^[9] e : ℝ) := by
        gcongr
        exact (Real.log_le_sub_one_of_pos hD).trans (by linarith)
    _ = (G^[9] e : ℝ) * finrank ℚ F := mul_comm _ _

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound_2
