import Mathlib
import Proofs.weight_ideal_weierstrass

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation

open MvPowerSeries elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

noncomputable section

theorem linear_independent_surjectivity {m : ℕ} (u : Fin m → Fin 4 → ℂ) (hli : LinearIndependent ℂ u) (t : Fin m → ℂ) :
    ∃ d : Fin 4 → ℂ, ∀ k, ∑ i, u k i * d i = t k := by
  set U : Matrix (Fin m) (Fin 4) ℂ := Matrix.of u with hU
  have hrank : U.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : Set.range U.row = Set.range u := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : LinearMap.range U.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨d, fun k => ?_⟩
  have := congrFun hd k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U] using this

variable {l : ℂ} (Λ : lattice_relation_data l) {m : ℕ}

theorem coeff_single_weierstrass_polynomial (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) (k : Fin m) (c : ℂ) :
    coeff (Finsupp.single k 1) (local_height Λ u w (a2_2 i - MvPolynomial.C c)) =
      u k i * PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (w i) := by
  rw [power_series_single_coeff, map_sub, linear_map_eval_at_omega_i, show (MvPolynomial.C c : hermitian_complex_structure) = algebraMap ℂ hermitian_complex_structure c from rfl,
    Derivation.map_algebraMap, sub_zero, map_smul, map_mul, x_var_high, MvPolynomial.aeval_X, lambert_series_nat_add_eval]
  simp only [lattice_relation_data.half_derivative_weierstrass_p, smul_eq_mul, map_ofNat]
  ring

theorem constant_coeff_zero_weierstrass_polynomial (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    constantCoeff (local_height Λ u w (a2_2 i - MvPolynomial.C (Λ.shifted_weierstrass_p_weierstrass_height_lattice i (w i)))) = 0 := by
  rw [power_series_constant_coeff, map_sub, a2_2, MvPolynomial.aeval_X, lambert_series_cast_add_eval, MvPolynomial.aeval_C]
  simp

theorem approximation_mod_square_ideal (hinj : injectivity_on_nonlattice) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ recurrence_seq J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) :
    ∀ r ∈ nonconstant_ideal m, ∃ c : Fin 4 → ℂ,
      r - ∑ i ∈ J, c i • local_height Λ u w (a2_2 i - MvPolynomial.C (Λ.shifted_weierstrass_p_weierstrass_height_lattice i (w i))) ∈ nonconstant_ideal m ^ 2 := by
  intro r hr
  obtain ⟨d, hd⟩ := linear_independent_surjectivity u hli (fun k => coeff (Finsupp.single k 1) r)
  refine ⟨fun i => d i / PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (w i), no_const_no_linear_implies_sq_maximal _ ?_ ?_⟩
  · have hz : ∀ (c : ℂ) (i : Fin 4),
        constantCoeff (c • local_height Λ u w (a2_2 i - MvPolynomial.C (Λ.shifted_weierstrass_p_weierstrass_height_lattice i (w i)))) = 0 := fun c i => by
      rw [smul_eq_C_mul, map_mul, constant_coeff_zero_weierstrass_polynomial, mul_zero]
    rw [map_sub, map_sum]
    simp only [hz, Finset.sum_const_zero, sub_zero]
    exact hr
  · intro k
    rw [map_sub, map_sum]
    simp only [coeff_smul, coeff_single_weierstrass_polynomial]
    have h1 : ∑ i ∈ J, d i / PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (w i) *
        (u k i * PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (w i)) = ∑ i ∈ J, u k i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := weierstrass_p_derivative_nonzero hinj _ _ (hw i hi)
      field_simp
    have h2 : ∑ i ∈ J, u k i * d i = ∑ i, u k i * d i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hu k i hi, zero_mul]
    rw [h1, h2, hd k, sub_self]

theorem power_series_approximation_mod_n (hinj : injectivity_on_nonlattice) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ recurrence_seq J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ product_finite_type J (2 * n), f - local_height Λ u w q ∈ nonconstant_ideal m ^ n :=
  approximation_by_filtered_submodules (local_height Λ u w) (power_series_map_smul Λ u w) (product_finite_type J) (one_in_filtered_submodule_zero J) (filtered_submodule_monotone_weight_ideal_weierstrass_approximation J) (filtered_submodule_mul_weight_ideal_weierstrass_approximation J) J
    (fun i => a2_2 i - MvPolynomial.C (Λ.shifted_weierstrass_p_weierstrass_height_lattice i (w i)))
    (fun i hi => Submodule.sub_mem _ (elem_in_filtration_level_two J i hi) (constant_in_filtered_submodule J 2 _))
    (fun i _ => RingHom.mem_ker.mpr (constant_coeff_zero_weierstrass_polynomial Λ u w i))
    (approximation_mod_square_ideal Λ hinj J u hu hli w hw)

theorem simultaneous_power_series_approximation (hinj : injectivity_on_nonlattice) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ recurrence_seq J) (hli : LinearIndependent ℂ u) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) (h_gamma_transpose : ∀ γ ∈ Γ, γ ∈ recurrence_seq J)
    (hdist : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ lattice_meet_coordinate Λ J → γ = γ')
    (h2 : ∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) (n : ℕ)
    (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) :
    ∃ q ∈ product_finite_type J (2 * n + 3 * n * Γ.card), ∀ γ ∈ Γ, t γ - local_height Λ u (p1 + γ) q ∈ nonconstant_ideal m ^ n := by
  classical
  have hsep : ∀ γ γ' : Fin 4 → ℂ, ∃ g ∈ product_finite_type J 3, γ ∈ Γ → γ' ∈ Γ → γ ≠ γ' →
      local_height Λ u (p1 + γ') g ∈ nonconstant_ideal m ∧ constantCoeff (local_height Λ u (p1 + γ) g) = 1 := by
    intro γ γ'
    by_cases hc : γ ∈ Γ ∧ γ' ∈ Γ ∧ γ ≠ γ'
    · obtain ⟨i, hi, hxy⟩ := distinct_shifts_distinguish_values Λ hinj J p1 γ γ' (h_gamma_transpose γ hc.1) (h_gamma_transpose γ' hc.2.1)
        (fun i hi => half_not_in_lattice _ _ (h2 γ hc.1 i hi))
        (fun i hi => half_not_in_lattice _ _ (h2 γ' hc.2.1 i hi)) (hdist γ hc.1 γ' hc.2.1) hc.2.2
      have key : ∃ V ∈ product_finite_type J 3, MvPolynomial.aeval (Λ.teichmuller_product (p1 + γ)) V ≠
          MvPolynomial.aeval (Λ.teichmuller_product (p1 + γ')) V := by
        rcases hxy with h | h
        · refine ⟨a2_2 i, filtered_submodule_monotone_weight_ideal_weierstrass_approximation J (by norm_num) (elem_in_filtration_level_two J i hi), ?_⟩
          rw [a2_2, MvPolynomial.aeval_X, MvPolynomial.aeval_X, lambert_series_cast_add_eval, lambert_series_cast_add_eval]
          exact h
        · refine ⟨x_var_high i, elem_in_filtration_level_three J i hi, ?_⟩
          rw [x_var_high, MvPolynomial.aeval_X, MvPolynomial.aeval_X, lambert_series_nat_add_eval, lambert_series_nat_add_eval]
          exact h
      obtain ⟨V, hV, kernel_nonzero⟩ := key
      set a := MvPolynomial.aeval (Λ.teichmuller_product (p1 + γ)) V with ha
      set b := MvPolynomial.aeval (Λ.teichmuller_product (p1 + γ')) V with hb
      refine ⟨MvPolynomial.C (a - b)⁻¹ * (V - MvPolynomial.C b), ?_, fun _ _ _ => ⟨?_, ?_⟩⟩
      · have := filtered_submodule_mul_weight_ideal_weierstrass_approximation J 0 3 (MvPolynomial.C (a - b)⁻¹) (V - MvPolynomial.C b) (constant_in_filtered_submodule J 0 _)
          (Submodule.sub_mem _ hV (constant_in_filtered_submodule J 3 b))
        simpa using this
      · show _ ∈ RingHom.ker constantCoeff
        rw [RingHom.mem_ker, power_series_constant_coeff, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.aeval_C, ← hb]
        simp
      · rw [power_series_constant_coeff, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← ha]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr kernel_nonzero)
    · exact ⟨1, filtered_submodule_monotone_weight_ideal_weierstrass_approximation J (Nat.zero_le 3) (one_in_filtered_submodule_zero J), fun h1 h2' h3 => absurd ⟨h1, h2', h3⟩ hc⟩
  choose G measurable_g hG using hsep
  set e : (Fin 4 → ℂ) → hermitian_complex_structure := fun γ => ∏ γ' ∈ Γ.erase γ, G γ γ' ^ n with he
  have e_in_finite_type : ∀ γ, e γ ∈ product_finite_type J (3 * n * Γ.card) := by
    intro γ
    have := product_in_filtration_level_scaled J (3 * n) (Γ.erase γ) _ (fun γ' _ => power_in_filtration_level_scaled J 3 _ (measurable_g γ γ') n)
    exact filtered_submodule_monotone_weight_ideal_weierstrass_approximation J (Nat.mul_le_mul_left _ (Finset.card_erase_le)) this
  have h_ideal_membership_2 : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → local_height Λ u (p1 + γ') (e γ) ∈ nonconstant_ideal m ^ n := by
    intro γ hγ γ' hγ' kernel_nonzero
    have hmem : γ' ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨kernel_nonzero.symm, hγ'⟩
    rw [he]
    simp only
    rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_pow (hG γ γ' hγ hγ' kernel_nonzero).1 n
  have h_aux_is_unit : ∀ γ ∈ Γ, IsUnit (local_height Λ u (p1 + γ) (e γ)) := by
    intro γ hγ
    refine isUnit_iff_constantCoeff.mpr ?_
    rw [he]
    simp only
    rw [map_prod, map_prod, Finset.prod_eq_one]
    · exact isUnit_one
    · intro γ' hγ'
      rw [map_pow, map_pow, (hG γ γ' hγ (Finset.mem_of_mem_erase hγ')
        (Finset.ne_of_mem_erase hγ').symm).2, one_pow]
  have hloc : ∀ γ, ∃ q ∈ product_finite_type J (2 * n), γ ∈ Γ →
      t γ - local_height Λ u (p1 + γ) q * local_height Λ u (p1 + γ) (e γ) ∈ nonconstant_ideal m ^ n := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · have hU := h_aux_is_unit γ hγ
      obtain ⟨q, hq, hqm⟩ := power_series_approximation_mod_n Λ hinj J u hu hli (p1 + γ) (fun i hi => h2 γ hγ i hi) n
        (t γ * ↑hU.unit⁻¹)
      refine ⟨q, hq, fun _ => ?_⟩
      have : t γ - local_height Λ u (p1 + γ) q * local_height Λ u (p1 + γ) (e γ) =
          (t γ * ↑hU.unit⁻¹ - local_height Λ u (p1 + γ) q) * local_height Λ u (p1 + γ) (e γ) := by
        rw [sub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ hqm
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hγ⟩
  choose Q h_witness_exists_2 hQ using hloc
  refine ⟨∑ h_gamma_nonneg ∈ Γ, Q h_gamma_nonneg * e h_gamma_nonneg, Submodule.sum_mem _ fun h_gamma_nonneg _ =>
    filtered_submodule_mul_weight_ideal_weierstrass_approximation J _ _ _ _ (h_witness_exists_2 h_gamma_nonneg) (e_in_finite_type h_gamma_nonneg), fun γ hγ => ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ hγ, map_mul]
  rw [show ∀ x y z : MvPowerSeries (Fin m) ℂ, x - (y + z) = (x - y) - z from fun x y z => by ring]
  refine Ideal.sub_mem _ (hQ γ hγ) (Ideal.sum_mem _ fun h_gamma_nonneg h_diag_bound_2 => ?_)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (h_ideal_membership_2 h_gamma_nonneg (Finset.mem_of_mem_erase h_diag_bound_2) γ hγ
    (Finset.ne_of_mem_erase h_diag_bound_2))

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation
