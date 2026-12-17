import Proofs.height_defect_jacobian
import Proofs.nonarchimedean_extension
import Proofs.nonarchimedean_coprime_valuation

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField bounded_height_framework.One

namespace polynomial_evaluation_bounds

theorem constant_coeff_aeval_commutes_polynomial_evaluation_bounds_2 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem coeff_one_aeval_formula {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply, constant_coeff_aeval_commutes_polynomial_evaluation_bounds_2]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem power_series_algebraic_independence_polynomial_evaluation_bounds_2 (hS : hasse_naturality_bound) {k L : Type} [Field k] [NumberField k] [Field L] [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : is_gamma_transform_of t u γ) {s : PowerSeries L}
    (hs : s ∈ reversed_hasse_list (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s = algebraMap k L (MvPolynomial.aeval t f) ∧
        logarithmic_derivative_coeff s = algebraMap k L (partial_derivative_log_ratio t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have k_nonneg : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constant_coeff_aeval_commutes_polynomial_evaluation_bounds_2, hc]
  have h_coeff_eq_15 : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [coeff_one_aeval_formula, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) := fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, k_nonneg, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (k_nonneg.trans h0), map_zero]
  · rw [hm, k_nonneg]
  · rw [logarithmic_derivative_coeff, hm, hm, k_nonneg, h_coeff_eq_15, partial_derivative_log_ratio, map_div₀]

theorem product_linear_factors_monic_roots {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem comp_one_minus_X_product_shift {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem nonarchimedean_extension (hE : bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly.absolute_value_extension) {F : Type} [Field F] [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ, fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp

theorem round_gamma_bounds (hS : hasse_naturality_bound) (hA : power_series_factorization_existence) (hR : root_valuation_bound_hensel_lift_main_2) (hT : nonarchimedean_bound_via_monic_polys)
    (hC : p_adic_valuation_rationality) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (h_intro_b : is_gamma_transform_of (charpoly_coeff_vector k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (ring_hom_ext_via_adic_hausdorff : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (nonvanishing_log_representation : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f)) ≤ 1) :
    w (sc_bound_coefficient x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (sc_bound_coefficient x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (sc_bound_coefficient x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => ring_hom_ext_via_adic_hausdorff _
  let alg_hom_lift_2 : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, h_coeff_eq_10⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd h_intro_b
  set i₀ := Fintype.equivFinOfCardEq hcard alg_hom_lift_2
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, alg_hom_lift_2]
  have h_cc_nonzero : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(h_coeff_eq_10 i₀).1, hσ]
  have eta_le_one_2 : PowerSeries.coeff 1 (η i₀) = ι (sc_bound_coefficient x₀ u) := by rw [(h_coeff_eq_10 i₀).2, hσ]
  have hsym : ∀ s ∈ reversed_hasse_list (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (logarithmic_derivative_coeff s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := power_series_algebraic_independence_polynomial_evaluation_bounds_2 hS h_intro_b hs
    exact ⟨h0, by rw [hj, hk]; exact nonvanishing_log_representation f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := product_linear_factors_monic_roots η
  obtain ⟨hm₂, hn₂, he₂⟩ := product_linear_factors_monic_roots fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← comp_one_minus_X_product_shift, ← hη] at hm₂ hn₂ he₂
  have h_sym_3 := fun s hs => hsym s (List.mem_append_left _ hs)
  have sym_mem_right := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using h_cc_nonzero
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (sc_bound_coefficient x₀ u) := by simp [eta_le_one_2, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← h_cc_nonzero, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (logarithmic_derivative_coeff (η i₀)) = w (sc_bound_coefficient x₀ u) / w x₀ := by rw [logarithmic_derivative_coeff, h_cc_nonzero, eta_le_one_2, map_div₀, ring_hom_ext_via_adic_hausdorff, ring_hom_ext_via_adic_hausdorff]
  have hj₂ : w' (logarithmic_derivative_coeff (1 - η i₀)) = w (sc_bound_coefficient x₀ u) / w (1 - x₀) := by
    rw [logarithmic_derivative_coeff, hy0, hy1, map_div₀, AbsoluteValue.map_neg, ring_hom_ext_via_adic_hausdorff, ring_hom_ext_via_adic_hausdorff]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, ring_hom_ext_via_adic_hausdorff]
  refine ⟨?_, fun q hq h_q_in_omega_set hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx h_sym_3).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy sym_mem_right).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have h_val_lt_one_10 : w' (q : L) < 1 := by rw [← map_natCast ι, ring_hom_ext_via_adic_hausdorff]; exact hwq
  have h_le_add_eq : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have h_factorization_11 : w' (d.factorial : L) = 1 :=
    nonarchimedean_coprime_valuation_result L w' q d.factorial hq h_le_add_eq h_val_lt_one_10 fun h => absurd (hq.dvd_factorial.1 h) (not_le.2 h_q_in_omega_set)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) h_le_add_eq h_factorization_11 h_sym_3
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) h_le_add_eq h_factorization_11 sym_mem_right
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong h_x_nonzero => ?_⟩
  have h_one_le_rho_2 : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ hasse_derivative_list d (monic_poly_from_coeffs_hensel_lift_main_2 fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w' (logarithmic_derivative_coeff s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := power_series_algebraic_independence_polynomial_evaluation_bounds_2 hS h_intro_b (List.mem_append_left _ hs)
    have boolean_component_weight : MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 := fun boolean_component_weight => hs0 (h0 (by rw [hc0, boolean_component_weight, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf boolean_component_weight
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx h_sym_3 hq h_q_in_omega_set
    h_le_add_eq h_val_lt_one_10 hN h_one_le_rho_2 hc
  rw [h_cc_nonzero, ring_hom_ext_via_adic_hausdorff, h_x_nonzero] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have h_mem_cast : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' h_mem_cast
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, h_x_nonzero, div_one] at he1
  exact he1

end polynomial_evaluation_bounds

theorem main_implication_from_conjunction : polynomial_evaluation_bounds := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 h_intro_b hw 𝒮 nonvanishing_log_representation
  obtain ⟨L, _, _, _, ι, w', ring_hom_ext_via_adic_hausdorff, hna⟩ :=
    polynomial_evaluation_bounds.nonarchimedean_extension bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly.nonarchimedean_extension_to_alg_closed_nonarchimedean_height_main_2 w hw
  exact polynomial_evaluation_bounds.round_gamma_bounds hS hA hR hT hC w x₀ u γ hd hx0 hx1 h_intro_b ι w' ring_hom_ext_via_adic_hausdorff hna nonvanishing_log_representation

end bounded_height_framework.field_jacobian_criterion_main
