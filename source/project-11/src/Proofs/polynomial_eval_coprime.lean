import Proofs.homogeneous_height_lift
import Proofs.homogeneous_poly_univariate

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

private theorem univariate_eval_as_bivariate_eval {K : Type} [Field K] (P : analytic_growth_bounds K) (s : K) :
    (alg_hom_option_elim P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp alg_hom_option_elim = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [alg_hom_option_elim]
    · intro i
      fin_cases i <;> simp [alg_hom_option_elim]
  exact RingHom.congr_fun key P

private theorem aeval_eval_commute_homogeneous_height_bounds {K : Type} [Field K] (g : Fin 2 → analytic_growth_bounds K) (v : Fin 2 → K) (P : analytic_growth_bounds K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
        MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem coprime_common_divisor_trivial {D : ℕ} {Δ Φ : analytic_growth_bounds F} (hΔ : Δ.IsHomogeneous D) (h_ne_zero_right : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : analytic_growth_bounds F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra total_coeff_degree
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2)
      (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with delta_ne_zero_3
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with diagonalize_cover_result
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have delta_ne_zero_2 : Δ' ≠ 0 := fun h0 => h_ne_zero_right (hinj (by rw [← delta_ne_zero_3, h0, map_zero]))
  have h_delta_homogeneous : Δ'.IsHomogeneous D := hΔ.map _
  have special_eigenvector : alg_hom_option_elim Δ' ≠ 0 := fun h0 =>
    delta_ne_zero_2 (univariate_injective_on_homogeneous h_delta_homogeneous (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (alg_hom_option_elim Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact special_eigenvector (Polynomial.funext fun r => by simp [hc r])
  rw [univariate_eval_as_bivariate_eval] at hc
  set g : Fin 2 → analytic_growth_bounds (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have h_rk_apply : ∀ P : analytic_growth_bounds (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have h_sigma_prop_2 : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := h_delta_homogeneous.aeval g hgh
  have height_zero_one_bound : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have complex_sign_to_zmod2 : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [aeval_eval_commute_homogeneous_height_bounds, complex_sign_to_zmod2]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have is_unit_preserved_under_ring_map : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← h_rk_apply h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', is_unit_preserved_under_ring_map, MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using
          (congrArg (fun p : analytic_growth_bounds (AlgebraicClosure F) => p.coeff 0) is_unit_preserved_under_ring_map).symm)
    exact total_coeff_degree (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := divisor_degree_bound_via_univariate h_sigma_prop_2 height_zero_one_bound hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (alg_hom_option_elim (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have existence_special_eigenvector : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have house_zero_eq_zero_house_function_and_theta_polynomials : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← existence_special_eigenvector, ← aeval_eval_commute_homogeneous_height_bounds, ← univariate_eval_as_bivariate_eval]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases height_of_finite_family_nonneg : t = 0
    · right
      simp [height_of_finite_family_nonneg]
    · exact Or.inl height_of_finite_family_nonneg
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [delta_ne_zero_3, hq, map_mul, map_mul, ← hh', house_zero_eq_zero_house_function_and_theta_polynomials, zero_mul]
  · rw [diagonalize_cover_result, hr, map_mul, map_mul, ← hh', house_zero_eq_zero_house_function_and_theta_polynomials, zero_mul]

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
