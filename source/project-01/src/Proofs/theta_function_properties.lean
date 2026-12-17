import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation

namespace matrix_quadratic_forms_2.height_approximation_main.action_total_on_pairs

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

variable {g k m q q' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ}
  {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ} {ι : Type} [Fintype ι] {Φ Φ' : ι → V (Fin g) → ℂ}

theorem omega_surjective (X : shimura_data_matrix_quadratic_forms g k Γ) (z : Fin g → ℂ) : ∃ x, affine_transform X.Ω x = z := by
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  exact ⟨R.symm z, by rw [← hR]; exact R.apply_symm_apply z⟩

theorem omega_linear (X : shimura_data_matrix_quadratic_forms g k Γ) (x y : V (Fin g)) : affine_transform X.Ω (x - y) = affine_transform X.Ω x - affine_transform X.Ω y := by
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  rw [← hR, map_sub]

theorem CD_composition_identity (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (affine_transform X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) (z : Fin g → ℂ) :
    C *ᵥ (D *ᵥ f z) = f z := by
  obtain ⟨x, rfl⟩ := omega_surjective X z
  obtain ⟨κ, infinite_place_coefficient_data, e⟩ := hκ x
  have := hC x
  rw [hD, e, mulVec_smul, mulVec_smul] at this
  exact (smul_right_injective _ infinite_place_coefficient_data this).symm

theorem theta_quasi_periodicity_theta_function_lattice_and_modular_properties (q : ℕ) {l : pair_of_rational_vectors (Fin g)} (hl : l ∈ X.lattice) (x : V (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F → F (x + replace_form l) = e * F x := by
  refine ⟨(ex ((q : ℝ) * sym (replace_form l) x))⁻¹, inv_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals _), fun F h => ?_⟩
  have := congrFun (h.2 l hl) x
  rw [sqrt_eight_lambda_eta] at this
  rw [← this, ← mul_assoc, inv_mul_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals _), one_mul]

omit [Fintype ι] in
theorem lattice_point_transfer (hψ' : ∀ j, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q (ψ' j))
    (n_complement : ∀ j, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (ψ j) (ψ' j)) (diagonalize_cover_result : ∀ i, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q' (Φ' i))
    (adjoin_range_c : ∀ i, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (Φ i) (Φ' i)) (a : pair_of_rational_vectors (Fin g)) :
    ∃ a', (∀ j, σ.1 (ψ j (replace_form a)) = ψ' j (replace_form a')) ∧ ∀ i, σ.1 (Φ i (replace_form a)) = Φ' i (replace_form a') := by
  obtain ⟨n, n₀, ha⟩ := X.bounded_element_in_closure a
  obtain ⟨a', h⟩ := X.exists_equiv_data σ (n := 2 * n) (by positivity) a
  exact ⟨a', fun j => equivariance_from_automorphic (hψ' j) (n_complement j) n₀ ha h, fun i => equivariance_from_automorphic (diagonalize_cover_result i) (adjoin_range_c i) n₀ ha h⟩

omit [Fintype ι] in
theorem proportional_evaluation_maps (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (affine_transform X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) {φ : ι → (Fin g → ℂ) → ℂ}
    (h_phi_compat : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (cast_to_complex a.1 ⬝ᵥ affine_transform X.Ω a)) * φ i (affine_transform X.Ω a)) (x : V (Fin g)) :
    ∃ s : ℂ, s ≠ 0 ∧ (fun p : Fin m × ι => ψ' p.1 x * Φ' p.2 x) =
      s • fun p => (D *ᵥ f (affine_transform X.Ω x)) p.1 * φ p.2 (affine_transform X.Ω x) := by
  obtain ⟨κ, infinite_place_coefficient_data, e⟩ := hκ x
  refine ⟨κ * ex (((q' : ℝ) : ℂ) * (cast_to_complex x.1 ⬝ᵥ affine_transform X.Ω x)), mul_ne_zero infinite_place_coefficient_data (complex_exp_ne_zero_complex_exponential_fundamentals _), funext fun p => ?_⟩
  have h₁ : ψ' p.1 x = κ * (D *ᵥ f (affine_transform X.Ω x)) p.1 := by
    have := congrFun (hD x) p.1
    rw [e, mulVec_smul] at this
    exact this
  rw [Pi.smul_apply, h₁, h_phi_compat, smul_eq_mul]
  ring

theorem span_set (E : theta_structure_matrix_quadratic_forms f Λ) (hΛ : ∀ a, affine_transform X.Ω a ∈ Λ ↔ a ∈ X.lattice_from_period_matrix_abelian_variety_classification)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (affine_transform X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ' : ∀ j, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q (ψ' j)) (diagonalize_cover_result : ∀ i, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q' (Φ' i))
    (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) {φ : ι → (Fin g → ℂ) → ℂ} (hφ : ∀ i, Differentiable ℂ (φ i))
    (h_phi_compat : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (cast_to_complex a.1 ⬝ᵥ affine_transform X.Ω a)) * φ i (affine_transform X.Ω a)) :
    Cone Set.univ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z := by
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  have primrec_list_int_get (z : Fin g → ℂ) : affine_transform X.Ω (R.symm z) = z := by rw [← hR]; exact R.apply_symm_apply z
  have complex_valued_graded := CD_composition_identity hκ hD hC
  let power_fourteen : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap D.mulVecLin
  let approx_def : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap C.mulVecLin
  have subspace_eq (v) : power_fourteen v = D *ᵥ v := by simp [power_fourteen]
  have compatible_subring_eq (v) : approx_def v = C *ᵥ v := by simp [approx_def]
  have has_fderiv_3 (u) : HasFDerivAt (fun z => D *ᵥ f z) (power_fourteen.comp (fderiv ℂ f u)) u := by
    have := power_fourteen.hasFDerivAt.comp u (E.differentiable u).hasFDerivAt
    simpa only [Function.comp_def, subspace_eq] using this
  have bounded_complexity_predicate_closure : Differentiable ℂ fun z => D *ᵥ f z := fun u => (has_fderiv_3 u).differentiableAt
  have vec_val_fin_to_nat_valued : Differentiable ℂ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z :=
    differentiable_pi.2 fun p => (differentiable_pi.1 bounded_complexity_predicate_closure p.1).mul (hφ p.2)
  have d_mulv_f_ne_zero (z) : D *ᵥ f z ≠ 0 := fun o => E.ne_zero z (by rw [← complex_valued_graded z, o, mulVec_zero])
  have φ₀ (z) : ∃ i, φ i z ≠ 0 := by
    obtain ⟨i, hi⟩ := ne' (R.symm z)
    refine ⟨i, fun o => hi ?_⟩
    rw [h_phi_compat, primrec_list_int_get, o, mul_zero]
  refine ⟨isOpen_univ, isPreconnected_univ, analytic_on_nhd_of_differentiable isOpen_univ vec_val_fin_to_nat_valued.differentiableOn,
    fun z _ o => ?_, ?_, fun u _ t c ht => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (d_mulv_f_ne_zero z)
    obtain ⟨i, hi⟩ := φ₀ z
    exact mul_ne_zero hj hi (congrFun o (j, i))
  · obtain ⟨K, hK, cover⟩ := E.compact
    refine ⟨K, hK, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨w, hw, hzw⟩ := cover z
    have mem : R.symm z - R.symm w ∈ X.lattice_from_period_matrix_abelian_variety_classification := (hΛ _).1 (by rwa [omega_linear, primrec_list_int_get, primrec_list_int_get])
    obtain ⟨l, hl, el⟩ := shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 mem
    have int_mv_polynomial_eval : R.symm z = R.symm w + replace_form l := by rw [el]; abel
    obtain ⟨e₁, -, h₁⟩ := theta_quasi_periodicity_theta_function_lattice_and_modular_properties q hl (R.symm w)
    obtain ⟨e₂, -, h₂⟩ := theta_quasi_periodicity_theta_function_lattice_and_modular_properties q' hl (R.symm w)
    obtain ⟨s, s₀, hs⟩ := proportional_evaluation_maps hκ hD h_phi_compat (R.symm z)
    obtain ⟨t, -, ht⟩ := proportional_evaluation_maps hκ hD h_phi_compat (R.symm w)
    rw [primrec_list_int_get] at hs ht
    refine ⟨w, hw, s⁻¹ * (e₁ * e₂) * t, funext fun p => ?_⟩
    have a₁ := congrFun hs p
    have a₂ := congrFun ht p
    simp only [Pi.smul_apply, smul_eq_mul] at a₁ a₂ ⊢
    rw [int_mv_polynomial_eval, h₁ _ (hψ' _), h₂ _ (diagonalize_cover_result _)] at a₁
    have a₃ : (D *ᵥ f z) p.1 * φ p.2 z = s⁻¹ * (e₁ * ψ' p.1 (R.symm w) * (e₂ * Φ' p.2 (R.symm w))) := by
      rw [a₁, inv_mul_cancel_left₀ s₀]
    rw [a₃]
    linear_combination (s⁻¹ * e₁ * e₂) * a₂
  · obtain ⟨i₀, hi₀⟩ := φ₀ u
    have d₁ : HasFDerivAt (fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z) (fderiv ℂ _ u) u :=
      (vec_val_fin_to_nat_valued u).hasFDerivAt
    have key (j) : (D *ᵥ fderiv ℂ f u t) j * φ i₀ u + (D *ᵥ f u) j * fderiv ℂ (φ i₀) u t =
        c * ((D *ᵥ f u) j * φ i₀ u) := by
      have a := hasFDerivAt_pi'.1 d₁ (j, i₀)
      have b := ((ContinuousLinearMap.proj j).hasFDerivAt.comp u (has_fderiv_3 u)).mul ((hφ i₀) u).hasFDerivAt
      have := congrArg (· t) (a.unique b)
      have h := congrFun ht (j, i₀)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, subspace_eq, Function.comp_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [this] at h
      linear_combination h
    have e : D *ᵥ fderiv ℂ f u t = ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) • D *ᵥ f u := by
      funext j
      have := key j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
    have d₂ : HasFDerivAt f (approx_def.comp (power_fourteen.comp (fderiv ℂ f u))) u := by
      have := approx_def.hasFDerivAt.comp u (has_fderiv_3 u)
      simpa only [Function.comp_def, compatible_subring_eq, complex_valued_graded] using this
    refine E.fderiv_condition u t ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) ?_
    rw [(E.differentiable u).hasFDerivAt.unique d₂]
    simp only [ContinuousLinearMap.comp_apply, compatible_subring_eq, subspace_eq, e, mulVec_smul, complex_valued_graded]

theorem bounded_point_existence (E : theta_structure_matrix_quadratic_forms f Λ) (hΛ : ∀ a, affine_transform X.Ω a ∈ Λ ↔ a ∈ X.lattice_from_period_matrix_abelian_variety_classification)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (affine_transform X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q (ψ j)) (hψ' : ∀ j, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q (ψ' j))
    (n_complement : ∀ j, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (ψ j) (ψ' j))
    (hΦ : ∀ i, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q' (Φ i)) (diagonalize_cover_result : ∀ i, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q' (Φ' i))
    (adjoin_range_c : ∀ i, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (Φ i) (Φ' i)) (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) (a : V (Fin g)) :
    ∃ u c, ∀ j i, σ.1 (ψ j a * Φ i a) = c * (ψ' j u * Φ' i u) := by
  choose φ hφ h_phi_compat using fun i => (diagonalize_cover_result i).1
  have K := span_set E hΛ hκ hD hC hψ' diagonalize_cover_result ne' hφ h_phi_compat
  by_cases v₀ : (fun p : Fin m × ι => σ.1 (ψ p.1 a * Φ p.2 a)) = 0
  · exact ⟨0, 0, fun j i => by simpa using congrFun v₀ (j, i)⟩
  obtain ⟨z, -, c, hc⟩ := K.cone_zero_set_characterization v₀ fun P hP => by
    let H : V (Fin g) → ℂ := fun x =>
      MvPolynomial.eval (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x) (P.map (σ.1.symm : ℂ →+* ℂ))
    have key (x) : σ.1 (H x) = MvPolynomial.eval (fun p : Fin m × ι => σ.1 (ψ p.1 x * Φ p.2 x)) P := by
      have e : (σ.1 : ℂ →+* ℂ).comp (σ.1.symm : ℂ →+* ℂ) = RingHom.id ℂ := by ext; simp
      have := MvPolynomial.hom_eval₂ P (σ.1.symm : ℂ →+* ℂ) (σ.1 : ℂ →+* ℂ)
        (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x)
      rw [e] at this
      simpa [H, MvPolynomial.eval_map] using this
    have Hc : Continuous H := (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun p => (hψ p.1).1.continuous_2.mul (hΦ p.2).1.continuous_2)
    have H₀ : H = 0 := Hc.ext_on rational_points_dense_complex_exponential_fundamentals continuous_zero fun x hx => (torsion_element_lifts_theta_galois_modular_2 hx).elim fun b e => by
      rw [← e]
      obtain ⟨b', h₁, h₂⟩ := lattice_point_transfer hψ' n_complement diagonalize_cover_result adjoin_range_c b
      obtain ⟨s, -, hs⟩ := proportional_evaluation_maps hκ hD h_phi_compat (replace_form b')
      refine σ.1.injective ?_
      rw [key, Pi.zero_apply, map_zero]
      have : (fun p : Fin m × ι => σ.1 (ψ p.1 (replace_form b) * Φ p.2 (replace_form b))) =
          s • fun p => (D *ᵥ f (affine_transform X.Ω (replace_form b'))) p.1 * φ p.2 (affine_transform X.Ω (replace_form b')) := by
        rw [← hs]
        funext p
        rw [map_mul, h₁, h₂]
      rw [this]
      exact hP _ trivial s
    have := key a
    rw [H₀, Pi.zero_apply, map_zero] at this
    exact this.symm
  obtain ⟨u, rfl⟩ := omega_surjective X z
  obtain ⟨s, s₀, hs⟩ := proportional_evaluation_maps hκ hD h_phi_compat u
  refine ⟨u, c * s⁻¹, fun j i => ?_⟩
  have e₁ := congrFun hc (j, i)
  have e₂ := congrFun hs (j, i)
  simp only [Pi.smul_apply, smul_eq_mul] at e₁ e₂
  rw [e₁, e₂]
  field_simp

theorem proportional_vectors_differ_by_lattice (E : theta_structure_matrix_quadratic_forms f Λ) (hΛ : ∀ a, affine_transform X.Ω a ∈ Λ ↔ a ∈ X.lattice_from_period_matrix_abelian_variety_classification)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (affine_transform X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) {u u' : V (Fin g)} {c c' : ℂ}
    (c₀ : c ≠ 0) (h : c • (ψ' · u) = c' • (ψ' · u')) : u - u' ∈ X.lattice_from_period_matrix_abelian_variety_classification := by
  obtain ⟨κ, infinite_place_coefficient_data, e⟩ := hκ u
  obtain ⟨κ', -, e'⟩ := hκ u'
  have := congrArg (C *ᵥ ·) h
  simp only [hD, e, e', mulVec_smul, CD_composition_identity hκ hD hC] at this
  rw [smul_smul, smul_smul] at this
  refine (hΛ _).1 ?_
  rw [omega_linear]
  refine (E.fibre _ _).1 ⟨(c * κ)⁻¹ * (c' * κ'), ?_⟩
  rw [mul_smul, ← this, ← mul_smul, inv_mul_cancel₀ (mul_ne_zero c₀ infinite_place_coefficient_data), one_smul]

end matrix_quadratic_forms_2.height_approximation_main.action_total_on_pairs
