module
public import Proofs.nonvanishing_height_scheme
public import Proofs.dual_number_expansion
public import Proofs.fraction_ring_theta_transformations
public import Proofs.localized_matrix_ring
public import Proofs.parity_map_radical_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial TrivSqZeroExt Complex bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

namespace dual_number_derivation_2

variable {g M : ℕ}

def dual_number_ring_hom (p : invertible_matrix_opens g) (t : extended_domain_as_option g → ℂ) : localized_ring_gaussian_theta_transformations g →+* DualNumber ℂ where
  toFun F := inl (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p F) + inr (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) t F))
  map_one' := by ext <;> simp
  map_mul' F G := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' F G := by ext <;> simp

theorem dual_number_fst_eq_eval (p : invertible_matrix_opens g) (t : extended_domain_as_option g → ℂ) (F : localized_ring_gaussian_theta_transformations g) :
    (dual_number_ring_hom p t F).fst = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p F := by
  simp [dual_number_ring_hom]

theorem dual_number_snd_eq_derivation (p : invertible_matrix_opens g) (t : extended_domain_as_option g → ℂ) (F : localized_ring_gaussian_theta_transformations g) :
    (dual_number_ring_hom p t F).snd = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) t F) := by
  simp [dual_number_ring_hom]

theorem derivation_single_element (p : invertible_matrix_opens g) (c : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M c)) =
      t.elim (theta_series_zero_linear_term M (matrix_from_extended_function p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * rational_point_lattice_term {q.1.1, q.1.2} M (matrix_from_extended_function p.1) 0 c := by
  rw [theta_series_with_characteristic, Derivation.leibniz, bilinear_form_delta]
  cases t with
  | none =>
    rw [bilinear_form_none_single_vanishes, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show rational_point_lattice_term 0 M (matrix_from_extended_function p.1) 0 c = theta_series_zero_linear_term M (matrix_from_extended_function p.1) c
    rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations]
  | some q =>
    rw [bilinear_form_some_single_shift, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * rational_point_lattice_term (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrix_from_extended_function p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * rational_point_lattice_term (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrix_from_extended_function p.1) 0 c
    ring

end dual_number_derivation_2

open dual_number_derivation_2 in
public theorem algebraic_closure_surjectivity_holds : dual_number_derivation_2 := by
  classical
  rintro g M T τ κ hτ hκ ⟨E₀, h_disjoint_surj_2⟩
  obtain ⟨p₀, h_invertible_ext, h_invertible_matrix⟩ := extend_invertible_matrix hτ κ
  have hθ : ∀ c, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀ (theta_series_with_characteristic M c) = κ * theta_series_zero_linear_term M τ c := fun c => by
    rw [← h_invertible_ext, ← h_invertible_matrix]
    exact eval_of_single_coefficient M c p₀
  obtain ⟨h_subalgebra_2, ⟨α₀, hα₀⟩, ⟨f₀, hf₀⟩, h_height_bound_42⟩ := T.existence_of_subalgebra_and_chart_height_bound_conjectures_3 τ hτ
  obtain ⟨k, _, _, -, -, hdvd⟩ := T.cone_div_cond α₀
  have h_aeval_ne_zero_8 : aeval (T.cone.eval_map_2 T.theta_equiv T.value τ) (T.ch k) ≠ 0 := by
    intro h0
    apply hα₀
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    simp [h0]
  obtain ⟨n, -, hn⟩ := T.height_function k
  have pred_trace : ∀ σ, ((product_over_parity_maps M σ).1 : localized_ring_gaussian_theta_transformations g) = ∏ s, theta_series_with_characteristic M (σ s) := fun σ => by
    simp [product_over_parity_maps]
  obtain ⟨bounded_matrix_structure, h_idempotent_exists⟩ : ∃ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      P = ∑ σ, C (n σ) * ∏ s, X (Sum.inl (T.theta_equiv.symm (σ s))) := ⟨_, rfl⟩
  have h_rho_eq_2 : T.ρ bounded_matrix_structure = T.ρ (T.ch k) := by
    rw [hn, h_idempotent_exists, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, pred_trace, map_prod]
    congr 1
    · exact eq_intCast (T.ρ.comp C) (n σ)
    · exact Finset.prod_congr rfl fun s _ => by rw [T.rho_inl_eq_theta, Equiv.apply_symm_apply]
  have h_in_cone : T.ch k - bounded_matrix_structure ∈ T.cone.I := by
    rw [← T.ker_eq_i, RingHom.mem_ker, map_sub, h_rho_eq_2, sub_self]
  have h_degree_bound_18 : ∀ y : T.cone.θ ⊕ T.cone.η → ℂ, (∀ G ∈ T.cone.I, aeval y G = 0) →
      aeval y (T.ch k) = ∑ σ, (n σ : ℂ) * ∏ s, y (Sum.inl (T.theta_equiv.symm (σ s))) := by
    intro y hy
    have h := hy _ h_in_cone
    rw [map_sub, sub_eq_zero] at h
    rw [h, h_idempotent_exists]
    simp
  have hS : (∑ σ, (n σ : ℂ) * ∏ s, theta_series_zero_linear_term M τ (σ s)) ≠ 0 := by
    rw [h_degree_bound_18 _ h_subalgebra_2] at h_aeval_ne_zero_8
    simpa [Cone.eval_map_2, Cone.cone_complex_evaluation] using h_aeval_ne_zero_8
  obtain ⟨h, h_sum_eq_9⟩ : ∃ h : localized_ring_gaussian_theta_transformations g, h = ∑ σ, (n σ : localized_ring_gaussian_theta_transformations g) * ∏ s, theta_series_with_characteristic M (σ s) := ⟨_, rfl⟩
  have hh : algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) h = T.ρ (T.ch k) := by
    rw [hn, h_sum_eq_9, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, pred_trace]
  have h_tensor_table_evaluate : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀ h =
      κ ^ Fintype.card (derivation_rank_kernel_structure g 2) * ∑ σ, (n σ : ℂ) * ∏ s, theta_series_zero_linear_term M τ (σ s) := by
    rw [h_sum_eq_9, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, map_prod]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have h_tensor_ne_zero : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀ h ≠ 0 := by
    rw [h_tensor_table_evaluate]
    exact mul_ne_zero (pow_ne_zero _ hκ) hS
  have hρ : ∀ G, ∃ (m : ℕ) (F : localized_ring_gaussian_theta_transformations g), T.ρ G * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) h ^ m =
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F := by
    intro G
    obtain ⟨m, F, -, hF⟩ := T.minimal_prime_element_annihilator_cramer_derivation_jacobian G k
    exact ⟨m, F, by rw [hh]; exact hF⟩
  obtain ⟨Φ₀, frac_ring_lift⟩ := fraction_ring_lift_to_ring T.ρ h hρ (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀).toRingHom
    (isUnit_iff_ne_zero.2 h_tensor_ne_zero)
  have rho_eval_eq : ∀ G F, T.ρ G = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F → Φ₀ G = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀ F := by
    intro G F hG
    simpa using frac_ring_lift G 0 F (by simpa using hG)
  let x : T.cone.θ ⊕ T.cone.η → ℂ := fun l => Φ₀ (X l)
  have x_eq_phi_zero : ∀ l, x l = Φ₀ (X l) := fun _ => rfl
  have hx : ∀ G, aeval x G = Φ₀ G := by
    intro G
    have h1 : (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom = Φ₀ :=
      MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun
        (RingHom.ext_int (((aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom).comp C)
          (Φ₀.comp C)) z) (fun l => by simp [x_eq_phi_zero])
    exact RingHom.congr_fun h1 G
  have h_delta_bound_7 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.ker_eq_i]
    exact hG
  have hxI : ∀ G ∈ T.cone.I, aeval x G = 0 := by
    intro G hG
    rw [hx, rho_eval_eq G 0 (by rw [h_delta_bound_7 G hG, map_zero]), map_zero]
  have linear_term_eq : ∀ a, x (Sum.inl a) = κ * theta_series_zero_linear_term M τ (T.theta_equiv a) := fun a => by
    rw [x_eq_phi_zero, rho_eval_eq _ _ (T.rho_inl_eq_theta a), hθ]
  have h_bound_75 : aeval x T.root = root_of_unity_exponential M := by
    rw [hx, rho_eval_eq _ (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M))
      (by rw [T.rho_root_eq, IsScalarTower.algebraMap_apply ℂ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)]), AlgHom.commutes]
    rfl
  have hxW : ∀ f, aeval x (T.cone.W f) = T.c * κ ^ dimension_formula_g g * extended_frame_determinant M τ (T.phi_equiv_frame f) := by
    intro f
    rw [hx, rho_eval_eq _ ((T.c : localized_ring_gaussian_theta_transformations g) * frame_polynomial_gaussian_theta_transformations M (T.phi_equiv_frame f)) (by rw [T.cone_image_eq, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀ (frame_polynomial_gaussian_theta_transformations M (T.phi_equiv_frame f)) =
        p₀.1 none ^ dimension_formula_g g * extended_frame_determinant M (matrix_from_extended_function p₀.1) (T.phi_equiv_frame f) from
      eval_of_frame_construction M (T.phi_equiv_frame f) p₀, h_invertible_ext, h_invertible_matrix]
    ring
  have hxD : ∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * determinant_of_column_matrix M τ E := by
    intro E
    rw [hx, rho_eval_eq _ ((T.c : localized_ring_gaussian_theta_transformations g) * frame_determinant_element M E) (by rw [T.h_rho_eq_scaled_det, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀ (frame_determinant_element M E) =
        p₀.1 none ^ (g + 2) * determinant_of_column_matrix M (matrix_from_extended_function p₀.1) E from eval_of_family_construction_gaussian_theta_transformations M E p₀,
      h_invertible_ext, h_invertible_matrix]
    ring
  have hJ₀ : extended_frame_determinant M τ (T.phi_equiv_frame f₀) ≠ 0 := by
    intro h0
    apply hf₀
    rw [h_height_bound_42 f₀, h0, mul_zero]
  have hc : (T.c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 T.quadratic_constant_positive.ne'
  have h_min_model : aeval x (T.cone.W f₀) ≠ 0 := by
    rw [hxW]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) hJ₀
  have h_eventually_4 : aeval x (T.D E₀) ≠ 0 := by
    rw [hxD]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) h_disjoint_surj_2
  have hxk : aeval x (T.ch k) ≠ 0 := by
    rw [hx, rho_eval_eq _ h hh.symm]
    exact h_tensor_ne_zero
  have hN : aeval x (C (T.N₀ : ℤ) * T.ch k) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hxk
    simpa using T.cone_pos.ne'
  have hΔ : ∃ α, aeval x (T.cone.Δ α) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hle : T.cone.I ⊔ Ideal.span (Set.range T.cone.Δ) ≤
        RingHom.ker (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom := by
      refine sup_le (fun G hG => RingHom.mem_ker.2 (hxI G hG)) (Ideal.span_le.2 ?_)
      rintro _ ⟨α, rfl⟩
      exact RingHom.mem_ker.2 (hno α)
    obtain ⟨m, hm⟩ := T.orthogonal_complement_in_submodule_mem_iff k f₀ E₀
    have h0 := RingHom.mem_ker.1 (hle hm)
    rw [map_pow] at h0
    have h1 : aeval x (C (T.N₀ : ℤ) * T.ch k * T.D E₀ * T.cone.W f₀) = 0 := IsNilpotent.eq_zero ⟨m, h0⟩
    exact (mul_ne_zero (mul_ne_zero hN h_eventually_4) h_min_model) (by simpa only [map_mul] using h1)
  have h_matrix_identity_2 : ∀ t : extended_domain_as_option g, ∃ V : T.cone.θ ⊕ T.cone.η → ℂ, cone_polynomial_data.busemann_retraction_structure T.cone x V ∧
      ∀ a, V (Sum.inl a) = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀
        (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M (T.theta_equiv a))) := by
    intro t
    have hu : IsUnit (dual_number_ring_hom p₀ (Pi.single t 1) h) := by
      rw [isUnit_iff_isUnit_fst, dual_number_fst_eq_eval]
      exact isUnit_iff_ne_zero.2 h_tensor_ne_zero
    obtain ⟨Φ, hΦ⟩ := fraction_ring_lift_to_ring T.ρ h hρ (dual_number_ring_hom p₀ (Pi.single t 1)) hu
    have hfst : ∀ G, (Φ G).fst = Φ₀ G := by
      intro G
      obtain ⟨m, F, hF⟩ := hρ G
      have h1 := congrArg TrivSqZeroExt.fst (hΦ G m F hF)
      have h2 := frac_ring_lift G m F hF
      rw [fst_mul, fst_pow, dual_number_fst_eq_eval, dual_number_fst_eq_eval] at h1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      exact mul_right_cancel₀ (pow_ne_zero m h_tensor_ne_zero) (h1.trans h2.symm)
    let V : T.cone.θ ⊕ T.cone.η → ℂ := fun l => (Φ (X l)).snd
    have h_phi_decomposition : ∀ G, Φ G = inl (aeval x G) + inr (∑ l, V l * aeval x (pderiv l G)) := by
      intro G
      rw [← aeval_dual_number_expansion_dual_number_derivation]
      have h1 : (aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom = Φ := by
        refine MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun (RingHom.ext_int
          (((aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom).comp C) (Φ.comp C)) z)
          (fun l => ?_)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        ext
        · simp [x_eq_phi_zero, hfst]
        · simp [V]
      exact (RingHom.congr_fun h1 G).symm
    refine ⟨V, ?_, fun a => ?_⟩
    · intro G hG
      have h1 := hΦ G 0 0 (by rw [h_delta_bound_7 G hG, zero_mul, map_zero])
      rw [pow_zero, mul_one, map_zero, h_phi_decomposition] at h1
      simpa using congrArg TrivSqZeroExt.snd h1
    · have h1 := hΦ (X (Sum.inl a)) 0 _ (by rw [pow_zero, mul_one]; exact T.rho_inl_eq_theta a)
      rw [pow_zero, mul_one] at h1
      rw [show V (Sum.inl a) = (Φ (X (Sum.inl a))).snd from rfl, h1, dual_number_snd_eq_derivation]
  choose V h_good_limit_2 h_choose_12 using h_matrix_identity_2
  let φ : Option (upper_triangle_indices g) → T.cone.θ ⊕ T.cone.η := fun s => Sum.inl (T.theta_equiv.symm (T.phi_equiv_frame f₀ s))
  let A : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ := Matrix.of fun s t => V t (φ s)
  have hA : A.det ≠ 0 := by
    have h1 : A.det = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀ (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def fun s => theta_series_with_characteristic M (T.phi_equiv_frame f₀ s)) := by
      rw [smooth_function_subalgebra_ring_localization_derivation.det_ratio_def, AlgHom.map_det]
      congr 1
      ext s t
      simp [A, φ, h_choose_12]
    have h2 := eval_of_frame_construction M (T.phi_equiv_frame f₀) p₀
    change smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p₀ (frame_polynomial_gaussian_theta_transformations M (T.phi_equiv_frame f₀)) = _ at h2
    rw [h_invertible_ext, h_invertible_matrix, frame_polynomial_gaussian_theta_transformations, residue_integral_transform, map_smul, map_mul] at h2
    rw [h1]
    intro h0
    rw [h0, mul_zero, smul_zero] at h2
    exact mul_ne_zero (pow_ne_zero _ hκ) hJ₀ h2.symm
  have h_weight_bounded_2 : T.cone.W f₀ ∉ T.cone.I := fun hmem => h_min_model (hxI _ hmem)
  let dual_basis_structure_galois_valuation_descent := T.comm_ring_polynomial_derivative_structure T.N₀ dvd_rfl k f₀ h_weight_bounded_2
  refine ⟨x, hxI, linear_term_eq, h_bound_75, hxW, hxD, hΔ, fun v ratio_le_sum_cross => ?_⟩
  let y : Option (upper_triangle_indices g) → ℂ := fun s => v (φ s)
  let cf : Option (upper_triangle_indices g) → ℂ := Matrix.mulVec A⁻¹ y
  let w : T.cone.θ ⊕ T.cone.η → ℂ := fun l => v l - ∑ t, cf t * V t l
  have hw : cone_polynomial_data.busemann_retraction_structure T.cone x w := by
    intro G hG
    have h1 : ∑ l, w l * aeval x (pderiv l G) =
        ∑ l, v l * aeval x (pderiv l G) - ∑ t, cf t * ∑ l, V t l * aeval x (pderiv l G) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, ratio_le_sum_cross G hG]
    simp [h_good_limit_2 _ G hG]
  have h_chart_def : Matrix.mulVec A cf = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  have h_w_def_3 : ∀ s, w (φ s) = 0 := by
    intro s
    have h2 := congrFun h_chart_def s
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at h2
    show v (φ s) - _ = 0
    rw [sub_eq_zero, show v (φ s) = y s from rfl, ← h2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hw0 := dual_number_vanishing_implies_zero x w hxI hw (C (T.N₀ : ℤ) * T.ch k) (T.cone.W f₀) hN h_min_model φ dual_basis_structure_galois_valuation_descent h_w_def_3
  have hv' : ∀ l, v l = ∑ t, cf t * V t l := fun l => sub_eq_zero.1 (congrFun hw0 l)
  refine ⟨cf none / κ, ∑ q, (cf (some q) * κ * (2 * Real.pi * I) / 2) • symmetric_single_entry_matrix q,
    weighted_symmetric_basis_is_symm _, fun a => ?_⟩
  have hsum := symmetric_matrix_double_sum (fun q => cf (some q) * κ * (2 * Real.pi * I))
    (fun j k => rational_point_lattice_term {j, k} M τ 0 (T.theta_equiv a)) (fun j k => by rw [Multiset.pair_comm])
  rw [hsum, hv', Fintype.sum_option, linear_term_eq]
  simp only [h_choose_12, derivation_single_element, Option.elim_none, Option.elim_some, h_invertible_ext, h_invertible_matrix]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun _ _ => by ring

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
