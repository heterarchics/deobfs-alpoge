import Proofs.root_lifting_vanishing
import Proofs.gaussian_theta_vanishing_2
import Proofs.mv_poly_coefficient_map

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

variable {g M n : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K]

private theorem four_divides_M (hM : conductivity_threshold g ∣ M) : 4 ∣ M :=
  ((Dvd.intro (2 ^ (g + 2) * (g + 2).factorial) (by unfold def_factorial_power_bound; ring) : 4 ∣ def_factorial_power_bound g).mul_right _).trans hM

private theorem eval_kernel_characterization (i : K →+* ℂ) (θ : (Fin g → ℂ) → derivation_rank_kernel_structure g M → ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure g M) K) :
    G ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval₂ i (θ z) G = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  exact eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) _ _ G

private theorem ideal_membership_iff_eval_zero (i : K →+* ℂ) (G : MvPolynomial (derivation_rank_kernel_structure g M) K) :
    G ∈ extended_vanishing_ideal K i Ω M ↔ ∀ z, eval₂ i (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) G = 0 :=
  eval_kernel_characterization i _ G

private theorem existence_of_special_point_under_embedding (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (h : symmetric_positive_definite_imaginary Ω) {i : K →+* ℂ}
    {y : derivation_rank_kernel_structure g M → K} (hy : proportional_to_embedding i (theta_series_zero_linear_term M Ω) y) :
    residue_pair_def i y (theta_series_zero_linear_term M Ω) := by
  obtain ⟨κ, hκ⟩ := hy
  refine ⟨κ, ?_, hκ⟩
  rintro rfl
  refine symmetric_positive_definite_imaginary.vector_x_one_ne_zero h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
  have value : bilinear_form_evaluation_matrix_quadratic_forms b * relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = 0 :=
    (twisted_eval_symmetric_case h.1 b).symm.trans ((congrFun hκ b).trans (zero_mul _))
  have e : relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = 0 := (mul_eq_zero.1 value).resolve_left (Complex.exp_ne_zero _)
  rw [ring_automorphism_lifting.K.to_int_finsupp, sqrt_eight_lambda_eta, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]

private theorem exists_lattice_map_satisfying_factorization_identity (z : theta_data_structure g M K) (M₀ : M ≠ 0) :
    ∃ y : derivation_rank_kernel_structure g M → K, residue_pair_def z.i y (theta_series_zero_linear_term M z.Ω) := by
  obtain ⟨ζ, e⟩ := z.root
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  refine ⟨fun b => ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) * z.y b, κ, infinite_place_coefficient_data, funext fun b => ?_⟩
  have phase : z.i (ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ))) = bilinear_form_evaluation_matrix_quadratic_forms b := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, e, ← zpow_natCast, ← ex_mul_pow, bilinear_form_evaluation_matrix_quadratic_forms]
    congr 1
    simp only [dotProduct, cast_to_complex, scaled_y0]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have value : relation_data_fast_growing_bounds_algebraic z.Ω (scaled_y0 b) = κ * z.i (z.y b) := congrFun hκ b
  rw [twisted_eval_symmetric_case z.symm_implies.1, value, Pi.smul_apply, Function.comp_apply, map_mul, phase,
    smul_eq_mul, mul_left_comm]

private theorem map_commutes_with_homogeneous_component_matrix_quadratic_forms {ι : Type} (i : K →+* ℂ) (k : ℕ) (G : MvPolynomial ι K) :
    map i (homogeneousComponent k G) = homogeneousComponent k (map i G) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

private theorem vanishing_iff_homogeneous_components_vanish (hg : g ≠ 0) (M₀ : M ≠ 0) (h : symmetric_positive_definite_imaginary Ω) (i : K →+* ℂ)
    (σ : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure g M) K) :
    (∀ z, eval₂ i (fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (σ c)) G = 0) ↔
      ∀ k z, eval₂ i (fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (σ c)) (homogeneousComponent k G) = 0 := by
  refine ⟨fun hG k z => ?_, fun hG z => ?_⟩
  · rw [← eval_map, map_commutes_with_homogeneous_component_matrix_quadratic_forms]
    exact gaussian_vanishing_homogeneous_component hg M₀ h σ ε (fun z => (eval_map _ _ _).trans (hG z)) k z
  · rw [← sum_homogeneousComponent G, eval₂_sum]
    exact Finset.sum_eq_zero fun k _ => hG k z

private theorem eval_equiv_under_two_embeddings [NumberField K] {i s : K →+* ℂ} (M₀ : M ≠ 0) (hM : conductivity_threshold g ∣ M)
    (hn : n.Coprime M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω')
    {y : derivation_rank_kernel_structure g M → K} (hy : residue_pair_def i y (theta_series_zero_linear_term M Ω))
    (hy' : residue_pair_def s y (evaluation_map_def M n Ω' 0)) (G : MvPolynomial (derivation_rank_kernel_structure g M) K) :
    (∀ z, eval₂ i (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) G = 0) ↔ ∀ z, eval₂ s (evaluation_map_def M n Ω' z) G = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have one (W : Matrix (Fin 0) (Fin 0) ℂ) (z) (j : K →+* ℂ) :
        eval₂ j (theta_series_with_shift_gaussian_theta_transformations_3 M W z) G = 0 ↔ eval 1 G = 0 := by
      rw [← map_eq_zero_iff j j.injective, ← coe_eval₂Hom, eval, map_eval₂Hom, RingHom.comp_id]
      simp only [Pi.one_apply, map_one, funext (gaussian_empty_dim W z)]
    have twist (z) : evaluation_map_def M n Ω' z = theta_series_with_shift_gaussian_theta_transformations_3 M Ω' z :=
      (funext fun c => congrArg (twisted_matrix_coefficient M Ω' z) (Subsingleton.elim _ _)).trans (theta_series_n_equals_one h' z)
    simp only [twist, one]
  · obtain ⟨σ, ε, -, -, -, twist⟩ := dual_element_existence (g := g) M₀ (four_divides_M hM) hn
    have e (z) : evaluation_map_def M n Ω' z = fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M Ω' z (σ c) := funext fun c => twist Ω' z c h'
    have left := vanishing_iff_homogeneous_components_vanish hg M₀ h i id 1 G
    have right := vanishing_iff_homogeneous_components_vanish hg M₀ h' s σ ε G
    simp only [Pi.one_apply, one_mul, id] at left
    simp only [← e] at right
    rw [left, right]
    exact forall_congr' fun k =>
      eval2_vanishing_equivalence_matrix_quadratic_forms M₀ hM hi hs h h' hy hy' (homogeneousComponent_isHomogeneous k G)

private theorem homogeneous_ideal_map_membership [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : conductivity_threshold g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : symmetric_positive_definite_imaginary Ω) {y : derivation_rank_kernel_structure g M → K}
    (hy : residue_pair_def i y (theta_series_zero_linear_term M Ω)) {k : ℕ} (hk : k ≠ 0) {G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ}
    (hG : G.IsHomogeneous k) (zero : ∀ z, eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) G = 0) :
    G ∈ Ideal.map (map i) (extended_vanishing_ideal K i Ω M) := by
  obtain ⟨m, hm⟩ := bounded_degree_extension_exists
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (four_divides_M hM) hk
  obtain ⟨F, _, _, _, z, rfl, rfl, -⟩ := hm Ω h K i y (hy.imp fun _ e => e.2)
  obtain ⟨w, hw⟩ := exists_lattice_map_satisfying_factorization_identity z (mul_ne_zero M₀ hk)
  obtain ⟨ξ, hξ⟩ := z.root
  obtain ⟨x, hx⟩ := existence_of_special_points M₀ (four_divides_M hM) hk (ξ ^ 2) w
  have square : z.i (ξ ^ 2) = ex (2 / (M * k : ℕ) ^ 2) ^ 1 := by
    rw [map_pow, hξ, ← zpow_natCast, ← ex_mul_pow, pow_one]
    congr 1
    push_cast
    ring
  have points := (hx z.i 1 z.Ω (Nat.coprime_one_left _) square h (by rw [theta_series_n_equals_one h]; exact hw)).2
  simp only [theta_series_n_equals_one h] at points
  have comap : extended_vanishing_ideal K (z.i.comp (algebraMap K F)) z.Ω M =
      (extended_vanishing_ideal ℂ (RingHom.id ℂ) z.Ω M).comap (map (z.i.comp (algebraMap K F))) := by
    ext P
    simp only [Ideal.mem_comap, ideal_membership_iff_eval_zero, eval₂_id, eval_map]
  have := Module.Finite.of_restrictScalars_finite ℚ K F
  refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
    (fun c P _ hP => smul_eq_C_mul P c ▸ Ideal.mul_mem_left _ _ hP)
    (homogeneous_vanishing_in_span z.i x hG ((points G hG).1 zero))
  rintro _ ⟨H, ⟨hH, cone_finite_set_vanishing⟩, rfl⟩
  rw [comap]
  refine ideal_membership_via_ring_homs z.i fun s hs => ?_
  have base := (points _ (hH.map z.i)).2 fun a => by
    rw [eval_map, ← eval₂_comp, cone_finite_set_vanishing, map_zero]
  have conjugate := (eval2_vanishing_equivalence_matrix_quadratic_forms (n := 1) (i := z.i) (s := s) (ζ := algebraMap K F ζ)
    (y := algebraMap K F ∘ y) M₀ hM hi (by rw [pow_one, ← hi, ← hs]; rfl) h h hy
    (by rw [theta_series_n_equals_one h]; rw [← hs] at hy; exact hy) hH).1 fun v => (eval_map _ _ _).symm.trans (base v)
  simpa only [ideal_membership_iff_eval_zero, eval₂_id, eval_map, theta_series_n_equals_one h] using conjugate

private theorem ideal_map_equals_complex_ideal [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : conductivity_threshold g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : symmetric_positive_definite_imaginary Ω) {y : derivation_rank_kernel_structure g M → K}
    (hy : residue_pair_def i y (theta_series_zero_linear_term M Ω)) :
    Ideal.map (map i) (extended_vanishing_ideal K i Ω M) = extended_vanishing_ideal ℂ (RingHom.id ℂ) Ω M := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun P hP => ?_) fun G hG => ?_
  · simpa only [Ideal.mem_comap, ideal_membership_iff_eval_zero, eval₂_id, eval_map] using hP
  rw [ideal_membership_iff_eval_zero] at hG
  rcases eq_or_ne g 0 with rfl | hg
  · have reduce (P : MvPolynomial (derivation_rank_kernel_structure 0 M) ℂ) :
        P - C (eval 1 P) ∈ Ideal.map (map i) (extended_vanishing_ideal K i Ω M) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [map_add, add_sub_add_comm] using add_mem hp hq
      | mul_X p c hp =>
        have generator : map i (X c - 1) ∈ Ideal.map (map i) (extended_vanishing_ideal K i Ω M) :=
          Ideal.mem_map_of_mem _ ((ideal_membership_iff_eval_zero _ _).2 fun z => by simp [gaussian_empty_dim])
        convert add_mem (Ideal.mul_mem_left _ p generator) hp using 1
        simp only [map_mul, map_sub, map_X, map_one, eval_X, Pi.one_apply]
        ring
    have value : eval 1 G = 0 := by
      rw [← hG 0, funext (gaussian_empty_dim Ω 0)]
      rfl
    simpa [value] using reduce G
  · have parts := vanishing_iff_homogeneous_components_vanish hg M₀ h (RingHom.id ℂ) id 1 G
    simp only [Pi.one_apply, one_mul, id] at parts
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have constant := parts.1 hG 0 0
      rw [homogeneousComponent_zero, eval₂_C, RingHom.id_apply] at constant
      rw [homogeneousComponent_zero, constant, C_0]
      exact zero_mem _
    · exact homogeneous_ideal_map_membership M₀ hM hi h hy hk (homogeneousComponent_isHomogeneous k G) (parts.1 hG k)

theorem main_result_matrix_quadratic_forms_4 (M₀ : M ≠ 0) (hM : conductivity_threshold g ∣ M) : multi_level_vanishing g M := by
  intro τ h L _ _ i y hy root
  have hy' := existence_of_special_point_under_embedding M₀ (four_divides_M hM) h hy
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨ζ, -, -, hi, -⟩ := primitive_root_coprime_mapping M₀ i i root
    exact ideal_map_equals_complex_ideal M₀ hM hi h hy'
  obtain ⟨ζ, n, hn, hi, hs⟩ := primitive_root_coprime_mapping M₀ i s root
  obtain ⟨W, hW, conjugate⟩ := existence_of_w_condition
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (four_divides_M hM) hi hs h hy'
  obtain ⟨σ, ε, unit, -, -, twist⟩ := dual_element_existence (g := g) M₀ (four_divides_M hM) hn
  have e (z) : evaluation_map_def M n W z = fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M W z (σ c) := funext fun c => twist W z c hW
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := conjugate
  refine ⟨W, σ, ε, κ, hW, fun c => Complex.norm_eq_one_of_pow_eq_one (unit c) M₀, Ideal.ext fun G => ?_,
    (e 0).symm.trans hκ⟩
  rw [ideal_membership_iff_eval_zero, eval_equiv_under_two_embeddings M₀ hM hn hi hs h hW hy' ⟨κ, infinite_place_coefficient_data, hκ⟩]
  simp only [e]
  exact (eval_kernel_characterization s (fun z c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M W z (σ c)) G).symm

end matrix_quadratic_forms_2
