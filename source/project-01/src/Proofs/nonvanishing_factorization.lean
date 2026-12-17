import Proofs.character_sum_independence
import Proofs.local_ring_stalk_subring
import Proofs.homogeneous_vanishing

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : cone_data_transcendence_cone_existence k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}

theorem nonvanishing_product_iff_local_factor {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.fin2_decompose b)}
    (ψ : localization_subring_at_prime Y b q →+* ℂ) {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    (hg : ∀ l, (g l).IsHomogeneous d) (hb : Y₀.fin2_decompose b₀ ≤ Y.fin2_decompose b)
    (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l) :
    extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (∏ i, z i ^ a i) ≠ 0 ↔ ∃ l', extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (eval_poly_divided_by_power Y₀ g d b₀ l') ≠ 0 := by
  obtain ⟨hz, -, hg0, h_graded_reduction_2, gap_eq⟩ := hloc
  have h_in_stalk_image : (∏ i, z i ^ a i) / eval_poly_divided_by_power Y₀ g d b₀ l ∈ Y.germ_image_set b q := h_graded_reduction_2
  have h_stalk_membership : ∀ l', eval_poly_divided_by_power Y₀ g d b₀ l' / (∏ i, z i ^ a i) ∈ Y.germ_image_set b q := gap_eq
  have hmem : ∀ l', eval_poly_divided_by_power Y₀ g d b₀ l' ∈ Y.germ_image_set b q :=
    fun l' => ring_element_in_localization Y b q (homogeneous_component_index_bound hg hb l')
  have hπ : (∏ i, z i ^ a i) ∈ Y.germ_image_set b q :=
    subring_closed_under_finite_product _ fun i _ => subring_closed_under_natural_power (hz i).1 (a i)
  have pi_ne_zero_2 : (∏ i, z i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i).2.1
  have gcd_ne_zero : eval_poly_divided_by_power Y₀ g d b₀ l ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ (Y₀.x_ne b₀))
  constructor
  · intro h
    refine ⟨l, fun h0 => h ?_⟩
    have he : (∏ i, z i ^ a i) = (∏ i, z i ^ a i) / eval_poly_divided_by_power Y₀ g d b₀ l * eval_poly_divided_by_power Y₀ g d b₀ l :=
      (div_mul_cancel₀ _ gcd_ne_zero).symm
    rw [he, ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ h_in_stalk_image (hmem l), h0, mul_zero]
  · rintro ⟨l', h⟩ h0
    refine h ?_
    have he : eval_poly_divided_by_power Y₀ g d b₀ l' = eval_poly_divided_by_power Y₀ g d b₀ l' / (∏ i, z i ^ a i) * ∏ i, z i ^ a i :=
      (div_mul_cancel₀ _ pi_ne_zero_2).symm
    rw [he, ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ (h_stalk_membership l') hπ, h0, mul_zero]

variable {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem matrix_factorization_with_linear_independence [Algebra k ℂ] [CharZero k] (hS : torsion_valuation_setup Y₀ Y g d n b₀)
    (D : IdealSheafDataStructure Y₀ Y g d b₀) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ (A : Matrix (Fin D.R) (Fin (n + 1)) ℂ) (Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ)
      (W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ) (L : Matrix (Fin (n + 1)) (Fin D.R) ℂ)
      (Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ), L * A = 1 ∧ Q * Q' = 1 ∧
      (∀ i l, aeval y (D.σ i l) = y b ^ D.e * (A * W) i l) ∧
      (∀ i c, aeval y (D.θ i c) = y b ^ (D.e + D.kf) * (A * Q) i c) ∧
      (∀ c, aeval y (D.u c) = y b ^ (D.kf + 1) * Q 0 c) ∧
      (∀ l, W 0 l = y l / y b) ∧
      (LinearIndependent ℂ (fun m : Fin (n + 1) => fun l => W m l) ↔
        ∃ L, aeval y (D.B L) ≠ 0) := by
  classical
  obtain ⟨φ, hφ⟩ := algebraic_extension_from_vanishing Y hy hb
  have existence_of_differentiable_determinant_function : RingHom.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.fin2_decompose b) ∈ RingHom.ker φ := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨I, h_max_valuation_2, h_choose_witness_3⟩ := Ideal.exists_le_maximal _ existence_of_differentiable_determinant_function
  let q : PrimeSpectrum (Y.fin2_decompose b) := ⟨I, h_max_valuation_2.isPrime⟩
  obtain ⟨ψ, hψ⟩ := factor_through_prime_ideal Y φ q h_choose_witness_3
  obtain ⟨z, a, l₀, hloc⟩ := hS.lipschitz_local_bound b q h_max_valuation_2
  obtain ⟨data_structure_height_bounds_and_theta_series_approximation, v, hDz, closed_under_d, ratio_le_sum_cross, -, ht, hreg⟩ :=
    witt_basis_construction hS.trdeg hloc
  have ht' : ∀ m, ∃ t : Y.fin2_decompose b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ associated_submodule Y₀ Y g d b₀ b := ht
  have h_level_bounds : ∀ w ∈ associated_submodule Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.germ_image_set b q := hreg
  have hz : ∀ i, z i ∈ Y.germ_image_set b q := fun i => (hloc.1 i).1
  have hunit : ∀ t : Y.fin2_decompose b, t ∉ q.asIdeal → extend_ring_hom_to_complex_witt_vector_dual_submodule ψ t ≠ 0 := by
    intro t helper_prop_in_P h
    rw [ring_hom_agrees_with_algebra_hom ψ hψ] at h
    exact helper_prop_in_P (h_choose_witness_3 (RingHom.mem_ker.mpr h))
  have existence_special_eigenvector : ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), F.IsHomogeneous e →
      aeval y F = y b ^ e * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (aeval Y.x F / Y.x b ^ e) := by
    intro F e hF
    rw [homogeneous_eval_relation Y hb hφ hF ⟨_, homogeneous_poly_divided_by_power_in_local_ring Y b hF⟩ rfl,
      ← ring_hom_agrees_with_algebra_hom ψ hψ]
  have h_ratio_in_oval : ∀ l, extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (Y.x l / Y.x b) = y l / y b := by
    intro l
    have h := ring_hom_agrees_with_algebra_hom ψ hψ ⟨_, div_x_b_mem_fractional_ideal Y b l⟩
    rw [hφ (X l) _ (by simp)] at h
    simpa using h
  have hP := repr_scaled_vector_in_lattice D b h_level_bounds
  have hQ := covector_eval_in_lattice D b ht'
  have hG := ratio_in_lattice b ht'
  choose h_convex_comb_3 h_intro_46 continuous_linear_map_pi_proj h_r_in_l using exists_idempotent_repr_decomposition D b ht'
  obtain ⟨int_to_real_matrix, log_bound_7, hR⟩ := exists_idempotent_dual_decomposition D b h_level_bounds
  choose rR hrR using hR
  let A : Matrix (Fin D.R) (Fin (n + 1)) ℂ :=
    Matrix.of fun i m => extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (v.repr (scaled_dual_vector D b i) m)
  let Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ :=
    Matrix.of fun m c => extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (scaled_dual_covector D b c (v m))
  let W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ :=
    Matrix.of fun m l => extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (apply_derivation_with_scalar (v m) (Y.x l) / Y.x b)
  let L : Matrix (Fin (n + 1)) (Fin D.R) ℂ :=
    Matrix.of fun m i => extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (continuous_linear_map_pi_proj m i) / extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (h_convex_comb_3 m)
  let Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ :=
    Matrix.of fun c m => extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (rR m c) / extend_ring_hom_to_complex_witt_vector_dual_submodule ψ int_to_real_matrix
  refine ⟨A, Q, W, L, Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m m'
    have h1 := congrArg (extend_ring_hom_to_complex_witt_vector_dual_submodule ψ) (h_r_in_l m m')
    rw [ring_hom_preserves_finset_sum_witt_vector_dual_submodule ψ _ fun i _ =>
      subring_closed_under_multiplication (ring_element_in_localization Y b q (continuous_linear_map_pi_proj m i).2) (hP i m')] at h1
    have h2 : (L * A) m m' = (∑ i, extend_ring_hom_to_complex_witt_vector_dual_submodule ψ ((continuous_linear_map_pi_proj m i : K) * v.repr (scaled_dual_vector D b i) m')) /
        extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (h_convex_comb_3 m) := by
      simp only [L, A, Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ (ring_element_in_localization Y b q (continuous_linear_map_pi_proj m i).2) (hP i m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ (h_intro_46 m))
    · rw [ring_hom_preserves_zero_witt_vector_dual_submodule, zero_div]
  · ext m' m
    have h1 := congrArg (extend_ring_hom_to_complex_witt_vector_dual_submodule ψ) (hrR m m')
    rw [ring_hom_preserves_finset_sum_witt_vector_dual_submodule ψ _ fun c _ =>
      subring_closed_under_multiplication (ring_element_in_localization Y b q (rR m c).2) (hQ c m')] at h1
    have h2 : (Q * Q') m' m = (∑ c, extend_ring_hom_to_complex_witt_vector_dual_submodule ψ ((rR m c : K) * scaled_dual_covector D b c (v m'))) /
        extend_ring_hom_to_complex_witt_vector_dual_submodule ψ int_to_real_matrix := by
      simp only [Q, Q', Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ (ring_element_in_localization Y b q (rR m c).2) (hQ c m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ log_bound_7)
    · rw [ring_hom_preserves_zero_witt_vector_dual_submodule, zero_div]
  · intro i l
    rw [existence_special_eigenvector _ _ (D.is_homogeneous i l), aeval_sigma_div_formula D b i l (v := v),
      ring_hom_preserves_finset_sum_witt_vector_dual_submodule ψ _ fun m _ => subring_closed_under_multiplication (hP i m) (hG m l)]
    simp only [A, W, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ (hP i m) (hG m l)
  · intro i c
    rw [existence_special_eigenvector _ _ (D.theta_homogeneous i c), aeval_theta_div_formula D b i c (v := v),
      ring_hom_preserves_finset_sum_witt_vector_dual_submodule ψ _ fun m _ => subring_closed_under_multiplication (hP i m) (hQ c m)]
    simp only [A, Q, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ (hP i m) (hQ c m)
  · intro c
    rw [existence_special_eigenvector _ _ (D.homogeneous_2 c), aeval_u_div_formula D b ratio_le_sum_cross c]
    rfl
  · intro l
    simp only [W, Matrix.of_apply]
    rw [v_zero_ratio_identity b ratio_le_sum_cross l, h_ratio_in_oval]
  · have hζ : ∀ j, log_barrier_function z a j ∈ Y.germ_image_set b q := by
      intro j
      unfold log_barrier_function
      split_ifs
      · exact hz j
      · exact subring_contains_one
    have height_bound_bilinear : (fun m : Fin (n + 1) => fun l => W m l) = fun m =>
        (Fin.cons 1 (fun j => extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (log_barrier_function z a j)) : Fin (n + 1) → ℂ) m •
          (Fin.cons (fun l => y l / y b) (fun j l => extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation j (Y.x l / Y.x b))) :
            Fin (n + 1) → Fin (Y.M + 1) → ℂ) m := by
      funext m l
      induction m using Fin.cases with
      | zero =>
        simp only [W, Matrix.of_apply, Fin.cons_zero, one_smul]
        rw [v_zero_ratio_identity b ratio_le_sum_cross l, h_ratio_in_oval]
      | succ j =>
        simp only [W, Matrix.of_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        rw [v_succ_ratio_identity b ratio_le_sum_cross j l, ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ (hζ j)
          (closed_under_d j _ (ring_element_in_localization Y b q (div_x_b_mem_fractional_ideal Y b l)))]
    have h_indep_gen : LinearIndependent ℂ (Fin.cons (fun l => y l / y b)
        (fun j l => extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation j (Y.x l / Y.x b))) : Fin (n + 1) → Fin (Y.M + 1) → ℂ) :=
      cons_preserves_linear_independence b (div_self hb)
        (fun j => by rw [div_self (Y.x_ne b), Derivation.map_one_eq_zero, ring_hom_preserves_zero_witt_vector_dual_submodule])
        (linear_independence_of_characters ψ hunit hDz closed_under_d hz)
    rw [height_bound_bilinear, scaled_family_linear_independence h_indep_gen, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    have hmono := nonvanishing_product_iff ψ (a := a) hz
    simp only [ne_eq] at hmono
    rw [hmono]
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := nonvanishing_product_iff_local_factor ψ hS.homogeneous (hS.subalgebra_inclusion b) hloc
    simp only [ne_eq] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    have hB : ∀ L, aeval y (D.B L) =
        y b ^ D.eB * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (aeval Y.x (D.B L) / Y.x b ^ D.eB) := fun L => existence_special_eigenvector _ _ (D.b_is_homogeneous_2 L)
    have h_sum_elim_eq : (fun L => (Y.x b ^ D.eB)⁻¹ • D.β L) =
        fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB := by
      funext L
      rw [D.aeval_eq_beta, smul_eq_mul, div_eq_inv_mul]
    have h_deformation : span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b = Submodule.span (Y.fin2_decompose b)
        (Set.range fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB) := by
      rw [D.span_eval_eq b, h_sum_elim_eq]
    constructor
    · rintro ⟨l', hl'⟩
      by_contra hcon
      push Not at hcon
      apply hl'
      have hmem : eval_poly_divided_by_power Y₀ g d (b₀ b) l' ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b :=
        Submodule.subset_span ⟨l', rfl⟩
      rw [h_deformation] at hmem
      refine ring_hom_vanishes_on_span ψ (fun L => homogeneous_poly_divided_by_power_in_local_ring Y b (D.b_is_homogeneous_2 L))
        (fun L => ?_) hmem
      have := hcon L
      rw [hB L] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hb)
    · rintro ⟨L, hL⟩
      by_contra hcon
      push Not at hcon
      apply hL
      have hmem : aeval Y.x (D.B L) / Y.x b ^ D.eB ∈ span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b := by
        rw [h_deformation]
        exact Submodule.subset_span ⟨L, rfl⟩
      rw [hB L, ring_hom_vanishes_on_span ψ
        (fun l' => homogeneous_component_index_bound hS.homogeneous (hS.subalgebra_inclusion b) l') hcon hmem, mul_zero]

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
