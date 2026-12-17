import Proofs.symplectic_embedding_props

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.T_structure
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def matrix_det_factorization (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
  AlgHom.ofLinearMap
    { toFun A := (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      map_add' A B := by rw [add_kronecker]; rfl
      map_smul' c A := by rw [smul_kronecker]; rfl }
    (by change ((1 : Matrix ι ι R) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e = 1
        rw [one_kronecker_one, submatrix_one_equiv])
    fun A B => by
      change ((A * B) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e =
        (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e * (B ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]
variable {R R' : Type} [CommRing R] [CommRing R']
theorem log_deriv_equals_smul_deriv (A : Matrix ι ι R) : matrix_det_factorization e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem alg_hom_kronecker_submatrix_entry (A : Matrix ι ι R) (i j : μ) : matrix_det_factorization e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [log_deriv_equals_smul_deriv, one_apply]
theorem alg_hom_kronecker_submatrix_map_commutes (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (matrix_det_factorization e R A).map f = matrix_det_factorization e R' (A.map f) := by
  ext i j; simp only [map_apply, alg_hom_kronecker_submatrix_entry]; split_ifs <;> simp [h]
theorem alg_hom_kronecker_submatrix_transpose (A : Matrix ι ι R) : (matrix_det_factorization e R A)ᵀ = matrix_det_factorization e R Aᵀ := by
  ext i j; simp only [transpose_apply, alg_hom_kronecker_submatrix_entry, eq_comm]
theorem alg_hom_kronecker_submatrix_trace (A : Matrix ι ι R) : (matrix_det_factorization e R A).trace = Fintype.card κ * A.trace := by
  refine (Equiv.sum_comp e fun p => (A ⊗ₖ (1 : Matrix κ κ R)) p p).trans ((trace_kronecker _ _).trans ?_)
  rw [trace_one, mul_comm]
theorem alg_hom_kronecker_submatrix_injective (k : ι → κ) : Function.Injective (matrix_det_factorization e R) := fun A B h => by
  ext i j
  simpa [alg_hom_kronecker_submatrix_entry] using congrFun (congrFun h (e.symm (i, k i))) (e.symm (j, k i))
theorem alg_hom_kronecker_submatrix_inv {A : Matrix ι ι R} (h : IsUnit A.det) : (matrix_det_factorization e R A)⁻¹ = matrix_det_factorization e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def epsilon_closure {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem slice_commutes_with_matrix_vec_mul (A : Matrix ι ι R) (y : μ → R) (k : κ) : epsilon_closure e (matrix_det_factorization e R A *ᵥ y) k = A *ᵥ epsilon_closure e y k := by
  ext i
  simp only [epsilon_closure, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [alg_hom_kronecker_submatrix_entry]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem dot_product_decomposition_integer_matrix_properties (x y : μ → R) : x ⬝ᵥ y = ∑ k, epsilon_closure e x k ⬝ᵥ epsilon_closure e y k := by
  simp only [epsilon_closure, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem alg_hom_kronecker_submatrix_pos_def {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (matrix_det_factorization e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem alg_hom_kronecker_submatrix_int_to_complex (A : Matrix ι ι ℤ) : relation_compose (matrix_det_factorization e ℤ A) = matrix_det_factorization e ℂ (relation_compose A) := alg_hom_kronecker_submatrix_map_commutes e _ (map_zero _) A
theorem real_to_complex_matrix_commutes_with_map (A : Matrix ι ι ℝ) : frobenius_power_apply (matrix_det_factorization e ℝ A) = matrix_det_factorization e ℂ (frobenius_power_apply A) := alg_hom_kronecker_submatrix_map_commutes e _ (map_zero _) A
theorem bilinear_form_integer_matrix_expansion (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : sigma_ratio (matrix_det_factorization e ℤ Ω) x y = ∑ k, sigma_ratio Ω (epsilon_closure e x k) (epsilon_closure e y k) := by
  simp only [sigma_ratio, alg_hom_kronecker_submatrix_int_to_complex, dot_product_decomposition_integer_matrix_properties e, slice_commutes_with_matrix_vec_mul]
omit [DecidableEq κ] in
theorem ex_sum_to_prod (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem relation_preserved_under_integer_matrix_map {N : ℕ} {A B : Matrix ι ι ℤ} (h : analytic_group_data N A B) : analytic_group_data N (matrix_det_factorization e ℤ A) (matrix_det_factorization e ℤ B) := fun i j => by
  rw [← map_sub, alg_hom_kronecker_submatrix_entry]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ h_witness_123 : (ι → ℂ) → ℂ}
  {tiling_type h_functional : (μ → ℂ) → ℂ}
theorem theta_product_proportionality (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D' : theta_structure_torus_fourier_theta_series (matrix_det_factorization e ℤ Ω) χ' (matrix_det_factorization e ℝ J) tiling_type) (h : ∀ m, χ' m = ∏ k, χ (epsilon_closure e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (epsilon_closure e y k) = c * tiling_type y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (epsilon_closure e y k)) = c • tiling_type by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [epsilon_closure]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v ratio_le_sum_cross y => ?_⟩ fun m => eigenvalue_shift_characterization.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.c_prime_is_valid.1.1.comp (by unfold epsilon_closure; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.c_prime_is_valid.1.2 (epsilon_closure e p k) (epsilon_closure e q k)
  · rw [bilinear_form_integer_matrix_expansion, ← Finset.sum_neg_distrib, Finset.sum_div, ex_sum_to_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.c_prime_is_valid.2 (epsilon_closure e v k) ?_ (epsilon_closure e y k)
    rw [← slice_commutes_with_matrix_vec_mul, ← real_to_complex_matrix_commutes_with_map, ratio_le_sum_cross]; rfl
  · rw [bilinear_form_integer_matrix_expansion, Finset.sum_div, ex_sum_to_prod, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.theta_shift_integer_lattice_theta_function_lattice_shifts (epsilon_closure e m k) (epsilon_closure e y k)
theorem functional_equation_lift_under_map {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ h_witness_123 u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (epsilon_closure e y k) = c * tiling_type y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, h_witness_123 (epsilon_closure e y k) = c * h_functional y) :
    spectral_data_structure_torus_fourier_theta_series (matrix_det_factorization e ℤ Ω) σ tiling_type h_functional fun N => matrix_det_factorization e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, ratio_le_sum_cross⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => relation_preserved_under_integer_matrix_map e (h.zmod_cast_compatibility N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [alg_hom_kronecker_submatrix_transpose, ← map_mul, ← map_mul, ← map_smul]; exact relation_preserved_under_integer_matrix_map e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [alg_hom_kronecker_submatrix_int_to_complex, slice_commutes_with_matrix_vec_mul]
    exact ratio_le_sum_cross N N' x y _ ⟨epsilon_closure e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def e_anticommutation : fin_g_coproduct G ≃ fin_g_coproduct g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem fromBlocks_commutes_with_map {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    matrix_det_factorization (e_anticommutation ε) R (fromBlocks a b c d) = fromBlocks (matrix_det_factorization ε R a) (matrix_det_factorization ε R b) (matrix_det_factorization ε R c) (matrix_det_factorization ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem J_matrix_commutes_with_map (R : Type) [CommRing R] : matrix_det_factorization (e_anticommutation ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, fromBlocks_commutes_with_map, map_zero, map_neg, map_one, J]
theorem tau_membership_and_trace_preservation {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : matrix_det_factorization ε ℂ τ ∈ symm_implies G ∧ cast_to_complex (matrix_det_factorization ε ℂ τ) = matrix_det_factorization (e_anticommutation ε) ℝ (cast_to_complex τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, alg_hom_kronecker_submatrix_transpose, h.1.eq], by rw [alg_hom_kronecker_submatrix_map_commutes ε _ zero_im]; exact alg_hom_kronecker_submatrix_pos_def ε h.2⟩, ?_⟩
  rw [cast_to_complex, cast_to_complex, fromBlocks_commutes_with_map, alg_hom_kronecker_submatrix_map_commutes ε _ zero_im, alg_hom_kronecker_submatrix_map_commutes ε _ zero_re, alg_hom_kronecker_submatrix_inv ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem proportionality_under_decomposition (l1 : inverse_sq_list) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, base_scale_factor τ (epsilon_closure (e_anticommutation ε) y k) = c * base_scale_factor (matrix_det_factorization ε ℂ τ) y := by
  refine theta_product_proportionality (e_anticommutation ε) (χ' := chi_extended) (lattice_polarization_property l1 h) ?_ fun m => ?_
  · rw [J_matrix_commutes_with_map, ← (tau_membership_and_trace_preservation ε h).2]; exact lattice_polarization_property l1 (tau_membership_and_trace_preservation ε h).1
  · rw [chi_extended, dot_product_decomposition_integer_matrix_properties ε, Finset.sum_div, ex_sum_to_prod]; rfl
theorem functional_relation_lift_under_complex_map (l1 : inverse_sq_list) {σ : ℂ ≃+* ℂ} {τ τ' : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (h : is_Galois_equivariant_pair σ τ τ' u) :
    is_Galois_equivariant_pair σ (matrix_det_factorization ε ℂ τ) (matrix_det_factorization ε ℂ τ') fun N => matrix_det_factorization (e_anticommutation ε) ℤ (u N) := by
  refine equiv_iff_symplectic_conj.2 ⟨(tau_membership_and_trace_preservation ε h.src).1, (tau_membership_and_trace_preservation ε h.tgt).1, ?_⟩
  rw [← J_matrix_commutes_with_map ε]
  exact functional_equation_lift_under_map (e_anticommutation ε) (equiv_iff_symplectic_conj.1 h).2.2 (proportionality_under_decomposition ε l1 h.src) (proportionality_under_decomposition ε l1 h.tgt)

theorem toR_commutes_with_rational_matrix_map (A : real_matrix g ℚ) : toR (matrix_det_factorization (e_anticommutation ε) ℚ A) = matrix_det_factorization (e_anticommutation ε) ℝ (toR A) := alg_hom_kronecker_submatrix_map_commutes _ _ Rat.cast_zero A
theorem integer_to_rational_commutes_with_map (A : real_matrix g ℤ) : int_to_rat_matrix (matrix_det_factorization (e_anticommutation ε) ℤ A) = matrix_det_factorization (e_anticommutation ε) ℚ (int_to_rat_matrix A) := alg_hom_kronecker_submatrix_map_commutes _ _ Int.cast_zero A
abbrev lie_algebra_map_abbrev : real_matrix g ℚ →ₗ⁅ℚ⁆ real_matrix G ℚ := (matrix_det_factorization (e_anticommutation ε) ℚ).toLieHom
theorem span_map_eq_map_span (𝔩 : Lie g) : real_span_lie (𝔩.map (lie_algebra_map_abbrev ε)) = (real_span_lie 𝔩).map (matrix_det_factorization (e_anticommutation ε) ℝ).toLinearMap := by
  rw [real_span_lie, real_span_lie, real_span_of_rational_set, real_span_of_rational_set, Submodule.map_span, Set.image_image]
  congr 1; ext Y
  exact ⟨fun ⟨_, ⟨A, a, b⟩, c⟩ => ⟨A, a, by rw [← c, ← b]; exact (toR_commutes_with_rational_matrix_map ε A).symm⟩,
    fun ⟨A, a, b⟩ => ⟨_, ⟨A, a, rfl⟩, (toR_commutes_with_rational_matrix_map ε A).trans b⟩⟩
theorem element_in_comap_lie_algebra (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) (k : fin_g_coproduct g → κ) (𝔥 : Lie G) {Y : real_matrix g ℝ} (h : matrix_det_factorization (e_anticommutation ε) ℝ Y ∈ real_span_lie 𝔥) :
    Y ∈ real_span_lie (𝔥.comap (lie_algebra_map_abbrev ε)) := by
  have t : real_span_lie (⊤ : Lie g) = ⊤ := by simpa using (cp_log_q_times_H1_pi_le_q_times g).1 ∅
  have i := (cp_log_q_times_H1_pi_le_q_times G).1 {𝔥, (⊤ : Lie g).map (lie_algebra_map_abbrev ε)}
  have j : 𝔥 ⊓ (⊤ : Lie g).map (lie_algebra_map_abbrev ε) = (𝔥.comap (lie_algebra_map_abbrev ε)).map (lie_algebra_map_abbrev ε) := by
    ext A
    exact ⟨fun ⟨a, B, _, b⟩ => ⟨B, by subst b; exact a, b⟩, fun ⟨B, a, b⟩ => ⟨by subst b; exact a, B, trivial, b⟩⟩
  rw [sInf_pair, iInf_pair, j, span_map_eq_map_span, span_map_eq_map_span, t] at i
  obtain ⟨Y', a, b⟩ := i.ge ⟨h, Y, trivial, rfl⟩
  rwa [← alg_hom_kronecker_submatrix_injective (e_anticommutation ε) k b]
theorem lie_algebra_map_and_order_preservation (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) (k : fin_g_coproduct g → κ) {τ : valuation_ring_structure g} {𝔩 : Lie g} (h : stewart_theorem_identity 𝔩 τ) :
    stewart_theorem_identity (𝔩.map (lie_algebra_map_abbrev ε)) (matrix_det_factorization ε ℂ τ) ∧ (𝔩 ≤ minimal_sub_object τ → 𝔩.map (lie_algebra_map_abbrev ε) ≤ minimal_sub_object (matrix_det_factorization ε ℂ τ)) := by
  obtain ⟨p1, p2⟩ := tau_membership_and_trace_preservation ε h.1.1
  refine ⟨⟨⟨p1, ?_, ?_⟩, fun coset_elem b => LieSubalgebra.map_le_iff_le_comap.2 (h.2 _ fun Y y => element_in_comap_lie_algebra ε cp_log_q_times_H1_pi_le_q_times k _ (b ⟨?_, ?_⟩))⟩,
    fun a => LieSubalgebra.map_le_iff_le_comap.2 (a.trans (((cp_log_q_times_H1_pi_le_q_times g).2.2.2.2 τ h.1.1).2 _ (element_in_comap_lie_algebra ε cp_log_q_times_H1_pi_le_q_times k _ ?_)))⟩
  · rintro _ ⟨A, a, rfl⟩
    change (matrix_det_factorization (e_anticommutation ε) ℚ A)ᵀ * _ + _ * matrix_det_factorization (e_anticommutation ε) ℚ A = 0
    rw [alg_hom_kronecker_submatrix_transpose, ← J_matrix_commutes_with_map ε, ← map_mul, ← map_mul, ← map_add, h.1.2.1 A a, map_zero]
  · rintro _ ⟨A, a, rfl⟩
    change _ * toR (matrix_det_factorization (e_anticommutation ε) ℚ A) - toR (matrix_det_factorization (e_anticommutation ε) ℚ A) * _ ∈ _
    rw [span_map_eq_map_span, toR_commutes_with_rational_matrix_map, p2, ← map_mul, ← map_mul, ← map_sub]
    exact ⟨_, h.1.2.2 A a, rfl⟩
  · rw [span_map_eq_map_span]; exact ⟨Y, y.1, rfl⟩
  · change cast_to_complex _ * matrix_det_factorization (e_anticommutation ε) ℝ Y + matrix_det_factorization (e_anticommutation ε) ℝ Y * cast_to_complex _ = 0
    rw [p2, ← map_mul, ← map_mul, ← map_add, show cast_to_complex τ * Y + Y * cast_to_complex τ = 0 from y.2, map_zero]
  · rw [← p2]; exact ((cp_log_q_times_H1_pi_le_q_times G).2.2.2.2 _ p1).1.2.2

end almost_complex_lattice_automorphic.T_structure
