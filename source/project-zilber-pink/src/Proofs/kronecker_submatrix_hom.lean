import Proofs.symplectic_embedding_props

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def evaluate_group_homomorphism_at_point (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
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
theorem det_D_as_real_eq_real_det (A : Matrix ι ι R) : evaluate_group_homomorphism_at_point e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem alg_hom_kronecker_submatrix_entry (A : Matrix ι ι R) (i j : μ) : evaluate_group_homomorphism_at_point e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [det_D_as_real_eq_real_det, one_apply]
theorem alg_hom_kronecker_submatrix_map_commutes (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (evaluate_group_homomorphism_at_point e R A).map f = evaluate_group_homomorphism_at_point e R' (A.map f) := by
  ext i j; simp only [map_apply, alg_hom_kronecker_submatrix_entry]; split_ifs <;> simp [h]
theorem alg_hom_kronecker_submatrix_transpose (A : Matrix ι ι R) : (evaluate_group_homomorphism_at_point e R A)ᵀ = evaluate_group_homomorphism_at_point e R Aᵀ := by
  ext i j; simp only [transpose_apply, alg_hom_kronecker_submatrix_entry, eq_comm]
theorem alg_hom_kronecker_submatrix_trace (A : Matrix ι ι R) : (evaluate_group_homomorphism_at_point e R A).trace = Fintype.card κ * A.trace := by
  refine (Equiv.sum_comp e fun p => (A ⊗ₖ (1 : Matrix κ κ R)) p p).trans ((trace_kronecker _ _).trans ?_)
  rw [trace_one, mul_comm]
theorem alg_hom_kronecker_submatrix_injective (k : ι → κ) : Function.Injective (evaluate_group_homomorphism_at_point e R) := fun A B h => by
  ext i j
  simpa [alg_hom_kronecker_submatrix_entry] using congrFun (congrFun h (e.symm (i, k i))) (e.symm (j, k i))
theorem alg_hom_kronecker_submatrix_inv {A : Matrix ι ι R} (h : IsUnit A.det) : (evaluate_group_homomorphism_at_point e R A)⁻¹ = evaluate_group_homomorphism_at_point e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def definable_x {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem slice_commutes_with_matrix_vec_mul (A : Matrix ι ι R) (y : μ → R) (k : κ) : definable_x e (evaluate_group_homomorphism_at_point e R A *ᵥ y) k = A *ᵥ definable_x e y k := by
  ext i
  simp only [definable_x, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [alg_hom_kronecker_submatrix_entry]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem dot_product_decomposition_integer_matrix_properties (x y : μ → R) : x ⬝ᵥ y = ∑ k, definable_x e x k ⬝ᵥ definable_x e y k := by
  simp only [definable_x, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem alg_hom_kronecker_submatrix_pos_def {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (evaluate_group_homomorphism_at_point e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem alg_hom_kronecker_submatrix_int_to_complex (A : Matrix ι ι ℤ) : map_ofReal_formula (evaluate_group_homomorphism_at_point e ℤ A) = evaluate_group_homomorphism_at_point e ℂ (map_ofReal_formula A) := alg_hom_kronecker_submatrix_map_commutes e _ (map_zero _) A
theorem real_to_complex_matrix_commutes_with_map (A : Matrix ι ι ℝ) : real_cast_bound_at_level (evaluate_group_homomorphism_at_point e ℝ A) = evaluate_group_homomorphism_at_point e ℂ (real_cast_bound_at_level A) := alg_hom_kronecker_submatrix_map_commutes e _ (map_zero _) A
theorem bilinear_form_integer_matrix_expansion (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : alternating_bilinear_form_siegel_parabolic_covering (evaluate_group_homomorphism_at_point e ℤ Ω) x y = ∑ k, alternating_bilinear_form_siegel_parabolic_covering Ω (definable_x e x k) (definable_x e y k) := by
  simp only [alternating_bilinear_form_siegel_parabolic_covering, alg_hom_kronecker_submatrix_int_to_complex, dot_product_decomposition_integer_matrix_properties e, slice_commutes_with_matrix_vec_mul]
omit [DecidableEq κ] in
theorem ex_sum_to_prod (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem relation_preserved_under_integer_matrix_map {N : ℕ} {A B : Matrix ι ι ℤ} (h : congruent_mod_n N A B) : congruent_mod_n N (evaluate_group_homomorphism_at_point e ℤ A) (evaluate_group_homomorphism_at_point e ℤ B) := fun i j => by
  rw [← map_sub, alg_hom_kronecker_submatrix_entry]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ h_witness_97 : (ι → ℂ) → ℂ}
  {tiling_type h_functional : (μ → ℂ) → ℂ}
theorem theta_product_proportionality (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D' : theta_structure_torus_fourier_theta_series (evaluate_group_homomorphism_at_point e ℤ Ω) χ' (evaluate_group_homomorphism_at_point e ℝ J) tiling_type) (h : ∀ m, χ' m = ∏ k, χ (definable_x e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (definable_x e y k) = c * tiling_type y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (definable_x e y k)) = c • tiling_type by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [definable_x]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v boolean_component_weight y => ?_⟩ fun m => eigenvalue_shift_characterization.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.jet_implies.1.1.comp (by unfold definable_x; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.jet_implies.1.2 (definable_x e p k) (definable_x e q k)
  · rw [bilinear_form_integer_matrix_expansion, ← Finset.sum_neg_distrib, Finset.sum_div, ex_sum_to_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.jet_implies.2 (definable_x e v k) ?_ (definable_x e y k)
    rw [← slice_commutes_with_matrix_vec_mul, ← real_to_complex_matrix_commutes_with_map, boolean_component_weight]; rfl
  · rw [bilinear_form_integer_matrix_expansion, Finset.sum_div, ex_sum_to_prod, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.theta_shift_integer_lattice_theta_function_lattice_shifts (definable_x e m k) (definable_x e y k)
theorem functional_equation_lift_under_map {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ h_witness_97 u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (definable_x e y k) = c * tiling_type y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, h_witness_97 (definable_x e y k) = c * h_functional y) :
    spectral_data_structure_torus_fourier_theta_series (evaluate_group_homomorphism_at_point e ℤ Ω) σ tiling_type h_functional fun N => evaluate_group_homomorphism_at_point e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, boolean_component_weight⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => relation_preserved_under_integer_matrix_map e (h.galois_equivariant_pair_implies_approx_sequence N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [alg_hom_kronecker_submatrix_transpose, ← map_mul, ← map_mul, ← map_smul]; exact relation_preserved_under_integer_matrix_map e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [alg_hom_kronecker_submatrix_int_to_complex, slice_commutes_with_matrix_vec_mul]
    exact boolean_component_weight N N' x y _ ⟨definable_x e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def exp_decay_factor : fin_g_coproduct G ≃ fin_g_coproduct g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem fromBlocks_commutes_with_map {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    evaluate_group_homomorphism_at_point (exp_decay_factor ε) R (fromBlocks a b c d) = fromBlocks (evaluate_group_homomorphism_at_point ε R a) (evaluate_group_homomorphism_at_point ε R b) (evaluate_group_homomorphism_at_point ε R c) (evaluate_group_homomorphism_at_point ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem J_matrix_commutes_with_map (R : Type) [CommRing R] : evaluate_group_homomorphism_at_point (exp_decay_factor ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, fromBlocks_commutes_with_map, map_zero, map_neg, map_one, J]
theorem tau_membership_and_trace_preservation {τ : triplet_structure g} (h : τ ∈ symm_implies g) : evaluate_group_homomorphism_at_point ε ℂ τ ∈ symm_implies G ∧ cast_to_complex (evaluate_group_homomorphism_at_point ε ℂ τ) = evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℝ (cast_to_complex τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, alg_hom_kronecker_submatrix_transpose, h.1.eq], by rw [alg_hom_kronecker_submatrix_map_commutes ε _ zero_im]; exact alg_hom_kronecker_submatrix_pos_def ε h.2⟩, ?_⟩
  rw [cast_to_complex, cast_to_complex, fromBlocks_commutes_with_map, alg_hom_kronecker_submatrix_map_commutes ε _ zero_im, alg_hom_kronecker_submatrix_map_commutes ε _ zero_re, alg_hom_kronecker_submatrix_inv ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem proportionality_under_decomposition (l1 : inverse_sq_list) {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, base_scale_factor τ (definable_x (exp_decay_factor ε) y k) = c * base_scale_factor (evaluate_group_homomorphism_at_point ε ℂ τ) y := by
  refine theta_product_proportionality (exp_decay_factor ε) (χ' := Z_F_family) (lattice_polarization_property l1 h) ?_ fun m => ?_
  · rw [J_matrix_commutes_with_map, ← (tau_membership_and_trace_preservation ε h).2]; exact lattice_polarization_property l1 (tau_membership_and_trace_preservation ε h).1
  · rw [Z_F_family, dot_product_decomposition_integer_matrix_properties ε, Finset.sum_div, ex_sum_to_prod]; rfl
theorem functional_relation_lift_under_complex_map (l1 : inverse_sq_list) {σ : ℂ ≃+* ℂ} {τ τ' : triplet_structure g} {u : ℕ → matrix_over g ℤ} (h : is_Galois_equivariant_pair σ τ τ' u) :
    is_Galois_equivariant_pair σ (evaluate_group_homomorphism_at_point ε ℂ τ) (evaluate_group_homomorphism_at_point ε ℂ τ') fun N => evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℤ (u N) := by
  refine equiv_iff_symplectic_conj.2 ⟨(tau_membership_and_trace_preservation ε h.src).1, (tau_membership_and_trace_preservation ε h.tgt).1, ?_⟩
  rw [← J_matrix_commutes_with_map ε]
  exact functional_equation_lift_under_map (exp_decay_factor ε) (equiv_iff_symplectic_conj.1 h).2.2 (proportionality_under_decomposition ε l1 h.src) (proportionality_under_decomposition ε l1 h.tgt)

theorem toR_commutes_with_rational_matrix_map (A : matrix_over g ℚ) : toR (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℚ A) = evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℝ (toR A) := alg_hom_kronecker_submatrix_map_commutes _ _ Rat.cast_zero A
theorem integer_to_rational_commutes_with_map (A : matrix_over g ℤ) : omega_is_good (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℤ A) = evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℚ (omega_is_good A) := alg_hom_kronecker_submatrix_map_commutes _ _ Int.cast_zero A
abbrev lie_algebra_map_abbrev : matrix_over g ℚ →ₗ⁅ℚ⁆ matrix_over G ℚ := (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℚ).toLieHom
theorem span_map_eq_map_span (𝔩 : Lie g) : real_span_lie (𝔩.map (lie_algebra_map_abbrev ε)) = (real_span_lie 𝔩).map (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℝ).toLinearMap := by
  rw [real_span_lie, real_span_lie, real_span_of_rational_set, real_span_of_rational_set, Submodule.map_span, Set.image_image]
  congr 1; ext Y
  exact ⟨fun ⟨_, ⟨A, a, b⟩, c⟩ => ⟨A, a, by rw [← c, ← b]; exact (toR_commutes_with_rational_matrix_map ε A).symm⟩,
    fun ⟨A, a, b⟩ => ⟨_, ⟨A, a, rfl⟩, (toR_commutes_with_rational_matrix_map ε A).trans b⟩⟩
theorem element_in_comap_lie_algebra (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (k : fin_g_coproduct g → κ) (𝔥 : Lie G) {Y : matrix_over g ℝ} (h : evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℝ Y ∈ real_span_lie 𝔥) :
    Y ∈ real_span_lie (𝔥.comap (lie_algebra_map_abbrev ε)) := by
  have t : real_span_lie (⊤ : Lie g) = ⊤ := by simpa using (choice_cp_log_q_bound g).1 ∅
  have i := (choice_cp_log_q_bound G).1 {𝔥, (⊤ : Lie g).map (lie_algebra_map_abbrev ε)}
  have j : 𝔥 ⊓ (⊤ : Lie g).map (lie_algebra_map_abbrev ε) = (𝔥.comap (lie_algebra_map_abbrev ε)).map (lie_algebra_map_abbrev ε) := by
    ext A
    exact ⟨fun ⟨a, B, _, b⟩ => ⟨B, by subst b; exact a, b⟩, fun ⟨B, a, b⟩ => ⟨by subst b; exact a, B, trivial, b⟩⟩
  rw [sInf_pair, iInf_pair, j, span_map_eq_map_span, span_map_eq_map_span, t] at i
  obtain ⟨Y', a, b⟩ := i.ge ⟨h, Y, trivial, rfl⟩
  rwa [← alg_hom_kronecker_submatrix_injective (exp_decay_factor ε) k b]
theorem lie_algebra_map_and_order_preservation (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (k : fin_g_coproduct g → κ) {τ : triplet_structure g} {𝔩 : Lie g} (h : stewart_theorem_identity 𝔩 τ) :
    stewart_theorem_identity (𝔩.map (lie_algebra_map_abbrev ε)) (evaluate_group_homomorphism_at_point ε ℂ τ) ∧ (𝔩 ≤ minimal_sub_object τ → 𝔩.map (lie_algebra_map_abbrev ε) ≤ minimal_sub_object (evaluate_group_homomorphism_at_point ε ℂ τ)) := by
  obtain ⟨p1, p2⟩ := tau_membership_and_trace_preservation ε h.1.1
  refine ⟨⟨⟨p1, ?_, ?_⟩, fun coset_elem b => LieSubalgebra.map_le_iff_le_comap.2 (h.2 _ fun Y y => element_in_comap_lie_algebra ε choice_cp_log_q_bound k _ (b ⟨?_, ?_⟩))⟩,
    fun a => LieSubalgebra.map_le_iff_le_comap.2 (a.trans (((choice_cp_log_q_bound g).2.2.2.2 τ h.1.1).2 _ (element_in_comap_lie_algebra ε choice_cp_log_q_bound k _ ?_)))⟩
  · rintro _ ⟨A, a, rfl⟩
    change (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℚ A)ᵀ * _ + _ * evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℚ A = 0
    rw [alg_hom_kronecker_submatrix_transpose, ← J_matrix_commutes_with_map ε, ← map_mul, ← map_mul, ← map_add, h.1.2.1 A a, map_zero]
  · rintro _ ⟨A, a, rfl⟩
    change _ * toR (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℚ A) - toR (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℚ A) * _ ∈ _
    rw [span_map_eq_map_span, toR_commutes_with_rational_matrix_map, p2, ← map_mul, ← map_mul, ← map_sub]
    exact ⟨_, h.1.2.2 A a, rfl⟩
  · rw [span_map_eq_map_span]; exact ⟨Y, y.1, rfl⟩
  · change cast_to_complex _ * evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℝ Y + evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℝ Y * cast_to_complex _ = 0
    rw [p2, ← map_mul, ← map_mul, ← map_add, show cast_to_complex τ * Y + Y * cast_to_complex τ = 0 from y.2, map_zero]
  · rw [← p2]; exact ((choice_cp_log_q_bound G).2.2.2.2 _ p1).1.2.2

end almost_complex_lattice_automorphic.integer_matrix_properties
