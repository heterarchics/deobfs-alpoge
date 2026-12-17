import Proofs.adjoint_action_eigenvector

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (CoefficientData)
open group_action_analytic_solution.polynomial_data_structure (X_subset_of_L J_eigenvalue J_pm_eigenvalue fixes_I_eigenvector pm_commutes_with_group_action decomposition_anticommutation_and_eigenvalue_decomposition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n N N' N'' : ℕ} {c : derivation_basis_structure μ n} {y : vec_2 D.n ℝ} {A B R : Type} [CommRing A] [CommRing B]
  [CommRing R]

theorem eval_matrix_composition (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') R)
    (Q : MvPolynomial (Fin N) A) : block_extract_lower_right φ' h (block_extract_lower_right φ g Q) = block_extract_lower_right (φ'.comp φ) (g.map φ' * h) Q := by
  refine (MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom _ _) _ _ Q).trans (congrArg₂ (MvPolynomial.eval₂ · · Q)
    (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ _) ?_)
  rw [ring_hom_map_matVec_mul, Matrix.map_mul, ← mulVec_mulVec]
  exact congrArg₂ _ (Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_C _ _ _) (funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
theorem to_matrix_one (φ : A →+* B) (Q : MvPolynomial (Fin N) A) : block_extract_lower_right φ 1 Q = MvPolynomial.map φ Q := by
  rw [block_extract_lower_right, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, MvPolynomial.map_eq_eval₂Hom_C_comp]; rfl
theorem eval_matrix_map_commute (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    MvPolynomial.map φ' (block_extract_lower_right φ g Q) = block_extract_lower_right (φ'.comp φ) (g.map φ') Q := by rw [← to_matrix_one, eval_matrix_composition, Matrix.mul_one]
theorem block_mul (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') B) (Q : MvPolynomial (Fin N) A) :
    block_extract_lower_right φ (g * h) Q = block_extract_lower_right (.id B) h (block_extract_lower_right φ g Q) := (eval_matrix_composition φ (.id B) g h Q).symm
theorem eval_matrix_map_simplify (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    block_extract_lower_right (.id B) g (MvPolynomial.map φ Q) = block_extract_lower_right φ g Q := by rw [← to_matrix_one, ← block_mul, Matrix.one_mul]
theorem rank_eq_from_nullspace {m : ℕ} {S : Matrix (Fin N) (Fin m) ℂ} {T : Matrix (Fin N') (Fin m) ℂ} (h : ∀ x, S *ᵥ x = 0 ↔ T *ᵥ x = 0) :
    S.rank = T.rank := add_right_cancel (S.mulVecLin.finrank_range_add_finrank_ker.trans
  ((Submodule.ext h : LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin) ▸ T.mulVecLin.finrank_range_add_finrank_ker.symm))
theorem E_diag_sandwich_identity {E : Matrix (Fin N) (Fin D.n) ℂ} {X : Matrix (Fin D.n) (Fin N) ℂ} {S : Matrix (Fin N') (Fin D.n) ℂ} (e : E * X = 1)
    (h : ∀ x, E *ᵥ x = 0 → S *ᵥ x = 0) : S * X * E = S := ext_iff_mulVec.2 fun x => by
  rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]
  exact h _ (by rw [mulVec_sub, mulVec_mulVec, e, one_mulVec, sub_self])
theorem lift_factorization_existence {F : Type} [CommRing F] {m : ℕ} {ι : Type} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (e : E * X = 1)
    {S T : Matrix ι (Fin N) F} (h : S * E = T * E) : S = T := by
  simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using congrArg (· * X) h
theorem is_unit_of_product_left {a b : sq_matrix N B} (h : IsUnit (a * b)) : IsUnit a :=
  (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (det_mul a b ▸ (isUnit_iff_isUnit_det _).1 h))
theorem ad_cubed_nilpotent (hy : y ∈ D.X) {s : ℂ} (hs : s * s = -1) {q : vec_2 D.n ℂ} (e : D.embed_right_real y *ᵥ q = s • q) : ad D.L ℂ q ^ 3 = 0 :=
  ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact group_action_analytic_solution.polynomial_data_structure.W_cubed_zero (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) hs (group_action_analytic_solution.polynomial_data_structure.uniform_ball (X_subset_of_L hy)) (group_action_analytic_solution.polynomial_data_structure.shift e) x

section
variable {P : subspace_data_structure A N n} {φ : A →+* μ.M} {𝓔 : Matrix (Fin N) (Fin D.n) μ.M} (ok : P.base_change_data) (re : Real c P φ 𝓔)
include ok re
theorem basis_element_in_submonoid (U : AddSubmonoid (vec_2 D.n μ.M)) (s : ∀ a, ∀ r ∈ U, φ a • r ∈ U) (h : ∀ w b, c.row w b ∈ U) (i : Fin N) :
    𝓔 i ∈ U := by
  obtain ⟨k, z, r, e⟩ := Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  choose w b p using fun j => (r j).2
  refine (congrArg (· ∈ U) ?_).mp (U.sum_mem (t := univ) fun j _ => s (z j) _ (h (w j) (b j)))
  simp only [← ring_hom_row_dot_product_identity re, ← smul_vecMul, ← sum_vecMul]
  refine (congrArg (· ᵥ* 𝓔) (funext fun l => ?_)).trans (single_one_vecMul i 𝓔)
  simpa [p, Pi.single_apply, apply_ite φ] using congrArg φ (congrFun e l)
theorem eval_agree_on_rows {u v : vec_2 D.n μ.M} (h : ∀ w b, c.row w b ⬝ᵥ u = c.row w b ⬝ᵥ v) : 𝓔 *ᵥ u = 𝓔 *ᵥ v := funext fun i =>
  basis_element_in_submonoid ok re ⟨⟨{r | r ⬝ᵥ u = r ⬝ᵥ v}, fun a b => by simp only [Set.mem_setOf_eq, add_dotProduct] at *; rw [a, b]⟩, by simp⟩
    (fun _ _ a => (smul_dotProduct _ _ _).trans ((congrArg _ a).trans (smul_dotProduct _ _ _).symm)) h i
theorem inverse_matrix_row_dot_product_identity {Y : Matrix (Fin D.n) (Fin N) μ.M} (e : 𝓔 * Y = 1) : (∀ b, c.row [] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = 0) ∧
    ∀ i b, c.row [i] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = if i = b then -1 else 0 := by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  simp only [← ring_hom_row_dot_product_identity re, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec, ← φ.map_dotProduct, ok.global_lift_condition]
  refine ⟨fun b => ?_, fun i b => by split_ifs <;> simp⟩
  have a := congrArg (· *ᵥ Y *ᵥ (φ ∘ P.h)) (re.lie.2 (Y *ᵥ (φ ∘ P.h)))
  simp only [← mulVec_mulVec, show ∀ x, ad D.L μ.M x *ᵥ x = 0 from fun x => funext fun k =>
    CharZero.eq_neg_self_iff.1 (congrFun (ad_antisymmetric_simultaneous_diagonalization_lie x x) k), mulVec_zero] at a
  have g := congrArg (fun M => φ ∘ (M *ᵥ P.h)) ok.to_onnf_abbrev.2
  simp only [mulVec_mulVec _ 𝓔, e, one_mulVec, subspace_data_structure.ad] at a
  simp only [← mulVec_mulVec, ring_hom_map_matVec_mul φ P.l (_ *ᵥ _), ring_hom_map_matVec_mul φ (ad_equivariance _ _), linear_combination_commutes_with_ring_map_evaluation_lift_propagation, ← a, mulVec_zero, neg_mulVec] at g
  exact neg_eq_zero.1 ((map_neg φ _).symm.trans (congrFun g b).symm)
end
theorem lift (hy : y ∈ D.X) {ι κ : Type} {S : Matrix ι κ μ.M} {S'} (h : matrix_entrywise_approximation μ y S S') {ε : μ.O y →ₐ[ℂ] ℂ} (e : ∀ a, ε a = μ.val y a) :
    ∃ S₁ : Matrix ι κ (μ.O y), S₁.map (μ.O y).val.toRingHom = S ∧ S₁.map ε.toRingHom = S' :=
  ⟨of fun i j => ⟨_, (h i j).1⟩, rfl, Matrix.ext fun i j => (e _).trans (h i j).2⟩

theorem congruence_lift_step (ch : almost_complex_lattice_automorphic.N.arc_relation_property) (property_N : almost_complex_lattice_automorphic.N.structural_axioms) (cons_vector_def : frame_orthogonality_property) : realization_and_frame_condition :=
    fun D s l H ν 𝒬 E₀ sh ⟨_, ⟨rk, p_adic_prime_nonzero, kappa_injective, height_zero_real, _⟩, g_at_base⟩ K μ c A _ P φ 𝓔 y ε ok re r v => by
  have hy := r.1
  obtain ⟨⟨term_cetfuu, inv_apply_2⟩, -, iterate_three_eq_compose⟩ := sh.inv
  replace inv_apply_2 := fun g => (inv_apply_2 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 term_cetfuu.factorial_ne_zero)⟩ g).1
  rw [← sh.constant_direction_field.1] at inv_apply_2 iterate_three_eq_compose
  have o : ∀ i k, 𝓔 i k ∈ μ.O y := basis_element_in_submonoid ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩, fun _ => zero_mem _⟩
    (fun a _ b k => mul_mem (v a).1 (b k)) (row_entries_in_ideal r)
  have ev : matrix_entrywise_approximation μ y 𝓔 (𝓔.map (μ.val y)) := fun i k => ⟨o i k, rfl⟩
  refine ⟨o, ?_⟩
  generalize 𝓔.map (μ.val y) = V at ev
  have mv := fun (z : vec_2 D.n ℂ) i => set_indicator_representation.dot_product hy (ev i) fun k => set_indicator_representation.const hy (z k)
  have lm : ∀ z, V * ad D.L ℂ z = P.ad ε (V *ᵥ z) * V := fun z => Matrix.ext fun i j =>
    (ev.mul hy (matrix_entrywise_approximation.ad hy fun k => set_indicator_representation.const hy (z k)) i j).2.symm.trans ((congrArg (fun M => μ.val y (M i j)) (re.lie.2 _)).trans
      ((matrix_entrywise_approximation.ad_equivariance hy (fun _ _ _ => v _) (mv z)).mul hy ev i j).2)
  have first_coord_increases : ∀ w b, μ.val y ∘ c.row w b = (ε ∘ P.cons_vector w b) ᵥ* V := fun w b => ring_hom_row_dot_product_identity re w b ▸ funext fun k =>
    (set_indicator_representation.dot_product hy (fun i => v _) fun i => ev i k).2
  have eventually_relation_at_top : ∀ x, V *ᵥ x = 0 ↔ power_bound_property D x := fun x => ⟨fun h => (((cons_vector_def D K μ _ c).2 y r).1 x).2.2.1 fun w b _ => by
    rw [first_coord_increases, ← dotProduct_mulVec, h, dotProduct_zero], fun h => funext fun i => (mv x i).2.symm.trans ((congrArg _ (congrFun
      ((eval_agree_on_rows ok re fun w b => ((cons_vector_def D K μ _ c).1 x h w b).trans (dotProduct_zero _).symm).trans (mulVec_zero _)) i)).trans
        (set_indicator_representation.integrable_zero_2 hy).2)⟩
  obtain ⟨Y, hY⟩ := full_rank_right_inverse_exists ((rank_eq_from_nullspace fun x => (eventually_relation_at_top x).trans (kappa_injective x).symm).trans rk)
  obtain ⟨X, hX⟩ := full_rank_right_inverse_exists rk
  obtain ⟨fg_subalgebra_separation, hM⟩ := full_rank_right_inverse_exists re.lie.1
  have alg_hom_rename : ∀ w b z, set_indicator_representation μ y (c.row w b ⬝ᵥ fg_subalgebra_separation *ᵥ (φ ∘ P.h)) z → (μ.val y ∘ c.row w b) ⬝ᵥ Y *ᵥ (ε ∘ P.h) = z := fun w b z e => by
    rw [← ring_hom_row_dot_product_identity re, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec] at e
    rw [first_coord_increases, ← dotProduct_mulVec, mulVec_mulVec, hY, one_mulVec]
    exact (set_indicator_representation.dot_product hy (fun i => v _) fun i => v _).2.symm.trans e.2
  obtain ⟨p, p1, -, -, -, ad_H_is_diagonalizable⟩ := existence_special_eigenvector property_N cons_vector_def r (fun b => alg_hom_rename _ _ _ ((inverse_matrix_row_dot_product_identity ok re hM).1 b ▸ set_indicator_representation.integrable_zero_2 hy)) fun i b => alg_hom_rename _ _ _ (by
    rw [(inverse_matrix_row_dot_product_identity ok re hM).2]; split_ifs; exacts [(set_indicator_representation.one_2 hy).neg_2 hy, set_indicator_representation.integrable_zero_2 hy])
  rw [← eventually_relation_at_top, mulVec_sub, mulVec_mulVec, hY, one_mulVec, sub_eq_zero] at ad_H_is_diagonalizable
  have E_in_algebra := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y ch property_N hy
  have commutation_with_action : V * X * E₀ = V := E_diag_sandwich_identity hX fun x h => (eventually_relation_at_top x).2 ((kappa_injective x).1 h)
  refine ⟨?_, fun g gi => ?_⟩
  · have ex : ∀ Z, ad D.L ℂ Z ^ 3 = 0 → Lie.nat_mul_exp_sub_one_le s.L (E₀ *ᵥ Z) * E₀ = E₀ * D.e2 Z ∧ Lie.nat_mul_exp_sub_one_le s.L (E₀ *ᵥ Z) ∈ algebraic_group_decomposition.G H ⊤ ⊤ := fun Z z =>
      ⟨by simp only [Lie.nat_mul_exp_sub_one_le, data_bundle_almost_complex_lattice_automorphic.e2, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, sq, ← Matrix.mul_assoc E₀, p_adic_prime_nonzero, Matrix.mul_assoc (ad s.L ℂ _)], iterate_three_eq_compose _ (lift_factorization_existence hX (by
          simpa only [pow_three, ← Matrix.mul_assoc E₀, p_adic_prime_nonzero, Matrix.mul_assoc (ad s.L ℂ _), Matrix.mul_zero, Matrix.zero_mul]
            using congrArg (E₀ * ·) z))⟩
    have t := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound ch property_N hy).2.1.2
    have e1 : D.embed_right_real D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y := (((ch D).1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).2 y hy).1 ▸ J_pm_eigenvalue D.mem _
    obtain ⟨q, q_bracket_bound, pm_identity⟩ : ∃ q, D.embed_right_real y *ᵥ q = I • q ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y *ᵥ (-I • unit_conjugate D.y₀) = -I • unit_conjugate y + p - q :=
      ⟨p - I • (unit_conjugate y - matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y *ᵥ unit_conjugate D.y₀), by rw [mulVec_sub, p1, mulVec_smul, ← t, J_eigenvalue (X_subset_of_L hy), smul_sub I p],
        by rw [mulVec_smul]; module⟩
    obtain ⟨a1, a2⟩ := ex (-D.co D.y₀ y) (ad_cubed_nilpotent matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V group_action_analytic_solution.polynomial_data_structure.neg_I_squared (by rw [mulVec_neg, e1, smul_neg]))
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := ex q (ad_cubed_nilpotent hy I_mul_I q_bracket_bound)
    have m := mul_mem a2 k_leq_R_bound
    have z : (Lie.nat_mul_exp_sub_one_le s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.nat_mul_exp_sub_one_le s.L (E₀ *ᵥ q) * E₀) *ᵥ (-I • unit_conjugate y + p) = E₀ *ᵥ (-I • unit_conjugate D.y₀) := by
      have z0 : ∀ u, D.embed_right_real y *ᵥ u = I • u → ad D.L ℂ q *ᵥ u = 0 := fun u e => by
        rw [← fixes_I_eigenvector e, mulVec_mulVec, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_orthogonality hy q_bracket_bound, zero_mulVec]
      have integer_matrix_one : ad D.L ℂ q *ᵥ (-I • unit_conjugate y + p) = -q := by
        rw [mulVec_add, z0 p p1, add_zero, mulVec_smul, ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℂ (unit_conjugate y) *ᵥ q = _ from q_bracket_bound, neg_smul_neg, smul_smul,
          I_mul_I, neg_one_smul]
      rw [Matrix.mul_assoc, bound_iterated, ← Matrix.mul_assoc, a1, ← mulVec_mulVec, ← mulVec_mulVec, show D.e2 q *ᵥ _ = _ from Eq.trans (by
        rw [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, integer_matrix_one, mulVec_neg, z0 q q_bracket_bound, neg_zero,
          smul_zero, add_zero, sub_eq_add_neg]) pm_identity.symm, mulVec_mulVec _ (D.e2 _), group_action_analytic_solution.polynomial_data_structure.e2_product_one D.mem e1, one_mulVec]
    generalize Lie.nat_mul_exp_sub_one_le s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.nat_mul_exp_sub_one_le s.L (E₀ *ᵥ q) = k at m z
    obtain ⟨u, span_of_algebra_map_image⟩ := ((inv_apply_2 k).1 m).1
    have e2_product_positive : k * E₀ * Y * V = k * E₀ := E_diag_sandwich_identity hY fun x h => by rw [← mulVec_mulVec, (kappa_injective x).2 ((eventually_relation_at_top x).1 h), mulVec_zero]
    have theta_log_map : ∀ x, k * E₀ * Y * P.ad ε (V *ᵥ x) = ad s.L ℂ ((k * E₀) *ᵥ x) * (k * E₀ * Y) := fun x => lift_factorization_existence hY (by
      rw [Matrix.mul_assoc _ _ V, ← lm, ← Matrix.mul_assoc, Matrix.mul_assoc (ad _ _ _), e2_product_positive, Matrix.mul_assoc, p_adic_prime_nonzero,
        ← Matrix.mul_assoc, span_of_algebra_map_image, mulVec_mulVec, Matrix.mul_assoc])
    refine ⟨k * E₀ * Y, k, m, ⟨is_unit_of_product_left (b := V * X) (by
      rwa [← Matrix.mul_assoc, e2_product_positive, Matrix.mul_assoc, hX, mul_one]), fun x => ?_, ?_⟩, e2_product_positive⟩
    · simpa only [mulVec_mulVec, hY, one_mulVec] using theta_log_map (Y *ᵥ x)
    · rw [ad_H_is_diagonalizable, theta_log_map, z, lift_factorization_existence hX ((p_adic_prime_nonzero _).symm.trans (((congrArg _ (ad_smul_linear_bilinear_symplectic_bounds _ _))).trans g_at_base))]
  have u := (isUnit_iff_isUnit_det _).1 gi.1
  have lE : ∀ x, g * V * ad D.L ℂ x = ad s.L ℂ ((g * V) *ᵥ x) * (g * V) := fun x => by
    rw [Matrix.mul_assoc, lm, ← Matrix.mul_assoc, gi.2.1, mulVec_mulVec, Matrix.mul_assoc]
  have orthogonal_complement_factorization : ∀ x, (g * V) *ᵥ x = 0 ↔ power_bound_property D x := fun x => by
    rw [← eventually_relation_at_top, ← mulVec_mulVec]; exact ⟨eq_zero_of_mulVec_eq_zero u.ne_zero, fun h => by rw [h, mulVec_zero]⟩
  have mem_pow_mul_E := lE (-I • unit_conjugate y + p)
  rw [← mulVec_mulVec, ← ad_H_is_diagonalizable, ad_of_galois_vector_equals gi] at mem_pow_mul_E
  have teichmuller_lift_one_teichmuller_lift_aggregation : g * V * (Y * g⁻¹) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hY, one_mul, mul_nonsing_inv _ u]
  have teichmuller_lift_zero_teichmuller_lift_aggregation : g * V * X * E₀ = g * V := by rw [Matrix.mul_assoc g, Matrix.mul_assoc g, commutation_with_action]
  refine ⟨?_, fun t => ?_⟩
  · generalize g * V = E at lE orthogonal_complement_factorization mem_pow_mul_E teichmuller_lift_one_teichmuller_lift_aggregation
    have ad_scaling_real_extended : ∀ (E : Matrix (Fin s.N) (Fin D.n) ℂ) y, y ∈ D.X → (∀ x, E *ᵥ x = 0 ↔ power_bound_property D x) → (E * D.filter_add_step y).rank = (D.filter_add_step y).rank :=
      fun E y m k => rank_eq_from_nullspace fun x => by
        rw [← mulVec_mulVec, k]
        exact ⟨fun h => (smul_eq_zero_iff_right I_ne_zero).1 ((J_eigenvalue (X_subset_of_L m) x).symm.trans (h y m)),
          fun h => h ▸ fun _ _ => mulVec_zero _⟩
    have index_map_apply : ∀ a x, E a ⬝ᵥ ad D.L ℂ (-I • unit_conjugate y + p) *ᵥ x = (((s.w a : ℕ) : ℂ) - 1) * (E a ⬝ᵥ x) := fun a x =>
      (congrFun (mulVec_mulVec x E _) a).trans (by rw [mem_pow_mul_E, ← mulVec_mulVec, diag_weight_shift, mulVec_diagonal]; rfl)
    have w_of_WEx_identity : ∀ a x, s.w a ≠ 2 → D.embed_right_real y *ᵥ x = I • x → E a ⬝ᵥ x = 0 := fun a x h e => char_zero_cancellation (s := s) (two_ne_zero.isUnit)
      (Fin.lt_last_iff_ne_last.2 h) (by
        have := index_map_apply a x
        rw [ad_additive_adjoint_structure_constants, add_mulVec, ← fixes_I_eigenvector e, mulVec_mulVec _ (ad _ _ p), matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_orthogonality hy p1, zero_mulVec, add_zero, fixes_I_eigenvector e, ad_smul_linear_bilinear_symplectic_bounds,
          smul_mulVec, show ad D.L ℂ (unit_conjugate y) *ᵥ x = _ from e, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
        rw [Fin.val_last, Nat.cast_two]; linear_combination this)
    refine ⟨right_inverse_implies_full_rank teichmuller_lift_one_teichmuller_lift_aggregation, lE, orthogonal_complement_factorization, ?_, fun a => ⟨fun h => dotProduct_eq_zero _ fun x => by
      rw [← dotProduct_mulVec, w_of_WEx_identity a _ h (J_eigenvalue (X_subset_of_L hy) x)], fun h => dotProduct_eq _ _ fun x => ?_⟩⟩
    · rw [ad_scaling_real_extended E y hy orthogonal_complement_factorization, ← height_zero_real, ad_scaling_real_extended E₀ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V kappa_injective]
      exact le_antisymm ((congrArg rank ((mul_nonsing_inv_cancel_left _ _ E_in_algebra.u).symm.trans (congrArg _ E_in_algebra.b.symm))).trans_le
        ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))) ((congrArg rank ((nonsing_inv_mul_cancel_left _ _ E_in_algebra.u).symm.trans
          (congrArg _ E_in_algebra.a.symm))).trans_le ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)))
    · have a0 : ad D.L ℂ (unit_conjugate y) *ᵥ (x - D.pm y *ᵥ x - D.filter_add_step y *ᵥ x) = 0 := by
        simp only [pm_commutes_with_group_action, decomposition_anticommutation_and_eigenvalue_decomposition, data_bundle_almost_complex_lattice_automorphic.embed_right_real, mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, group_action_analytic_solution.polynomial_data_structure.uniform_ball (X_subset_of_L hy)]
        module
      have shift_two : s.w a ≠ 2 := by simp [h]
      have := index_map_apply a (x - D.pm y *ᵥ x - D.filter_add_step y *ᵥ x)
      rw [ad_additive_adjoint_structure_constants, add_mulVec, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, a0, smul_zero, zero_add, w_of_WEx_identity a _ shift_two ((group_action_analytic_solution.polynomial_data_structure.shift p1 _).trans (by
        rw [a0, mulVec_zero, zero_add])), dotProduct_sub, dotProduct_sub, w_of_WEx_identity a _ shift_two (J_eigenvalue (X_subset_of_L hy) x), h] at this
      rw [← dotProduct_mulVec]
      simp only [Fin.val_zero, Nat.cast_zero] at this
      linear_combination -this
  have tV : ∀ Q ∈ 𝒬, block_extract_lower_right ε V (P.τ Q) = block_extract_lower_right (Int.castRingHom ℂ) E₀ Q := fun Q m => by
    obtain ⟨η, e⟩ := (μ.hom y hy).1
    obtain ⟨S, s1, s2⟩ := lift hy ev e
    obtain ⟨T, t1, t2⟩ := lift hy (matrix_entrywise_approximation.const hy E₀) e
    have := congrArg (MvPolynomial.map η.toRingHom) (MvPolynomial.map_injective (μ.O y).val.toRingHom Subtype.val_injective
      (a₁ := block_extract_lower_right (φ.codRestrict (μ.O y) fun a => (v a).1) S (P.τ Q)) (a₂ := block_extract_lower_right (Int.castRingHom _) T Q) (by
        rw [eval_matrix_map_commute, eval_matrix_map_commute, s1, t1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact t Q m))
    rwa [eval_matrix_map_commute, eval_matrix_map_commute, s2, t2, RingHom.ext_int (RingHom.comp _ (Int.castRingHom _)) (Int.castRingHom _),
      show η.toRingHom.comp _ = ε from RingHom.ext fun a => (e _).trans (v a).2] at this
  refine ⟨fun i => ⟨g * V * X, (inv_apply_2 _).2 ⟨⟨.of_mul_eq_one (E₀ * (Y * g⁻¹)) (by rw [← Matrix.mul_assoc, teichmuller_lift_zero_teichmuller_lift_aggregation, teichmuller_lift_one_teichmuller_lift_aggregation]), fun x => lift_factorization_existence hX ?_⟩,
    fun Q m => by rw [block_mul, block_mul, i.2 Q m, eval_matrix_map_simplify, tV Q m, ← block_mul, hX, to_matrix_one]⟩, teichmuller_lift_zero_teichmuller_lift_aggregation.symm⟩, fun ⟨k, m, e⟩ => ⟨gi, fun Q a => by
      rw [← mul_one g, ← hY, ← Matrix.mul_assoc, e, block_mul, block_mul, ((inv_apply_2 k).1 m).2 Q a, eval_matrix_map_simplify, ← tV Q a, ← block_mul, hY, to_matrix_one]⟩⟩
  have := p_adic_prime_nonzero (X *ᵥ x)
  rw [mulVec_mulVec, hX, one_mulVec] at this
  rw [Matrix.mul_assoc _ _ E₀, ← this, ← Matrix.mul_assoc, teichmuller_lift_zero_teichmuller_lift_aggregation, lE, Matrix.mul_assoc (ad _ _ _), teichmuller_lift_zero_teichmuller_lift_aggregation, mulVec_mulVec]

end almost_complex_lattice_automorphic.evaluation_subspace.P
