import Proofs.block_matrix_decomposition
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.solution_constraints
open Matrix almost_complex_lattice_automorphic.L MvPolynomial
variable {D D' : data_bundle_almost_complex_lattice_automorphic}

theorem block_diag_conj {n n' : ℕ} (x : vec_2 n ℝ) (x' : vec_2 n' ℝ) : unit_conjugate (vec_concat x x') = vec_concat (unit_conjugate x) (unit_conjugate x') := sum_embedding_map_commutes x x' fun t : ℝ => (t : ℂ)
theorem pairing_commutes_with_scalar_mul {n n' : ℕ} (c : ℂ) (x : vec_2 n ℂ) (x' : vec_2 n' ℂ) : c • vec_concat x x' = vec_concat (c • x) (c • x') := ((matrix_sum_linear_map ℂ).map_smul c (x, x')).symm
theorem block_inverse_of_invertible_blocks {n n' : ℕ} {A : sq_matrix n ℂ} {B : sq_matrix n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (make_tuple ℂ (A, B))⁻¹ = make_tuple ℂ (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (make_tuple ℂ))
theorem product_compat (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : (diag_combine D D').embed_right_real (vec_concat x x') = make_tuple ℂ (D.embed_right_real x, D'.embed_right_real x') :=
  (congrArg (ad (graph_subalgebra D.L D'.L) ℂ) (block_diag_conj x x')).trans (ad_blockDiag_decomp _ _)
theorem product_pm_compat (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : (diag_combine D D').pm (vec_concat x x') = make_tuple ℂ (D.pm x, D'.pm x') := by
  have e : make_tuple ℂ (D.pm x, D'.pm x') = (2 : ℂ)⁻¹ • (Complex.I • make_tuple ℂ (D.embed_right_real x, D'.embed_right_real x') - make_tuple ℂ (D.embed_right_real x, D'.embed_right_real x') ^ 2) := by
    rw [← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
  rw [e, ← product_compat]; rfl
theorem real_valuation_commutes_with_pair_map (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : (diag_combine D D').filter_add_step (vec_concat x x') = make_tuple ℂ (D.filter_add_step x, D'.filter_add_step x') := by
  have e : make_tuple ℂ (D.filter_add_step x, D'.filter_add_step x') = -((2 : ℂ)⁻¹ • (Complex.I • make_tuple ℂ (D.embed_right_real x, D'.embed_right_real x') + make_tuple ℂ (D.embed_right_real x, D'.embed_right_real x') ^ 2)) := by
    rw [← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
  rw [e, ← product_compat]; rfl
theorem product_map_commutes_with_e2 (x : vec_2 D.n ℂ) (x' : vec_2 D'.n ℂ) : (diag_combine D D').e2 (vec_concat x x') = make_tuple ℂ (D.e2 x, D'.e2 x') := by
  have e : make_tuple ℂ (D.e2 x, D'.e2 x') = 1 + make_tuple ℂ (ad D.L ℂ x, ad D'.L ℂ x') + (2 : ℂ)⁻¹ • make_tuple ℂ (ad D.L ℂ x, ad D'.L ℂ x') ^ 2 := by
    rw [← map_pow, ← map_smul, ← map_one (make_tuple ℂ), ← map_add, ← map_add]; rfl
  rw [e, ← ad_blockDiag_decomp]; rfl
theorem product_map_commutes_with_co (ch : N.arc_relation_property) {y x : vec_2 D.n ℝ} {y' x' : vec_2 D'.n ℝ} (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    (diag_combine D D').co (vec_concat y y') (vec_concat x x') = vec_concat (D.co y x) (D'.co y' x') := by
  have e : vec_concat (D.co y x) (D'.co y' x') = Complex.I • ((make_tuple ℂ (D.pm x, D'.pm x') * make_tuple ℂ (D.pm y, D'.pm y') +
      (1 - make_tuple ℂ (D.pm x, D'.pm x')) * (1 - make_tuple ℂ (D.pm y, D'.pm y')))⁻¹ *ᵥ (make_tuple ℂ (D.pm x, D'.pm x') *ᵥ vec_concat (unit_conjugate y) (unit_conjugate y'))) := by
    have i := block_inverse_of_invertible_blocks (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
    rw [← map_one (make_tuple ℂ), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
    refine Eq.trans ?_ (congrArg (fun M => Complex.I • (M *ᵥ (make_tuple ℂ (D.pm x, D'.pm x') *ᵥ vec_concat (unit_conjugate y) (unit_conjugate y')))) i.symm)
    rw [block_diag_mul_vec, block_diag_mul_vec, pairing_commutes_with_scalar_mul]; rfl
  rw [e, ← product_pm_compat, ← product_pm_compat, ← block_diag_conj]; rfl
theorem zero_mem_V (D : data_bundle_almost_complex_lattice_automorphic) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem product_map_co_with_basepoint (ch : N.arc_relation_property) {x : vec_2 D.n ℝ} {x' : vec_2 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    (diag_combine D D').co (diag_combine D D').y₀ (vec_concat x x') = vec_concat (D.co D.y₀ x) (D'.co D'.y₀ x') := product_map_commutes_with_co ch (zero_mem_V D) b (zero_mem_V D') b'
theorem product_map_multiplicative (ch : N.arc_relation_property) {x : vec_2 D.n ℝ} {x' : vec_2 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : sq_matrix D.n ℂ) (g' : sq_matrix D'.n ℂ) :
    (diag_combine D D').twisted_determinant (make_tuple ℂ (g, g')) (vec_concat x x') = D.twisted_determinant g x * D'.twisted_determinant g' x' := by
  have e : D.twisted_determinant g x * D'.twisted_determinant g' x' = (make_tuple ℂ (D.filter_add_step D.y₀, D'.filter_add_step D'.y₀) * make_tuple ℂ (g, g') * make_tuple ℂ (D.e2 (D.co D.y₀ x), D'.e2 (D'.co D'.y₀ x')) *
      make_tuple ℂ (D.filter_add_step D.y₀, D'.filter_add_step D'.y₀) + (1 - make_tuple ℂ (D.filter_add_step D.y₀, D'.filter_add_step D'.y₀))).det := by
    rw [← map_one (make_tuple ℂ), ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, block_diag_det_block_matrix_decomposition_4]; rfl
  rw [e, ← real_valuation_commutes_with_pair_map, ← product_map_commutes_with_e2, ← product_map_co_with_basepoint ch b b']; rfl
theorem one_plus_norm_pairing_bound {n n' : ℕ} (x : vec_2 n ℝ) (x' : vec_2 n' ℝ) : 1 + ‖vec_concat x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖vec_concat x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := (exp_decay_factor n n').surjective i
    · rw [sum_elim_inl_inr]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [sum_elim_inl_inr]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem pairing_is_differentiable {n n' : ℕ} : Differentiable ℂ fun p : vec_2 n ℂ × vec_2 n' ℂ => vec_concat p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (matrix_sum_linear_map ℂ (n := n) (n' := n'))).differentiable
theorem grow_function {f : vec_2 (D.n + D'.n) ℝ → ℂ} {C : ℝ} {k : ℕ} (h : ∀ y ∈ (diag_combine D D').X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    {x : vec_2 D.n ℝ} {x' : vec_2 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) : ‖f (vec_concat x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (h _ ((product_domain_iff x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (one_plus_norm_pairing_bound x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
theorem partial_fix_preserves_space_D (ch : N.arc_relation_property) {f : vec_2 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (diag_combine D D').tempered_analytic_functions) {x' : vec_2 D'.n ℝ} (b' : x' ∈ D'.X) :
    (fun x => f (vec_concat x x')) ∈ D.tempered_analytic_functions := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => vec_concat ξ (D'.co D'.y₀ x'), d.comp (pairing_is_differentiable.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (e _ ((product_domain_iff x x').2 ⟨b, b'⟩)).trans (congrArg φ (product_map_co_with_basepoint ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (grow_function c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨vec_concat x x', (product_domain_iff x x').2 ⟨b, b'⟩, product_map_co_with_basepoint ch b b'⟩
theorem partial_fix_preserves_space_Dprime (ch : N.arc_relation_property) {f : vec_2 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (diag_combine D D').tempered_analytic_functions) {x : vec_2 D.n ℝ} (b : x ∈ D.X) :
    (fun x' => f (vec_concat x x')) ∈ D'.tempered_analytic_functions := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => vec_concat (D.co D.y₀ x) ξ, d.comp (pairing_is_differentiable.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (e _ ((product_domain_iff x x').2 ⟨b, b'⟩)).trans (congrArg φ (product_map_co_with_basepoint ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (grow_function c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨vec_concat x x', (product_domain_iff x x').2 ⟨b, b'⟩, product_map_co_with_basepoint ch b b'⟩
theorem transform_under_sections (ch : N.arc_relation_property) (lv : F.theta_abelian_variety_heights) {M k : ℕ} (h3 : 3 ∣ M) {f : vec_2 (D.n + D'.n) ℝ → ℂ} (h : (diag_combine D D').symplectic_change_of_basis M k f)
    {γ δ} (g : γ ∈ D.tag_of M) (g' : δ ∈ D'.tag_of M) {x : vec_2 D.n ℝ} {x' : vec_2 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (vec_concat (multiplicative_action_instance γ x) (multiplicative_action_instance δ x')) = (D.twisted_determinant (gl_int_to_matrix_R ℂ γ) x * D'.twisted_determinant (gl_int_to_matrix_R ℂ δ) x') ^ k * f (vec_concat x x') := by
  rw [← action_pair_decompose, ← product_map_multiplicative ch b b', ← unit_pair_map_cast]
  exact h.2 _ ((mem_special_subset_iff_pair lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((product_domain_iff x x').2 ⟨b, b'⟩)
theorem fiberwise_class_left (ch : N.arc_relation_property) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) {M k : ℕ} (h3 : 3 ∣ M) {f : vec_2 (D.n + D'.n) ℝ → ℂ}
    (h : (diag_combine D D').symplectic_change_of_basis M k f) {x' : vec_2 D'.n ℝ} (b' : x' ∈ D'.X) : D.symplectic_change_of_basis M k fun x => f (vec_concat x x') :=
  ⟨partial_fix_preserves_space_D ch h.1 b', fun γ g x b => by
    have := transform_under_sections ch lv h3 h g (one_mem _) b b'
    rwa [bounded_lattice_approximation.gl_rep_one, gl_int_to_matrix_R_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn b', mul_one] at this⟩
theorem fiberwise_class_right (ch : N.arc_relation_property) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) {M k : ℕ} (h3 : 3 ∣ M) {f : vec_2 (D.n + D'.n) ℝ → ℂ}
    (h : (diag_combine D D').symplectic_change_of_basis M k f) {x : vec_2 D.n ℝ} (b : x ∈ D.X) : D'.symplectic_change_of_basis M k fun x' => f (vec_concat x x') :=
  ⟨partial_fix_preserves_space_Dprime ch h.1 b, fun γ g x' b' => by
    have := transform_under_sections ch lv h3 h (one_mem _) g b b'
    rwa [bounded_lattice_approximation.gl_rep_one, gl_int_to_matrix_R_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn b, one_mul] at this⟩

end almost_complex_lattice_automorphic.solution_constraints
