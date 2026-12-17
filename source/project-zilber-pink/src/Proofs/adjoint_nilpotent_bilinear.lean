import Proofs.filtration_approximation_graded
import Proofs.matrix_exp_structural_axioms
import Proofs.matrix_eigenvalue_identities

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N.special_point_condition
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L
open NormedSpace (exp)
variable (D : data_bundle_almost_complex_lattice_automorphic)

scoped instance left_right_mul : LieRing (vec_2 D.n ℝ) where
  toAddCommGroup := Pi.addCommGroup
  bracket x y := ad D.L ℝ x *ᵥ y
  add_lie x y z := (congrArg (· *ᵥ z) (ad_additive_adjoint_structure_constants x y)).trans (add_mulVec _ _ _)
  lie_add _ _ _ := mulVec_add _ _ _
  lie_self := ad_self_zero
  leibniz_lie := twisted_discriminant
scoped instance la : LieAlgebra ℝ (vec_2 D.n ℝ) where
  toModule := Pi.Function.module (Fin D.n) ℝ ℝ
  lie_smul _ _ _ := mulVec_smul _ _ _
def iterate_f_bound : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ transpose_relation D.L ℝ *ᵥ y)
  (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
  (fun _ _ _ => by simp only [mulVec_add, dotProduct_add]) fun _ _ _ => by simp only [mulVec_smul, dotProduct_smul]
def witt_vector_twist (y : vec_2 D.n ℝ) : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ := (left_mult_conjugation D.L y).mulVecLin
def witt_index_inl (Z : vec_2 D.n ℝ) : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ := (exp (ad D.L ℝ Z)).mulVecLin
abbrev matrix_entrywise_differentiable_analytic_growth_bounds_2 : Prop := A.structure_ambient_group_axioms (iterate_f_bound D) (witt_vector_twist D) (witt_index_inl D) D.X (fun y _ e => sl2_triple_structure_analytic_structural_axioms D y e) fun Y => D.structure_morphism_data (I • unit_conjugate Y)
def t_pow_r_eq (φ : ℝ →ₗ[ℚ] ℚ) : vec_2 D.n ℝ →+ vec_2 D.n ℝ := .mk' (fun x => int_to_rat_coe (φ ∘ x)) fun x y => funext fun i => by simp [int_to_rat_coe]
variable {D}
def block_extract_lower_right (S : Submodule ℝ (vec_2 D.n ℝ)) : nat_le_mul_class D.n := (S.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)

theorem comap_restrict_scalars_eq_self {S : Submodule ℝ (vec_2 D.n ℝ)} (h : A.auxiliary_structure_analytic_functions_and_graded_rings (t_pow_r_eq D) S) : real_span_lie (block_extract_lower_right S) = S :=
  le_antisymm (real_span_le_iff.2 fun _ => id) fun x m => toR_mem_span_toR.2 fun φ => h φ x m
theorem scaling_factor_existence : ∃ φ, A.triangular_group_structure (t_pow_r_eq D) φ := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  refine ⟨φ, fun S x h => (real_span_le_iff (U := block_extract_lower_right S)).2 (fun _ => id) (toR_mem_span_toR.2 h), fun φ ψ u x => ?_,
    fun ψ u => congrArg int_to_rat_coe (funext fun i => LinearMap.congr_fun e (ψ (u i)))⟩
  show int_to_rat_coe (φ ∘ (ad D.L ℝ (int_to_rat_coe (ψ ∘ u)) *ᵥ x)) = ad D.L ℝ (int_to_rat_coe (ψ ∘ u)) *ᵥ int_to_rat_coe (φ ∘ x)
  rw [ad_real_mulVec_coe, ad_real_commutes_with_coe, qlinear_map_matrix_vecMul_commute]

theorem twisted_bilinear_form_eval (y u v : vec_2 D.n ℝ) : A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) u v = u ⬝ᵥ D.real_quadratic_operator y *ᵥ v := by
  rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  rfl
theorem ad_kernel_isotropic_subspace {y : vec_2 D.n ℝ} (h : y ∈ special_mu_set D.L) : A.cartan_involution_structure (iterate_f_bound D) (witt_vector_twist D y) where
  tr x z := (ad_trace_bilinear_form x z).trans ((trace_toLin'_eq _).symm.trans
    (congrArg _ (LinearMap.ext fun v => (mulVec_mulVec v _ _).symm)))
  sq := trace_norm_weight h
  lie := (left_mult_matrix_is_invertible h.1).commutator_x
  iso x z := by
    show (left_mult_conjugation D.L y *ᵥ x) ⬝ᵥ transpose_relation D.L ℝ *ᵥ z = x ⬝ᵥ transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L y *ᵥ z
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, commutes_simultaneous_diagonalization_lie h, mulVec_mulVec]
  pos x n := neg_pos.1 (((posDef_simultaneous_diagonalization_lie h).dotProduct_mulVec_pos n).trans_eq (twisted_bilinear_form_eval y x x).symm)

theorem aeval_intertwining (Z x : vec_2 D.n ℝ) : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (D.embed_right_real x) (D.embed_right_real (exp (ad D.L ℝ Z) *ᵥ x)) := by
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ad_complex_lifts_real]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (exp_conjugation_formula Z x)).trans
    (Matrix.map_mul (f := ofRealHom)))
theorem lift_frame_iff {g : sq_matrix D.n ℂ} {x y : vec_2 D.n ℝ} (h : is_fixed_point_condition D g x y) (Z : vec_2 D.n ℝ) :
    is_fixed_point_condition D ((exp (ad D.L ℝ Z)).map ofReal * g) x (exp (ad D.L ℝ Z) *ᵥ y) :=
  ⟨exp_ad_preserves_set Z h.1, (matrix_eigenvalue_identity (X_mem_domain_of_L (exp_ad_preserves_set Z h.1))).2 (by
    rw [mat_vec_mul_commutes_real_embedding, ← mulVec_mulVec, ← mulVec_sub, mulVec_mulVec, ← (aeval_intertwining Z y).eq, ← mulVec_mulVec, (matrix_eigenvalue_identity (X_mem_domain_of_L h.1)).1 h.2,
      mulVec_smul])⟩

theorem theorem_combining_ld_tb (sp : sl2_decomposition_existence) {y : vec_2 D.n ℝ} (h : y ∈ D.X) : A.complex_structure_data (iterate_f_bound D) (witt_vector_twist D y) y fun _ e => sl2_triple_structure_analytic_structural_axioms D y e := by
  refine ⟨ad_kernel_isotropic_subspace (X_mem_domain_of_L h), left_inverse_on_vector, fun _ => fixed_point_implies_ad_zero (X_mem_domain_of_L h), fun H m => ?_⟩
  obtain ⟨r, e, l, a, b, o, k⟩ := sp D y h H ((pp_membership_iff (X_mem_domain_of_L h)).2 m)
  refine ⟨r, e, fun i => l i / 2, fun _ _ u => div_lt_div_of_pos_right (a u) two_pos, fun i => ⟨half_pos (b i).1, (b i).2⟩, o,
    ⟨fun i j => (o.mapped_G_satisfies_condition i j).1, fun i j => (o.mapped_G_satisfies_condition i j).2, o.def_complement_element, fun i => (smul_lie _ _ _).trans
      ((congrArg ((-4 : ℝ) • ·) (o.sl2 i)).trans ?_)⟩, k.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · exact (smul_smul _ _ _).trans (congrArg (· • e i) (by norm_num))
  · exact (congrArg (· • commutator_x D ℝ (e i) (coefficient_true_branch D y *ᵥ e i)) (by ring)).trans (smul_smul (l i / 2) (-4 : ℝ) _).symm

theorem co_exp_ad_eq_xi (Z Y x y : vec_2 D.n ℝ) (h : D.structure_morphism_data (I • unit_conjugate Y) x y) : D.structure_morphism_data (I • unit_conjugate (witt_index_inl D Z Y)) (witt_index_inl D Z x) (witt_index_inl D Z y) := by
  have s : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (ad D.L ℂ (I • unit_conjugate Y)) (ad D.L ℂ (I • unit_conjugate (witt_index_inl D Z Y))) := by
    rw [ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds]
    exact (aeval_intertwining Z Y).smul_right I
  have s' : SemiconjBy _ (D.e2 (I • unit_conjugate Y)) (D.e2 (I • unit_conjugate (witt_index_inl D Z Y))) :=
    ((SemiconjBy.one_right _).add_right s).add_right ((s.pow_right 2).smul_right _)
  have := lift_frame_iff (g := D.e2 (I • unit_conjugate Y)) h Z
  rw [s'.eq, is_fixed_point_condition, ← mulVec_mulVec, ← mat_vec_mul_commutes_real_embedding _ x] at this
  exact this

theorem good_dim (sp : sl2_decomposition_existence) (s2 : rational_basis_decomposition) (tr : step_two_vanishing_transfer) (ev : matrix_exp_properties) (lt : LT) : matrix_entrywise_differentiable_analytic_growth_bounds_2 D where
  theorem_combining_ld_tb _ := theorem_combining_ld_tb sp
  coefficient_true_branch y v := by
    show left_mult_conjugation D.L y *ᵥ v = v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  wt y h _ e o m x n k := (s2 D _ e y h o m x n k).imp_right fun a i => (a i).1
  trace_divisibility_bound y h _ e t o := tr D _ e t y h o
  lie Z := (exp_conjugation_formula Z).commutator_x
  iso Z x y := by
    show (exp (ad D.L ℝ Z) *ᵥ x) ⬝ᵥ transpose_relation D.L ℝ *ᵥ exp (ad D.L ℝ Z) *ᵥ y = x ⬝ᵥ transpose_relation D.L ℝ *ᵥ y
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (exp_conjugation_formula Z).transpose_relation (exp_delta_mul_exp_neg_delta _)]
  mem Z _ := exp_ad_preserves_set Z
  inv Z v := by
    show exp (ad D.L ℝ Z) *ᵥ exp (ad D.L ℝ (-Z)) *ᵥ v = v
    rw [mulVec_mulVec, ad_negation_simultaneous_diagonalization_lie, exp_delta_mul_exp_neg_delta, one_mulVec]
  span_covers_top _ := (ev.1 _ _).1
  star_preserves_lie_bracket _ := (ev.1 _ _).2.1
  cont _ := (ev.2 D).1.matrix_mulVec continuous_const
  co_exp_ad_eq_xi := co_exp_ad_eq_xi
  cl := (complexify_cone_eq_image D.mem).2
  lt S h := (lt D S h).imp_left fun k y m O o => by
    obtain ⟨ε, a, b⟩ := Metric.mem_nhds_iff.1 o
    exact (k y m ε a).mono fun x ⟨Z, u, v, w⟩ => ⟨Z, u, b (mem_ball_zero_iff.2 v), w⟩

theorem truncated_composition_in_kernel (s2 : matrix_quadratic_form_bounds.extended_structure_polynomial_ring_hom_triangulation) (P : gl_int D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (vec_2 D.n ℝ))
    (χ : vec_2 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ φ x i, bs.repr x i = 0 → bs.repr (t_pow_r_eq D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.approximable_by_witness P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, bound_iterated, k_leq_R_bound⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (vec_2 D.n ℝ), (∀ x i, bs.repr x i = (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (gl_int_to_matrix_R_inv P).1 (gl_int_to_matrix_R_inv P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.approximable_by_witness P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : gl_int_to_matrix_R ℝ P⁻¹ = map_to_real_x (gl_int_to_matrix_R ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [bound_iterated, e] at h ⊢
    refine (congrFun ((coe_matrix_vecMul_commute _ _).trans (congrArg int_to_rat_coe (qlinear_map_matrix_vecMul_commute φ _ x).symm)) i).trans ?_
    rw [int_to_rat_coe, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) (gl_int_to_matrix_R ℝ P *ᵥ a) v = a ⬝ᵥ ((gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator y * gl_int_to_matrix_R ℝ P) *ᵥ gl_int_to_matrix_R ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [twisted_bilinear_form_eval, mulVec_mulVec, mul_assoc, (gl_int_to_matrix_R_inv P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have matrix_right_inverse := fun v => k (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (gl_int_to_matrix_R ℝ P), (gl_int_to_matrix_R_inv P).1, one_mulVec] at matrix_right_inverse
  simp only [bound_iterated, k_leq_R_bound]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (matrix_right_inverse x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((matrix_right_inverse v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (gl_int_to_matrix_R ℝ P⁻¹), (gl_int_to_matrix_R_inv P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

end almost_complex_lattice_automorphic.N.special_point_condition
