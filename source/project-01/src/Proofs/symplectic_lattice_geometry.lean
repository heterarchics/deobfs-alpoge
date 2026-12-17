import Proofs.symplectic_intertwining
import Proofs.galois_alg_closure_lift
import Proofs.integer_matrix_bounds
import Proofs.symplectic_mobius_action
import Proofs.teichmuller_polarization
import Proofs.hermitian_embedding_inject
import Proofs.matrix_theta_equivalence
set_option autoImplicit false
noncomputable section
namespace theta_abelian_variety_heights.P.lattice_symplectic_injectivity
open Matrix vanishing_ideal_cone_geometry ring_automorphism_lifting.K generic_point_structure complex_torus_lattice.P.polarization_and_intertwining_lift
open complex_torus_lattice (integer_matrix_cocycle int_matrix_cast_mul int_matrix_cast_add)
open matrix_quadratic_form_bounds (fin_g_coproduct symm_implies tau_matrix neg_j_times_tau)
open galois_stabilizer_arithmetic (algebraic_closure_Q_galois_stabilizer_arithmetic)
variable {h : ℕ} {W : matrix_quadratic_form_bounds.valuation_ring_structure h}

theorem equal_quotient_implies_diff_in_lattice {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε θ c} (ex_mem_degree_sum : noetherian_condition e W c ε θ) {a b : pair_of_rational_vectors (Fin h)} (q : theta_term_vanishing_ideal_cone_geometry 4 ε θ a = theta_term_vanishing_ideal_cone_geometry 4 ε θ b) :
    a - b ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) := by
  have v : ∀ a, ring_automorphism_lifting.K.to_int_finsupp 4 W (replace_form a) = c • (e ∘ theta_term_vanishing_ideal_cone_geometry 4 ε θ a) := fun a => by
    rw [← group_action_lifting.T.polarization_lattice_membership.evaluation_identity_theta_term]
    funext i
    simp only [theta_term_vanishing_ideal_cone_geometry, ex_mem_degree_sum.coefficient_true_branch, ← ex_mem_degree_sum.ex, map_mul, Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  obtain ⟨l, hl⟩ := group_action_lifting.T.polarization_lattice_membership.inj ex_mem_degree_sum.sg (a := replace_form a) (a' := replace_form b) (c := 1) (by rw [one_smul, v, v, q])
  refine integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, ?_⟩
  rw [← add_sub_cancel_left (replace_form b) (lattice_span l), ← hl]
  ext <;> simp [replace_form]

theorem divisor_preserves_lattice_membership_lattice_symplectic_injectivity {N N' : ℕ} (d : N ∣ N') {a : pair_of_rational_vectors (Fin h)} (ha : N • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h)) : N' • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) := by
  obtain ⟨m, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha m

theorem lift_to_over_mk {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε θ c} (ex_mem_degree_sum : noetherian_condition e W c ε θ) (k : IntermediateField ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)
    (H : ∀ (s : algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[k] algebraic_closure_Q_galois_stabilizer_arithmetic) (N : ℕ), N ≠ 0 → ∃ U, group_action_lifting.commutes_with_family ε θ s (32 * N) U ∧
      ∀ a, N • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) → s ∘ theta_term_vanishing_ideal_cone_geometry 4 ε θ a = theta_term_vanishing_ideal_cone_geometry 4 ε θ (U a)) : complex_torus_lattice.Over (k.map e.toRatAlgHom) W := by
  refine ⟨ex_mem_degree_sum.sg, fun σ hσ => ?_⟩
  choose! U hU using H (complex_torus_lattice.P.approximation_data_structure_inner_product_convergence.g e (k := k.map e.toRatAlgHom) (fun x => ⟨x, x.2, rfl⟩)
    ⟨σ, (mem_fixingSubgroup_iff (RingAut ℂ)).2 hσ⟩)
  have d : ∀ N : ℕ, N ∣ 32 * N := fun N => dvd_mul_left N 32
  obtain ⟨u, mk, -⟩ := log_val_sum_bound ex_mem_degree_sum (σ := σ) (fun x => complex_torus_lattice.P.approximation_data_structure_inner_product_convergence.lift_ring_aut_commutes_with_embedding e σ x) U
    (fun N n => ⟨(hU N n).1.1, fun a ha => ⟨((hU N n).1.2 a (divisor_preserves_lattice_membership_lattice_symplectic_injectivity (d N) ha)).1,
      fun b hb => ((hU N n).1.2 a (divisor_preserves_lattice_membership_lattice_symplectic_injectivity (d N) ha)).2 b (divisor_preserves_lattice_membership_lattice_symplectic_injectivity (d N) hb)⟩⟩)
    fun N N' n' exponent_phase a ha => equal_quotient_implies_diff_in_lattice ex_mem_degree_sum (((hU N (ne_zero_of_dvd_ne_zero n' exponent_phase)).2 a ha).symm.trans ((hU N' n').2 a (divisor_preserves_lattice_membership_lattice_symplectic_injectivity exponent_phase ha)))
  refine ⟨W, u, 1, mk, ?_⟩
  have o : matrix_quadratic_form_bounds.int_to_rat_matrix (1 : matrix_quadratic_form_bounds.multiplicative_submultiplicative h).1 = 1 := by
    ext i l
    simp [matrix_quadratic_form_bounds.int_to_rat_matrix, one_apply]
  rw [(matrix_quadratic_form_bounds.helper_lemma h).1, o]
  exact ((matrix_quadratic_form_bounds.helper_lemma h).2.2.1 W).1

def approximation_from_matrix_structure_homogeneous_approximation_4 (y : fin_g_coproduct h → ℝ) : V (Fin h) := (-(y ∘ .inr), y ∘ .inl)
theorem split_real_vector_surjective (a : V (Fin h)) : ∃ y, approximation_from_matrix_structure_homogeneous_approximation_4 y = a := ⟨Sum.elim a.2 (-a.1), by ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4]⟩
theorem matrix_action_on_split_vector (W : matrix_quadratic_form_bounds.valuation_ring_structure h) (y : fin_g_coproduct h → ℝ) : affine_transform W (approximation_from_matrix_structure_homogeneous_approximation_4 y) = tau_matrix W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [affine_transform, approximation_from_matrix_structure_homogeneous_approximation_4, tau_matrix, ring_automorphism_lifting.K.cast_to_complex, mulVec, dotProduct, one_apply, add_comm]
theorem sym_via_split_vectors (x y : fin_g_coproduct h → ℝ) : sym (approximation_from_matrix_structure_homogeneous_approximation_4 x) (approximation_from_matrix_structure_homogeneous_approximation_4 y) = x ⬝ᵥ integer_matrix_cocycle ℝ (-J (Fin h) ℤ) *ᵥ y := by
  simp [sym, approximation_from_matrix_structure_homogeneous_approximation_4, J, dotProduct, mulVec, one_apply, add_comm]
theorem matrix_injective_on_positive_cone (s : W ∈ symm_implies h) : Function.Injective fun x : fin_g_coproduct h → ℝ => tau_matrix W *ᵥ fun i => (x i : ℂ) := fun x y e => by
  have := group_action_lifting.T.injective_embedding s ((matrix_action_on_split_vector W x).trans (e.trans (matrix_action_on_split_vector W y).symm))
  ext (i | i)
  exacts [congrFun (congrArg Prod.snd this) i, neg_injective (congrFun (congrArg Prod.fst this) i)]
theorem matrix_inverse_identity_lattice_symplectic_injectivity : tau_matrix W * (fromRows 1 0 : Matrix (fin_g_coproduct h) (Fin h) ℝ).map Complex.ofReal = 1 := by
  ext i l
  simp [tau_matrix, mul_apply, one_apply, apply_ite Complex.ofReal]

def matrix_to_nested_list (b : matrix_quadratic_form_bounds.real_matrix h ℤ) : pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin h) := co.toLinearMap ∘ₗ (integer_matrix_cocycle ℚ b).mulVecLin ∘ₗ co.symm.toLinearMap
theorem integral_linear_map_evaluates_correctly (b : matrix_quadratic_form_bounds.real_matrix h ℤ) (y : fin_g_coproduct h → ℚ) : matrix_to_nested_list b (co y) = co (integer_matrix_cocycle ℚ b *ᵥ y) := by simp [matrix_to_nested_list]
def integral_linear_map_additive_hom : matrix_quadratic_form_bounds.real_matrix h ℤ →+ (pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin h)) := .mk' matrix_to_nested_list fun a b => LinearMap.ext fun v => by
  obtain ⟨y, rfl⟩ := co.surjective v
  rw [LinearMap.add_apply, integral_linear_map_evaluates_correctly, integral_linear_map_evaluates_correctly, integral_linear_map_evaluates_correctly, int_matrix_cast_add, add_mulVec, map_add]
theorem preserves_lattice (b : matrix_quadratic_form_bounds.real_matrix h ℤ) : ∀ l ∈ growth_condition_transcendence_degree_bounds_6 (Fin h), matrix_to_nested_list b l ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) := fun l m => by
  obtain ⟨y, rfl⟩ := co.surjective l
  obtain ⟨z, rfl⟩ := co_mem_lattice_iff_int.1 m
  rw [integral_linear_map_evaluates_correctly]
  exact co_mem_lattice_iff_int.2 ⟨b *ᵥ z, by ext i; simp [mulVec, dotProduct]⟩
theorem lattice_preserving_maps_are_realized (y : pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin h)) (hy : ∀ l ∈ growth_condition_transcendence_degree_bounds_6 (Fin h), y l ∈ growth_condition_transcendence_degree_bounds_6 (Fin h)) : ∃ a, matrix_to_nested_list a = y := by
  choose m hm using fun k : fin_g_coproduct h => co_mem_lattice_iff_int.1 (show co (co.symm (y (co (Pi.single k 1)))) ∈ _ by
    rw [co.apply_symm_apply]
    exact hy _ (co_mem_lattice_iff_int.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
  refine ⟨(of m)ᵀ, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := co.surjective v
  have : integer_matrix_cocycle ℚ (of m)ᵀ = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ y ∘ₗ co.toLinearMap) := by
    ext i k
    simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
  rw [integral_linear_map_evaluates_correctly, this, LinearMap.toMatrix'_mulVec]
  exact co.apply_symm_apply _
theorem independent_family_Z (s : W ∈ symm_implies h) {a : matrix_quadratic_form_bounds.real_matrix h ℤ} (l : matrix_equivalence_via_linear_map W W (matrix_to_nested_list a)) : integer_matrix_cocycle ℝ a * -matrix_quadratic_form_bounds.cast_to_complex W = -matrix_quadratic_form_bounds.cast_to_complex W * integer_matrix_cocycle ℝ a := by
  obtain ⟨N, hN⟩ := l
  exact linear_map_preserves_reduction s (mul_toC_eq_negI_smul s) (matrix_injective_on_positive_cone s) (N := N) (D := 1) fun x => by rw [one_smul, ← complex_embedding_polarization_and_intertwining_lift, ← complex_embedding_polarization_and_intertwining_lift, ← integral_linear_map_evaluates_correctly, hN]

theorem quadratic_form_identity_with_commutation (s : W ∈ symm_implies h) {b : matrix_quadratic_form_bounds.real_matrix h ℤ} (c : integer_matrix_cocycle ℝ b * -matrix_quadratic_form_bounds.cast_to_complex W = -matrix_quadratic_form_bounds.cast_to_complex W * integer_matrix_cocycle ℝ b) :
    (integer_matrix_cocycle ℝ b)ᵀ * neg_j_times_tau W * integer_matrix_cocycle ℝ b = neg_j_times_tau W * integer_matrix_cocycle ℝ (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)) := by
  have o : -J (Fin h) ℤ * J (Fin h) ℤ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  rw [← complex_torus_lattice.P.full_hypotheses.tau_matrix_decomposition s, Matrix.mul_assoc (-matrix_quadratic_form_bounds.cast_to_complex W)ᵀ, ← int_matrix_cast_mul, ← Matrix.mul_assoc (-J (Fin h) ℤ), o, Matrix.one_mul,
    int_matrix_cast_mul, int_matrix_cast_mul, ← Matrix.mul_assoc (integer_matrix_cocycle ℝ b)ᵀ, ← transpose_mul, ← c, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem bounded_cover_monotone (s : W ∈ symm_implies h) {b : matrix_quadratic_form_bounds.real_matrix h ℤ} {N : matrix_quadratic_form_bounds.valuation_ring_structure h} {C : ℝ} (c : integer_matrix_cocycle ℝ b * -matrix_quadratic_form_bounds.cast_to_complex W = -matrix_quadratic_form_bounds.cast_to_complex W * integer_matrix_cocycle ℝ b)
    (hN : ∀ x : fin_g_coproduct h → ℝ, (tau_matrix W *ᵥ fun i => ((integer_matrix_cocycle ℝ b *ᵥ x) i : ℂ)) = N *ᵥ tau_matrix W *ᵥ fun i => (x i : ℂ))
    (hq : ∀ x, (integer_matrix_cocycle ℝ b *ᵥ x) ⬝ᵥ neg_j_times_tau W *ᵥ (integer_matrix_cocycle ℝ b *ᵥ x) ≤ C * (x ⬝ᵥ neg_j_times_tau W *ᵥ x)) :
    (∀ a, affine_transform W (replace_form (matrix_to_nested_list b a)) = N *ᵥ affine_transform W (replace_form a)) ∧ ∀ a a' v v', affine_transform W a' = Complex.I • affine_transform W a →
      affine_transform W v = N *ᵥ affine_transform W a → affine_transform W v' = N *ᵥ affine_transform W a' → sym v' v ≤ C * sym a' a := by
  refine ⟨fun a => ?_, fun a a' v v' e1 e2 phi_preserves_sum_condition => ?_⟩
  · obtain ⟨y, rfl⟩ := co.surjective a
    rw [integral_linear_map_evaluates_correctly, complex_embedding_polarization_and_intertwining_lift, complex_embedding_polarization_and_intertwining_lift]
    have := hN fun i => (y i : ℝ)
    simp only [Complex.ofReal_ratCast] at this
    rw [← this]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  obtain ⟨x, rfl⟩ := split_real_vector_surjective a
  obtain ⟨x', rfl⟩ := split_real_vector_surjective a'
  obtain ⟨w, rfl⟩ := split_real_vector_surjective v
  obtain ⟨w', rfl⟩ := split_real_vector_surjective v'
  rw [matrix_action_on_split_vector, matrix_action_on_split_vector] at e1 e2 phi_preserves_sum_condition
  obtain rfl : x' = (-matrix_quadratic_form_bounds.cast_to_complex W) *ᵥ x := matrix_injective_on_positive_cone s (e1.trans (by
    rw [← smul_mulVec, ← mul_toC_eq_negI_smul s, ← mulVec_mulVec]
    refine congrArg (tau_matrix W *ᵥ ·) (funext fun i => ?_)
    generalize -matrix_quadratic_form_bounds.cast_to_complex W = j
    simp [mulVec, dotProduct]))
  obtain rfl : w = integer_matrix_cocycle ℝ b *ᵥ x := matrix_injective_on_positive_cone s (e2.trans (hN x).symm)
  obtain rfl : w' = integer_matrix_cocycle ℝ b *ᵥ (-matrix_quadratic_form_bounds.cast_to_complex W) *ᵥ x := matrix_injective_on_positive_cone s (phi_preserves_sum_condition.trans (hN _).symm)
  have q : ∀ z, sym (approximation_from_matrix_structure_homogeneous_approximation_4 ((-matrix_quadratic_form_bounds.cast_to_complex W) *ᵥ z)) (approximation_from_matrix_structure_homogeneous_approximation_4 z) = z ⬝ᵥ neg_j_times_tau W *ᵥ z := fun z => by
    rw [sym_via_split_vectors, ← complex_torus_lattice.P.full_hypotheses.tau_matrix_decomposition s, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  rw [mulVec_mulVec, c, ← mulVec_mulVec, q, q]
  exact hq x

end theta_abelian_variety_heights.P.lattice_symplectic_injectivity
