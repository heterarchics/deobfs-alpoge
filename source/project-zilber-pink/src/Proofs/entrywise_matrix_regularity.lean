import Proofs.orbit_map_structural_axioms
import Proofs.adjoint_lie_algebra_2
import Proofs.analytic_separate_diff

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B

section
variable {X κ ι : Type} (𝓡 : Subalgebra ℂ (X → ℂ))
def matrix_entrywise_polynomial_growth_bound (A : X → Matrix κ κ ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡
def is_polynomial_function_analytic_geometry_and_lie_algebra (v : X → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
variable {𝓡} {A B : X → Matrix κ κ ℂ} {v w : X → κ → ℂ}
theorem matrix_entrywise_polynomial_growth_bound.const (C : Matrix κ κ ℂ) : matrix_entrywise_polynomial_growth_bound 𝓡 fun _ => C := fun i j => 𝓡.algebraMap_mem (C i j)
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.const (C : κ → ℂ) : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun _ => C := fun i => 𝓡.algebraMap_mem (C i)
theorem matrix_entrywise_polynomial_growth_bound.add (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) (k : matrix_entrywise_polynomial_growth_bound 𝓡 B) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => A x + B x := fun i j => add_mem (h i j) (k i j)
theorem matrix_entrywise_polynomial_growth_bound.smul {c : X → ℂ} (k : c ∈ 𝓡) (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => c x • A x := fun i j => mul_mem k (h i j)
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.smul (c : ℂ) (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 v) : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => c • v x := fun i => 𝓡.smul_mem (h i) c
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.neg_2 (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 v) : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => -v x := fun i => neg_mem (h i)
theorem matrix_entrywise_polynomial_growth_bound.transpose_2 (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => (A x)ᵀ := fun i j => h j i
theorem map_finset_sum_matrix [Fintype ι] {f g : ι → X → ℂ} (h : ∀ i, f i ∈ 𝓡) (k : ∀ i, g i ∈ 𝓡) : (fun x => ∑ i, f i x * g i x) ∈ 𝓡 := by
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun i _ => mul_mem (h i) (k i)
  convert this using 1
  ext
  simp
theorem matrix_entrywise_polynomial_growth_bound.mul [Fintype κ] (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) (k : matrix_entrywise_polynomial_growth_bound 𝓡 B) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => A x * B x := fun i j => map_finset_sum_matrix (h i) fun l => k l j
theorem matrix_entrywise_polynomial_growth_bound.map_submodule_by_linear [Fintype κ] (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) (k : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 v) : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => A x *ᵥ v x := fun i => map_finset_sum_matrix (h i) k
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.cluster_set_def [Fintype ι] {c : X → ι → ℂ} (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 c) (ξ : ι → κ → ℂ) : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => ∑ j, c x j • ξ j := fun i => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact map_finset_sum_matrix h fun j => 𝓡.algebraMap_mem (ξ j i)
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.ad {D : data_bundle_almost_complex_lattice_automorphic} {v : X → vec_2 D.n ℂ} (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 v) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => ad D.L ℂ (v x) := fun i j => by
  simp only [almost_complex_lattice_automorphic.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact map_finset_sum_matrix h fun k => 𝓡.algebraMap_mem ((D.L.c k).map (Int.cast : ℤ → ℂ) i j)
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.e2 {D : data_bundle_almost_complex_lattice_automorphic} {v : X → vec_2 D.n ℂ} (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 v) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => D.e2 (v x) := by
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, pow_two]
  exact ((matrix_entrywise_polynomial_growth_bound.const 1).add h.ad).add (matrix_entrywise_polynomial_growth_bound.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) (h.ad.mul h.ad))
end

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype κ]
def analytic_at_subalgebra_matrix_regularity_and_sqrt (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' a b := AnalyticAt.mul a b
  add_mem' a b := AnalyticAt.add a b
  algebraMap_mem' _ := analyticAt_const
theorem analytic_at_iff_subalgebra_membership {x : E} {v : E → κ → ℂ} : is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt x) v ↔ AnalyticAt ℂ v x := (analyticAt_pi_iff (f := fun i w => v w i)).symm
theorem matrix_entrywise_polynomial_growth_bound.analytic {x : E} {A : E → κ → κ → ℂ} (h : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt x) A) : AnalyticAt ℂ A x :=
  (analyticAt_pi_iff (f := fun i w => A w i)).2 fun i => analytic_at_iff_subalgebra_membership.1 (h i)
theorem finite_dimensional_join {Φ : E → F} {ψ : ℂ → F} {x V : E} {c : F} (a : DifferentiableAt ℂ Φ x) (b : DifferentiableAt ℂ ψ 0)
    (e : ∀ t : ℂ, Φ (x + t • V) = c + t • ψ t) : fderiv ℂ Φ x V = ψ 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • V) V 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add x
  have h2 : HasDerivAt (fun t : ℂ => c + t • ψ t) (ψ 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_smul b.hasDerivAt).const_add c
  rw [← funext e] at h2
  exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h2
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A E X : Matrix κ κ ℂ} {c : ℂ} {v : κ → ℂ}
def mod_p_map (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (I • A - A ^ 2)
def pos_sqrt_matrix (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := -((2 : ℂ)⁻¹ • (I • A + A ^ 2))
theorem neg_sqrt_mul_eigen_neg_one (h : X * A = -I • X) : X * mod_p_map A = X ∧ X * pos_sqrt_matrix A = 0 := by
  have := I_mul_I
  simp only [mod_p_map, pos_sqrt_matrix, mul_neg, mul_smul_comm, mul_sub, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  constructor <;> match_scalars <;> grind
theorem pos_sqrt_mul_eigen_one (h : X * A = I • X) : X * pos_sqrt_matrix A = X := by
  have := I_mul_I
  simp only [pos_sqrt_matrix, mul_neg, mul_smul_comm, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  match_scalars
  grind
theorem pos_sqrt_vec_eigen_one (h : A *ᵥ v = I • v) : pos_sqrt_matrix A *ᵥ v = v := by
  have := I_mul_I
  simp only [pos_sqrt_matrix, neg_mulVec, smul_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul]
  match_scalars
  grind
theorem neg_sqrt_vec_ker (h : A *ᵥ v = 0) : mod_p_map A *ᵥ v = 0 := by
  simp only [mod_p_map, smul_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_self]
theorem neg_sqrt_intertwines (h : A * X = X * E) : mod_p_map A * X = X * mod_p_map E := by
  simp only [mod_p_map, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, pow_two, mul_assoc, h]
  rw [← mul_assoc A, h, mul_assoc]
theorem f_subadditivity_property (A : Matrix κ κ ℂ) : I • (pos_sqrt_matrix A - mod_p_map A) = A := by
  have := I_mul_I
  rw [pos_sqrt_matrix, mod_p_map]
  match_scalars <;> grind
variable (h : A ^ 3 = -A)
include h
theorem rat_matrix_det_mul : mod_p_map A * A = -I • mod_p_map A := by
  have := I_mul_I
  rw [mod_p_map, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem times_matrix_equals_i_times : pos_sqrt_matrix A * A = I • pos_sqrt_matrix A := by
  have := I_mul_I
  rw [pos_sqrt_matrix, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem conjugate_matrix_is_idempotent : mod_p_map A * mod_p_map A = mod_p_map A := (neg_sqrt_mul_eigen_neg_one (rat_matrix_det_mul h)).1
theorem map_complement (e : X * A = c • X) (hc : c * c = -4) : X = 0 := by
  have := congrArg (X * ·) h
  simp only [pow_three', ← mul_assoc, e, smul_mul_assoc, smul_smul, mul_neg] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem eigenvector_zero_when_eigenvalue_squared_neg_four (e : A *ᵥ v = c • v) (hc : c * c = -4) : v = 0 := by
  have := congrArg (· *ᵥ v) h
  simp only [pow_three', ← mulVec_mulVec, e, mulVec_smul, smul_smul, neg_mulVec] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem conjugate_eigenvector_eigenvalue_neg_I (e : mod_p_map A *ᵥ v = v) : A *ᵥ v = -I • v := by
  rw [← e, mulVec_mulVec, ← neg_sqrt_intertwines rfl, rat_matrix_det_mul h, smul_mulVec]
omit h
theorem commutator_idempotent_decomposition {rational_pauli_element eval_linear_map lie_algebra_data cubic_rational_function_identity C : Matrix κ κ ℂ} (h1 : eval_linear_map * cubic_rational_function_identity = eval_linear_map) (h2 : cubic_rational_function_identity * eval_linear_map = cubic_rational_function_identity) (h3 : lie_algebra_data * rational_pauli_element = rational_pauli_element) (h4 : rational_pauli_element * lie_algebra_data = lie_algebra_data)
    (a : cubic_rational_function_identity * lie_algebra_data = 0) (b : lie_algebra_data * lie_algebra_data = lie_algebra_data) (c : cubic_rational_function_identity * cubic_rational_function_identity = cubic_rational_function_identity)
    (e : C = (lie_algebra_data - cubic_rational_function_identity) * (rational_pauli_element - eval_linear_map) - (rational_pauli_element - eval_linear_map) * (lie_algebra_data - cubic_rational_function_identity) - (rational_pauli_element - eval_linear_map) + (lie_algebra_data - cubic_rational_function_identity)) :
    (lie_algebra_data - cubic_rational_function_identity) * C - C * (lie_algebra_data - cubic_rational_function_identity) = C + C := by
  have e1 : cubic_rational_function_identity * rational_pauli_element = 0 := by rw [← h3, ← mul_assoc, a, zero_mul]
  have e2 : eval_linear_map * lie_algebra_data = 0 := by rw [← h1, mul_assoc, a, mul_zero]
  obtain rfl : C = rational_pauli_element * cubic_rational_function_identity - lie_algebra_data * eval_linear_map := by
    simp only [e, mul_sub, sub_mul, h1, h2, h3, h4, e1, e2]
    abel
  linear_combination (norm := noncomm_ring) h3 * cubic_rational_function_identity - b * eval_linear_map - e1 * cubic_rational_function_identity + a * eval_linear_map - rational_pauli_element * a + lie_algebra_data * e2 + rational_pauli_element * c - lie_algebra_data * h1
theorem left_cancel_invertible_matrix (u : A.det ≠ 0) (e : A * X = A * E) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_left_cancel e
theorem right_cancel_invertible_matrix (u : A.det ≠ 0) (e : X * A = E * A) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_right_cancel e
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {a b : vec_2 D.n ℂ}
theorem two_I_squared_is_neg_four : 2 * I * (2 * I) = -4 ∧ -2 * I * (-2 * I) = -4 := by have := I_mul_I; grind
theorem ad_L_injective_char_zero {R : Type} [Field R] [CharZero R] : Function.Injective (ad D.L R) :=
  (injective_iff_map_eq_zero (ad_linear_map_simultaneous_diagonalization_lie D.L R)).2 fun _ => ad_trivial_kernel D.mem
theorem ad_self_zero {R : Type} [Field R] [CharZero R] (x : vec_2 D.n R) : ad D.L R x *ᵥ x = 0 :=
  ad_trivial_kernel D.mem (by rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_self])
theorem ad_L_conjugate_transpose_relation (a : vec_2 D.n ℂ) : (mod_p_map (ad D.L ℂ a))ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * pos_sqrt_matrix (ad D.L ℂ a) := by
  have t : (ad D.L ℂ a)ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * -ad D.L ℂ a := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (ad_antisymmetry_simultaneous_diagonalization_lie a)
  rw [show (mod_p_map (ad D.L ℂ a))ᵀ = mod_p_map (ad D.L ℂ a)ᵀ by simp only [mod_p_map, transpose_smul, transpose_sub, transpose_pow], neg_sqrt_intertwines t,
    mod_p_map, pos_sqrt_matrix, neg_sq]
  congr 1
  module

theorem to_module_map (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h1 : mod_p_map (ad D.L ℂ a) * mod_p_map (ad D.L ℂ b) = mod_p_map (ad D.L ℂ a))
    (h2 : mod_p_map (ad D.L ℂ b) * mod_p_map (ad D.L ℂ a) = mod_p_map (ad D.L ℂ b)) : ad D.L ℂ b *ᵥ (b - a) = I • (b - a) := by
  have t : ∀ {a b}, mod_p_map (ad D.L ℂ a) * mod_p_map (ad D.L ℂ b) = mod_p_map (ad D.L ℂ a) → pos_sqrt_matrix (ad D.L ℂ b) * pos_sqrt_matrix (ad D.L ℂ a) = pos_sqrt_matrix (ad D.L ℂ a) :=
    fun h => left_cancel_invertible_matrix (M_nonsingular D.mem) (by rw [← mul_assoc, ← ad_L_conjugate_transpose_relation, mul_assoc, ← ad_L_conjugate_transpose_relation, ← mul_assoc, ← transpose_mul, h])
  have := I_mul_I
  refine sub_eq_zero.1 (eigenvector_zero_when_eigenvalue_squared_neg_four hb (ad_L_injective_char_zero ?_) two_I_squared_is_neg_four.1)
  have e := commutator_idempotent_decomposition h1 h2 (t h1) (t h2) (neg_sqrt_mul_eigen_neg_one (rat_matrix_det_mul hb)).2 (pos_sqrt_mul_eigen_one (times_matrix_equals_i_times hb)) (conjugate_matrix_is_idempotent hb)
    (C := ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a))) (by
      rw [ad_eq_linear_map (_ - _), map_sub, map_smul, ← ad_eq_linear_map (_ *ᵥ _), ad_antisymmetry_lie_algebra_adjoint_properties, ad_eq_linear_map (_ - _), map_sub, ← ad_eq_linear_map, ← ad_eq_linear_map]
      have idempotent_commutes_with_a := f_subadditivity_property (ad D.L ℂ a)
      have prime_bound := f_subadditivity_property (ad D.L ℂ b)
      generalize pos_sqrt_matrix (ad D.L ℂ a) - mod_p_map (ad D.L ℂ a) = S at *
      generalize pos_sqrt_matrix (ad D.L ℂ b) - mod_p_map (ad D.L ℂ b) = T at *
      rw [← idempotent_commutes_with_a, ← prime_bound]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      match_scalars <;> grind)
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, ad_eq_linear_map (_ • _), map_smul, ← ad_eq_linear_map]
  generalize ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a)) = C at *
  rw [← f_subadditivity_property (ad D.L ℂ b), smul_mul_assoc, mul_smul_comm, ← smul_sub, e]
  module

theorem ad_L_b_projector_sandwich_identity (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : mod_p_map (ad D.L ℂ b) *ᵥ a = 0) :
    mod_p_map (ad D.L ℂ b) * ad D.L ℂ a * mod_p_map (ad D.L ℂ b) = mod_p_map (ad D.L ℂ b) * ad D.L ℂ a := by
  rw [mod_p_map, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec] at h
  have e := congrArg (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) h
  rw [map_smul, ← ad_eq_linear_map, ← ad_eq_linear_map, ad_antisymmetry_lie_algebra_adjoint_properties b (_ *ᵥ _)] at e
  have k := map_complement hb (X := mod_p_map (ad D.L ℂ b) * ad D.L ℂ (ad D.L ℂ b *ᵥ a)) (by
    rw [mul_assoc, eq_sub_of_add_eq' (add_eq_of_eq_sub e), mul_sub, ← mul_assoc, rat_matrix_det_mul hb, smul_mul_assoc, mul_smul_comm]
    module) two_I_squared_is_neg_four.2
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, rat_matrix_det_mul hb, smul_mul_assoc] at k
  exact (neg_sqrt_mul_eigen_neg_one k.symm).1

theorem ad_L_a_times_conj_ad_L_b_zero (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : mod_p_map (ad D.L ℂ b) *ᵥ a = a) : ad D.L ℂ a * mod_p_map (ad D.L ℂ b) = 0 := by
  have e := congrArg (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (conjugate_eigenvector_eigenvalue_neg_I hb h)
  rw [map_smul, ← ad_eq_linear_map, ← ad_eq_linear_map, ad_antisymmetry_lie_algebra_adjoint_properties] at e
  refine matrix_bilinear_form_injective fun _ v => congrArg _ ((eigenvector_zero_when_eigenvalue_squared_neg_four hb ?_ two_I_squared_is_neg_four.2).trans (zero_mulVec v).symm)
  rw [mulVec_mulVec, ← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, ← neg_sqrt_intertwines rfl, rat_matrix_det_mul hb, smul_mul_assoc,
    mul_smul_comm, add_mulVec, smul_mulVec]
  module

theorem ad_map_eq (y : vec_2 D.n ℝ) : D.embed_right_real y = (ad D.L ℝ y).map ofReal := by
  ext p q
  simp only [embed_right_real, unit_conjugate, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast]
theorem x_in_eigenspace {y : vec_2 D.n ℝ} (h : y ∈ D.X) : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
theorem uniform_ball {y : vec_2 D.n ℝ} (h : y ∈ D.X) : ad D.L ℂ (unit_conjugate y) ^ 3 = -ad D.L ℂ (unit_conjugate y) := by
  have := congrArg ofRealHom.mapMatrix (x_in_eigenspace h).1
  rw [map_pow, map_neg] at this
  exact (congrArg (fun A => A ^ 3 = -A) (ad_map_eq y)).mpr this

section
variable {R : Type} [CommRing R] {g g' : sq_matrix D.n R}
theorem one_is_in_domain : is_good_transform D (1 : sq_matrix D.n R) := ⟨by simp, fun x => by simp⟩
theorem unit_product (h : is_good_transform D g) (k : is_good_transform D g') : is_good_transform D (g * g') := ⟨by rw [det_mul]; exact h.1.mul k.1, fun x => by
  rw [mul_assoc, k.2, ← mul_assoc, h.2, mulVec_mulVec, mul_assoc]⟩
theorem stability_inverse (h : is_good_transform D g) (i : g * g' = 1) : is_good_transform D g' := ⟨isUnit_det_of_left_inverse i, fun x => by
  have := h.2 (g' *ᵥ x)
  rw [mulVec_mulVec, i, one_mulVec] at this
  rw [← mul_one (g' * _), ← i, ← mul_assoc, mul_assoc g', ← this, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]⟩
theorem unit_conjugates_form (h : is_good_transform D g) : gᵀ * transpose_relation D.L R * g = transpose_relation D.L R := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, ← mul_one (_ * ad _ _ (g *ᵥ v)),
    ← mul_nonsing_inv g h.1, ← mul_assoc, mul_assoc _ _ g, ← h.2, ← mul_assoc, ← h.2, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, nonsing_inv_mul g h.1, one_mul]
end

theorem unit_one_diagonal {x : vec_2 D.n ℝ} (h : x ∈ D.X) : is_fixed_point_condition D 1 x x := ⟨h, by simp⟩

theorem lift_frame_iff {y₀ y₁ : vec_2 D.n ℝ} (h₀ : y₀ ∈ D.X) (h₁ : y₁ ∈ D.X) {k : sq_matrix D.n ℂ} (u : is_good_transform D k)
    (d : (D.pm y₁ * k * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)).det ≠ 0) (e : D.pm y₁ *ᵥ k *ᵥ unit_conjugate y₀ = 0) :
    is_fixed_point_condition D k y₀ y₁ := by
  have f : D.pm y₁ * _ * D.pm y₁ = D.pm y₁ * _ := ad_L_b_projector_sandwich_identity (uniform_ball h₁) e
  have q : _ = k * D.pm y₀ := neg_sqrt_intertwines (u.2 (unit_conjugate y₀)).symm
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := conjugate_matrix_is_idempotent (uniform_ball h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := conjugate_matrix_is_idempotent (uniform_ball h₁)
  have g1 : D.pm y₁ * mod_p_map (ad D.L ℂ (k *ᵥ unit_conjugate y₀)) * D.pm y₁ = D.pm y₁ * mod_p_map (ad D.L ℂ (k *ᵥ unit_conjugate y₀)) := by
    generalize ad D.L ℂ (k *ᵥ unit_conjugate y₀) = A at *
    have : D.pm y₁ * (A * A) * D.pm y₁ = D.pm y₁ * (A * A) := by
      linear_combination (norm := noncomm_ring) D.pm y₁ * A * f + f * A - f * A * D.pm y₁
    simp only [mod_p_map, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, pow_two, f, this]
  have i := mul_nonsing_inv k u.1
  suffices mod_p_map (ad D.L ℂ (k *ᵥ unit_conjugate y₀)) * D.pm y₁ = mod_p_map (ad D.L ℂ (k *ᵥ unit_conjugate y₀)) ∧
      D.pm y₁ * mod_p_map (ad D.L ℂ (k *ᵥ unit_conjugate y₀)) = D.pm y₁ from ⟨h₁, pos_sqrt_vec_eigen_one (to_module_map (uniform_ball h₁) this.1 this.2)⟩
  generalize mod_p_map (ad D.L ℂ (k *ᵥ unit_conjugate y₀)) = Q at *
  generalize D.pm y₀ = P₀ at *
  generalize D.pm y₁ = P₁ at *
  generalize k⁻¹ = k' at *
  have q' : Q = k * P₀ * k' := by rw [← q, mul_assoc, i, mul_one]
  have r : P₀ * k' * P₁ = P₀ * k' := left_cancel_invertible_matrix d (by
    linear_combination (norm := noncomm_ring) g1 - P₁ * q' * (P₁ - 1) + (P₁ * k - (1 - P₁)) * s₀ * k' * (P₁ - 1))
  have r' : Q * P₁ = Q := by rw [q', mul_assoc k, mul_assoc k, r]
  refine ⟨r', right_cancel_invertible_matrix d ?_⟩
  linear_combination (norm := noncomm_ring) P₁ * r' * (k * P₀ - (1 - P₀)) + P₁ * q * P₀ + P₁ * k * s₀
    - s₁ * (k * P₀ - (1 - P₀))

end almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt
