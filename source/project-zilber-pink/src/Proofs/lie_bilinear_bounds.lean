import Proofs.centralizer_embedding
import Proofs.exp_local_factorization
import Proofs.integer_approximation_bound
import Proofs.integer_matrix_embedding

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity Submodule
open galois_descent_framework.adjoint_action_invariant_subspace (is_idempotent_adjoint_compatible y0_in_X_adjoint_action_invariant_subspace valuation_comap_le standard_derivative_on_ratfunc)
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure height_growth_structure compatible_subring_structure)
open N.A (quasi_parallelogram_law cartan_involution_structure quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist twisted_bilinear_form_eval)
open NormedSpace (exp)
open scoped N.special_point_condition
variable {n W : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℝ} {T T' : ℝ}
theorem bilinear_form_definable {R M N P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) {s : Set M} {t : Set N} {V : Submodule R P} (h : ∀ a ∈ s, ∀ b ∈ t, f a b ∈ V) :
    ∀ a ∈ span R s, ∀ b ∈ span R t, f a b ∈ V := fun _ p b q =>
  (span_le (p := V.comap (f.flip b))).2 (fun a p => (span_le (p := V.comap (f a))).2 (h a p) q) p
def commutator_x (D : data_bundle_almost_complex_lattice_automorphic) (R : Type) [CommRing R] : vec_2 D.n R →ₗ[R] vec_2 D.n R →ₗ[R] vec_2 D.n R := toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L R
def bounded_by_s_class (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℝ) (T : ℝ) : Set (vec_2 D.n ℝ) := {v | v ∈ int_lattice_subgroup D.n ∧ 𝐐[D, x] v v ≤ T}
def base_change_data (n W : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := D.n ≤ n ∧ irreducibility_and_nonzero D ∧ |(transpose_relation D.L ℤ).det| ≤ W ∧ 2 ≤ W
theorem sublevel_set_monotone_in_bound (l : T ≤ T') : bounded_by_s_class D x T ⊆ bounded_by_s_class D x T' := fun _ a => ⟨a.1, a.2.trans l⟩
theorem base_change_data.mono (o : base_change_data n W D) {W' : ℕ} (l : W ≤ W') : base_change_data n W' D := ⟨o.1, o.2.1, o.2.2.1.trans (Nat.cast_le.2 l), o.2.2.2.trans l⟩
theorem base_change_data.iterate_R_ge_two (o : base_change_data n W D) : (2 : ℝ) ≤ W := by exact_mod_cast o.2.2.2
theorem sc_from_ack {a b : vec_2 D.n ℝ} (q : ⁅a, b⁆ = 0) : ⁅b, a⁆ = 0 := by rw [← lie_skew, q, neg_zero]
theorem quadratic_form_on_kernel_of_adjoint {u v : vec_2 D.n ℝ} (e : ⁅x, v⁆ = 0) : 𝐐[D, x] u v = -iterate_f_bound D u v := by
  rw [cartan_involution_structure.twisted_bilinear_form_eval, (D_satisfies_property_2 D).coefficient_true_branch, e, lie_zero, smul_zero, add_zero]
theorem perturbed_point (l : D.n ≤ n) (t : 2 ≤ T) (m : x ∈ D.X) (h : x ∈ span ℝ (bounded_by_s_class D x T)) {Z : ℕ} (z : T ^ n ≤ Z) : section_data D Z x :=
  ⟨m, fun a a0 => not_lt.1 fun s => by
  have C := matrix_entry_bound_conjTranspose m
  have a1 : int_to_real_matrix_map a ≠ 0 := fun e => a0 (int_cast_injective_main_reduction_assembly (e.trans (map_zero (int_to_real_addMonoidHom _)).symm))
  have e0 := C.p_inv_positive a1
  replace s : T ^ n * 𝐐[D, x] (int_to_real_matrix_map a) (int_to_real_matrix_map a) < 1 := (mul_le_mul_of_nonneg_right z e0.le).trans_lt (twisted_bilinear_form_eval x _ _ ▸ s)
  let V := fun k : ℕ => span ℝ (bounded_by_s_class D x (T ^ k * 𝐐[D, x] (int_to_real_matrix_map a) (int_to_real_matrix_map a)))
  have monomial_to_poly : Monotone V := fun i j l => span_mono (sublevel_set_monotone_in_bound (mul_le_mul_of_nonneg_right (computable_pred_nat_le_computable_function_closure_5 t l) e0.le))
  have a2 : int_to_real_matrix_map a ∈ V 0 := subset_span ⟨int_cast_mem_lattice a, by simp⟩
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ : ∃ k < n, V (k + 1) ≤ V k := by
    by_contra! c
    have : ∀ k ≤ n, k < Module.finrank ℝ (V k) := fun k l => by
      induction k with
      | zero => exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, a2⟩, fun e => a1 (congrArg Subtype.val e)⟩
      | succ k i => exact Nat.lt_of_le_of_lt (i (by omega)) (finrank_lt_finrank_of_lt (lt_of_le_not_ge (monomial_to_poly k.le_succ) (c k l)))
    have := (this n le_rfl).trans_le (finrank_le _)
    rw [Module.finrank_fin_fun] at this
    omega
  have st : ∀ u ∈ V k, ⁅x, u⁆ ∈ V k := bilinear_form_definable (commutator_x D ℝ) (fun b p u q => matrix_left_inverse (subset_span ⟨lattice_closed_under_bracket p.1 q.1, (C.has_transition b u).trans (by
    rw [pow_succ', mul_assoc]; exact mul_le_mul p.2 q.2 (C.twisted_form_nonneg _) (by linarith))⟩)) x h
  have kappa_injective := bilinear_form_definable (iterate_f_bound D) (V := ⊥) (s := bounded_by_s_class D x (T ^ k * 𝐐[D, x] (int_to_real_matrix_map a) (int_to_real_matrix_map a))) (t := bounded_by_s_class D x (T ^ k * 𝐐[D, x] (int_to_real_matrix_map a) (int_to_real_matrix_map a))) fun u p v q => by_contra fun z => by
    have := (mul_le_mul_of_nonneg_right (computable_pred_nat_le_computable_function_closure_5 t matrix_right_inverse.le) e0.le).trans_lt s
    exact ((for_rationals (bilinear_form_on_lattice_is_integer p.1 q.1) z).trans (C.real_inner_product_compatibility u v)).not_gt (mul_lt_one_of_nonneg_of_lt_one_left (C.twisted_form_nonneg _) (p.2.trans_lt this)
      (q.2.trans this.le))
  have a3 := monomial_to_poly k.zero_le a2
  exact e0.ne' (neg_eq_zero.2 (kappa_injective _ a3 _ ((D_satisfies_property_2 D).coefficient_true_branch x _ ▸ add_mem a3 (smul_mem _ _ (st _ (st _ a3))))))⟩
theorem p_adic_norm_bound (l : D.n ≤ n) (t : 2 ≤ W) (m : x ∈ D.X) (h : ⊤ ≤ span ℝ (bounded_by_s_class D x W)) : |(transpose_relation D.L ℤ).det| ≤ (W ^ (n * n + n) : ℕ) := by
  obtain ⟨s, s1, s2, cancellation_mod_three⟩ := exists_linearIndependent ℝ (bounded_by_s_class D x W)
  let e := (Module.Basis.mk cancellation_mod_three (by rw [Subtype.range_coe, s2]; exact h)).indexEquiv (Pi.basisFun ℝ (Fin D.n))
  choose a p using fun i => (s1 (e.symm i).2).1
  have q : (of a).map (Int.cast : ℤ → ℝ) = of fun i => (e.symm i).1 := Matrix.ext fun i j => (Rat.cast_intCast _).symm.trans (congrFun (p i) j)
  have u := for_rationals ⟨_, (Int.cast_det (of a)).symm⟩ ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
    (q ▸ cancellation_mod_three.comp _ e.symm.injective))).ne_zero
  have b := det_bound_by_entry_bound_main_reduction_assembly l (T := W) (by exact_mod_cast t) (A := (of a).map (Int.cast : ℤ → ℝ) * (transpose_relation D.L ℝ * ((of a).map (Int.cast : ℤ → ℝ))ᵀ))
    fun i j => abs_le_of_sq_le_sq' (by
      rw [q, sq (W : ℝ)]
      exact ((matrix_entry_bound_conjTranspose m).real_inner_product_compatibility _ _).trans (mul_le_mul (s1 (e.symm i).2).2 (s1 (e.symm j).2).2 ((matrix_entry_bound_conjTranspose m).twisted_form_nonneg _) W.cast_nonneg)) W.cast_nonneg |> abs_le.2
  rw [det_mul, det_mul, det_transpose, mul_left_comm, ← sq, abs_mul, ← det_D_as_real_eq_real_det, abs_sq] at b
  exact_mod_cast (show ((|(transpose_relation D.L ℤ).det| : ℤ) : ℝ) ≤ _ from (Int.cast_abs.le.trans (le_mul_of_one_le_right (abs_nonneg _) u)).trans b)
theorem block_extract_lower_right (w : spectral_and_orbit_bound) (n : ℕ) : ∃ c, ∀ D W x, base_change_data n W D → section_data D W x → ∃ P, bounded_quadratic_form_condition_main_reduction_assembly D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := existence_polynomial_bound_exponent w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.iterate_R_ge_two
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (computable_pred_nat_le_computable_function_closure_5 this (Nat.le_succ _)))
theorem poly_property_implies_full_span {P : gl_int D.n} (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) : ⊤ ≤ span ℝ (bounded_by_s_class D x T) :=
  (fin2_to_int_embedding P).span_eq.ge.trans (span_mono (Set.range_subset_iff.2 fun i => ⟨basis_vector_in_lattice i, s.2.2 i⟩))
theorem r_le_f_r (t : (2 : ℝ) ≤ W) (c : ℕ) : (W : ℝ) ≤ (W ^ (c + 1)) ^ 1 := by rw [pow_one]; exact le_self_pow₀ (by linarith) c.succ_ne_zero
theorem commuting_subset_span_bound (w : spectral_and_orbit_bound) (z : bounded_rational_solution_existence_bounded_complex_field_properties) (n : ℕ) : ∃ c, ∀ D W x (S : Set _), base_change_data n W D → x ∈ D.X → S ⊆ bounded_by_s_class D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → multiplicative_submultiplicative D (W ^ c) x := by
  obtain ⟨c, w⟩ := block_extract_lower_right w n
  obtain ⟨c1, integer_matrix_one⟩ := equiv_extension_pointwise_iff z n 1
  obtain ⟨c2, total_scale⟩ := equiv_extension_pointwise_iff z n c1
  refine ⟨(n + 1) * ((c + 1) * c2 + 1), fun D W x S o m s k h => ?_⟩
  have C := matrix_entry_bound_conjTranspose m
  have w_of_EE_identity := Nat.le_self_pow n.succ_ne_zero W
  have coefficient_true_branch : section_data D (W ^ (n + 1)) x := perturbed_point o.1 o.iterate_R_ge_two m (span_mono s h) (by exact_mod_cast computable_pred_nat_le_computable_function_closure_5 o.iterate_R_ge_two n.le_succ)
  replace o := o.mono w_of_EE_identity
  replace s := s.trans (sublevel_set_monotone_in_bound (Nat.cast_le.2 w_of_EE_identity))
  rw [pow_mul]
  generalize W ^ (n + 1) = W at o s coefficient_true_branch
  obtain ⟨P, B⟩ := w D W x o coefficient_true_branch
  have t := B.2.1
  obtain ⟨u, matrix_right_inverse⟩ := integer_matrix_one D x P _ S (fun a => N.A.ad a.1) o.1 B fun a i => ⟨lattice_closed_under_bracket (s a.2).1 (basis_vector_in_lattice i), (C.has_transition _ _).trans
    (product_le_pow_sum t ((s a.2).2.trans (r_le_f_r o.iterate_R_ge_two c)) (B.one_2 i) (C.twisted_form_nonneg _))⟩
  obtain ⟨v, matrix_left_inverse⟩ := total_scale D x P _ _ (fun j => N.A.ad (u j)) o.1 B fun j i => ⟨lattice_closed_under_bracket (matrix_right_inverse.1 j).1 (basis_vector_in_lattice i), (C.has_transition _ _).trans
    (product_le_pow_sum t (matrix_right_inverse.1 j).2.1 (B.one_2 i) (C.twisted_form_nonneg _))⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (vec_2 D.n ℝ), ∀ a, a ∈ V ↔ ∀ j, N.A.ad (u j) a = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (u j)), fun u => by simp only [mem_iInf, LinearMap.mem_ker]⟩
  have a0 : ∀ {a : vec_2 D.n ℝ} {s : Set (vec_2 D.n ℝ)}, (∀ b ∈ s, ⁅b, a⁆ = 0) → ∀ b ∈ span ℝ s, ⁅a, b⁆ = 0 := fun {a _} q =>
    (span_le (p := LinearMap.ker (N.A.ad a))).2 fun b r => sc_from_ack (q b r)
  have a1 : ∀ a ∈ V, ∀ b : vec_2 D.n ℝ, (∀ s ∈ S, ⁅s, b⁆ = 0) → ⁅a, b⁆ = 0 := fun a p b q =>
    a0 (Set.forall_mem_range.2 ((hV a).1 p)) b (matrix_right_inverse.2.1 b fun s => q s s.2)
  have embed_single_coord : ∀ a ∈ V, ⁅x, a⁆ = 0 := fun a p => sc_from_ack (a1 a p x fun s q => a0 (fun b r => k b r s q) x h)
  have a2 : ∀ a ∈ N.special_point_condition.block_extract_lower_right V, ∀ b ∈ N.special_point_condition.block_extract_lower_right V, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((ad_real_mulVec_coe a b).symm.trans (a1 _ p _ fun s r => sc_from_ack (a1 _ q s fun s' r' => k s' r' s r))) i)
  have a3 : D.good_sequence_properties (N.special_point_condition.block_extract_lower_right V) x := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := matrix_left_inverse.1 j
    rw [← r] at q ⊢
    exact coe_mem_real_span ((hV _).2 q)) (matrix_left_inverse.2.1 x fun j => a0 (fun b r => (matrix_right_inverse.1 j).2.2 ⟨b, r⟩) x h)⟩
  obtain ⟨N, n0, n1, q⟩ := matrix_left_inverse.2.2 fun a p b => C.q_vanishes_beyond_n (by rw [quadratic_form_on_kernel_of_adjoint (embed_single_coord a ((hV a).2 p)), b, neg_zero])
  refine ⟨monotone_T_centralizer_extension_2 coefficient_true_branch (Nat.le_self_pow (Nat.succ_ne_zero _) _), ?_, N, by
    exact_mod_cast n1.trans ((pow_mul _ _ _).ge.trans (computable_pred_nat_le_computable_function_closure_5 o.iterate_R_ge_two (Nat.le_succ _))), _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0,
    fun a => (q a).imp fun b r => ⟨(hV _).2 r.1, fun u p => ?_⟩⟩
  · rw [data_bundle_almost_complex_lattice_automorphic.sd, data_bundle_almost_complex_lattice_automorphic.product_height, finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := ad_y_squared_neg_one m a.2
    rw [show ad D.L ℝ x *ᵥ u = 0 from embed_single_coord u (real_span_le_iff.2 (fun _ p => (sInf_le a3.2 : D.minimal_sub_object x ≤ _) p) a.1), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  have := r.2 _ ((hV _).1 p)
  rw [show (N : ℝ) • int_to_real_matrix_map a - int_to_real_matrix_map b = int_to_rat_coe ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat b) from funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat]] at this
  exact Rat.cast_eq_zero.1 ((bounded_lattice_approximation.dot_prod_coe_commute _ _).symm.trans this)
theorem quadratic_form_minimization (m : x ∈ D.X) {u v : vec_2 D.n ℝ} (h : 𝐐[D, x] (u - v) v = 0) : 𝐐[D, x] v v ≤ 𝐐[D, x] u u := by
  have := (matrix_entry_bound_conjTranspose m).twisted_form_nonneg (u - v)
  simp only [map_sub, LinearMap.sub_apply, (matrix_entry_bound_conjTranspose m).twisted_form_symmetric v u] at h this
  linarith
theorem commuting_basis_from_involution (w : spectral_and_orbit_bound) (z : bounded_rational_solution_existence_bounded_complex_field_properties) (n : ℕ) : ∃ c, ∀ D W x l, base_change_data n W D → multiplicative_submultiplicative D W x → D.matroid_isomorphism D l → denominators_bounded_by W l → integrality_conditions_main l x = x →
    ∃ S ⊆ bounded_by_s_class D x (W ^ c), (∀ a ∈ S, integrality_conditions_main l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := block_extract_lower_right w n
  obtain ⟨c1, integer_matrix_one⟩ := equiv_extension_pointwise_iff z n 3
  obtain ⟨c2, total_scale⟩ := equiv_extension_pointwise_iff z n (c1 + 4)
  refine ⟨(c + 1) * c2, fun D W x l o ⟨coefficient_true_branch, s0, N, n1, U, u1, double_submodule_via_product, n0, triple_product_of_t_minus_one_is_zero⟩ i ⟨q, q0, q_bracket_bound, bounded_of_succ⟩ e => ?_⟩
  obtain ⟨P, B⟩ := w D W x o coefficient_true_branch
  have t := B.2.1
  have C := matrix_entry_bound_conjTranspose coefficient_true_branch.1
  have embed_single_coord : ∀ a ∈ real_span_lie U, ⁅x, a⁆ = 0 := fun a p => (finrank_eq_zero.1 ((finrank_meet_eq_double_dim (strong_implies_weak_condition (projection_satisfies_relation coefficient_true_branch.1))).trans (congrArg (2 * ·) s0))).le
    ⟨ad_real_span_pair_closure (fun a p b q => coe_mem_real_span (double_submodule_via_product a p b q)) x u1.2.2 a p, a, rfl⟩
  choose b bound_iterated k_leq_R_bound using fun i => triple_product_of_t_minus_one_is_zero (P.1ᵀ i)
  replace k_leq_R_bound : ∀ i, ∀ a ∈ real_span_lie U, iterate_f_bound D ((N : ℝ) • fin2_to_int_embedding P i - int_to_real_matrix_map (b i)) a = 0 := fun i a p => by
    rw [basis_vector_as_transpose_row, show (N : ℝ) • int_to_real_matrix_map _ - int_to_real_matrix_map (b i) = int_to_rat_coe ((N : ℚ) • cast_vec_int_to_rat (P.1ᵀ i) - cast_vec_int_to_rat (b i)) from funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat]]
    exact rational_orthogonality_lifts_to_real (k_leq_R_bound i) a p
  have card_le_two_pow_T : ∀ i j, ⁅int_to_real_matrix_map (b i), fin2_to_int_embedding P j⁆ ∈ int_lattice_subgroup D.n ∧ 𝐐[D, x] ⁅int_to_real_matrix_map (b i), fin2_to_int_embedding P j⁆ ⁅int_to_real_matrix_map (b i), fin2_to_int_embedding P j⁆ ≤ (W ^ (c + 1)) ^ (3 + 1) := fun i j =>
    ⟨lattice_closed_under_bracket (int_cast_mem_lattice _) (basis_vector_in_lattice j), (C.has_transition _ _).trans (product_le_pow_sum t ((quadratic_form_minimization coefficient_true_branch.1 ((quadratic_form_on_kernel_of_adjoint (embed_single_coord _ (coe_mem_real_span (bound_iterated i)))).trans (neg_eq_zero.2
      (k_leq_R_bound i _ (coe_mem_real_span (bound_iterated i)))))).trans ((quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _).trans_le (product_le_pow_sum t (square_power_bound t N.cast_nonneg ((Nat.cast_le.2 n1).trans (r_le_f_r o.iterate_R_ge_two c)))
      (B.one_2 i) (C.twisted_form_nonneg _)))) (B.one_2 j) (C.twisted_form_nonneg _))⟩
  have hx : (N : ℝ) • x = ∑ i, (fin2_to_int_embedding P).repr x i • int_to_real_matrix_map (b i) := sub_eq_zero.1 (nondegenerate_on_span (strong_implies_weak_condition u1) _ (sub_mem (smul_mem _ _ u1.2.2)
    (sum_mem fun i _ => smul_mem _ _ (coe_mem_real_span (bound_iterated i)))) fun a p => by
      nth_rw 1 [← (fin2_to_int_embedding P).sum_repr x]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (k_leq_R_bound i a p))
  obtain ⟨u, matrix_right_inverse⟩ := integer_matrix_one D x P _ _ (fun i => almost_complex_lattice_automorphic.N.A.ad (int_to_real_matrix_map (b i))) o.1 B card_le_two_pow_T
  obtain ⟨v, v1, v2, -⟩ := total_scale D x P _ _ (fun j : Option (Fin D.n ⊕ Fin D.n) => j.elim ((q : ℝ) • ((over_morphism_component_properties l).mulVecLin - LinearMap.id))
    fun j => almost_complex_lattice_automorphic.N.A.ad (j.elim u fun i => int_to_real_matrix_map (b i))) o.1 B (by
    rintro (_ | j | j) k
    · show (q : ℝ) • (over_morphism_component_properties l *ᵥ fin2_to_int_embedding P k - fin2_to_int_embedding P k) ∈ _ ∧ 𝐐[D, x] ((q : ℝ) • (over_morphism_component_properties l *ᵥ fin2_to_int_embedding P k - fin2_to_int_embedding P k)) ((q : ℝ) • _) ≤ _
      have := quadratic_form_invariance_under_group (rational_point_implies_lattice_condition i).1 x (fin2_to_int_embedding P k) (fin2_to_int_embedding P k)
      have a := sum_le_pow_succ t (B.one_2 k) (B.one_2 k)
      rw [show over_morphism_component_properties l *ᵥ x = x from e] at this
      exact ⟨smul_sub (q : ℝ) _ (fin2_to_int_embedding P k) ▸ sub_mem (scaled_rational_matrix_maps_lattice_into_lattice bounded_of_succ (basis_vector_in_lattice k)) (int_scalar_maps_lattice_into_lattice ⟨q, rfl⟩ (basis_vector_in_lattice k)), (quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _).trans_le
        ((product_le_pow_sum t (square_power_bound t q.cast_nonneg ((Nat.cast_le.2 q_bracket_bound).trans (r_le_f_r o.iterate_R_ge_two c))) ((C.f_subadditivity_property _ _).trans
          (by linarith [sum_le_pow_succ t a a] : _ ≤ ((W : ℝ) ^ (c + 1)) ^ (1 + 1 + 1))) (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))⟩
    exacts [⟨lattice_closed_under_bracket (matrix_right_inverse.1 j).1 (basis_vector_in_lattice k), ((C.has_transition _ _).trans (product_le_pow_sum t (matrix_right_inverse.1 j).2.1 (B.one_2 k) (C.twisted_form_nonneg _))).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))⟩,
      ⟨(card_le_two_pow_T j k).1, (card_le_two_pow_T j k).2.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))⟩])
  refine ⟨_, Set.range_subset_iff.2 fun j => ⟨(v1 j).1, pow_mul (W : ℝ) _ _ ▸ (v1 j).2.1⟩, Set.forall_mem_range.2 fun j => ⟨sub_eq_zero.1
    ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ((v1 j).2.2 none)), Set.forall_mem_range.2 fun k =>
    (span_le (p := LinearMap.ker (almost_complex_lattice_automorphic.N.A.ad (v j)))).2 (Set.range_subset_iff.2 fun i => sc_from_ack ((v1 j).2.2 (some (.inl i))))
      (matrix_right_inverse.2.1 _ fun i => (v1 k).2.2 (some (.inr i)))⟩, v2 x ?_⟩
  rintro (_ | j | j)
  · exact smul_eq_zero_of_right (q : ℝ) (sub_eq_zero.2 e)
  · refine (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n0.ne' : (N : ℝ) ≠ 0)).1 ((lie_smul _ (u j) x).symm.trans ?_)
    rw [hx, lie_sum]
    exact Finset.sum_eq_zero fun i _ => (lie_smul _ _ _).trans (smul_eq_zero_of_right _ (sc_from_ack ((matrix_right_inverse.1 j).2.2 i)))
  exact sc_from_ack (embed_single_coord _ (coe_mem_real_span (bound_iterated j)))

end almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
