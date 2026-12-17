import Proofs.intertwining_properties

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent Function
open W (irreducibility_and_nonzero theta_functoriality derivation_as_end integrality_conditions_main)
open matrix_determinant_diophantine_approximation (map_int_to_rat poly_degree_bound_structure filtration_pair domain_regular_axiom)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V group_action_preserves_subset)
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {E : Fin m → data_bundle_almost_complex_lattice_automorphic} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {x : ∀ j, vec_2 (E j).n ℝ} {y : vec_2 D.n ℝ} {γ : gl_int D.n} {g : ∀ j, gl_int (E j).n} {N d : ℕ}
variable (ι) in
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (x : ∀ j, vec_2 (E j).n ℝ) : vec_2 D.n ℝ := ∑ j, map_to_real_x (ι j) *ᵥ x j
variable (D E π ι) in
structure direct_sum_decomposition : Prop where
  s : ∀ j, irreducibility_and_nonzero (E j)
  h : ∀ j, D.Hom (E j) (π j)
  o : ∀ j, π j * ι j = 1
  z : ∀ i j, i ≠ j → π i * ι j = 0
  p : ∀ y ∈ D.X, ∑ j, map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y = y
  b : ∀ j, (E j).y₀ = map_to_real_x (π j) *ᵥ D.y₀
namespace direct_sum_decomposition
variable (c : direct_sum_decomposition D E π ι)
include c
theorem o' (j) : map_to_real_x (π j) * map_to_real_x (ι j) = 1 := by rw [← rat_det_mul, c.o, coe_matrix_one]
theorem z' (i j) (e : i ≠ j) : map_to_real_x (π i) * map_to_real_x (ι j) = 0 := by rw [← rat_det_mul, c.z i j e]; exact Matrix.map_zero _ Rat.cast_zero
theorem restrict_first_coords (i) : map_to_real_x (π i) *ᵥ approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x = x i := partition_of_unity_vector_sum (π := fun j => map_to_real_x (π j)) (ι := fun j => map_to_real_x (ι j)) c.o' c.z' x i
theorem of_symm_c (hy : y ∈ D.X) (φ : ℝ →ₗ[ℚ] ℚ) : ∑ j, ι j *ᵥ π j *ᵥ (φ ∘ y) = φ ∘ y := by
  simp only [← qlinear_map_matrix_vecMul_commute]
  exact (map_sum (φ.compLeft (Fin D.n)) _ _).symm.trans (congrArg (φ ∘ ·) (c.p y hy))
theorem matrix_left_inverse (j x) : ad D.L ℚ x * ι j = ι j * ad (E j).L ℚ (π j *ᵥ x) := by
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ : ∃ G : nat_le_mul_class D.n, D.y₀ ∈ real_span_lie G ∧ (∀ x, ∀ v ∈ G, ad D.L ℚ x *ᵥ v ∈ G) ∧ ∀ v ∈ G, ∑ j, ι j *ᵥ π j *ᵥ v = v := by
    have a : galois_descent_framework.adjoint_action_invariant_subspace.beta_characterization_via_ring_hom D ≤ real_span_lie (sInf {U | ∀ y ∈ D.X, y ∈ real_span_lie U}) := Submodule.span_le.2 fun y m => mem_real_span_sInf.2 fun _ k => k y m
    have b : ∀ V, (∀ y ∈ D.X, y ∈ real_span_lie V) → sInf {U | ∀ y ∈ D.X, y ∈ real_span_lie U} ≤ V := fun _ k => sInf_le k
    exact ⟨_, a (Submodule.subset_span zero_mem_V), fun x _ w => Submodule.mem_comap.1 (b (Submodule.comap (ad D.L ℚ x).mulVecLin _) (fun y m =>
      span_rational_comap_iff.2 (by rw [← ad_real_commutes_with_coe]; exact a (galois_descent_framework.adjoint_action_invariant_subspace.invariant_subspace_under_lie_action _ (Submodule.subset_span m)))) w), fun v m =>
      (LinearMap.sum_apply _ (fun j => (ι j).mulVecLin ∘ₗ (π j).mulVecLin) v).symm.trans (b (LinearMap.eqLocus _ .id)
        (fun y t => toR_mem_span_toR.2 fun φ => (LinearMap.sum_apply _ _ _).trans (c.of_symm_c t φ)) m)⟩
  have matrix_right_inverse : ∀ x, ∀ v ∈ G, (∀ i, i ≠ j → ad (E i).L ℚ (π i *ᵥ x) *ᵥ π i *ᵥ v = 0) →
      ad D.L ℚ x *ᵥ v = ι j *ᵥ ad (E j).L ℚ (π j *ᵥ x) *ᵥ π j *ᵥ v := fun x v m t => by
    rw [← eta2_over_eta3_cubed _ (g2 x v m), Finset.sum_eq_single j (fun i _ e => by rw [← intertwine_mat_vec ((c.h i).1 x).symm, t i e, mulVec_zero]) (by simp),
      intertwine_mat_vec ((c.h j).1 x).symm]
  have search_elimination : ∀ v, π j *ᵥ ι j *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o, one_mulVec]
  have gamma_in_level3_implies : ∀ i, i ≠ j → ∀ v, π i *ᵥ ι j *ᵥ v = 0 := fun i e v => by rw [mulVec_mulVec, c.z i j e, zero_mulVec]
  have t : G.map (π j).mulVecLin = ⊤ := ((c.s j).2 _ (by
    rintro u _ ⟨v, m, rfl⟩
    exact ⟨_, g2 (ι j *ᵥ u) v m, (intertwine_mat_vec ((c.h j).1 _).symm v).symm.trans (by rw [search_elimination]; rfl)⟩)).resolve_left fun e => (c.s j).1 (by
      have : (E j).y₀ ∈ real_span_lie (G.map (π j).mulVecLin) := by rw [span_map_eq_map_span, c.b j]; exact ⟨_, g1, rfl⟩
      rw [e] at this
      exact (real_span_le_iff (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this)
  have commutator_x : ∀ u w, ι j *ᵥ ad (E j).L ℚ u *ᵥ w ∈ G := fun u w => by
    obtain ⟨v, m, rfl⟩ := t.ge (Submodule.mem_top (x := w))
    have := g2 (ι j *ᵥ u) v m
    rwa [matrix_right_inverse _ v m fun i e => by rw [gamma_in_level3_implies i e, ad_zero_simultaneous_diagonalization_lie, zero_mulVec], search_elimination] at this
  have top_level_sigma_equals_base : ∀ v, ι j *ᵥ v ∈ G := fun v => ((c.s j).2 (G.comap (ι j).mulVecLin) fun u w _ => commutator_x u w).elim (fun e => by
    rw [ad_trivial_kernel (E j).mem (x := v) (mulVec_injective (funext fun w => ((Submodule.mem_bot ℚ).1 (e.le (commutator_x v w))).trans
      (zero_mulVec w).symm)), mulVec_zero]
    exact zero_mem _) fun e => e.ge trivial
  exact mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_right_inverse x _ (top_level_sigma_equals_base v) fun i e => by rw [gamma_in_level3_implies i e, mulVec_zero], search_elimination])
theorem action_intertwines_real (j x) : ad D.L ℝ x * map_to_real_x (ι j) = map_to_real_x (ι j) * ad (E j).L ℝ (map_to_real_x (π j) *ᵥ x) :=
  (real_span_le_iff (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (map_to_real_x (ι j)) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)
    (mulLinearMap ℝ (map_to_real_x (ι j)) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie (E j).L ℝ ∘ₗ (map_to_real_x (π j)).mulVecLin))).2 (fun x _ =>
      show ad D.L ℝ _ * map_to_real_x (ι j) = map_to_real_x (ι j) * ad (E j).L ℝ (map_to_real_x (π j) *ᵥ _) by rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, ← rat_det_mul, c.matrix_left_inverse]) mem_real_span_top
theorem embed_single_slice (hy : y ∈ D.X) (j) : intertwining_data_cone_pullback_descent (E j) D (map_to_real_x (ι j)) (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y) 1 := by
  have search_elimination : ∀ v, map_to_real_x (π j) *ᵥ map_to_real_x (ι j) *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o', one_mulVec]
  have a : ∀ x, ad D.L ℝ (map_to_real_x (ι j) *ᵥ x) * map_to_real_x (ι j) = map_to_real_x (ι j) * ad (E j).L ℝ x := fun x => by rw [c.action_intertwines_real, search_elimination]
  have b : ad D.L ℝ (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y) * map_to_real_x (ι j) = 0 := by rw [c.action_intertwines_real, mulVec_sub, search_elimination, sub_self, ad_zero_simultaneous_diagonalization_lie, Matrix.mul_zero]
  refine ⟨a, b, fun x hx => ?_, LeftInverse.injective (g := (map_to_real_x (π j)).mulVec) search_elimination, matrix_bilinear_form_injective fun u v => by
    rw [one_smul, ad_trace_bilinear_form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, unit_shift_lemma (c.action_intertwines_real j) u,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, a, Matrix.mul_assoc, ← Matrix.mul_assoc (map_to_real_x (π j)), c.o', Matrix.one_mul]⟩
  obtain ⟨v, -, rfl, -⟩ := ((beta_characterization_via_ring_hom (E j)).2.2.2.2 _ (ad_mul_vec_swap_right (c.h j) hy)).2.2.1 x hx
  have e1 : NormedSpace.exp (ad D.L ℝ (map_to_real_x (ι j) *ᵥ v)) * map_to_real_x (ι j) = map_to_real_x (ι j) * NormedSpace.exp (ad (E j).L ℝ v) :=
    exp_preserves_intertwining_subalgebra (intertwiner_property (map_to_real_x (ι j))) (A := ad D.L ℝ (map_to_real_x (ι j) *ᵥ v)) (B := ad (E j).L ℝ v) (a v)
  have e0 : ad D.L ℝ (map_to_real_x (ι j) *ᵥ v) *ᵥ (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y) = 0 := by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec v, b, zero_mulVec, neg_zero]
  have e2 : _ * _ = _ * _ := exp_preserves_intertwining_subalgebra (intertwiner_property (replicateCol (Fin 1) (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y))) (A := ad D.L ℝ (map_to_real_x (ι j) *ᵥ v))
    (B := 0) (show _ * _ = _ * _ from Matrix.ext fun i _ => (congrFun e0 i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at e2
  replace e2 : NormedSpace.exp (ad D.L ℝ (map_to_real_x (ι j) *ᵥ v)) *ᵥ (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y) = y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y :=
    funext fun i => congrFun (congrFun e2 i) 0
  rw [← intertwine_mat_vec e1, ← e2, ← mulVec_add, add_sub_cancel]
  exact (implies_central_idempotent_decomposition (exp_ad_mem _)).2 y hy
theorem direct_sum_update_decomposition (j t) : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι (update x j t) = map_to_real_x (ι j) *ᵥ t + (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x) := by
  rw [c.restrict_first_coords, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self,
    add_sub_cancel_left]
  exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem action_end (h : ∀ j, x j ∈ (E j).X) : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x ∈ D.X := lift_equiv (P := fun u => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι u ∈ D.X) (x₀ := fun j => map_to_real_x (π j) *ᵥ D.y₀)
  ((congrArg (· ∈ D.X) (c.p _ zero_mem_V)).mpr zero_mem_V) fun y j m => (congrArg (· ∈ D.X) (c.direct_sum_update_decomposition j _)).mpr ((c.embed_single_slice m j).mem _ (h j))
theorem eval_gamma_decomposition (a : preserves_structure D.L D.y₀ γ) (r : ∀ j, map_int_to_rat (g j) * π j = π j * map_int_to_rat γ) (hy : y ∈ D.X) :
    multiplicative_action_instance γ y = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι fun j => multiplicative_action_instance (g j) (map_to_real_x (π j) *ᵥ y) :=
  (c.p _ (group_action_preserves_subset a hy)).symm.trans (Finset.sum_congr rfl fun j _ => congrArg _ (commutant_preserves_eigenspace (r j) y).symm)
theorem norm_gamma_product_formula (r : ∀ j, map_int_to_rat (g j) * π j = π j * map_int_to_rat γ) (hy : y ∈ D.X) :
    D.twisted_determinant (integer_cast_bound_at_level D γ) y = ∏ j, (E j).twisted_determinant (integer_cast_bound_at_level (E j) (g j)) (map_to_real_x (π j) *ᵥ y) := by
  have pl : ∀ j, (E j).filter_add_step (E j).y₀ * (map_to_real_x (π j)).map ofReal = (map_to_real_x (π j)).map ofReal * D.filter_add_step D.y₀ := fun j => by
    rw [c.b j]; exact intertwining_structured_decomposition_partition_3 (c.h j) _
  have t : D.filter_add_step D.y₀ = D.embed_right_real D.y₀ * -((2 : ℂ)⁻¹ • (I • 1 + D.embed_right_real D.y₀)) := by
    rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, mul_one, sq]
  generalize -((2 : ℂ)⁻¹ • (I • 1 + D.embed_right_real D.y₀)) = T at t
  refine det_factorization_via_partition (π := fun j => (map_to_real_x (π j)).map ofReal) (ι := fun j => (map_to_real_x (ι j)).map ofReal) (Y := D.embed_right_real D.y₀)
    (T := T * (integer_cast_bound_at_level D γ * D.e2 (D.co D.y₀ y) * D.filter_add_step D.y₀) - T)
    (fun j => (mapMatrix_mul _ _).symm.trans (by rw [c.o']; exact Matrix.map_one _ ofReal_zero ofReal_one))
    (fun i j e => (mapMatrix_mul _ _).symm.trans (by rw [c.z' i j e]; exact Matrix.map_zero _ ofReal_zero))
    (fun j => intertwine_add (intertwine_mul (intertwine_mul (intertwine_mul (pl j) (pi_maps_constant_polynomial (r j))) (by rw [c.b j, co_intertwining (c.h j) zero_mem_V hy]; exact e2_intertwining (c.h j) _)) (pl j))
      (intertwine_sub intertwine_one (pl j))) (by rw [mul_sub, ← mul_assoc (D.embed_right_real _), ← t]; noncomm_ring) ?_
  simp only [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ← mapMatrix_mul]
  refine (map_sum ofRealHom.mapMatrix _ _).symm.trans (congrArg (Matrix.map · ofReal) ?_)
  exact (Finset.sum_congr rfl fun j _ => by rw [unit_shift_lemma (c.action_intertwines_real j), phi_preserves_bracket (c.h j)]).trans ((ad_finset_sum _ _).symm.trans (congrArg _ (c.p _ zero_mem_V)))
theorem sum_complexity_leq_D : ∑ j, derivation_as_end (E j) ≤ derivation_as_end D := (Nat.le_div_iff_mul_le two_pos).2 (by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _).trans (rank_inequality_partition (π := fun j => map_to_real_x (π j)) (ι := fun j => map_to_real_x (ι j))
    c.o' c.z' fun j => (c.action_intertwines_real j _).trans (by rw [← c.b j])))
theorem m_leq_D_n : m ≤ D.n := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 fun j _ => (descent_approximation_framework.filtered_ring_approximation.degree_succ_decomposition (c.s j)).elim fun _ e => by omega).trans
    (c.sum_complexity_leq_D.trans descent_approximation_framework.filtered_ring_approximation.le_dim)
theorem of_componentwise (h : ∀ j, (E j).matrix_entrywise_bounded_analytic (x j)) : D.matrix_entrywise_bounded_analytic (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x) := (bottom_iff_le_closure (c.action_end fun j => (h j).1)).2 fun φ ψ => by
  rw [← c.of_symm_c (c.action_end fun j => (h j).1) ψ, mulVec_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [intertwine_mat_vec (c.matrix_left_inverse j _), ← qlinear_map_matrix_vecMul_commute, ← qlinear_map_matrix_vecMul_commute, c.restrict_first_coords, (bottom_iff_le_closure (h j).1).1 (h j), mulVec_zero]
variable (hd : ∀ j a b, (d : ℚ) * π j a b ∈ (⊥ : Subring ℚ)) (hd' : ∀ j a b, (d : ℚ) * ι j a b ∈ (⊥ : Subring ℚ))
include hd hd'
theorem bounded_of_succ (t : 3 ∣ N) (h : γ ∈ D.tag_of (N * (d * d))) (j) : ∃ g ∈ (E j).tag_of N, map_int_to_rat g * π j = π j * map_int_to_rat γ :=
  (truncate_to_vars_below (c.o j) (fun x => by rw [c.matrix_left_inverse, mulVec_mulVec, c.o, one_mulVec]) (hd j) (hd' j) (fun γ A a _ e x hx => by
    have := ad_mul_vec_swap_right (c.h j) (group_action_preserves_subset a (c.action_end (product_update_split (X := fun i => (E i).X) (fun i => zero_mem_V) hx)))
    rwa [show map_to_real_x (π j) *ᵥ multiplicative_action_instance γ _ = _ from (intertwine_mat_vec (show map_to_real_x A * map_to_real_x (π j) = map_to_real_x (π j) * gl_int_to_matrix_R ℝ γ by
      rw [← zeta_first_n_coords, ← rat_det_mul, ← rat_det_mul, e]) _).symm, c.restrict_first_coords, update_self] at this) h
    (descent_approximation_framework.integral_lattice_transfer.commutation_divisibility (t.mul_right _) h _ fun z => by
      rw [Matrix.mul_assoc, (c.h j).1, ← Matrix.mul_assoc, ← c.matrix_left_inverse, Matrix.mul_assoc]).symm).imp fun _ u => ⟨u.1, u.2.2⟩
theorem up (h : ∀ j, g j ∈ (E j).tag_of (N * (d * d))) : ∃ γ ∈ D.tag_of N, ∀ j, map_int_to_rat (g j) * π j = π j * map_int_to_rat γ := by
  have k : ∀ g : ∀ j, gl_int (E j).n, (∀ j, g j ∈ (E j).tag_of (N * (d * d))) → ∃ A, (∀ j, map_int_to_rat (g j) * π j = π j * A) ∧
      (1 - ∑ j, ι j * π j) * A = 1 - ∑ j, ι j * π j ∧ D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g h => by
    have l : ∀ i, map_int_to_rat (g i) * π i = π i * (1 + ∑ j, ι j * ((map_int_to_rat (g j) - 1) * π j)) := fun i => by
      rw [Matrix.mul_add, pi_mulVec_sum_eq c.o c.z, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    refine ⟨_, l, (pm_identity c.o c.z _ _).trans (mul_one _), ⟨fun x => matrix_equality_from_partition (π := π) (ι := ι) (fun i => ?_) ?_, fun y hy => ?_⟩, fun a b => ?_⟩
    · rw [← intertwine_mul (l i) ((c.h i).1 x).symm, ← intertwine_mul ((c.h i).1 _).symm (l i), ← intertwine_mat_vec (l i)]
      exact congrArg (· * π i) (ad_int_equivariance (la (h i)) _)
    · rw [← mul_assoc, pm_identity c.o c.z, mul_one, mul_add (ad D.L ℚ _), Finset.mul_sum]
      simp only [← Matrix.mul_assoc (ad D.L ℚ _), c.matrix_left_inverse, Matrix.mul_assoc (ι _)]
      rw [pm_identity c.o c.z, mul_one, add_mulVec, one_mulVec, sum_mulVec, ad_additive_adjoint_structure_constants, ad_finset_sum]
      simp only [← mulVec_mulVec, fun j => unit_shift_lemma (c.matrix_left_inverse j)]
      rw [pm_identity c.o c.z]
    · have e : ∀ j, (Rat.castHom ℝ).mapMatrix (ι j * ((map_int_to_rat (g j) - 1) * π j)) = map_to_real_x (ι j) * ((gl_int_to_matrix_R ℝ (g j) - 1) * map_to_real_x (π j)) := fun j =>
        (rat_det_mul _ _).trans (by
          rw [rat_det_mul, show map_to_real_x (map_int_to_rat (g j) - 1) = _ from (map_sub (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg₂ _ (zeta_first_n_coords _) coe_matrix_one)])
      change (Rat.castHom ℝ).mapMatrix _ *ᵥ y ∈ _
      simp only [map_add, map_one, map_sum, e, add_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub,
        Finset.sum_sub_distrib, c.p y hy, add_sub_cancel]
      exact c.action_end fun j => group_action_preserves_subset (la (h j)) (ad_mul_vec_swap_right (c.h j) hy)
    choose t e using fun j => integrality_of_matrix_product (hd' j) (hd j) (unit_in_set_implies_coprime (h j)) a b
    exact ⟨∑ j, t j, by simp only [add_sub_cancel_left, Matrix.sum_apply, e, Int.cast_sum, Finset.mul_sum]⟩
  obtain ⟨A, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := k g h
  obtain ⟨A', r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := k (fun j => (g j)⁻¹) fun j => inv_mem (h j)
  obtain ⟨γ, u, rfl⟩ := congruence_factorization_lift (matrix_equality_from_partition (π := π) (ι := ι) (fun i => by rw [← intertwine_mul (p1 i) (r1 i), (evaluate_over_D _).1, intertwine_one])
    (by rw [← mul_assoc, p2, r2, mul_one])) two_pow_le_ack_three minimum_exponential_sum_implies_zero_derivative pow_four_le_two_pow fin24_to_fin4_integer_table
  exact ⟨γ, u, p1⟩
theorem lift_basis_up (d0 : 0 < d) {Γ B} (l : filtration_pair D Γ B) (j) : ∃ Γ', filtration_pair (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ a ∈ Γ', ∃ γ ∈ Γ, ∀ i, map_int_to_rat (update (fun i => (1 : gl_int (E i).n)) j a i) * π i = π i * map_int_to_rat γ := by
  obtain ⟨φ, e⟩ : ∃ φ : ∀ i, gl_int (E j).n × gl_int D.n →* gl_int D.n × gl_int (E i).n, ∀ i p,
      φ i p = (p.2, update (fun i => (1 : gl_int (E i).n)) j p.1 i) := ⟨fun i => (MonoidHom.snd _ _).prod ((Pi.evalMonoidHom _ i).comp
        ((MonoidHom.mulSingle (fun i => gl_int (E i).n) j).comp (MonoidHom.fst _ _))), fun _ _ => rfl⟩
  obtain ⟨S, s⟩ : ∃ S : Subgroup (gl_int (E j).n × gl_int D.n), ∀ a γ, (a, γ) ∈ S ↔
      ∀ i, map_int_to_rat (update (fun i => (1 : gl_int (E i).n)) j a i) * π i = π i * map_int_to_rat γ :=
    ⟨⨅ i, (structure_equiv_lift (π i)).comap (φ i), fun a γ => by simp only [Subgroup.mem_iInf, Subgroup.mem_comap, e]; exact Iff.rfl⟩
  have t : ∀ a ∈ (E j).tag_of (3 * (d * d)), ∃ γ ∈ D.tag_of 3, (a, γ) ∈ S := fun a m => by
    simp only [s]
    exact c.up hd hd' ((forall_update_iff (fun i => (1 : gl_int (E i).n)) fun i (a : gl_int (E i).n) => a ∈ (E i).tag_of (3 * (d * d))).2
      ⟨m, fun i _ => one_mem _⟩)
  have u := property_R_monotone_with_params t l.2.1.ne'
  exact ⟨_, bounded_rel_index_implies_property (fun _ m => (mem_projection_iff.1 m).1) ⟨u.1, u.2.trans l.2.2⟩ (mul_pos three_pos (mul_pos d0 d0)) (dvd_mul_right _ _),
    fun a m => by simpa only [s] using (mem_projection_iff.1 m).2⟩
omit hd hd' in
theorem update_eval_commute (cn : image_density_property) (hx : ∀ i, x i ∈ (E i).X) {j a t} (ht : t ∈ (E j).X) (u : preserves_structure D.L D.y₀ γ)
    (r : ∀ i, map_int_to_rat (update (fun i => (1 : gl_int (E i).n)) j a i) * π i = π i * map_int_to_rat γ) :
    approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι (update x j (multiplicative_action_instance a t)) = multiplicative_action_instance γ (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι (update x j t)) ∧
      (E j).twisted_determinant (integer_cast_bound_at_level (E j) a) t = D.twisted_determinant (integer_cast_bound_at_level D γ) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι (update x j t)) := by
  have v := c.action_end (product_update_split (X := fun i => (E i).X) hx ht)
  rw [c.eval_gamma_decomposition u r v, c.norm_gamma_product_formula r v, Finset.prod_eq_single j (fun i _ e => by
    rw [update_of_ne e, show integer_cast_bound_at_level (E i) 1 = 1 from gl_int_to_matrix_R_one]; exact matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn (ad_mul_vec_swap_right (c.h i) v)) (by simp)]
  simp only [c.restrict_first_coords, update_self, and_true]
  refine congrArg _ (funext fun i => ?_)
  by_cases e : i = j
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]
theorem fiber_set_bounded_dependence_structure (cn : image_density_property) (proj_second_component : domain_regular_axiom) (d0 : 0 < d) {Γ B} (l : filtration_pair D Γ B) (j) : ∃ Γ', filtration_pair (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ k, ∀ f ∈ integral_dependence_pred D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) → (fun t => f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι (update x j t))) ∈ integral_dependence_pred (E j) Γ' k := by
  obtain ⟨Γ', p, q⟩ := c.lift_basis_up hd hd' d0 l j
  refine ⟨Γ', p, fun k f F x hx => And.intro (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((c.embed_single_slice (c.action_end hx) j).tempered_analytic_functions proj_second_component F.1) fun t _ => congrArg f (c.direct_sum_update_decomposition j t))
    fun a m t ht => ?_⟩
  obtain ⟨γ, m, r⟩ := q a m
  obtain ⟨u, v⟩ := c.update_eval_commute cn hx ht (la (l.1 m)) r
  beta_reduce
  rw [u, v]
  exact F.2 γ m _ (c.action_end (product_update_split (X := fun i => (E i).X) hx ht))
end direct_sum_decomposition
end fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
