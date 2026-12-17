import Proofs.lie_bilinear_bounds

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
section
variable {D₀ D H : data_bundle_almost_complex_lattice_automorphic} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω A B : sq_matrix D.n ℚ} {A₀ B₀ : sq_matrix D₀.n ℚ}
theorem map_int_poly_to_rat {R : Type} [CommRing R] {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem rank_in_subset {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} : A.rank = b ↔ Function.Injective A.mulVec := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact ⟨fun h => (LinearMap.ker_eq_bot (f := A.mulVecLin)).1 (finrank_eq_zero.1 (by unfold rank at h; omega)), fun h => by
    rwa [(LinearMap.ker_eq_bot (f := A.mulVecLin)).2 h, finrank_bot] at this⟩
theorem lift_factorization_existence {R : Type} [CommRing R] {a b c : ℕ} {φ : Matrix (Fin a) (Fin b) R} (h : Function.Injective φ.mulVec)
    {A B : Matrix (Fin b) (Fin c) R} (e : φ * A = φ * B) : A = B := map_int_poly_to_rat fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])
theorem tangent_space_def {n : ℕ} {V : Submodule ℝ (vec_2 n ℝ)} {A : sq_matrix n ℝ} {x : vec_2 n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l hl => (standard_derivative_on_ratfunc A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((mem_dualAnnihilator l).1 hl _ (h t)))))
theorem derivation_top_maps_to_top (s : irreducibility_and_nonzero D) : D.shift_deriv ⊤ = ⊤ := (s.2 (D.shift_deriv ⊤) fun x y _ => subset_span ⟨x, trivial, y, trivial, rfl⟩).resolve_left fun e =>
  s.1 (ad_trivial_kernel D.mem (map_int_poly_to_rat fun z => (trivial_action_on_orthogonal_complement e _ mem_real_span_top z mem_real_span_top).trans (zero_mulVec z).symm))
theorem proportional_entries_from (s : irreducibility_and_nonzero D) {K : nat_le_mul_class D.n} (h : ∀ y ∈ D.X, ∀ y' ∈ D.X, y - y' ∈ real_span_lie K) (v : vec_2 D.n ℚ) : v ∈ K := by
  have a : ∀ Z, ∀ v ∈ galois_descent_framework.adjoint_action_invariant_subspace.beta_characterization_via_ring_hom D, ad D.L ℝ Z *ᵥ v ∈ real_span_lie K := fun Z => (span_le (p := (real_span_lie K).comap (ad D.L ℝ Z).mulVecLin)).2
    fun y m => tangent_space_def fun t => h _ (by rw [← ad_smul_linear_bilinear_symplectic_bounds]; exact exp_ad_preserves_set _ m) y m
  have J := (s.2 (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ galois_descent_framework.adjoint_action_invariant_subspace.beta_characterization_via_ring_hom D, φ ∘ v = u}) fun x y m => (span_le (p := comap (ad D.L ℚ x).mulVecLin
      (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ galois_descent_framework.adjoint_action_invariant_subspace.beta_characterization_via_ring_hom D, φ ∘ v = u}))).2 (by
    rintro _ ⟨φ, v, m, rfl⟩
    exact subset_span ⟨φ, _, galois_descent_framework.adjoint_action_invariant_subspace.invariant_subspace_under_lie_action (int_to_rat_coe x) m, by rw [ad_real_commutes_with_coe, qlinear_map_matrix_vecMul_commute]; rfl⟩) m).resolve_left fun e => s.1 (funext fun i =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (e.le (subset_span ⟨φ, _, subset_span y0_in_X_adjoint_action_invariant_subspace, rfl⟩)) i)
  refine span_le.2 ?_ ((derivation_top_maps_to_top s).ge (mem_top (x := v)))
  rintro _ ⟨x, -, u, -, rfl⟩
  refine (span_le (p := K.comap (ad D.L ℚ x).mulVecLin)).2 ?_ (J.ge (mem_top (x := u)))
  rintro _ ⟨φ, v, m, rfl⟩
  exact (qlinear_map_matrix_vecMul_commute φ _ v ▸ toR_mem_span_toR.1 (ad_real_commutes_with_coe (L := D.L) x ▸ a _ v m) φ :)
theorem centralizer_zero (s : irreducibility_and_nonzero D₀) (h : ∀ z, ∃ B : sq_matrix D.n ℚ, ι * ad D₀.L ℚ z = B * ι) {v} (d : v ≠ 0) (e : ι *ᵥ v = 0) : ι = 0 :=
  map_int_poly_to_rat fun u => ((s.2 (LinearMap.ker ι.mulVecLin) fun x y m => show ι *ᵥ _ = 0 by
    obtain ⟨B, q⟩ := h x
    rw [mulVec_mulVec, q, ← mulVec_mulVec, show ι *ᵥ y = 0 from m, mulVec_zero]).resolve_left (fun z => d (z.le e))).ge trivial |>.trans
      (zero_mulVec u).symm
theorem central_element_vanishes (s : irreducibility_and_nonzero D) (w : ω ∈ commutant_of_lie_element D) (d : ω ≠ 0) : Function.Injective ω.mulVec :=
  (injective_iff_map_eq_zero ω.mulVecLin).2 fun _ e => by_contra fun z => d (centralizer_zero s (fun z => ⟨_, w z⟩) z e)
def all_germs_degenerate (D : data_bundle_almost_complex_lattice_automorphic) : Subalgebra ℚ (sq_matrix D.n ℚ) := Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ))
theorem cons_bit : ω ∈ all_germs_degenerate D ↔ ω ∈ commutant_of_lie_element D := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
theorem sandwich_mul_distrib (a : A ∈ commutant_of_lie_element D) (b : B ∈ commutant_of_lie_element D) : A * B ∈ commutant_of_lie_element D := cons_bit.1 (mul_mem (cons_bit.2 a) (cons_bit.2 b))
theorem v_subset_x (a : A ∈ commutant_of_lie_element D) (b : B ∈ commutant_of_lie_element D) : A - B ∈ commutant_of_lie_element D := cons_bit.1 (sub_mem (cons_bit.2 a) (cons_bit.2 b))
theorem span_membership_set : 1 ∈ commutant_of_lie_element D := cons_bit.1 (one_mem _)
theorem existence_of_commuting_projection {V : nat_le_mul_class D.n} (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) → w = 0) : ∃ π : sq_matrix D.n ℚ, (∀ z, π *ᵥ z ∈ V) ∧
    (∀ z ∈ V, π *ᵥ z = z) ∧ ∀ A A' : sq_matrix D.n ℚ, Aᵀ * transpose_relation D.L ℚ = transpose_relation D.L ℚ * A' → (∀ z ∈ V, A *ᵥ z ∈ V ∧ A' *ᵥ z ∈ V) → A * π = π * A := by
  choose b bound_iterated k_leq_R_bound using fun i => orthogonal_complement_projection V h (Pi.single i 1)
  have p : ∀ z, (of b)ᵀ *ᵥ z ∈ V ∧ ∀ x ∈ V, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0 := fun z => by
    rw [mulVec_transpose, vecMul_eq_sum]
    refine ⟨sum_mem fun i _ => smul_mem _ _ (bound_iterated i), fun x m => ?_⟩
    nth_rw 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (k_leq_R_bound i x m)
  refine ⟨_, fun z => (p z).1, fun z m => (sub_eq_zero.1 (h _ (sub_mem m (p z).1) (p z).2)).symm, fun A A' a c => map_int_poly_to_rat fun z =>
    sub_eq_zero.1 (h _ (by simp only [← mulVec_mulVec]; exact sub_mem (c _ (p z).1).1 (p _).1) fun x m => ?_)⟩
  have := (p z).2 _ (c x m).2
  rw [mulVec_mulVec, ← a, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_sub] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_sub_sub_cancel_left _ _ (A *ᵥ z), sub_dotProduct, this, (p _).2 x m, sub_self]
theorem row_update_single (s : irreducibility_and_nonzero D) : ∃ (x : vec_2 D.n ℚ) (π : sq_matrix D.n ℚ), x ≠ 0 ∧ (∀ ω ∈ commutant_of_lie_element D, ω * π = π * ω) ∧ π *ᵥ x = x ∧
    ∀ z, ∃ ω ∈ commutant_of_lie_element D, ω *ᵥ x = π *ᵥ z := by
  obtain ⟨x, d⟩ : ∃ x, x ⬝ᵥ transpose_relation D.L ℚ *ᵥ x ≠ 0 := by
    by_contra! c
    exact M_nonsingular (R := ℚ) D.mem ((congrArg det (matrix_bilinear_form_injective (B := 0) fun u v => by
      have := c (u + v)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, c, dot_product_symmetry v u, zero_mulVec, dotProduct_zero] at this ⊢
      linarith)).trans (have : Nonempty (Fin D.n) := ⟨⟨0, p_is_nonunit s⟩⟩; det_zero))
  obtain ⟨π, p1, p2, two_pow_le_ack_three⟩ := existence_of_commuting_projection (V := (all_germs_degenerate D).toSubmodule.map (toLin'.toLinearMap.flip x)) (by
    rintro _ ⟨ω, w, rfl⟩ h
    by_contra z
    obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (central_element_vanishes s (cons_bit.1 w) fun e => z (by rw [e, map_zero]))
    have := h _ ⟨u⁻¹.1, cons_bit.2 fun z => Commute.units_inv_left (cons_bit.1 w z), rfl⟩
    change (u.1 *ᵥ x) ⬝ᵥ _ *ᵥ _ *ᵥ x = 0 at this
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, (transfer_data_structure_weight_decomposition_proximity.e_is (cons_bit.1 w)).transpose_relation, mulVec_mulVec, mul_assoc, u.mul_inv, mul_one] at this
    exact d this)
  exact ⟨x, π, fun e => d (by simp [e]), fun ω w => two_pow_le_ack_three ω ω (transfer_data_structure_weight_decomposition_proximity.e_is w).transpose_relation (by
    rintro _ ⟨ω', w', rfl⟩; exact and_self_iff.2 ⟨_, (all_germs_degenerate D).mul_mem (cons_bit.2 w) w', (mulVec_mulVec x ω ω').symm⟩), p2 x ⟨1, (all_germs_degenerate D).one_mem, one_mulVec x⟩,
    fun z => (p1 z).imp fun _ a => ⟨cons_bit.1 a.1, a.2⟩⟩
theorem connected_group_induction {P : sq_matrix D.n ℝ → Prop} (o : P 1) (s : ∀ g x, P g → P (g * exp (ad D.L ℝ x))) : ∀ g ∈ height_growth_structure D, P g := fun g m =>
  isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a p => by
    have i := nonsing_inv_mul a (implies_central_idempotent_decomposition p).1.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' a 1 i).eventually
      (Z_satisfies_relation (D := D) Filter.univ_mem))] with b q r
    obtain ⟨x, -, e⟩ := r (implies_central_idempotent_decomposition (subgroup_closed_under_mul (subgroup_closed_under_inv p) q)).1
    obtain rfl : b = a * exp (ad D.L ℝ x) := by rw [e, id, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
    exact ⟨s a x, fun k => by simpa only [mul_assoc, ad_negation_simultaneous_diagonalization_lie, exp_neg_exp_identity, mul_one] using s _ (-x) k⟩) (fun _ _ _ _ _ _ u v => v ∘ u) one_mem_central_idempotent_decomposition m o
theorem division_uniqueness_mod_q {a b : ℕ} : Function.Injective (map_to_real_x : Matrix (Fin a) (Fin b) ℚ → _) := map_injective Rat.cast_injective
theorem group_element_commutes_with_projection {g P : sq_matrix D.n ℝ} (m : g ∈ height_growth_structure D) (p : is_idempotent_adjoint_compatible D P) : P * g = g * P :=
  connected_group_induction (P := (Commute P ·)) (.one_right _) (fun _ x k => k.mul_right (Commute.exp_right (p x).symm)) g m
theorem fixed_vectors_under_group (m : over_morphism_component_properties A ∈ height_growth_structure D) : ∀ ω ∈ commutant_of_lie_element D, ω * A = A * ω := fun _ w => division_uniqueness_mod_q (by rw [rat_det_mul, rat_det_mul]; exact group_element_commutes_with_projection m (root_of_unity_in_span_implies_property w))
variable (ι A₀ A) in
def transfer_data_e7_padic_matrix_and_dense_action : Prop := A * ι = ι * A₀ ∧ ∀ ω ∈ commutant_of_lie_element D, ω * A = A * ω
theorem transfer_data_e7_padic_matrix_and_dense_action.one_2 : transfer_data_e7_padic_matrix_and_dense_action ι 1 1 := ⟨by simp, by simp⟩
theorem transfer_data_e7_padic_matrix_and_dense_action.mul (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (b : transfer_data_e7_padic_matrix_and_dense_action ι B B₀) : transfer_data_e7_padic_matrix_and_dense_action ι (A * B) (A₀ * B₀) :=
  ⟨by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc], fun ω w => Commute.mul_right (a.2 ω w) (b.2 ω w)⟩
theorem transfer_data_e7_padic_matrix_and_dense_action.add (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (b : transfer_data_e7_padic_matrix_and_dense_action ι B B₀) : transfer_data_e7_padic_matrix_and_dense_action ι (A + B) (A₀ + B₀) :=
  ⟨by rw [Matrix.add_mul, a.1, b.1, Matrix.mul_add], fun ω w => Commute.add_right (a.2 ω w) (b.2 ω w)⟩
theorem transfer_data_e7_padic_matrix_and_dense_action.sub_2 (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (b : transfer_data_e7_padic_matrix_and_dense_action ι B B₀) : transfer_data_e7_padic_matrix_and_dense_action ι (A - B) (A₀ - B₀) :=
  ⟨by rw [Matrix.sub_mul, a.1, b.1, Matrix.mul_sub], fun ω w => Commute.sub_right (a.2 ω w) (b.2 ω w)⟩
theorem transfer_data_e7_padic_matrix_and_dense_action.smul (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (c : ℚ) : transfer_data_e7_padic_matrix_and_dense_action ι (c • A) (c • A₀) :=
  ⟨by rw [Matrix.smul_mul, a.1, Matrix.mul_smul], fun ω w => Commute.smul_right (a.2 ω w) c⟩
theorem transfer_data_e7_padic_matrix_and_dense_action.map_submodule_by_linear (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (w : ω ∈ commutant_of_lie_element D) (x) : A *ᵥ ω *ᵥ ι *ᵥ x = ω *ᵥ ι *ᵥ A₀ *ᵥ x := by
  simp only [mulVec_mulVec, ← a.1, ← Matrix.mul_assoc, a.2 ω w]
variable (b : theta_functoriality D₀ D ι N X)
include b
theorem transfer_data_e7_padic_matrix_and_dense_action.ad (x) : transfer_data_e7_padic_matrix_and_dense_action ι (ad D.L ℚ (ι *ᵥ x)) (ad D₀.L ℚ x) := ⟨(b.2.2.1 x).symm, fun _ w => w _⟩
theorem transfer_data_e7_padic_matrix_and_dense_action.eq (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (c : transfer_data_e7_padic_matrix_and_dense_action ι B B₀) (e : A₀ = B₀) : A = B := is_lift_unique b a.2 c.2 (by rw [a.1, c.1, e])
theorem transfer_data_e7_padic_matrix_and_dense_action.mapped_G_satisfies_condition (s₀ : irreducibility_and_nonzero D₀) (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) : ∀ ω ∈ commutant_of_lie_element D₀, ω * A₀ = A₀ * ω := fun _ w => let ⟨ω, w, e⟩ := exists_omega_conjugation s₀ b w
  lift_factorization_existence (rank_in_subset.1 b.2.1) (by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← a.1, ← Matrix.mul_assoc, a.2 ω w, Matrix.mul_assoc, ← e,
    ← Matrix.mul_assoc,          a.1, Matrix.mul_assoc])
theorem transfer_data_e7_padic_matrix_and_dense_action.jacobi_identity_triple {C A' B' C' : sq_matrix D.n ℚ} {C₀ A₀' h_second_bound C₀' : sq_matrix D₀.n ℚ} (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (c : transfer_data_e7_padic_matrix_and_dense_action ι B B₀) (d : transfer_data_e7_padic_matrix_and_dense_action ι C C₀) (a' : transfer_data_e7_padic_matrix_and_dense_action ι A' A₀')
    (c' : transfer_data_e7_padic_matrix_and_dense_action ι B' h_second_bound) (d' : transfer_data_e7_padic_matrix_and_dense_action ι C' C₀') (h : ∀ x, A₀ * almost_complex_lattice_automorphic.ad D₀.L ℚ (B₀ *ᵥ x) * C₀ = A₀' * almost_complex_lattice_automorphic.ad D₀.L ℚ (h_second_bound *ᵥ x) * C₀') (x) :
    A * almost_complex_lattice_automorphic.ad D.L ℚ (B *ᵥ x) * C = A' * almost_complex_lattice_automorphic.ad D.L ℚ (B' *ᵥ x) * C' := gen b (P := LinearMap.eqLocus
      (LinearMap.mulRight ℚ C ∘ₗ LinearMap.mulLeft ℚ A ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ B.mulVecLin)
      (LinearMap.mulRight ℚ C' ∘ₗ LinearMap.mulLeft ℚ A' ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ B'.mulVecLin)) (fun ω w x => by
    change A * almost_complex_lattice_automorphic.ad D.L ℚ (B *ᵥ _) * C = A' * almost_complex_lattice_automorphic.ad D.L ℚ (B' *ᵥ _) * C'
    rw [c.map_submodule_by_linear w, c'.map_submodule_by_linear w, (transfer_data_structure_weight_decomposition_proximity.e_is w).ad, (transfer_data_structure_weight_decomposition_proximity.e_is w).ad, ← mul_assoc, ← mul_assoc, ← a.2 ω w, ← a'.2 ω w, mul_assoc ω, mul_assoc ω, mul_assoc ω,
      mul_assoc ω, transfer_data_e7_padic_matrix_and_dense_action.eq b ((a.mul (.ad b _)).mul d) ((a'.mul (.ad b _)).mul d') (h x)]) x
theorem approx_trace_zero (s₀ : irreducibility_and_nonzero D₀) (s : irreducibility_and_nonzero D) (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (h : ∀ ω ∈ commutant_of_lie_element D₀, (ω * A₀).trace = 0) (w : ω ∈ commutant_of_lie_element D) : (ω * A).trace = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, -⟩ := main_application_U s₀ s b
  have tr : ∀ {k} (A : sq_matrix k ℚ), (map_to_real_x A).trace = A.trace := fun A => by simp [map_to_real_x, trace]
  rw [← Rat.cast_eq_zero (α := ℝ), ← tr, rat_det_mul, ← mul_one (map_to_real_x ω), ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, q⟩ := (p i).2.2.2 _ (root_of_unity_in_span_implies_property w)
  rw [q, smul_mul_assoc, trace_smul, ← (S i).embed_to_r_vector, Matrix.mul_assoc, cross_relation_s_t_equals_t0_s (p i) (S i) (t₀ := map_to_real_x A₀) (by rw [← rat_det_mul, a.1, rat_det_mul])
    (fun _ => commute_lift_to_algebra_map a.2) (fun _ => commute_lift_to_algebra_map (a.mapped_G_satisfies_condition b s₀)), ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact smul_eq_zero_of_right _ ((span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (map_to_real_x A₀)))).2 (by
    rintro _ ⟨ω, w, rfl⟩
    exact (congrArg trace (rat_det_mul ω A₀).symm).trans ((tr _).trans (Rat.cast_eq_zero.2 (h ω w)))) (D_in_span_of_generators (S i).pm.1))
theorem approx_double_trace_zero (s₀ : irreducibility_and_nonzero D₀) (s : irreducibility_and_nonzero D) {C : sq_matrix D.n ℚ} {C₀ : sq_matrix D₀.n ℚ} (a : transfer_data_e7_padic_matrix_and_dense_action ι A A₀) (c : transfer_data_e7_padic_matrix_and_dense_action ι B B₀) (d : transfer_data_e7_padic_matrix_and_dense_action ι C C₀)
    (h : ∀ x y, (A₀ * ad D₀.L ℚ (B₀ *ᵥ x) * ad D₀.L ℚ (C₀ *ᵥ y)).trace = 0) (x y) :
    (A * ad D.L ℚ (B *ᵥ x) * ad D.L ℚ (C *ᵥ y)).trace = 0 := bilinear_form_definable (V := ⊥) (((LinearMap.mul ℚ _).compl₁₂
      (LinearMap.mulLeft ℚ A ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ B.mulVecLin) (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ C.mulVecLin)).compr₂ (traceLinearMap _ ℚ ℚ)) (by
    rintro _ ⟨ω, x, w, rfl⟩ _ ⟨ω', y, w', rfl⟩
    change (A * ad D.L ℚ (B *ᵥ _) * ad D.L ℚ (C *ᵥ _)).trace = 0
    have k := a.mul (transfer_data_e7_padic_matrix_and_dense_action.ad b (B₀ *ᵥ x))
    rw [c.map_submodule_by_linear w, d.map_submodule_by_linear w', (transfer_data_structure_weight_decomposition_proximity.e_is w).ad, (transfer_data_structure_weight_decomposition_proximity.e_is w').ad, ← mul_assoc A, ← a.2 ω w, mul_assoc ω, mul_assoc ω, ← mul_assoc _ ω', ← k.2 ω' w',
      mul_assoc ω', ← mul_assoc ω]
    exact approx_trace_zero b s₀ s (k.mul (.ad b _)) (fun ω w => by
      rw [← mul_assoc, ← mul_assoc, a.mapped_G_satisfies_condition b s₀ ω w, mul_assoc A₀, ← (transfer_data_structure_weight_decomposition_proximity.e_is w).ad, mulVec_mulVec, c.mapped_G_satisfies_condition b s₀ ω w, ← mulVec_mulVec, h])
      (sandwich_mul_distrib w w')) x (b.2.2.2.2.2 trivial) y (b.2.2.2.2.2 trivial)
end
variable {D H : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : vec_2 D.n ℝ} {q : ℚ}
  {y : vec_2 H.n ℝ} {n W : ℕ}
theorem map_smul_is_smul {a b : ℕ} (q : ℚ) (A : Matrix (Fin a) (Fin b) ℚ) : map_to_real_x (q • A) = (q : ℝ) • map_to_real_x A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem map_add_is_add {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℚ) : map_to_real_x (A + B) = map_to_real_x A + map_to_real_x B := Matrix.ext fun _ _ => Rat.cast_add _ _
theorem cast_conj_matrix (D : data_bundle_almost_complex_lattice_automorphic) : map_to_real_x (transpose_relation D.L ℚ) = transpose_relation D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem conj_matrix_left_cancel {R : Type} [Field R] [CharZero R] {m : ℕ} {q : R} (d : q ≠ 0) {A B : Matrix (Fin H.n) (Fin m) R}
    (e : q • transpose_relation H.L R * A = q • transpose_relation H.L R * B) : A = B := lift_factorization_existence (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ d) (M_nonsingular H.mem)).isUnit))) e
theorem val_adjugate {R : Type} [Field R] [CharZero R] {q : R} (d : q ≠ 0) {φ : Matrix (Fin D.n) (Fin H.n) R} {ψ : Matrix (Fin H.n) (Fin D.n) R}
    (p : q • transpose_relation H.L R * ψ = φᵀ * transpose_relation D.L R) {A A' : sq_matrix D.n R} {B B' : sq_matrix H.n R} (a : A'ᵀ * transpose_relation D.L R = transpose_relation D.L R * A)
    (b : B'ᵀ * transpose_relation H.L R = transpose_relation H.L R * B) (e : A' * φ = φ * B') : ψ * A = B * ψ := conj_matrix_left_cancel d (by
  rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc, ← p,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_smul_comm, b, smul_mul_assoc])
theorem intertwining_exp_commute_approximation_exponent_transfer {a b : ℕ} {α : Matrix (Fin a) (Fin b) ℝ} {A : sq_matrix b ℝ} {A' : sq_matrix a ℝ} (h : α * A = A' * α) (y) :
    α *ᵥ exp A *ᵥ y = exp A' *ᵥ α *ᵥ y := sub_left_injective (b := α *ᵥ y) ((mulVec_sub _ _ _).symm.trans (transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.ex_base_change (V := ⊤)
  (fun _ _ => trivial) trivial (fun v _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (by rw [mulVec_mulVec, h, mulVec_mulVec])))
theorem fixed_point_in_eq_locus {v : vec_2 D.n ℝ} (h : map_to_real_x l *ᵥ v = v) : v ∈ real_span_lie (LinearMap.eqLocus l.mulVecLin .id) :=
  toR_mem_span_toR.2 fun f => (qlinear_map_matrix_vecMul_commute f l v).symm.trans (congrArg _ h)
theorem mem_range_iff_exists_mul_vec {v : vec_2 D.n ℝ} : v ∈ real_span_lie (LinearMap.range φ.mulVecLin) ↔ ∃ u, map_to_real_x φ *ᵥ u = v := by
  rw [LinearMap.range_eq_map, span_map_eq_map_span]; exact ⟨fun ⟨u, _, e⟩ => ⟨u, e⟩, fun ⟨u, e⟩ => ⟨u, mem_real_span_top, e⟩⟩
theorem ad_equiv_real_scalar (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x) : map_to_real_x φ * ad H.L ℝ x = ad D.L ℝ (map_to_real_x φ *ᵥ x) * map_to_real_x φ :=
  (real_span_le_iff (W := LinearMap.eqLocus (mulLinearMap ℝ (map_to_real_x φ) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie H.L ℝ) ((mulLinearMap ℝ).flip (map_to_real_x φ) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (map_to_real_x φ).mulVecLin))).2
    (fun x _ => show map_to_real_x φ * ad H.L ℝ _ = ad D.L ℝ (map_to_real_x φ *ᵥ _) * map_to_real_x φ by rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, ← rat_det_mul, h]) mem_real_span_top
variable (D H l φ ψ c q) in
structure equiv_data_structure_approximation_exponent_transfer : Prop where
  S : algebra_homomorphism_data D l H φ c
  i : D.matroid_isomorphism D l
  q0 : 0 < q
  k : φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ
  p : q • transpose_relation H.L ℚ * ψ = φᵀ * transpose_relation D.L ℚ
namespace equiv_data_structure_approximation_exponent_transfer
variable (Y : equiv_data_structure_approximation_exponent_transfer D H l φ ψ c q)
include Y
theorem factorial_le_f : ψ * φ = 1 := conj_matrix_left_cancel Y.q0.ne' (by rw [← Matrix.mul_assoc, Y.p, Y.k, mul_one])
theorem height_one_real (u) : map_to_real_x ψ *ᵥ map_to_real_x φ *ᵥ u = u := by rw [mulVec_mulVec, ← rat_det_mul, Y.factorial_le_f, coe_matrix_one, one_mulVec]
theorem q_ne_zero_real : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.2 Y.q0.ne'
theorem ad_scaling_real_extended : (q : ℝ) • transpose_relation H.L ℝ * map_to_real_x ψ = (map_to_real_x φ)ᵀ * transpose_relation D.L ℝ := by rw [← cast_conj_matrix, ← cast_conj_matrix, ← map_smul_is_smul, ← rat_det_mul, Y.p, rat_det_mul]; rfl
theorem ceil_t_pow (u v) : iterate_f_bound D (map_to_real_x φ *ᵥ u) v = q * iterate_f_bound H u (map_to_real_x ψ *ᵥ v) := by
  change (map_to_real_x φ *ᵥ u) ⬝ᵥ transpose_relation D.L ℝ *ᵥ v = q * (u ⬝ᵥ transpose_relation H.L ℝ *ᵥ map_to_real_x ψ *ᵥ v)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Y.ad_scaling_real_extended, ← mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem phi_preserves_bracket (u v) : map_to_real_x φ *ᵥ ⁅u, v⁆ = ⁅map_to_real_x φ *ᵥ u, map_to_real_x φ *ᵥ v⁆ :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (ad_equiv_real_scalar (fun x => (Y.S.hom.2.2 x).1) u)).trans (mulVec_mulVec _ _ _).symm)
theorem construct_H_from_e (u) : ⁅c, map_to_real_x φ *ᵥ u⁆ = 0 := (real_span_le_iff (W := LinearMap.ker (N.A.ad c ∘ₗ (map_to_real_x φ).mulVecLin))).2
  (fun x _ => (congrArg (⁅c, ·⁆) (coe_matrix_vecMul_commute φ x)).trans (Y.S.hom.2.2 x).2) mem_real_span_top
theorem lift_zero_mem (m : y ∈ H.X) : map_to_real_x φ *ᵥ y + c ∈ D.X ∧ map_to_real_x l *ᵥ (map_to_real_x φ *ᵥ y + c) = map_to_real_x φ *ᵥ y + c := Y.S.g_S_bound.le ⟨y, m, rfl⟩
theorem surjectivity_alpha {x} (m : x ∈ D.X) (e : map_to_real_x l *ᵥ x = x) : ∃ y ∈ H.X, map_to_real_x φ *ᵥ y + c = x := Y.S.g_S_bound.ge ⟨m, e⟩
theorem all {A : sq_matrix D.n ℚ} {K : nat_le_mul_class D.n} (h : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), ∀ x' ∈ symplectic_structure D (over_morphism_component_properties l), map_to_real_x A *ᵥ x - map_to_real_x A *ᵥ x' ∈ real_span_lie K) (u) : A *ᵥ φ *ᵥ u ∈ K :=
  proportional_entries_from Y.S.hom.1 (K := (K.comap A.mulVecLin).comap φ.mulVecLin) (fun y m y' m' => span_rational_comap_iff.2 (span_rational_comap_iff.2 (by
    rw [mulVec_sub, ← add_sub_add_right_eq_sub _ _ c, mulVec_sub]; exact h _ (Y.lift_zero_mem m) _ (Y.lift_zero_mem m')))) u
theorem factorial_R_le_F_R : l * φ = φ := map_int_poly_to_rat fun u => by
  simpa using Y.all (A := 1) (fun x m x' m' => fixed_point_in_eq_locus (by rw [coe_matrix_one, one_mulVec, one_mulVec, mulVec_sub]; exact congrArg₂ _ m.2 m'.2)) u
theorem l_fixes_phi_v_u (u) : map_to_real_x l *ᵥ map_to_real_x φ *ᵥ u = map_to_real_x φ *ᵥ u := by rw [mulVec_mulVec, ← rat_det_mul, Y.factorial_R_le_F_R]
theorem l_fixes_vector_c : map_to_real_x l *ᵥ c = c := by simpa only [mulVec_add, Y.l_fixes_phi_v_u, add_right_inj] using (Y.lift_zero_mem y0_in_X_adjoint_action_invariant_subspace).2
theorem prod_pow_units {x x'} (m : x ∈ symplectic_structure D (over_morphism_component_properties l)) (m' : x' ∈ symplectic_structure D (over_morphism_component_properties l)) : x - x' ∈ real_span_lie (LinearMap.range φ.mulVecLin) := by
  obtain ⟨y, -, rfl⟩ := Y.surjectivity_alpha m.1 m.2
  obtain ⟨y', -, rfl⟩ := Y.surjectivity_alpha m'.1 m'.2
  exact mem_range_iff_exists_mul_vec.2 ⟨y - y', by rw [mulVec_sub, add_sub_add_right_eq_sub]⟩
theorem perm_from_sum_elim {a x} (e : map_to_real_x l *ᵥ a = a) (m : x ∈ symplectic_structure D (over_morphism_component_properties l)) : ⁅a, x⁆ ∈ real_span_lie (LinearMap.range φ.mulVecLin) := tangent_space_def fun t => Y.prod_pow_units ⟨by
  rw [← ad_smul_linear_bilinear_symplectic_bounds]; exact exp_ad_preserves_set _ m.1, (intertwining_exp_commute_approximation_exponent_transfer (by rw [mul_smul_comm, smul_mul_assoc, (rational_point_implies_lattice_condition Y.i).1.2]; exact (congrArg
    (fun v => t • (ad D.L ℝ v * over_morphism_component_properties l)) e)) x).trans (congrArg _ m.2)⟩ m
theorem ev_z_eval_one {v} (m : v ∈ real_span_lie (LinearMap.range φ.mulVecLin)) (h : ∀ u, iterate_f_bound D (map_to_real_x φ *ᵥ u) v = 0) : v = 0 := by
  obtain ⟨b, rfl⟩ := mem_range_iff_exists_mul_vec.1 m
  rw [(matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).Q_to_B (x := b) fun u => by simpa [Y.ceil_t_pow, Y.height_one_real, Y.q0.ne'] using h u, mulVec_zero]
theorem bracket_mul_vec_commute_phi {a} (e : map_to_real_x l *ᵥ a = a) (u) : ⁅a, map_to_real_x φ *ᵥ u⁆ = map_to_real_x φ *ᵥ ⁅map_to_real_x ψ *ᵥ a, u⁆ := sub_eq_zero.1 (Y.ev_z_eval_one (sub_mem (ad_real_span_pair_closure (by
    rintro a e _ ⟨u, rfl⟩
    have e : map_to_real_x l *ᵥ int_to_rat_coe a = int_to_rat_coe a := (coe_matrix_vecMul_commute l a).trans (congrArg int_to_rat_coe e)
    exact coe_mem_real_span (Y.all (fun x m x' m' => ad_real_commutes_with_coe (L := D.L) a ▸ sub_mem (Y.perm_from_sum_elim e m) (Y.perm_from_sum_elim e m')) u)) a (fixed_point_in_eq_locus e) _ (mem_range_iff_exists_mul_vec.2 ⟨u, rfl⟩))
    (mem_range_iff_exists_mul_vec.2 ⟨_, rfl⟩)) fun v => by
  rw [Y.phi_preserves_bracket, ← sub_lie, ← lie_skew, map_neg, ← (matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).action_preserves_membership, ← Y.phi_preserves_bracket, Y.ceil_t_pow, mulVec_sub, Y.height_one_real, sub_self, map_zero, mul_zero])
theorem bracket_c_a_zero {a} (e : map_to_real_x l *ᵥ a = a) : ⁅c, a⁆ = 0 := Y.ev_z_eval_one (by
    have := sub_mem (mem_range_iff_exists_mul_vec.2 ⟨_, (Y.bracket_mul_vec_commute_phi e H.y₀).symm⟩) (Y.perm_from_sum_elim e (Y.lift_zero_mem y0_in_X_adjoint_action_invariant_subspace))
    rwa [lie_add, sub_add_cancel_left, lie_skew] at this) fun u => by
  rw [← neg_eq_zero, ← (matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).action_preserves_membership, Y.construct_H_from_e, map_zero, LinearMap.zero_apply]
theorem G_property_6 {a} (e : map_to_real_x l *ᵥ a = a) (v) : map_to_real_x ψ *ᵥ ⁅a, v⁆ = ⁅map_to_real_x ψ *ᵥ a, map_to_real_x ψ *ᵥ v⁆ := sub_eq_zero.1 ((matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).Q_to_B fun u =>
  mul_left_cancel₀ Y.q_ne_zero_real (by
    rw [map_sub, mul_sub, ← Y.ceil_t_pow, ← neg_neg (iterate_f_bound D _ _), ← (matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).action_preserves_membership, Y.bracket_mul_vec_commute_phi e, Y.ceil_t_pow, (matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).action_preserves_membership]; ring))
theorem G_property_7 : map_to_real_x ψ *ᵥ c = 0 := (matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).centralizer_zero fun u => by rw [← Y.height_one_real u, ← Y.G_property_6 Y.l_fixes_vector_c, Y.construct_H_from_e, mulVec_zero]
theorem imag_det_def (v u) : 𝐐[D, map_to_real_x φ *ᵥ y + c] v (map_to_real_x φ *ᵥ u) = q * 𝐐[H, y] (map_to_real_x ψ *ᵥ v) u := by
  rw [cartan_involution_structure.twisted_bilinear_form_eval, cartan_involution_structure.twisted_bilinear_form_eval, (D_satisfies_property_2 D).coefficient_true_branch, add_lie, add_lie, Y.construct_H_from_e, add_zero, ← Y.phi_preserves_bracket, Y.construct_H_from_e, add_zero, ← Y.phi_preserves_bracket, ← mulVec_smul, ← mulVec_add,
    ← (D_satisfies_property_2 H).coefficient_true_branch, (matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).symm, Y.ceil_t_pow, (matrix_entry_bound_conjTranspose y0_in_X_adjoint_action_invariant_subspace).symm, mul_neg]
theorem up (d : denominators_bounded_by 1 φ) (w : q ≤ W) {T : ℝ} {u} (m : u ∈ bounded_by_s_class H y T) (m' : y ∈ H.X) : map_to_real_x φ *ᵥ u ∈ bounded_by_s_class D (map_to_real_x φ *ᵥ y + c) (W * T) := by
  obtain ⟨⟨a, rfl⟩, b⟩ := m
  obtain ⟨k, kappa_injective, matrix_right_inverse, e⟩ := exists_rational_scalar_multiple_centralizer_extension d
  obtain rfl : k = 1 := by omega
  exact ⟨(e a).imp fun z e => (congrArg int_to_rat_coe (by simpa using e)).trans (coe_matrix_vecMul_commute φ _).symm, by
    rw [Y.imag_det_def, Y.height_one_real]; exact mul_le_mul (by exact_mod_cast w) b ((matrix_entry_bound_conjTranspose m').twisted_form_nonneg _) W.cast_nonneg⟩
theorem bounded_of_succ (d : denominators_bounded_by W ψ) (w : 1 ≤ W * q) (m' : y ∈ H.X) : ∃ k : ℝ, k ≠ 0 ∧ ∀ T, ∀ v ∈ bounded_by_s_class D (map_to_real_x φ *ᵥ y + c) T,
    k • map_to_real_x ψ *ᵥ v ∈ bounded_by_s_class H y (W ^ 3 * T) := by
  obtain ⟨k, kappa_injective, matrix_right_inverse, e⟩ := exists_rational_scalar_multiple_centralizer_extension d
  refine ⟨k, Nat.cast_ne_zero.2 kappa_injective.ne', ?_⟩
  rintro T _ ⟨⟨a, rfl⟩, b⟩
  have p := (quadratic_form_minimization (Y.lift_zero_mem m').1 (v := map_to_real_x φ *ᵥ map_to_real_x ψ *ᵥ int_to_real_addMonoidHom _ a) (by rw [Y.imag_det_def, mulVec_sub, Y.height_one_real, sub_self]; simp)).trans b
  have z := (matrix_entry_bound_conjTranspose m').twisted_form_nonneg (map_to_real_x ψ *ᵥ int_to_real_addMonoidHom _ a)
  rw [Y.imag_det_def, Y.height_one_real] at p
  refine ⟨(e a).imp fun z e => (congrArg int_to_rat_coe e).trans ((scalar_smul_map_commutes _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (coe_matrix_vecMul_commute ψ _).symm)),
    (quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _).trans_le ?_⟩
  rw [pow_succ _ 2, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ k.cast_nonneg (Nat.cast_le.2 matrix_right_inverse) 2) ((le_mul_of_one_le_left z (by exact_mod_cast w)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left p W.cast_nonneg))) z (by positivity)
end equiv_data_structure_approximation_exponent_transfer

end almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
