import Proofs.cayley_transform_lie_construction
import Proofs.lie_algebra_rat_cast

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.cayley_transform_lie_construction
open Matrix Set Complex Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.transcendence_degree
variable {D : data_bundle_almost_complex_lattice_automorphic} {y y' : vec_2 D.n ℝ} {G G' : sq_matrix D.n ℂ} {u w : vec_2 D.n ℂ} {a b : ℂ}

theorem operator_action_on_eigenvector (h : p_adic_condition y a u) : D.filter_add_step y *ᵥ u = (-(2⁻¹ * (I * a + a * a))) • u := by
  simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, neg_mulVec, smul_mulVec, add_mulVec, sq, ← mulVec_mulVec, show D.embed_right_real y *ᵥ u = a • u from h, mulVec_smul]
  module
theorem pm_fixes_vector (h : p_adic_condition y (-I) u) : D.pm y *ᵥ u = u := by
  simp only [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, show D.embed_right_real y *ᵥ u = -I • u from h, mulVec_smul, smul_smul, ← sub_smul]
  rw [show (2 : ℂ)⁻¹ * (I * -I - -I * -I) = 1 by linear_combination -I_mul_I, one_smul]
theorem commutation_relations (g : L.parabolic_automorphism_structure D.L G) (e : G *ᵥ unit_conjugate y = unit_conjugate y') : G * D.pm y = D.pm y' * G ∧ G * D.filter_add_step y = D.filter_add_step y' * G := by
  have a : G * D.embed_right_real y = D.embed_right_real y' * G := by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, g, e, data_bundle_almost_complex_lattice_automorphic.embed_right_real]
  have b : G * D.embed_right_real y ^ 2 = D.embed_right_real y' ^ 2 * G := by rw [sq, sq, ← mul_assoc, a, mul_assoc, a, mul_assoc]
  simp only [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.filter_add_step, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, a, b, and_self]
theorem jacobian_norm_measure_invariance (g : L.parabolic_automorphism_structure D.L G) (i : G * G' = 1) (e₀ : G *ᵥ unit_conjugate D.y₀ = unit_conjugate D.y₀) (e : G *ᵥ unit_conjugate y = unit_conjugate y') :
    D.co D.y₀ y' = G *ᵥ D.co D.y₀ y := by
  have n := isUnit_det_of_right_inverse i
  have a := (commutation_relations g e).1
  have b := (commutation_relations g e₀).1
  have c : D.pm y' * D.pm D.y₀ + (1 - D.pm y') * (1 - D.pm D.y₀) = G * (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) * G⁻¹ := by
    rw [← mul_nonsing_inv_cancel_right G (_ + _) n]
    congr 1
    linear_combination (norm := noncomm_ring) a + b - 2 * (a * D.pm D.y₀) - 2 * (D.pm y' * b)
  rw [data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.co, c, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ n, mulVec_smul, ← congrArg (D.pm y' *ᵥ ·) e₀]
  simp only [mulVec_mulVec, ← a, mul_assoc, nonsing_inv_mul_cancel_left _ _ n]
theorem det_formula_via_eigenvector (ch : N.arc_relation_property) (g : L.parabolic_automorphism_structure D.L G) (e₀ : G *ᵥ unit_conjugate D.y₀ = unit_conjugate D.y₀) (h : y ∈ D.X) :
    D.twisted_determinant G y = (G * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀)).det := by
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have x : p_adic_condition D.y₀ (-I) (D.co D.y₀ y) := (((ch D).1 _ y0_in_domain_X).2 y h).1 ▸ pm_shifts_eigenvalue y0_in_domain_X _
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, ← (commutation_relations g e₀).2, mul_assoc, mul_assoc]
  refine congrArg (fun M => (G * M + (1 - D.filter_add_step D.y₀)).det) (ext_iff_mulVec.2 fun v => ?_)
  have p := shifts_eigenvalue y0_in_domain_X v
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, operator_action_on_eigenvector p, operator_action_on_eigenvector (x.commutator_x p),
    operator_action_on_eigenvector (x.commutator_x (x.commutator_x p))]
  simp [← two_mul]
theorem j_det_eq_N {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (vec_2 D.n ℂ)) {d : ι → ℂ} (h : ∀ i, G *ᵥ e i = d i • e i) :
    G.det = ∏ i, d i := by
  classical
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix e, ← det_diagonal]
  exact congrArg det (Matrix.ext fun i j => by
    by_cases q : i = j <;> simp [LinearMap.toMatrix_apply, h, q])
theorem inverse_in_L_when_nonzero {𝔱} (ρ : triangular_group_structure D 𝔱) (g : L.parabolic_automorphism_structure D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) (σ) :
    l (σ, 2) * l (σ, 0) = 1 := by_contra fun z => by
  have k : ∀ j, ρ.e j ⬝ᵥ transpose_relation D.L ℂ *ᵥ ρ.e (σ, 0) = 0 := fun j => by_contra fun d => by
    have t := ad_skew_orthogonality (L := D.L) (ρ.e (σ, 1)) (ρ.e j) (ρ.e (σ, 0))
    rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul, smul_eq_mul, smul_eq_mul, mul_left_inj' d] at t
    obtain ⟨τ, c⟩ := j
    obtain rfl : σ = τ := by_contra fun q => by simp [q] at t
    obtain rfl : c = 2 := Fin.ext (Nat.cast_injective (R := ℂ) (by simp at t ⊢; linear_combination -t))
    have := congrArg (fun M => ρ.e (σ, 2) ⬝ᵥ M *ᵥ ρ.e (σ, 0)) (g.transpose_relation i)
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec _ Gᵀ, vecMul_transpose, h, h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    exact z this
  refine ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (M_nonsingular (R := ℂ) D.mem) (dotProduct_eq_zero_iff.1 fun v => ?_))
  rw [dotProduct_comm, ← ρ.e.sum_repr v]
  simp only [sum_dotProduct, smul_dotProduct, k, smul_zero, Finset.sum_const_zero]
theorem J_weight_eigenvalue_property {𝔱} (ρ : triangular_group_structure D 𝔱) (i) : p_adic_condition D.y₀ (-I * ∑ j, fixed_weight_structure.wt (ρ.J j) i) (ρ.e i) := by
  have := congrArg (fun x => -I • transcendence_degree.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ x *ᵥ ρ.e i) ρ.specialized_chart_implication
  simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
  refine this.trans ?_
  rw [mul_smul, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => ρ.wt _ _)
theorem weight_sum_complement {𝔱} (ρ : triangular_group_structure D 𝔱) (j c) : ∑ k, fixed_weight_structure.wt (ρ.J k) (ρ.J j, c) = 1 - (c.1 : ℂ) := by simp [fixed_weight_structure.wt]
theorem det_times_eigenvalue_product_one {𝔱} (ρ : triangular_group_structure D 𝔱) (g : L.parabolic_automorphism_structure D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) :
    (G * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀)).det * ∏ j, l (ρ.J j, 0) = 1 := by
  have a := j_det_eq_N (G := G * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀)) ρ.e (d := fun k => 1 + (l k - 1) * (2⁻¹ * ((∑ j, fixed_weight_structure.wt (ρ.J j) k) *
    ((∑ j, fixed_weight_structure.wt (ρ.J j) k) - 1)))) fun k => by
      rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, operator_action_on_eigenvector (J_weight_eigenvalue_property ρ k), mulVec_smul, h, one_mulVec]
      generalize ∑ j, fixed_weight_structure.wt (ρ.J j) k = c
      rw [show I * (-I * c) + -I * c * (-I * c) = -(c * (c - 1)) by linear_combination (c * c - c) * I_mul_I]
      module
  rw [a, ← Fintype.prod_of_injective (fun j => (ρ.J j, (2 : Fin 3))) (fun i j q => ρ.J.injective (congrArg Prod.fst q))
    (fun j => l (ρ.J j, 2)) _ ?_ fun j => ?_, ← Finset.prod_mul_distrib]
  · simp only [inverse_in_L_when_nonzero ρ g i h, Finset.prod_const_one]
  · rintro ⟨σ, c⟩ q
    by_cases z : σ ∈ range ρ.J
    · obtain ⟨j, rfl⟩ := z
      rw [weight_sum_complement]
      fin_cases c
      · simp
      · simp
      · exact (q ⟨j, rfl⟩).elim
    · rw [Finset.sum_eq_zero fun j _ => fixed_weight_structure.wt_vanishes_off_diagonal fun r => z ⟨j, r⟩]; simp
  · rw [weight_sum_complement, show (((2 : Fin 3).1 : ℕ) : ℂ) = 2 by simp]
    ring

section
variable {ψ : vec_2 D.n ℂ → vec_2 D.n ℝ} {O : Set (vec_2 D.n ℂ)} (one_le_I_one : IsOpen O)
  (one_le_two_pow_nat : D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) (p : ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y)
theorem determinant_of_identity_is_zero : D.co D.y₀ D.y₀ = 0 := by rw [data_bundle_almost_complex_lattice_automorphic.co, (zero_eigenvec_exists D.y₀).pm (by simp), mulVec_zero, smul_zero]
include one_le_I_one one_le_two_pow_nat p
theorem Z_satisfies_relation (h : D.pm D.y₀ *ᵥ u = u) : ∀ᶠ s : ℂ in 𝓝 0, ψ (s • u) ∈ D.X ∧ D.co D.y₀ (ψ (s • u)) = s • u := by
  refine ((continuous_id.smul (continuous_const (y := u))).continuousAt.eventually_mem (s := O) (one_le_I_one.mem_nhds ?_)).mono fun s m => ?_
  · exact (one_le_two_pow_nat.le ⟨_, mem_connectedComponentIn D.mem, determinant_of_identity_is_zero.trans (zero_smul ℂ u).symm⟩).1
  · obtain ⟨y, one_le_y_x, y2 : _ = s • u⟩ := one_le_two_pow_nat.ge ⟨m, s • u, (mulVec_smul _ _ _).trans (congrArg _ h)⟩
    rw [← y2, p y one_le_y_x]
    exact ⟨one_le_y_x, rfl⟩
theorem dvd_map (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) {F} (f : D.smooth_decay_condition F) : ∃ Λ : vec_2 D.n ℂ →L[ℂ] ℂ, ∀ u, D.pm D.y₀ *ᵥ u = u →
    HasDerivAt (fun s : ℂ => F (ψ (s • u))) (Λ u) 0 := by
  obtain ⟨φ, a, b⟩ := ((ho D).2.1 F f).2.1
  refine ⟨fderiv ℂ φ 0, fun u h => HasDerivAt.congr_of_eventuallyEq ?_ ((Z_satisfies_relation one_le_I_one one_le_two_pow_nat p h).mono fun s m => (b _ m.1).trans
    (congrArg φ m.2))⟩
  simpa only [Function.comp_def, one_smul, id] using (a 0 ⟨_, mem_connectedComponentIn D.mem, determinant_of_identity_is_zero⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℂ)).smul_const u) (zero_smul ℂ u).symm
theorem eigenvector_vanishing {M : ℕ} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base M θ 𝒯) (h : D.pm D.y₀ *ᵥ u = u)
    (d : ∀ (ε : ℂ) i, HasDerivAt (fun s : ℂ => θ (ψ (s • ε • u)) i) (ε * a * θ D.y₀ i) 0) : u = 0 := by_contra fun z => by
  obtain ⟨ε, e0, e⟩ := Metric.eventually_nhds_iff_ball.1 (Z_satisfies_relation one_le_I_one one_le_two_pow_nat p h)
  have z' := smul_ne_zero (ofReal_ne_zero.2 e0.ne') z
  replace e : ∀ t ∈ Metric.ball (0 : ℂ) 1, ψ (t • (ε : ℂ) • u) ∈ D.X ∧ D.co D.y₀ (ψ (t • (ε : ℂ) • u)) = t • (ε : ℂ) • u := fun t m => by
    rw [smul_smul]
    refine e _ ?_
    rw [mem_ball_zero_iff] at m ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg e0.le]
    exact mul_lt_of_lt_one_left e0 m
  replace d := d ε
  generalize (ε : ℂ) • u = u at e d z'
  have index_three := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have k_leq_R_bound : (2 : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]; norm_num
  refine z' (funext fun i => Eq.trans ?_ (B.derivative_injectivity (fun t => ψ (t • u)) ⟨fun i => (differentiableOn_id.mul_const (u i)).congr fun t m =>
    congrFun (e t m).2 i, fun t m => (e t m).1, _, k_leq_R_bound, fun q => z' ?_⟩ (ε * a) (fun i => ?_) i))
  · exact ((hasDerivAt_mul_const (u i)).congr_of_eventuallyEq (mem_of_superset (Metric.isOpen_ball.mem_nhds index_three) fun t m =>
      congrFun (e t m).2 i)).deriv.symm
  · simpa using (e _ k_leq_R_bound).2.symm.trans ((congrArg (D.co D.y₀) q).trans (e _ index_three).2)
  · rw [(d i).deriv, zero_smul, ← determinant_of_identity_is_zero, p _ (mem_connectedComponentIn D.mem)]
end
theorem jet_implies {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (t : ℂˣ) (f : T.R) : D.smooth_decay_condition fun y => T.ev (t • o.sec y) f := by
  obtain ⟨N, g, a, rfl⟩ := T.to_onnf_abbrev f
  choose φ b c using fun j => evaluation_of_section o (a j)
  exact ⟨fun v => ∑ j ∈ Finset.range N, t.1 ^ j * φ j v, DifferentiableOn.fun_sum fun j _ => (b j).const_mul _, fun y m =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => (a j t _).trans (congrArg _ (c j y m)))⟩
theorem tor {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {𝔱} (ρ : triangular_group_structure D 𝔱) {δ} (h : ∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) : L.parabolic_automorphism_structure D.L (matrix_degree_bounded.le_pow_base_bound (o.mat δ)) ∧
    matrix_degree_bounded.le_pow_base_bound (o.mat δ) *ᵥ unit_conjugate D.y₀ = unit_conjugate D.y₀ ∧ ∃ l : _ → ℂ, ∀ i, matrix_degree_bounded.le_pow_base_bound (o.mat δ) *ᵥ ρ.e i = l i • ρ.e i := by
  have g : L.parabolic_automorphism_structure D.L (matrix_degree_bounded.le_pow_base_bound (o.mat δ)) := Top.U.intertwines_ad.bounded_of_le ℂ ((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.1
  have f : ∀ σ, matrix_degree_bounded.le_pow_base_bound (o.mat δ) *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1) := fun σ => Submodule.span_le
    (p := LinearMap.eqLocus (matrix_degree_bounded.le_pow_base_bound (o.mat δ)).mulVecLin .id).2 (image_subset_iff.2 fun a m =>
      (Top.U.matrix_rat_cast_vec_mul (R := ℂ) _ a).trans (congrArg _ (h a m))) (ρ.tor σ)
  refine ⟨g, smul_right_injective _ I_ne_zero ?_, Classical.skolem.1 (fixed_weight_structure.group_element_eigenvalue ρ.wt g f)⟩
  simp only [← mulVec_smul, ρ.specialized_chart_implication, mulVec_sum, f]

theorem matrix_exp_vanishing (ch : N.arc_relation_property) (matrix_entry_bound_conjTranspose : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) : torus_eigenvalue_factorization_condition := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 block_matrix_type is x one_point_to_k => by
  obtain ⟨-, -, -, ⟨O, one_le_I_one, one_le_two_pow_nat⟩, ψ, -, p⟩ := matrix_entry_bound_conjTranspose D
  have y0_in_domain_X := b.1.1
  have B := (C.base M M0 block_matrix_type).1
  obtain ⟨t, rfl⟩ : ∃ t : ℂˣ, x = t • o.sec D.y₀ := one_point_to_k ▸ decomposition_via_projection_section o x
  choose Λ hΛ using fun f => dvd_map one_le_I_one one_le_two_pow_nat p ho (jet_implies o t f)
  have combined_map_first_component : ∀ u : vec_2 D.n ℂ, ψ ((0 : ℂ) • u) = D.y₀ := fun u => by rw [zero_smul, ← determinant_of_identity_is_zero, p _ y0_in_domain_X]
  have perm_cond_apply : ∀ j, D.pm D.y₀ *ᵥ ρ.e (ρ.J j, 0) = ρ.e (ρ.J j, 0) := fun j => pm_fixes_vector (by simpa [weight_sum_complement] using J_weight_eigenvalue_property ρ (ρ.J j, 0))
  refine ⟨fun i => ⟨⟨fun f => Λ f (ρ.e (ρ.J (i.cast o.can.2), 0)), fun f f' => (hΛ _ _ (perm_cond_apply _)).unique (by
    simpa only [map_add] using (hΛ f _ (perm_cond_apply _)).fun_add (hΛ f' _ (perm_cond_apply _)))⟩, fun c f => (hΛ _ _ (perm_cond_apply _)).unique (by
      simp only [map_smul]; exact (hΛ f _ (perm_cond_apply _)).const_mul c.1)⟩, ⟨fun i f f' => (hΛ _ _ (perm_cond_apply _)).unique ?_, fun c₀ c h => ?_⟩,
    fun δ h => ?_⟩
  · have := (hΛ f' _ (perm_cond_apply (i.cast o.can.2))).fun_mul (hΛ f _ (perm_cond_apply (i.cast o.can.2)))
    simp only [combined_map_first_component, ← map_mul, mul_comm f', mul_comm (Λ f' _)] at this
    exact this
  · refine funext (Fintype.linearIndependent_iff.1 (ρ.e.linearIndependent.comp (fun i => (ρ.J (Fin.cast o.can.2 i), 0))
      fun i j q => Fin.cast_injective _ (ρ.J.injective (congrArg Prod.fst q))) c ?_)
    simp only [Function.comp_apply]
    have pu : D.pm D.y₀ *ᵥ ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) = ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) := by
      simp only [mulVec_sum, mulVec_smul, perm_cond_apply]
    replace h : ∀ j, Λ (m.z j) (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) = -(c₀ * T.ev (t • o.sec D.y₀) (m.z j)) := fun j => by
      simp only [map_sum, map_smul, smul_eq_mul]; exact eq_neg_of_add_eq_zero_right (h j)
    obtain ⟨a, e, v, -⟩ := is.deriv_coefficient_vanishing
    obtain ⟨k, kappa_injective : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 (B.model.ne _ y0_in_domain_X)
    choose Θ hΘ using fun i => dvd_map one_le_I_one one_le_two_pow_nat p ho (B.jet_implies i).1
    have r : ∀ y ∈ D.X, ∃ s, s ≠ 0 ∧ ∀ i, T.ev (t • o.sec y) (m.z (e.symm (Fin.cons i fun _ => k))) = s * (C.θ M y i * C.θ M y k ^ a) :=
      fun y q => (v (t • o.sec y)).imp fun s w => ⟨section_value_nonzero m w, fun i => by
        rw [w, hom_identity_action, projection_smul_invariant, (o.sc y q).1, e.apply_symm_apply, Fin.prod_univ_succ]; simp⟩
    refine eigenvector_vanishing one_le_I_one one_le_two_pow_nat p B pu (a := Θ k (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) / C.θ M D.y₀ k) fun ε i =>
      (hΘ i _ (by rw [mulVec_smul, pu])).congr_deriv ?_
    have := (((hΛ (m.z (e.symm (Fin.cons i fun _ => k))) _ pu).fun_mul (hΘ k _ pu)).congr_of_eventuallyEq
      ((Z_satisfies_relation one_le_I_one one_le_two_pow_nat p pu).mono fun s q => by obtain ⟨_, -, w⟩ := r _ q.1; simp only [w]; ring)).unique
      ((hΛ (m.z (e.symm (Fin.cons k fun _ => k))) _ pu).fun_mul (hΘ i _ pu))
    obtain ⟨s, s0, w⟩ := r _ y0_in_domain_X
    simp only [combined_map_first_component, h, w] at this
    rw [map_smul, smul_eq_mul, mul_assoc, div_mul_eq_mul_div]
    exact congrArg _ (eq_div_of_mul_eq kappa_injective (mul_left_cancel₀ (mul_ne_zero s0 (pow_ne_zero a kappa_injective)) (by linear_combination -this)))
  obtain ⟨g, e₀, l, hl⟩ := tor o ρ h
  have i : matrix_degree_bounded.le_pow_base_bound (o.mat δ) * matrix_degree_bounded.le_pow_base_bound (o.mat δ⁻¹) = 1 := (Top.U.matrix_map_rat_cast_mul _ _).symm.trans (by
    rw [← map_mul, mul_inv_cancel, map_one]; exact Top.U.matrix_map_rat_cast_one)
  have cg : ∀ y, matrix_degree_bounded.le_pow_base_bound (o.mat δ) *ᵥ unit_conjugate y = unit_conjugate (matrix_degree_bounded.transpose_2 (o.mat δ) y) := fun y => ((mat_vec_mul_commutes_real_embedding _ y).trans (congrArg (· *ᵥ unit_conjugate y)
    (Matrix.ext fun i j => ofReal_ratCast _))).symm
  obtain ⟨s, -, s2⟩ := (o.sc _ y0_in_domain_X).2 δ
  have s1 : ∀ y ∈ D.X, s • δ • t • o.sec y = t • o.sec (matrix_degree_bounded.transpose_2 (o.mat δ) y) := fun y q => by
    obtain ⟨s', q_bracket_bound, pm_identity⟩ := (o.sc y q).2 δ
    rw [q_bracket_bound, T.mapped_G_satisfies_condition, smul_comm, Units.ext (pm_identity.trans (by rw [s2, det_formula_via_eigenvector ch g e₀ q, det_formula_via_eigenvector ch g e₀ y0_in_domain_X]))]
  refine ⟨s, fun σ => l (σ, 0), fun σ => hl _, ?_, ?_, fun Φ P i f => (hΛ _ _ (perm_cond_apply _)).unique ?_, fun δ' h' => ?_⟩
  · rw [s2, det_formula_via_eigenvector ch g e₀ y0_in_domain_X, ← mul_pow, det_times_eigenvalue_product_one ρ g i hl, one_pow]
  · rw [s1 _ y0_in_domain_X, show matrix_degree_bounded.transpose_2 (o.mat δ) D.y₀ = D.y₀ from funext fun k => ofReal_injective (congrFun ((cg _).symm.trans e₀) k)]
  · refine ((hΛ f (l (ρ.J (i.cast o.can.2), 0) • ρ.e _) (by rw [mulVec_smul, perm_cond_apply])).congr_deriv (map_smul _ _ _)).congr_of_eventuallyEq
      ((Z_satisfies_relation one_le_I_one one_le_two_pow_nat p (perm_cond_apply (i.cast o.can.2))).mono fun r q => ?_)
    have := p (matrix_degree_bounded.transpose_2 (o.mat δ) _) (((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.2 _ q.1)
    rw [jacobian_norm_measure_invariance g ‹_› e₀ (cg _), q.2, mulVec_smul, hl] at this
    simp only [P _ f, s1 _ q.1, this]
  · obtain ⟨-, -, l', hl'⟩ := tor o ρ h'
    refine o.inj.1 (map_injective (Rat.cast_injective (α := ℂ)) ?_)
    simp only [map_mul]
    exact (Top.U.matrix_map_rat_cast_mul _ _).trans ((fixed_weight_structure.eigenvector_separation ρ.e fun k => show (matrix_degree_bounded.le_pow_base_bound _ * matrix_degree_bounded.le_pow_base_bound _) *ᵥ _ = (matrix_degree_bounded.le_pow_base_bound _ * matrix_degree_bounded.le_pow_base_bound _) *ᵥ _ by
      simp only [← mulVec_mulVec, hl, hl', mulVec_smul, smul_smul, mul_comm]).trans (Top.U.matrix_map_rat_cast_mul _ _).symm)
end almost_complex_lattice_automorphic.derivations_valuations_frobenius.cayley_transform_lie_construction
