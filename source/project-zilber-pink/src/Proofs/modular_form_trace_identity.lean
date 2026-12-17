import Proofs.transfer_structure_congruence
import Proofs.bounded_function_subalgebra
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.Ab
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type}

theorem det_row_update_trace_identity {n : Type} [Fintype n] [DecidableEq n] (A Z : Matrix n n ℂ) :
    ∑ i, (A.updateRow i ((A * Z) i)).det = A.det * Z.trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
  refine Eq.trans (b := (A * Z * adjugate A).trace) rfl ?_
  rw [trace_mul_comm, ← mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
theorem divisibility_preserves_modular_property (lv : F.theta_abelian_variety_heights) {M M' k : ℕ} (d : M ∣ M') {f : vec_2 D.n ℝ → ℂ} (h : D.symplectic_change_of_basis M k f) : D.symplectic_change_of_basis M' k f :=
  ⟨h.1, fun γ i => h.2 γ (((lv D M).1 γ).2 ((((lv D M').1 γ).1 i).imp_right fun a p q =>
    (Int.natCast_dvd_natCast.2 d).trans (a p q)))⟩
theorem bounded_fn_mul {M k k' : ℕ} {f f' : vec_2 D.n ℝ → ℂ} (h : D.symplectic_change_of_basis M k f) (h' : D.symplectic_change_of_basis M k' f') : D.symplectic_change_of_basis M (k + k') fun x => f x * f' x :=
  ⟨(symplectic_family_condition D).mul_mem h.1 h'.1, fun γ i y hy => by simp only [h.2 γ i y hy, h'.2 γ i y hy]; ring⟩
theorem matrix_combination_preserves_modular_property [Fintype κ] {M k : ℕ} {θ : vec_2 D.n ℝ → κ → ℂ} (h : ∀ i, D.symplectic_change_of_basis M k fun x => θ x i) (A : Matrix κ κ ℂ) (i : κ) :
    D.symplectic_change_of_basis M k fun x => (A *ᵥ θ x) i :=
  ⟨sum_preserves_S Finset.univ fun j => (symplectic_family_condition D).smul_mem (h j).1 (A i j), fun γ a y hy => by
    beta_reduce
    rw [show θ (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k • θ y from funext fun j => (h j).2 γ a y hy, mulVec_smul]; rfl⟩

def iterated_power_tower_bounded_height_finiteness (α : sq_matrix D.n ℚ) (k : ℕ) (ϑ : κ → vec_2 D.n ℝ → ℂ) (p : κ × κ) (x : vec_2 D.n ℝ) : ℂ :=
  ϑ p.1 x * (ϑ p.2 (map_to_real_x α *ᵥ x) / D.twisted_determinant (α.map (Rat.cast : ℚ → ℂ)) x ^ k)

theorem implies_next (cn : image_density_property) (sl : SL) (c : chart_data_structure D) {α : sq_matrix D.n ℚ} (h : D.matroid_isomorphism D α) {y : vec_2 D.n ℝ} (hy : y ∈ D.X)
    (e : map_to_real_x α *ᵥ y = y) (k : ℕ) {ϑ : κ → vec_2 D.n ℝ → ℂ} (o : ∀ i, D.smooth_decay_condition (ϑ i)) {j : κ} (z : ϑ j y ≠ 0) (I : Fin (c.N + 1) → κ) :
    (taylor_determinant c (ϑ ∘ I) y ≠ 0 → taylor_determinant c (iterated_power_tower_bounded_height_finiteness α k ϑ ∘ fun i => (I i, j)) y ≠ 0) ∧
      ∑ i, taylor_determinant c (iterated_power_tower_bounded_height_finiteness α k ϑ ∘ Function.update (fun i => (I i, j)) i (j, I i)) y =
        taylor_determinant c (iterated_power_tower_bounded_height_finiteness α k ϑ ∘ fun i => (I i, j)) y * (1 + (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace) := by
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 y hy
  obtain ⟨ring_int_embedding, analytic, tr⟩ := (sl D α h).2 c y hy
  have d := fun f (a : D.smooth_decay_condition f) => (((analytic_on_chart_iff c).1 a).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt
  obtain ⟨μ, good_dim⟩ : ∃ μ : (Fin c.N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun v => 1 / D.twisted_determinant (α.map (Rat.cast : ℚ → ℂ)) (c.pt v) ^ k) μ (c.cd y) :=
    ⟨_, d _ (division_preserves_membership (f := fun _ => 1) ((symplectic_family_condition D).one_mem).1 (evaluation_map_well_defined cn _).1 (fun x hx => ((sl D α h).2 c x hx).1) k)⟩
  have formal_derivative_coeffwise := analytic.differentiableAt.hasFDerivAt
  rw [← tr e]
  generalize fderiv ℂ (fun v => c.cd (map_to_real_x α *ᵥ c.pt v)) (c.cd y) = T at formal_derivative_coeffwise ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / D.twisted_determinant (α.map (Rat.cast : ℚ → ℂ)) y ^ k := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ one_div_ne_zero (pow_ne_zero k ring_int_embedding)
  obtain ⟨l, hl⟩ : ∃ l : κ → _, l = fun i => fderiv ℂ (fun v => ϑ i (c.pt v)) (c.cd y) := ⟨_, rfl⟩
  have v0 : ∀ p, iterated_power_tower_bounded_height_finiteness α k ϑ p y = ϑ p.2 y * s * ϑ p.1 y := fun p => by rw [iterated_power_tower_bounded_height_finiteness, e, hs]; ring
  have v1 : ∀ p w, fderiv ℂ (fun v => iterated_power_tower_bounded_height_finiteness α k ϑ p (c.pt v)) (c.cd y) w =
      ϑ p.2 y * s * l p.1 w + ϑ p.1 y * (ϑ p.2 y * μ w + s * l p.2 (T w)) := fun p w => by
    have a := (d _ (o p.1)).mul ((HasFDerivAt.comp (g := fun v => ϑ p.2 (c.pt v)) (g' := l p.2) (c.cd y)
      (by simp only [double_poly_map, e, hl]; exact d _ (o p.2)) formal_derivative_coeffwise).mul good_dim)
    rw [(a.congr_of_eventuallyEq (f₁ := fun v => iterated_power_tower_bounded_height_finiteness α k ϑ p (c.pt v)) ((c.op.1.eventually_mem m1).mono fun v boolean_component_weight => by
      simp only [iterated_power_tower_bounded_height_finiteness, Pi.mul_apply, Function.comp, (c.bij.2 (map_to_real_x α *ᵥ c.pt v) (h.2.2.2 _ (c.bij.1 v boolean_component_weight).1)).2.1,
        mul_one_div])).fderiv, hl, hs]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      Pi.mul_apply, Function.comp, double_poly_map, e]
    ring
  constructor
  · have := group_action_analytic_solution.bordered_matrix_and_killing_form.det_bordered_scaling (x := fun i => ϑ (I i) y) (x' := fun i => iterated_power_tower_bounded_height_finiteness α k ϑ (I i, j) y) (l := fun i => l (I i))
      (l' := fun i => fderiv ℂ (fun v => iterated_power_tower_bounded_height_finiteness α k ϑ (I i, j) (c.pt v)) (c.cd y)) (M := 1) (s := ϑ j y * s)
      (μ := fun w => ϑ j y * μ w + s * l j (T w)) (fun i => v0 _) fun i w => by rw [one_mulVec]; exact v1 _ w
    rw [det_one, mul_one, hl] at this
    exact fun a => this.trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero z s0)) a)
  · have := det_row_update_trace_identity (group_action_analytic_solution.bordered_matrix_and_killing_form.taylor_determinant (fun i => iterated_power_tower_bounded_height_finiteness α k ϑ (I i, j) y)
      fun i => fderiv ℂ (fun v => iterated_power_tower_bounded_height_finiteness α k ϑ (I i, j) (c.pt v)) (c.cd y)) (group_action_analytic_solution.bordered_matrix_and_killing_form.fromBlocks_2 1 (fun q => (s * l j (Pi.single q 1) +
        ϑ j y * μ (Pi.single q 1) - (ϑ j y * μ (T (Pi.single q 1)) + s * l j (T (T (Pi.single q 1))))) / (ϑ j y * s))
          (LinearMap.toMatrix' T.toLinearMap))
    rw [group_action_analytic_solution.bordered_matrix_and_killing_form.bordered_matrix_mul_extension] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg det (Matrix.ext fun p q => ?_)) (this.trans ?_)
    · rcases eq_or_ne p i with rfl | a
      · rw [updateRow_self, of_apply, of_apply, Function.comp_apply, Function.update_self]
        refine Fin.cases ?_ (fun q => ?_) q
        · simp only [Fin.cons_zero, v0]; ring
        · simp only [Fin.cons_succ, v0, v1, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
          field_simp
          ring
      · rw [updateRow_ne a, of_apply, Function.comp_apply, Function.update_of_ne a]; rfl
    · exact congrArg₂ (· * ·) rfl ((Fin.sum_univ_succ _).trans (congrArg (1 + ·) (Finset.sum_congr rfl fun p _ =>
        (congrFun (mulVec_single_one (LinearMap.toMatrix' T.toLinearMap) p) p).symm.trans
          (congrFun (LinearMap.toMatrix'_mulVec _ _) p))))

theorem tangent_space_def (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (lv : F.theta_abelian_variety_heights) (m0 : galois_analytic_division_framework) (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (sl : SL) : auxiliary_condition_b :=
    fun D C σ α β y y' u a b idempotent_commutes_with_a prime_bound m un => by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, -, triple_y_one_one_y_inv⟩ := B.full
  have f1 : ∀ i, D.symplectic_change_of_basis 3 (k * 1) fun x => C.θ 3 x i := fun i =>
    (triple_y_one_one_y_inv 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
  obtain ⟨A, mem_A_zero_iff, li⟩ := C.lin 3 σ y y' u three_pos dvd_rfl m
  obtain ⟨I, hI⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c y hy).2
  obtain ⟨I', hI'⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c y' hy').2
  obtain ⟨j, z⟩ := Function.ne_iff.1 (B.model.ne y hy)
  obtain ⟨M₁, p₁, s₁⟩ := (sl D α a).1 3 three_pos
  obtain ⟨M₂, p₂, s₂⟩ := (sl D β b).1 3 three_pos
  obtain ⟨M₃, p₃, s₃⟩ := un 3 three_pos
  let ϑ : _ ⊕ _ → vec_2 D.n ℝ → ℂ := Sum.elim (fun i x => C.θ 3 x i) fun i x => (A⁻¹.map σ.symm *ᵥ C.θ 3 x) i
  let threshold_val : _ ⊕ _ → vec_2 D.n ℝ → ℂ := Sum.elim (fun i x => (A *ᵥ C.θ 3 x) i) fun i x => C.θ 3 x i
  have f2 : ∀ i, D.symplectic_change_of_basis 3 (k * 1) (ϑ i) ∧ D.symplectic_change_of_basis 3 (k * 1) (threshold_val i) := Sum.rec (fun i => ⟨f1 i, matrix_combination_preserves_modular_property f1 _ i⟩) fun i => ⟨matrix_combination_preserves_modular_property f1 _ i, f1 i⟩
  have pa : ∀ x x', C.transfer_relation_at_N σ u 3 x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, threshold_val i x' = s * σ (ϑ i x) := fun x x' ⟨v, h1, h2⟩ => by
    obtain ⟨s, s0, e⟩ := (li x (C.wf _ _ _ _ h1).1).2 x' v h1 h2
    refine ⟨s, s0, Sum.rec (congrFun e) fun i => ?_⟩
    have := congrFun (congrArg (A⁻¹ *ᵥ ·) e) i
    simp only [mulVec_mulVec, nonsing_inv_mul A mem_A_zero_iff.isUnit, one_mulVec, mulVec_smul] at this
    refine this.trans (congrArg (s * ·) ?_)
    simp [ϑ, mulVec, dotProduct]
  obtain ⟨s, s0, e⟩ := pa y y' ⟨u, m, fun _ _ => by simp⟩
  have z' : threshold_val (.inl j) y' ≠ 0 := (e _).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 z))
  have p : 0 < 3 * M₁ * M₂ * M₃ := by positivity
  have d3 : 3 ∣ 3 * M₁ * M₂ * M₃ := ⟨M₁ * M₂ * M₃, by ring⟩
  have J := disjoint_complement_and_subgroup D C c σ y y' u _ _ _ (iterated_power_tower_bounded_height_finiteness α (k * 1) ϑ) (iterated_power_tower_bounded_height_finiteness β (k * 1) threshold_val) p d3 m
    (fun i => ⟨bounded_fn_mul (divisibility_preserves_modular_property lv d3 (f2 i.1).1) (divisibility_preserves_modular_property lv ⟨3 * M₂ * M₃, by ring⟩ (s₁ _ _ (f2 i.2).1)),
      bounded_fn_mul (divisibility_preserves_modular_property lv d3 (f2 i.1).2) (divisibility_preserves_modular_property lv ⟨3 * M₁ * M₃, by ring⟩ (s₂ _ _ (f2 i.2).2))⟩) fun x x' r => by
      have bounded_of_succ := ((m0 D (transfer_from_class C) σ y y' u m).2.2.2 _ x x' p d3 r).1
      obtain ⟨s, s0, e⟩ := pa x x' (bounded_of_succ 3 d3)
      obtain ⟨t, t0, e'⟩ := pa _ _ (s₃ x x' (bounded_of_succ _ (dvd_mul_left _ _)))
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ r.choose_spec.1
      have a1 := pow_ne_zero (k * 1) ((map_ne_zero σ).2 ((sl D α a).2 c x hx).1)
      refine ⟨s * t * (_ / _), mul_ne_zero (mul_ne_zero s0 t0) (div_ne_zero a1 (pow_ne_zero (k * 1) ((sl D β b).2 c x' hx').1)),
        funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, iterated_power_tower_bounded_height_finiteness, iterated_power_tower_bounded_height_finiteness, e, e', map_mul, map_div₀, map_pow]
      field_simp
  obtain ⟨a1, a2⟩ := implies_next cn sl c a hy idempotent_commutes_with_a (k * 1) (fun i => (f2 i).1.1.1) (j := .inl j) z fun i => .inl (I i)
  have k_leq_R_bound := (implies_next cn sl c b hy' prime_bound (k * 1) (fun i => (f2 i).2.1.1) z' fun i => .inl (I i)).2
  have a3 := (map_ne_zero σ).2 (a1 hI)
  have card_le_two_pow_T := right_ne_zero_of_mul ((J _ _).symm.trans_ne (mul_ne_zero a3
    ((implies_next cn sl c b hy' prime_bound (k * 1) (fun i => (f2 i).2.1.1) z' fun i => .inr (I' i)).1 hI')))
  have := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    J (Function.update (fun i => (.inl (I i), .inl j)) i (.inl j, .inl (I i))) fun i => (.inl (I i), .inl j)
  rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, a2, k_leq_R_bound, map_mul, map_add, map_one, mul_assoc, mul_comm (1 + _)] at this
  exact add_left_cancel (mul_left_cancel₀ card_le_two_pow_T (mul_left_cancel₀ a3 this))

end almost_complex_lattice_automorphic.transfer_structure_congruence.Ab
