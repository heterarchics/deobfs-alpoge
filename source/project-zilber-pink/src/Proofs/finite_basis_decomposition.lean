import Proofs.lattice_frame_cone
import Proofs.integral_extension_automorphism_2
import Proofs.projection_intertwining

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter
open MvPolynomial hiding funext
open frobenius_lift_framework (rule_entry Eqv map_int_to_rat complex_structure_matrix trace_JAJA)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d d' M k κ j : ℕ} {α β : sq_matrix D.n ℚ} {f g : vec_2 D.n ℝ → ℂ} {x : vec_2 D.n ℝ}

theorem Z_satisfies_relation (h : multiplier_structure D D d α) (h' : multiplier_structure D D d β) {A B : sq_matrix D.n ℤ} (a : map_int_to_rat A = (d : ℚ) • α) (b : map_int_to_rat B = (d : ℚ) • β)
    (c : congruent_mod_n (M * d ^ 2) A B) : ∃ γ ∈ D.tag_of M, α = int_vec_to_rat γ * β := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have k : ∀ {α β : sq_matrix D.n ℚ} {A B : sq_matrix D.n ℤ}, multiplier_structure D D d β → map_int_to_rat A = (d : ℚ) • α → map_int_to_rat B = (d : ℚ) • β → congruent_mod_n (M * d ^ 2) A B →
      ∃ Z : sq_matrix D.n ℤ, map_int_to_rat (1 + (M : ℤ) • Z) = α * β⁻¹ := fun {α β A B} h a b c => by
    obtain ⟨B', b'⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.2
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using c
    have e : α = β + ((M : ℚ) * d) • map_int_to_rat (of Z) := smul_right_injective _ d0 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds i j)
      simp only [smul_add, ← a, ← b]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_int_to_rat, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this)
    refine ⟨of Z * B', (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, e, add_mul, right_inv_2 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (map_int_to_rat (of Z) * map_int_to_rat B') = _
    simp only [b', smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast]
  obtain ⟨Z, e⟩ := k h' a b c
  obtain ⟨Z', e'⟩ := k h b a fun i j => dvd_sub_comm.1 (c i j)
  obtain ⟨γ, g1, g2⟩ := unit_norm_lift (mul_integral_extension_automorphism_3 h (inv_integral_extension_automorphism h')) e (e'.trans (by rw [Matrix.mul_inv_rev, inv_eq_left_inv (right_inv_2 h')]))
  exact ⟨γ, mem_set_iff_norm_and_coprime.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, by
    rw [show int_vec_to_rat γ = _ from (congrArg map_int_to_rat g2).trans e, mul_assoc, left_inv_2 h', mul_one]⟩
theorem finite_transversal (S : Set (sq_matrix D.n ℚ)) (N : ℕ) (triangular_action_conditions : 0 < N) (A : sq_matrix D.n ℚ → sq_matrix D.n ℤ)
    (h : ∀ α ∈ S, ∀ β ∈ S, congruent_mod_n N (A α) (A β) → ∃ γ ∈ D.tag_of M, α = int_vec_to_rat γ * β) : ∃ T : Finset (sq_matrix D.n ℚ),
      T.card ≤ N ^ D.n ^ 2 ∧ ↑T ⊆ S ∧ ∀ α ∈ S, ∃! β, β ∈ T ∧ ∃ γ ∈ D.tag_of M, α = int_vec_to_rat γ * β := by
  classical
  have : NeZero N := ⟨triangular_action_conditions.ne'⟩
  let r : Setoid S := ⟨fun α β => ∃ γ ∈ D.tag_of M, α.1 = int_vec_to_rat γ * β.1, fun α => ⟨1, one_mem _, by
    rw [show int_vec_to_rat 1 = 1 from L.gl_int_to_matrix_R_one, one_mul]⟩, fun ⟨γ, g, e⟩ => ⟨γ⁻¹, inv_mem g, by
      rw [e, ← mul_assoc, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (L.gl_int_to_matrix_R_inv γ).2, one_mul]⟩,
    fun ⟨γ, g, e⟩ ⟨δ, g', e'⟩ => ⟨γ * δ, mul_mem g g', by rw [e, e', character_mul_homomorphism, mul_assoc]⟩⟩
  have i : Function.Injective fun q : Quotient r => fun i : Fin D.n × Fin D.n => (A q.out.1 i.1 i.2 : ZMod N) :=
    fun q q' e => Quotient.out_equiv_out.1 (h _ q.out.2 _ q'.out.2 fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun e (i, j)).symm)
  have := Fintype.ofInjective _ i
  refine ⟨Finset.univ.image fun q : Quotient r => q.out.1, Finset.card_image_le.trans ((Fintype.card_le_of_injective _ i).trans_eq
    (by simp [pow_two])), fun _ m => ?_, fun α m => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ⟦⟨α, m⟩⟧),
      r.symm (Quotient.mk_out (s := r) ⟨α, m⟩)⟩, fun _ ⟨a, b⟩ => ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
    exact q.out.2
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 a
    rw [(Quotient.sound (s := r) (a := ⟨α, m⟩) b).trans q.out_eq]
theorem finite_basis_unique_decomposition_holds : finite_basis_and_unique_decomposition := fun D d M m => by
  have ch : ∀ d, ∃ A : sq_matrix D.n ℚ → sq_matrix D.n ℤ, ∀ α, multiplier_structure D D d α → map_int_to_rat (A α) = (d : ℚ) • α := fun d => by
    choose! A h using fun α (h : multiplier_structure D D d α) => (iff_integral_extension_automorphism.1 h).2.2.2.2.1
    exact ⟨A, h⟩
  refine ⟨?_, fun p j κ c => ?_⟩
  · obtain ⟨A, h⟩ := ch d
    obtain rfl | d0 := d.eq_zero_or_pos
    · exact ⟨∅, fun α a => a.1.false.elim⟩
    exact (finite_transversal {α | multiplier_structure D D d α} (M * d ^ 2) (by positivity) A fun α a β b => Z_satisfies_relation a b (h α a) (h β b)).imp
      fun T t α a => (t.2.2 α a).exists
  obtain ⟨A, h⟩ := ch (p ^ j)
  obtain d0 | d0 := (p ^ j).eq_zero_or_pos
  · exact ⟨∅, Nat.zero_le _, by simp, fun α a => (a.1.1.ne' d0).elim⟩
  rw [mul_comm 2, pow_mul, pow_mul]
  refine finite_transversal _ _ (by positivity) A fun α ⟨a, e⟩ β ⟨b, e'⟩ k => Z_satisfies_relation a b (h α a) (h β b) fun r s => ?_
  obtain ⟨i, X, e⟩ := equiv_from_data m (equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 e q).trans (equiv_iff_valuation.1 e' q).symm)
  rw [Nat.cast_mul]
  refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 ((c.pow_right j).pow_right 2)) (IsCoprime.dvd_of_dvd_mul_left
    (Nat.isCoprime_iff_coprime.2 (c.pow_right i)) ⟨p ^ j * X r s, Int.cast_injective (α := ℚ) ?_⟩) (k r s)
  have e1 := congrFun (congrFun e r) s
  have g_inverse_lipschitz := congrFun (congrFun (h α a) r) s
  have eventually_property_c_at_top := congrFun (congrFun (h β b) r) s
  simp only [Matrix.sub_apply, Matrix.smul_apply, map_int_to_rat, map_apply, smul_eq_mul] at e1 g_inverse_lipschitz eventually_property_c_at_top ⊢
  push_cast at g_inverse_lipschitz eventually_property_c_at_top ⊢
  linear_combination (p : ℚ) ^ i * (g_inverse_lipschitz - eventually_property_c_at_top) + p ^ j * e1

theorem scaled_hom_implies_lattice_hom (h : multiplier_structure D D d α) : D.matroid_isomorphism D α :=
  ⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (right_inv_2 h))).trans (Fintype.card_fin _), rfl, h.2.1⟩
theorem nonvanishing_and_multiplicativity (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h : multiplier_structure D D d α) (m : x ∈ D.X) : D.twisted_determinant (le_pow_base_bound α) x ≠ 0 ∧
    ∀ β, D.twisted_determinant (le_pow_base_bound (β * α)) x = D.twisted_determinant (le_pow_base_bound β) (transpose_2 α x) * D.twisted_determinant (le_pow_base_bound α) x := by
  have a : N.is_good_transform D (map_to_real_x α) := ⟨isUnit_det_of_right_inverse (B := map_to_real_x α⁻¹) (by rw [← L.rat_det_mul, right_inv_2 h, L.coe_matrix_one]),
    L.hom_equivariance_of_ad h.2.1⟩
  have := (cn D).1 _ (transfer_structure_congruence.Ab.map_ofReal_preserves_property a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)
  rw [show (map_to_real_x α).map Complex.ofReal = le_pow_base_bound α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
  exact ⟨this.1, fun β => mul_integral_extension_automorphism_4 β α ▸ this.2.1 _⟩
def e_is_idempotent (k : ℕ) (α : sq_matrix D.n ℚ) (f : vec_2 D.n ℝ → ℂ) (x : vec_2 D.n ℝ) : ℂ := f (transpose_2 α x) / D.twisted_determinant (le_pow_base_bound α) x ^ k
theorem normalized_evaluation_scaling_identity (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h : multiplier_structure D D d α) (m : x ∈ D.X) : e_is_idempotent k β f (transpose_2 α x) = D.twisted_determinant (le_pow_base_bound α) x ^ k * e_is_idempotent k (β * α) f x := by
  rw [e_is_idempotent, e_is_idempotent, (nonvanishing_and_multiplicativity cn h m).2, hom_composition_action, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (nonvanishing_and_multiplicativity cn h m).1)]
theorem twist_valuation_invariance (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (a : D.symplectic_change_of_basis M k f) {γ : gl_int D.n} (g : γ ∈ D.tag_of M) (h : multiplier_structure D D d α) (m : x ∈ D.X) :
    e_is_idempotent k (int_vec_to_rat γ * α) f x = e_is_idempotent k α f x := by
  rw [e_is_idempotent, e_is_idempotent, (nonvanishing_and_multiplicativity cn h m).2, hom_composition_action, hom_group_action_equiv, a.2 γ g (transpose_2 α x) (h.2.1.2 x m), mul_pow, ← eq_int_cast_map,
    mul_div_mul_left _ _ (pow_ne_zero _ (nonvanishing_and_multiplicativity cn (unit_for g) (x := transpose_2 α x) (h.2.1.2 x m)).1)]
theorem bounded_fn_mul (a : D.symplectic_change_of_basis M k f) (b : D.symplectic_change_of_basis M κ g) : D.symplectic_change_of_basis M (k + κ) fun x => f x * g x :=
  ⟨(symplectic_family_condition D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem power_of_bounded_function_q_submodule_and_formal_series (a : D.symplectic_change_of_basis M k f) (n : ℕ) : D.symplectic_change_of_basis M (k * n) fun x => f x ^ n :=
  ⟨(symplectic_family_condition D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem bound_monotone_in_modulus {M' : ℕ} (a : D.symplectic_change_of_basis M k f) (h : M ∣ M') : D.symplectic_change_of_basis M' k f := ⟨a.1, fun γ c => a.2 γ (set_antitone_in_M h c)⟩
theorem coordinate_projection_preserves_bound {ι : Type} {θ : vec_2 D.n ℝ → ι → ℂ} (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k) (i : ι) : D.symplectic_change_of_basis M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
variable (v : rule_entry p)
theorem valuation_le_threshold (x : vec_2 D.n ℝ) (i) : v.ν (C.θ 3 x i) ≤ trace_JAJA C v x :=
  le_ciSup (f := fun i => v.ν (C.θ 3 x i)) (Finite.bddAbove_range _) i
theorem sup_valuation_norm_pos (m : x ∈ D.X) : 0 < trace_JAJA C v x ∧ ∃ i, trace_JAJA C v x = v.ν (C.θ 3 x i) := by
  obtain ⟨i, e⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  have : Nonempty _ := ⟨i⟩
  exact ⟨(v.ν.pos e).trans_le (valuation_le_threshold v x i), (exists_eq_ciSup_of_finite).imp fun _ => Eq.symm⟩
theorem bound_characterization_via_valuation (w : ∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) (h3 : 3 ∣ M) :
    complex_structure_matrix C v M κ f ↔ D.symplectic_change_of_basis M (k * κ) f ∧ ∀ y ∈ D.X, v.ν (f y) ≤ trace_JAJA C v y ^ κ := by
  have e := fun γ (g : γ ∈ D.tag_of M) y m => (funext fun i => (w i).2 γ (set_antitone_in_M h3 g) y m :
    C.θ 3 (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map Int.cast) y ^ k • C.θ 3 y)
  exact ⟨fun h => ⟨⟨h.1, fun γ g y m => by rw [pow_mul]; exact h.2.2 γ g y m _ (e γ g y m)⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2,
    fun γ g y m s q => by rw [h.1.2 γ g y m, pow_mul, smul_left_injective ℂ
      ((C.base 3 three_pos dvd_rfl).1.model.ne y m) (q.symm.trans (e γ g y m))]⟩⟩
theorem homogeneous_polynomial_norm_bound {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) {z : ι → ℂ} {r : ℝ}
    (b : ∀ i, v.ν (z i) ≤ r) : v.ν (eval z P) ≤ (∑ μ ∈ P.support, v.ν (P.coeff μ)) * r ^ n := by
  rw [eval_eq', Finset.sum_mul]
  refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun μ m => ?_)
  rw [map_mul, map_prod, ← (DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans (h (mem_support_iff.1 m)),
    Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => v.ν.nonneg _) fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left₀ (v.ν.nonneg _) (b i) _)) (v.ν.nonneg _)
theorem finite_twist_orbit_existence (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) (m : 0 < M) (a : D.symplectic_change_of_basis M k f) : ∃ S : Finset (D.X → ℂ),
    (∀ F, F ∈ S ↔ ∃ γ ∈ D.tag_of 3, F = D.X.restrict (e_is_idempotent k (int_vec_to_rat γ) f)) ∧ D.X.restrict f ∈ S ∧
    ∀ F ∈ S, ∃ F' ∈ D.tempered_analytic_functions, F = D.X.restrict F' ∧ ∀ γ ∈ D.tag_of 3, D.X.restrict (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k F') ∈ S := by
  obtain ⟨T, t⟩ := (finite_basis_unique_decomposition_holds D 1 M m).1
  have proper_subgroup_existence : {F | ∃ γ ∈ D.tag_of 3, F = D.X.restrict (e_is_idempotent k (int_vec_to_rat γ) f)}.Finite :=
    (T.finite_toSet.image fun β => D.X.restrict (e_is_idempotent k β f)).subset (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨β, b, δ, c, e⟩ := t _ (unit_for g)
      refine ⟨β, b, funext fun x => Eq.trans ?_ (twist_valuation_invariance cn a (inv_mem c) (unit_for g) x.2)⟩
      rw [e, ← mul_assoc, show int_vec_to_rat δ⁻¹ * int_vec_to_rat δ = 1 from (L.gl_int_to_matrix_R_inv δ).2, one_mul]
      rfl)
  refine ⟨proper_subgroup_existence.toFinset, fun F => proper_subgroup_existence.mem_toFinset, proper_subgroup_existence.mem_toFinset.2 ⟨1, one_mem _, funext fun x => ?_⟩, fun F h => ?_⟩
  · show f x = e_is_idempotent k (int_vec_to_rat 1) f x
    rw [e_is_idempotent, show int_vec_to_rat (1 : gl_int D.n) = 1 from L.gl_int_to_matrix_R_one, hom_identity_action, one_integral_extension_automorphism, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn x.2, one_pow, div_one]
  obtain ⟨γ, g, rfl⟩ := proper_subgroup_existence.mem_toFinset.1 h
  refine ⟨_, (((sl D _ (scaled_hom_implies_lattice_hom (unit_for g))).1 M m).choose_spec.2 k f a).1, rfl, fun δ c => proper_subgroup_existence.mem_toFinset.2
    ⟨γ * δ, mul_mem g c, funext fun x => ?_⟩⟩
  show e_is_idempotent k (int_vec_to_rat γ) f (multiplicative_action_instance δ x) / D.twisted_determinant (δ.1.map Int.cast) x ^ k = _
  rw [← hom_group_action_equiv, normalized_evaluation_scaling_identity cn (unit_for c) x.2, ← eq_int_cast_map, mul_div_cancel_left₀ _ (pow_ne_zero _ (nonvanishing_and_multiplicativity cn (unit_for c) x.2).1), character_mul_homomorphism]
  rfl
theorem bounded_on (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) (witt_trunc_lift : transcendence_flatness_framework.monic_polynomial_separation) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) (m : 0 < M) (a : D.symplectic_change_of_basis M (k * κ) f) :
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ D.X, v.ν (f y) ≤ p ^ j * trace_JAJA C v y ^ κ := by
  obtain ⟨S, -, s1, s2⟩ := finite_twist_orbit_existence cn sl m a
  obtain ⟨P, p1, -, p2, two_pow_le_ack_three⟩ := witt_trunc_lift D 3 k κ _ _ S w s2
  refine ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 v.hp.1.one_lt : (1 : ℝ) < p)).eventually_ge_atTop
    (1 + ∑ e ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ))).mono fun j b y h =>
      le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_pos (sup_valuation_norm_pos v h).1 κ).le)
  have z := (two_pow_le_ack_three ⟨y, h⟩ (f y)).trans (Finset.prod_eq_zero s1 (sub_self _))
  have r := pow_pos (sup_valuation_norm_pos (C := C) v h).1 κ
  have t : ∀ e, 0 ≤ ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ) := fun e => Finset.sum_nonneg fun _ _ => v.ν.nonneg _
  by_contra! c
  have c1 := (le_mul_of_one_le_left r.le (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => t e))).trans_lt c
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_neg_eq] at z
  have u := pow_pos (r.trans c1) P.natDegree
  refine (mul_lt_mul_of_pos_right c u).not_ge (le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) r.le) u.le))
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (((map_pow v.ν _ _).symm.trans ((congrArg v.ν z.symm).trans (v.ν.map_neg _))).trans_le
    (v.ν.sum_le _ _)) (v.ν.nonneg _)).trans ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun e q => ?_))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 q)
  have := homogeneous_polynomial_norm_bound v (p2 e) (valuation_le_threshold v y)
  rw [hn, show e + n + 1 - e = n + 1 by omega, pow_mul, pow_succ] at this
  rw [map_mul, map_pow, hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le c1.le n) r.le) (t e))) (by positivity)) (v.ν.nonneg _)).trans_eq ?_
  ring

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
