import Proofs.eigenvector_basis_expansion
import Proofs.projection_intertwining
import Proofs.galois_dense_subgroup

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (le_pow_base_bound)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n : ℕ} (c : derivation_basis_structure μ n) {y : vec_2 D.n ℝ} {α : sq_matrix D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M}

theorem map_ofReal_eq_coe (α : sq_matrix D.n ℚ) : (map_to_real_x α).map ofReal = le_pow_base_bound α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem submonoid_element_is_nonsingular (h : D.matroid_isomorphism D α) : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (map_to_real_x α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (equiv_implies_bijective_and_image_containment h).1.1), hom_equivariance_of_ad h.2.2⟩, h.2.2.2⟩
theorem integral_matrix_implies_normality (h : D.matroid_isomorphism D α) : N.is_good_transform D (le_pow_base_bound α) := map_ofReal_eq_coe α ▸ transfer_structure_congruence.Ab.map_ofReal_preserves_property (submonoid_element_is_nonsingular h).1
def conjugate_derivation_evaluation_lift_propagation (π : μ.M ≃ₐ[ℂ] μ.M) (d : Derivation ℂ μ.M μ.M) : Derivation ℂ μ.M μ.M :=
  .mk' (π.toLinearMap ∘ₗ d.toLinearMap ∘ₗ π.symm.toLinearMap) fun a b => by simp
theorem conjugate_derivation_eval (d : Derivation ℂ μ.M μ.M) (a : μ.M) : conjugate_derivation_evaluation_lift_propagation π d (π a) = π (d a) := congrArg (fun z => π (d z)) (π.symm_apply_apply a)
def pull (u : IsUnit (le_pow_base_bound α).det) (p : μ.coprime_polynomial_existence α π) : derivation_basis_structure μ n where
  t b := π (c.t b)
  δ b := conjugate_derivation_evaluation_lift_propagation π (c.δ b)
  dt i j := by rw [conjugate_derivation_eval, c.dt]; split_ifs <;> simp
  ch x := π.surjective.forall.2 fun a => by simp only [(p _).1, conjugate_derivation_eval, c.ch _ a, map_sum, map_mul]
  sp b := by
    have e : ∀ a, conjugate_derivation_evaluation_lift_propagation π (c.δ b) a = ∑ q, π (c.δ b (μ.v q)) * μ.ξ ((le_pow_base_bound α)⁻¹ *ᵥ K.Bᵀ q) a := π.surjective.forall.2 fun a => by
      simp only [conjugate_derivation_eval, (p _).1, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, c.sp b a, map_sum, map_mul]
    intro a
    simp only [e, fun q => μ.ch ((le_pow_base_bound α)⁻¹ *ᵥ K.Bᵀ q) a, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
theorem pull_row_formula (u : IsUnit (le_pow_base_bound α).det) (p : μ.coprime_polynomial_existence α π) (w : List (Fin n)) (b : Fin n) :
    (pull c u p).row w b = (π ∘ c.row w b) ᵥ* (le_pow_base_bound α).map (algebraMap ℂ μ.M) := funext fun k => by
  have e : ∀ a, w.foldr ((pull c u p).δ · ·) (π a) = π (w.foldr (c.δ · ·) a) := fun a => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih]; exact conjugate_derivation_eval _ _
  refine (congrArg (w.foldr ((pull c u p).δ · ·)) ((p _).1 _)).trans ((e _).trans ?_)
  rw [← row_dot_product_foldr, mulVec_single_one, dotProduct, map_sum]
  exact sum_congr rfl fun i _ => by simp
theorem pull_preserves_evaluation_lift_propagation (u : IsUnit (le_pow_base_bound α).det) (p : μ.coprime_polynomial_existence α π) (hy : y ∈ D.X) (r : c.structure_morphism (map_to_real_x α *ᵥ y)) : (pull c u p).structure_morphism y :=
  ⟨hy, fun b => ⟨((p _).2 y hy).1.2 (r.2 b).1, π.surjective.forall.2 fun a m =>
    (congrArg (· ∈ _) (conjugate_derivation_eval _ a)).mpr (((p _).2 y hy).1.2 ((r.2 b).2 a (((p _).2 y hy).1.1 m)))⟩⟩
theorem det_approximable {F : Type} [CommRing F] (B : Subring F) {J : sq_matrix n F} (h : ∀ i j, J i j ∈ B) : J.det ∈ B := by
  rw [det_apply']
  exact B.sum_mem fun σ _ => B.mul_mem (intCast_mem B _) (B.prod_mem fun i _ => h _ _)
theorem inv_mem' {F : Type} [Field F] (B : Subring F) {J S : sq_matrix n F} (e : J * S = 1) (h : ∀ i j, J i j ∈ B) (d : J.det⁻¹ ∈ B)
    (i j : Fin n) : S i j ∈ B := by
  rw [← inv_eq_right_inv e, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine B.mul_mem d (det_approximable B fun p q => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [B.one_mem, B.zero_mem, h p q]
theorem cocycle_product_identity (c' : derivation_basis_structure μ n) : (of fun b u => c.δ u (c'.t b)) * (of fun u j => c'.δ j (c.t u)) = 1 := Matrix.ext fun b j => by
  rw [one_apply, mul_apply, ← ite_cond_congr (propext eq_comm), ← c'.dt, delta_basis_expansion c c']
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem left_inverse_of_evaluation_map : ∃ l : ℂ →+ ℂ, (∀ z, l z = 0 ↔ IsAlgebraic ℚ z) ∧ ∀ a z, IsAlgebraic ℚ a → l (a * z) = a * l z := by
  obtain ⟨q, h⟩ := (LinearMap.range (Algebra.linearMap algebraic_closure_Q_in_C ℂ)).exists_isCompl
  exact ⟨q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm, fun z => (Submodule.coe_eq_zero.trans
    (Submodule.linearProjOfIsCompl_apply_eq_zero_iff h.symm)).trans ⟨by rintro ⟨a, rfl⟩; exact mem_algebraicClosure_iff.1 a.2,
      fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩⟩, fun a z m =>
    map_smul (q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm) (⟨a, mem_algebraicClosure_iff.2 m⟩ : algebraic_closure_Q_in_C) z⟩
variable {c} in
theorem surj_onto_image (r : c.structure_morphism y) : (of fun b => μ.val y ∘ c.row [] b) * (K.B * of fun p a => μ.val y (c.δ a (μ.v p))) = 1 := by
  ext b a
  have := (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 r.1 (fun p => set_indicator_representation.mul r.1 ⟨(r.2 a).2 _ ((μ.hom y r.1).2.1 p).1, rfl⟩ (row_dot_product_vanishes_evaluation_lift_propagation_2 r [] b (K.Bᵀ p))) univ).2
  simp only [List.foldr_nil, ← c.sp, c.dt] at this
  rw [← Matrix.mul_assoc, mul_apply, one_apply]
  refine ((sum_congr rfl fun p _ => mul_comm _ _).trans this.symm).trans ?_
  rcases eq_or_ne a b with rfl | e
  · simp [(set_indicator_representation.one_2 r.1).2]
  · simp [e, e.symm, (set_indicator_representation.integrable_zero_2 r.1).2]

theorem ideal_membership_from_derivations (cn : bounded_conjugate_existence) (cons_vector_def : frame_orthogonality_property) (el : galois_descent_framework.group_action_closure_axioms) : algebraic_independence_property_frame_derivation_lift := fun D K μ n c y B cm r hB hπ => by
  obtain ⟨l, p_adic_prime_nonzero, l1⟩ := left_inverse_of_evaluation_map
  have hy := r.1
  have on := surj_onto_image r
  generalize K.B * (of fun p a => μ.val y (c.δ a (μ.v p))) = X₀ at on
  obtain ⟨R, hR⟩ : ∃ R : List (Fin n) → Matrix (Fin n) (Fin D.n) ℂ, R = fun w => of fun b => μ.val y ∘ c.row w b := ⟨_, rfl⟩
  have kappa_injective : ∀ x, R [] *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := fun x => Iff.trans ⟨fun e w b p => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 p)]; exact congrFun (hR ▸ e :) b, fun e => hR ▸ funext fun b => e [] b le_rfl⟩
    (((cons_vector_def D K μ n c).2 y r).1 x).1
  have e0 : R [] * (D.pm y * X₀) = 1 := by
    rw [← Matrix.mul_assoc, show R [] * D.pm y = R [] from ext_iff_mulVec.2 fun x => by
      rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_sub, kappa_injective, mulVec_sub, transfer_structure_congruence.Ab.pm_y0_idempotent hy, sub_self], hR, on]
  have e1 : D.pm y * X₀ * R [] = D.pm y := ext_iff_mulVec.2 fun x => by
    rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub, ← kappa_injective, mulVec_sub, mulVec_mulVec, hR, on, one_mulVec, sub_self]
  have e2 : D.embed_right_real y * (D.pm y * X₀) = -I • (D.pm y * X₀) := ext_iff_mulVec.2 fun x => by
    simp only [smul_mulVec, ← mulVec_mulVec, group_action_analytic_solution.polynomial_data_structure.J_pm_eigenvalue (group_action_analytic_solution.polynomial_data_structure.X_subset_of_L hy)]
  generalize D.pm y * X₀ = Ξ at e0 e1 e2
  suffices ∀ k (w : Fin k → Fin n), (R (List.ofFn w) * Ξ).map l = 0 from ⟨Ξ, _, e1, fun w b a => (p_adic_prime_nonzero _).1 (by
    have := congrFun (congrFun (this _ w.get) b) a
    rwa [List.ofFn_get, hR] at this)⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | kappa_injective
  · exact fun w => by rw [List.ofFn_zero, e0]; ext b a; exact (p_adic_prime_nonzero _).2 (by rw [one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : (Fin k → Fin n) → sq_matrix n ℂ, Z = fun w => (R (List.ofFn w) * Ξ).map l := ⟨_, rfl⟩
  let T := fun g : sq_matrix D.n ℝ => R [] * (g.map ofReal * Ξ)
  let S := fun g : sq_matrix D.n ℝ => R [] * ((transpose_relation D.L ℂ)⁻¹ * ((g.map ofReal)ᵀ * transpose_relation D.L ℂ) * Ξ)
  have cr : Continuous fun g : sq_matrix D.n ℝ => g.map ofReal := continuous_id.matrix_map continuous_ofReal
  have c_k_in_T : Continuous T := continuous_const.matrix_mul (cr.matrix_mul continuous_const)
  have cS : Continuous S := continuous_const.matrix_mul ((continuous_const.matrix_mul (cr.matrix_transpose.matrix_mul
    continuous_const)).matrix_mul continuous_const)
  intro w
  obtain ⟨g1, g2⟩ := closure_minimal (t := {g | S g * T g = 1} ∩ {g | Z w * T g = ∑ u, (∏ j, S g (u j) (w j)) • (T g * Z u)})
    (by
      rintro _ ⟨α, ⟨-, -, ⟨a, -⟩, f, -⟩, rfl⟩
      obtain ⟨π, p, m⟩ := hπ α a f
      have u := integral_matrix_implies_normality a
      have t : le_pow_base_bound α * Ξ = Ξ * T (map_to_real_x α) := by
        rw [← Matrix.mul_assoc Ξ, e1, ← Matrix.mul_assoc, ← f, ← transfer_structure_congruence.Ab.pm_intertwining_relation (submonoid_element_is_nonsingular a).1, ← e1, map_ofReal_eq_coe, Matrix.mul_assoc,
          Matrix.mul_assoc, e0, Matrix.mul_one]
      have st : S (map_to_real_x α) * T (map_to_real_x α) = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc _ (le_pow_base_bound α), map_ofReal_eq_coe, mul_assoc,
          parabolic_automorphism_structure.transpose_relation u.2 (mul_nonsing_inv _ u.1), nonsing_inv_mul _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit, Matrix.one_mul, e0]
      have r' := pull_preserves_evaluation_lift_propagation c u.1 p hy (f.symm ▸ r)
      have v : ∀ w b, (μ.val y ∘ (pull c u.1 p).row w b) ᵥ* Ξ = (R w * Ξ * T (map_to_real_x α)) b := fun w b => by
        rw [Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, pull_row_formula, hR]
        refine congrArg (· ᵥ* Ξ) (funext fun k => (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun i => set_indicator_representation.mul hy (a := π (c.row w b i))
          (z := μ.val y (c.row w b i)) ?_ (set_indicator_representation.const hy (le_pow_base_bound α i k))) univ).2)
        have := ((p _).2 y hy).1.2 (f.symm ▸ row_entries_in_ideal r w b i)
        exact ⟨this, (((p _).2 y hy).2 this).trans (congrArg (μ.val · _) f)⟩
      replace m : ∀ b, (pull c u.1 p).t b ∈ B := m
      generalize pull c u.1 p = c' at r' v m
      have j := cocycle_product_identity c c'
      have delta_x_expansion_sum := fun b u => (hB _ (m b)).2.2.2 u
      have d := det_approximable B (J := of fun b u => c.δ u (c'.t b)) delta_x_expansion_sum
      have delta_eq_difference := inv_mem' B j delta_x_expansion_sum ((hB _ d).2.2.1 (left_ne_zero_of_mul_eq_one ((set_indicator_representation.mul hy ⟨(hB _ d).1, rfl⟩ ⟨det_approximable (μ.O y).toSubring
        (J := of fun u j => c'.δ j (c.t u)) fun u j => (r'.2 j).2 _ (r.2 u).1, rfl⟩).2.symm.trans (by
          rw [← det_mul, j, det_one]; exact (set_indicator_representation.one_2 hy).2))))
      have dot : ∀ {s : vec_2 D.n μ.M} (a), (∀ i, s i ∈ μ.O y) → set_indicator_representation μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) (((μ.val y ∘ s) ᵥ* Ξ) a) :=
        fun a h => set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun i => set_indicator_representation.mul hy ⟨h i, rfl⟩ (set_indicator_representation.const hy _)) univ
      have first_coord_increases : ∀ u e a, set_indicator_representation μ y (c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) ((R u * Ξ) e a) := fun u e a => hR ▸ dot a (row_entries_in_ideal r u e)
      have h_theta_vanishing_2 : ∀ b a, set_indicator_representation μ y (c.δ a (c'.t b)) (T (map_to_real_x α) b a) := fun b a => ⟨(hB _ (delta_x_expansion_sum b a)).1, by
        have := (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun e => (first_coord_increases [] e a).mul hy ⟨(hB _ (delta_x_expansion_sum b e)).1, rfl⟩) univ).2
        simp only [row_dot_product_foldr, List.foldr_nil, ← c.ch, e0, one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at this
        rw [← this, ← Matrix.one_mul (T _), ← e0, ← v, ← (dot a (row_entries_in_ideal r' [] b)).2, row_dot_product_foldr, List.foldr_nil]⟩
      have vS : S (map_to_real_x α) = of fun u j => μ.val y (c'.δ j (c.t u)) := left_inv_eq_right_inv st (Matrix.ext fun b a => by
        refine (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun u => (h_theta_vanishing_2 b u).mul hy ⟨(hB _ (delta_eq_difference u a)).1, rfl⟩) univ).2.symm.trans
          ((congrArg _ (congrFun (congrFun j b) a)).trans ?_)
        rw [one_apply, one_apply]; split_ifs; exacts [(set_indicator_representation.one_2 hy).2, (set_indicator_representation.integrable_zero_2 hy).2])
      refine ⟨st, Matrix.ext fun b a => ?_⟩
      have sp : ∀ s ∈ Submodule.span B {s | ∃ u e, u.length < k ∧ s = c.row u e},
          ∃ z, set_indicator_representation μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) z ∧ l z = 0 := fun s h => by
        induction h using Submodule.span_induction with
        | mem s h =>
          obtain ⟨u, e, h, rfl⟩ := h
          exact ⟨_, first_coord_increases u e a, by simpa using congrFun (congrFun (ih _ h u.get) e) a⟩
        | zero => exact ⟨0, (congrArg (set_indicator_representation μ y · _) (zero_dotProduct _)).mpr (set_indicator_representation.integrable_zero_2 hy), map_zero l⟩
        | add s s' _ _ h h' =>
          obtain ⟨z, h1, h2⟩ := h; obtain ⟨z', h3, h4⟩ := h'
          exact ⟨_, (congrArg (set_indicator_representation μ y · _) (add_dotProduct s s' _)).mpr (h1.add hy h3), by rw [map_add, h2, h4, add_zero]⟩
        | smul x s _ h =>
          obtain ⟨z, h1, h2⟩ := h
          exact ⟨_, (congrArg (set_indicator_representation μ y · _) (smul_dotProduct x.1 s _)).mpr (set_indicator_representation.mul hy ⟨(hB _ x.2).1, rfl⟩ h1),
            by rw [l1 _ _ (hB _ x.2).2.1, h2, mul_zero]⟩
      obtain ⟨z, integer_matrix_one, total_scale⟩ := sp _ ((cn D K μ n c).2 n c' B (fun i => ⟨fun x h => (hB x h).2.2.2 i, fun j => ⟨delta_x_expansion_sum j i, delta_eq_difference i j⟩⟩) k w b)
      have pm := fun u : Fin k → Fin n => B.prod_mem (t := univ) fun j _ => delta_eq_difference (u j) (w j)
      have power_p_minus_one_in_closure := (integer_matrix_one.add hy (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun u : Fin k → Fin n => set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun e => ((set_indicator_representation.height_prod_le hy (fun j =>
        ⟨(hB _ (delta_eq_difference (u j) (w j))).1, rfl⟩) univ).mul hy (h_theta_vanishing_2 b e)).mul hy (first_coord_increases (List.ofFn u) e a)) univ) univ)).2
      simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, of_apply, sub_add_cancel,
        (dot a (row_entries_in_ideal r' _ b)).2, v] at power_p_minus_one_in_closure
      have sum_selected_in_T := fun b a => (h_theta_vanishing_2 b a).2 ▸ (hB _ (delta_x_expansion_sum b a)).2.1
      have coefficient_with_base := fun u : Fin k → Fin n => (set_indicator_representation.height_prod_le hy (fun j => ⟨(hB _ (delta_eq_difference (u j) (w j))).1, rfl⟩) univ).2 ▸ (hB _ (pm u)).2.1
      have := congrArg l power_p_minus_one_in_closure
      simp only [of_apply] at coefficient_with_base
      rw [mul_apply] at this
      simp only [map_add, total_scale, zero_add, map_sum, mul_comm _ (T (map_to_real_x α) _ a), mul_assoc, l1 _ _ (sum_selected_in_T _ _), l1 _ _ (coefficient_with_base _)] at this
      simp only [one_point_weighted_sum_probabilistic_independence_bounds, vS, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply (N := T _), mul_apply (M := T _), map_apply,
        of_apply, mul_sum, mul_comm _ (T (map_to_real_x α) _ a)]
      exact this)
    ((isClosed_eq (cS.matrix_mul c_k_in_T) continuous_const).inter (isClosed_eq (continuous_const.matrix_mul c_k_in_T)
      (continuous_finset_sum _ fun u _ => (continuous_finset_prod _ fun j _ => cS.matrix_elem _ _).smul
        (c_k_in_T.matrix_mul continuous_const)))) (((el D).1 y cm).2.2 (Real.pi / k))
  have t : T (NormedSpace.exp (ad D.L ℝ ((Real.pi / k) • y))) = exp (-(Real.pi / k * I)) • 1 := by
    rw [← e0, ← Matrix.mul_smul]
    refine congrArg (R [] * ·) (ext_iff_mulVec.2 fun x : Fin n → ℂ => ?_)
    rw [← mulVec_mulVec, smul_mulVec]
    refine galois_descent_framework.galois_eigenvalue_adjoint_action.lie_algebra_consequence _ ?_
    rw [← ad_complex_lifts_real, show unit_conjugate ((Real.pi / k) • y) = (Real.pi / k : ℂ) • unit_conjugate y from funext fun i => by simp [unit_conjugate], ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
      mulVec_mulVec, show ad D.L ℂ (unit_conjugate y) * Ξ = _ from e2, smul_mulVec, smul_smul, mul_neg]
  simp only [Set.mem_setOf_eq, t, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at g1 g2
  rw [(eq_inv_smul_iff₀ (exp_ne_zero _)).2 g1, sum_eq_single w (fun u _ e => by
    obtain ⟨j, e⟩ := Function.ne_iff.1 e
    rw [prod_eq_zero (mem_univ j) (by simp [e]), zero_smul]) (by simp), smul_comm] at g2
  have := smul_right_injective _ (exp_ne_zero _) g2
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin, ← exp_neg, neg_neg,
    ← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 kappa_injective.ne' : (k : ℂ) ≠ 0), exp_pi_mul_I, neg_smul, one_smul] at this
  exact Matrix.ext fun b a => CharZero.eq_neg_self_iff.1 (congrFun (congrFun (one_point_weighted_sum_probabilistic_independence_bounds ▸ this :) b) a)

theorem p_power_coprime_condition (h : D.matroid_isomorphism D α) : ∃ d, matrix_degree_bounded.multiplier_structure D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => (submonoid_element_is_nonsingular h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _)))
  have i := mul_nonsing_inv α u
  have bounded_of_succ : ∀ (A : sq_matrix D.n ℚ) (m : ℕ) i j, (((m * A.den : ℕ) : ℚ) * A i j).den = 1 := fun A m i j => by
    rw [← A.num_div_den i j, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 A.den_ne_zero)]
    exact_mod_cast Rat.den_intCast (m * A.num i j)
  refine ⟨α⁻¹.den * α.den, Nat.pos_of_ne_zero (mul_ne_zero α⁻¹.den_ne_zero α.den_ne_zero), h.2.2, α⁻¹, ⟨parabolic_automorphism_structure.action_preserves_membership h.2.2.1 i,
    fun y hy => ?_⟩, nonsing_inv_mul α u, i, fun p q => ⟨bounded_of_succ _ _ _ _, mul_comm α.den _ ▸ bounded_of_succ _ _ _ _⟩⟩
  obtain ⟨x, m, rfl⟩ := (equiv_implies_bijective_and_image_containment h).2 hy
  change map_to_real_x α⁻¹ *ᵥ map_to_real_x α *ᵥ x ∈ _
  rwa [mulVec_mulVec, ← rat_det_mul, nonsing_inv_mul α u, coe_matrix_one, one_mulVec]
theorem val_monotone_subgroup {T : arithmetic_galois_representation_data.structure_equiv_lift} {A : Subgroup T.G} {x : T.X} {a : T.F} {z : ℂ} : Val A x a z → Val ⊥ x a z :=
  fun ⟨j, f, _, g, _, h⟩ => ⟨j, f, by rintro _ rfl; simp, g, by rintro _ rfl; simp, h⟩
variable {c} in
theorem eventually_in_nhds_set (r : c.structure_morphism y) : ∀ᶠ x in 𝓝[D.X] y, c.structure_morphism x := by
  have e := fun a h => ((μ.hom y r.1).2.2.2 a h).2.2.1
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun b => e _ (r.2 b).1,
    eventually_all.2 fun b => eventually_all.2 fun p => e _ ((r.2 b).2 _ ((μ.hom y r.1).2.1 p).1)] with x m h h'
  exact ⟨m, fun b => ⟨h b, fun a o => c.sp b a ▸ sum_mem fun p _ => mul_mem (h' b p) (eval_maps_into_neighborhood m o _)⟩⟩

theorem proportional_entries_from (va : main_axiom_system) (cons_vector_def : frame_orthogonality_property) (transition_matrix_e7_padic_matrix_and_dense_action : algebraic_independence_property_frame_derivation_lift) (pl : vector_vanishing_condition) : cross_domain_galois_bound := fun T D o m K μ ψ n a c x L span_of_algebra_map_image hc t_is_divisible_by_p embed_single_coord hL ι κ _ _ z f w b li e i => by
  have r := t_is_divisible_by_p x embed_single_coord
  have box_projection_property := fun i j => let ⟨_, h⟩ := (hL _).1 (f i j).2; ((span_of_algebra_map_image.val _ _ _).1 (val_monotone_subgroup h)).1
  have ev : ∀ y, c.structure_morphism y → (∀ i j, ψ (f i j) ∈ μ.O y) → ∀ i k, set_indicator_representation μ y ((∑ j, ψ (f i j) • c.row (w j) (b j)) k)
      (∑ j, μ.val y (ψ (f i j)) * μ.val y (c.row (w j) (b j) k)) := fun y r h i k => by
    rw [Finset.sum_apply]; exact set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 r.1 (fun j => set_indicator_representation.mul r.1 ⟨h i j, rfl⟩ ⟨row_entries_in_ideal r _ _ k, rfl⟩) univ
  refine pl D K μ _ (fun v h => by simp [sum_dotProduct, (cons_vector_def D K μ n c).1 v h]) _ r.1 (fun k => (ev _ r box_projection_property i k).1) ?_
  filter_upwards [eventually_in_nhds_set r, eventually_all.2 fun i => eventually_all.2 fun j => ((μ.hom _ r.1).2.2.2 _ (box_projection_property i j)).2.2.1]
    with y r h cm
  obtain ⟨x, rfl⟩ := o.im.1.ge r.1
  have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => span_of_algebra_map_image.cm x cm g _ ((span_of_algebra_map_image.val _ _ _).2 ⟨p, rfl⟩)
  obtain ⟨Ξ, G, g1, g2⟩ := transition_matrix_e7_padic_matrix_and_dense_action D K μ n c _ (ψ.range ⊓ (μ.O (o.pr x)).toSubring) cm r (by
    rintro _ ⟨⟨g, rfl⟩, p⟩
    exact ⟨p, al g p, fun s => ⟨⟨g⁻¹, map_inv₀ _ _⟩, ((μ.hom _ r.1).2.2.2 _ p).1 s⟩, fun i => ⟨⟨_, (hc i).2 g⟩, (r.2 i).2 _ p⟩⟩)
    fun α h s => by
      obtain ⟨g, rfl⟩ := (o.inj.2 α).2 (p_power_coprime_condition h)
      obtain ⟨π, p, -⟩ := (va T).2.1 g
      obtain ⟨π', p1, p2⟩ := span_of_algebra_map_image.pull g π p
      exact ⟨π', p1, fun b => ⟨⟨_, (p2 _).trans (congrArg π' (hc b).1)⟩, ((p1 _).2 _ r.1).1.2 (s.symm ▸ (r.2 b).1)⟩⟩
  have q : ∀ i s, ((μ.val (o.pr x) ∘ ∑ j, ψ (f i j) • c.row (w j) (b j)) ᵥ* Ξ) s =
      ∑ j, μ.val (o.pr x) (ψ (f i j)) * ((μ.val (o.pr x) ∘ c.row (w j) (b j)) ᵥ* Ξ) s := fun i s => by
    simp only [vecMul, dotProduct, Function.comp_apply, (ev _ r h i _).2, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [← g1, ← vecMul_vecMul, show _ ᵥ* Ξ = 0 from funext fun s => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li
    (fun i => ⟨_, (congrArg (· ∈ algebraic_closure_Q_in_C) (q i s)).mpr (sum_mem fun j _ => mul_mem (mem_algebraicClosure_iff.2 (al _ (h i j)))
      (mem_algebraicClosure_iff.2 (g2 _ _ s)))⟩) ?_ i), zero_vecMul]
  have t : ∀ k, ∑ i, z i * μ.val (o.pr x) ((∑ j, ψ (f i j) • c.row (w j) (b j)) k) = 0 := fun k =>
    (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 r.1 (fun i => set_indicator_representation.smul r.1 (z i) ⟨(ev _ r h i k).1, rfl⟩) univ).2.symm.trans
      ((congrArg _ ((Finset.sum_apply _ _ _).symm.trans (congrFun e k))).trans (set_indicator_representation.integrable_zero_2 r.1).2)
  refine (sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_sum _ _ _)).trans (sum_comm.trans (sum_eq_zero fun k _ => ?_))
  simp only [← mul_assoc, ← sum_mul, Function.comp_apply, t, zero_mul]

end almost_complex_lattice_automorphic.evaluation_subspace.P
