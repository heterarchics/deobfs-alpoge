import Proofs.intertwining_subalgebra_cone

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A Filter Topology
open NormedSpace (exp)
open W (height_growth_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up proj_second_component image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (prod_X_sub_C E zero_mem_V)
open N (is_good_transform is_fixed_point_condition)
open Z.ultraproduct_germs_and_hyperfilter (map_ofReal_preserves map_ofReal_preserves_action positive_component_mul)

section
variable {n : ℕ} {P A B : sq_matrix n ℂ}
theorem det_block_diagonal_map (p : P * P = P) (b : P * B * P = B * P) : (prod_X_sub_C P (A * B)).det = (prod_X_sub_C P A).det * (prod_X_sub_C P B).det := by
  rw [← det_mul, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.block_diagonal_map_mul p]
  exact congrArg det (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.projector_transform_congruence (by simp only [mul_assoc] at b ⊢; rw [b]))
theorem factorization_exponent_stability_result {μ : ℂ} : μ ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm (b := A *ᵥ _)]
theorem eigenvalue_decomposition_of_idempotent (p : P * P = P) (a : P * A * P = A * P) {μ : ℂ} (m : μ ∈ (prod_X_sub_C P A).charpoly.roots) :
    μ = 1 ∨ ∃ v ≠ 0, P *ᵥ v = v ∧ A *ᵥ v = μ • v := by
  obtain ⟨v, v0, e⟩ := factorization_exponent_stability_result.1 m
  have k := congrArg (P *ᵥ ·) e
  simp only [prod_X_sub_C, a, mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, p, mul_one, sub_self, add_zero, mulVec_smul] at k
  rw [prod_X_sub_C, a, add_mulVec, k, sub_mulVec, one_mulVec] at e
  refine (smul_eq_zero.1 (show (μ - 1) • (P *ᵥ v - v) = 0 by linear_combination (norm := module) e)).imp sub_eq_zero.1 fun f => ?_
  rw [← mulVec_mulVec, sub_eq_zero.1 f] at k
  exact ⟨v, v0, sub_eq_zero.1 f, k⟩
theorem exists_good_element_independent_family_triangular_decomposition (S : Submonoid ℂ) (p : P * P = P) (a : P * A * P = A * P) (h : ∀ μ v, v ≠ 0 → A *ᵥ v = μ • v → μ ∈ S) :
    (prod_X_sub_C P A).det ∈ S := by
  rw [det_eq_prod_roots_charpoly]
  exact multiset_prod_mem _ fun μ m => (eigenvalue_decomposition_of_idempotent p a m).elim (· ▸ one_mem S) fun ⟨v, v0, _, e⟩ => h μ v v0 e
end
theorem connected_group_induction {H : data_bundle_almost_complex_lattice_automorphic} {P : sq_matrix H.n ℝ → Prop} (o : P 1) (m : ∀ g x, P g → P (g * exp (ad H.L ℝ x))) {g : sq_matrix H.n ℝ} (hg : g ∈ height_growth_structure H) :
    P g := by
  refine (isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a ha => ?_) (fun _ _ _ _ _ _ p r => r ∘ p)
    one_mem_central_idempotent_decomposition hg) o
  have u := (implies_central_idempotent_decomposition ha).1.1
  have c : Tendsto (a⁻¹ * ·) (𝓝[height_growth_structure H] a) (𝓝 1) :=
    ((continuous_const.matrix_mul continuous_id).tendsto' a 1 (nonsing_inv_mul a u)).mono_left nhdsWithin_le_nhds
  filter_upwards [c.eventually (Z_satisfies_relation univ_mem), self_mem_nhdsWithin] with b k hb
  obtain ⟨x, -, e⟩ := k (implies_central_idempotent_decomposition (subgroup_closed_under_mul (subgroup_closed_under_inv ha) hb)).1
  obtain rfl : a * exp (ad H.L ℝ x) = b := by rw [e, mul_nonsing_inv_cancel_left _ _ u]
  exact ⟨m a x, fun p => by simpa only [mul_assoc, ad_negation_simultaneous_diagonalization_lie, exp_delta_mul_exp_neg_delta, mul_one] using m _ (-x) p⟩

variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : vec_2 D.n ℝ} {q : ℝ} {x y : vec_2 H.n ℝ} {a b : ℕ} {g k : sq_matrix D.n ℝ}
  {g' k' : sq_matrix H.n ℝ}
def ad_invariant_submodule_filtration_weight_decomposition (D : data_bundle_almost_complex_lattice_automorphic) {m : ℕ} (φ : Matrix (Fin D.n) (Fin m) ℂ) (P : sq_matrix D.n ℂ) : Prop :=
  P * P = P ∧ ∀ Z, P * ad D.L ℂ (φ *ᵥ Z) * P = ad D.L ℂ (φ *ᵥ Z) * P
structure Lift (H D : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : vec_2 D.n ℝ) (a b : ℕ) (g : sq_matrix D.n ℝ) (g' : sq_matrix H.n ℝ) : Prop where
  submonoid_element_is_nonsingular : uniformly_expressible_family D g ∧ uniformly_expressible_family H g'
  semiconj_submodule : g * φ = φ * g' ∧ g *ᵥ z = z
  j : ∀ y ∈ H.X, real_part_of_2i_mu D g (φ *ᵥ y + z) ^ b = real_part_of_2i_mu H g' y ^ a
  st : ∀ P, ad_invariant_submodule_filtration_weight_decomposition D (φ.map ofReal) P → P * g.map ofReal * P = g.map ofReal * P ∧ (prod_X_sub_C P (g.map ofReal)).det = 1
  cm : ∀ T, galois_descent_framework.adjoint_action_invariant_subspace.is_idempotent_adjoint_compatible D T → g * T = T * g
theorem lift_vector_action (i : g * φ = φ * g' ∧ g *ᵥ z = z) (y : vec_2 H.n ℝ) : g *ᵥ (φ *ᵥ y + z) = φ *ᵥ g' *ᵥ y + z := by
  rw [mulVec_add, intertwine_mat_vec i.1, i.2]
namespace intertwining_data_cone_pullback_descent
variable (h : intertwining_data_cone_pullback_descent H D φ z q)
include h
theorem mul (l : Lift H D φ z a b g g') (m : Lift H D φ z a b k k') : Lift H D φ z a b (g * k) (g' * k') where
  submonoid_element_is_nonsingular := ⟨positive_component_mul l.submonoid_element_is_nonsingular.1 m.submonoid_element_is_nonsingular.1, positive_component_mul l.submonoid_element_is_nonsingular.2 m.submonoid_element_is_nonsingular.2⟩
  semiconj_submodule := ⟨intertwine_mul l.semiconj_submodule.1 m.semiconj_submodule.1, by rw [← mulVec_mulVec, m.semiconj_submodule.2, l.semiconj_submodule.2]⟩
  j y hy := by
    rw [real_part_of_2i_mu, real_part_of_2i_mu, mapMatrix_mul, mapMatrix_mul, bilinear_form_group_action_transform m.submonoid_element_is_nonsingular.1 (h.mem y hy), bilinear_form_group_action_transform m.submonoid_element_is_nonsingular.2 hy, mul_pow, mul_pow, m.j y hy, lift_vector_action m.semiconj_submodule]
    exact congrArg (· * _) (l.j _ (m.submonoid_element_is_nonsingular.2.2 y hy))
  st P p := by
    rw [mapMatrix_mul, det_block_diagonal_map p.1 (m.st P p).1, (m.st P p).2, (l.st P p).2, mul_assoc, mul_assoc, ← (m.st P p).1]
    exact ⟨by simp only [← mul_assoc, (l.st P p).1], mul_one _⟩
  cm T t := by rw [mul_assoc, m.cm T t, ← mul_assoc, l.cm T t, mul_assoc]
theorem ex (x : vec_2 H.n ℝ) : exp (ad D.L ℝ (φ *ᵥ x)) * φ = φ * exp (ad H.L ℝ x) ∧ exp (ad D.L ℝ (φ *ᵥ x)) *ᵥ z = z :=
  ⟨exp_preserves_intertwining_subalgebra (intertwiner_property φ) (h.hom x), funext fun i => by
    have : _ * _ = _ * _ := exp_preserves_intertwining_subalgebra (intertwiner_property (replicateCol (Fin 1) z)) (A := ad D.L ℝ (φ *ᵥ x)) (B := 0)
      (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun (h.integer_cast_bound_at_level x) i).trans (by simp))
    rw [NormedSpace.exp_zero, Matrix.mul_one] at this
    exact congrFun (congrFun this i) 0⟩
variable (cn : image_density_property) (bs : D.y₀ = φ *ᵥ H.y₀ + z) (ad_orthogonality : b * q = a)
include cn bs ad_orthogonality
theorem exp_neg_bound_bounded_arithmetic_instances_3 (x : vec_2 H.n ℝ) : Lift H D φ z a b (exp (ad D.L ℝ (φ *ᵥ x))) (exp (ad H.L ℝ x)) := by
  have d := exp_matrix_map_ofReal (ad D.L ℝ (φ *ᵥ x))
  have d' := exp_matrix_map_ofReal (ad H.L ℝ x)
  rw [← ad_complex_lifts_real] at d d'
  rw [mat_vec_mul_commutes_real_embedding] at d
  refine ⟨⟨exp_ad_preserves_data_structure D _, exp_ad_preserves_data_structure H _⟩, h.ex x, fun y hy => ?_, fun P p => ?_, fun T t => exp_preserves_intertwining_subalgebra (intertwiner_property T) (t _)⟩
  · simpa only [one_smul, real_part_of_2i_mu] using h.aeval_is_ad_invariant cn bs ad_orthogonality d d' hy fun t _ => by
      rw [← ad_smul_linear_bilinear_symplectic_bounds, ← ad_smul_linear_bilinear_symplectic_bounds, ← mulVec_smul]
      exact ⟨map_ofReal_preserves (exp_ad_preserves_data_structure D _).1, map_ofReal_preserves (exp_ad_preserves_data_structure H _).1, _, map_ofReal_preserves_action (exp_ad_preserves_data_structure H _) hy,
        lift_vector_action (h.ex (t • x)) y ▸ map_ofReal_preserves_action (exp_ad_preserves_data_structure D _) (h.mem y hy)⟩
  let S : Subalgebra ℝ (sq_matrix D.n ℝ × sq_matrix D.n ℝ) :=
    { carrier := {M | P * M.1.map ofReal * P = M.1.map ofReal * P}
      mul_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 * N.1).map _ * P = (M.1 * N.1).map _ * P by
        rw [mapMatrix_mul, mul_assoc, mul_assoc, ← v]; simp only [← mul_assoc, u]
      add_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 + N.1).map _ * P = (M.1 + N.1).map _ * P by
        rw [Matrix.map_add _ ofReal_add, mul_add, add_mul, add_mul, u, v]
      algebraMap_mem' := fun c => show P * (diagonal fun _ => c).map _ * P = (diagonal fun _ => c).map _ * P by
        rw [diagonal_map ofReal_zero, ← smul_one_eq_diagonal]; simp [p.1] }
  have s : ∀ t : ℝ, _ * _ = _ * _ := fun t => exp_preserves_intertwining_subalgebra S (A := t • ad D.L ℝ (φ *ᵥ x)) (B := t • 0) (S.smul_mem (x := (ad D.L ℝ (φ *ᵥ x), 0))
    (show _ * _ = _ * _ by rw [← ad_complex_lifts_real, mat_vec_mul_commutes_real_embedding]; exact p.2 _) t)
  have t := det_derivative_projected_exponential d (show P * 1 * P = P by rw [mul_one, p.1])
  replace t := t.congr_deriv (lift_uniqueness_mod_p (((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ((LinearMap.mulLeft ℂ P).comp
    (LinearMap.mulRight ℂ 1)))).comp ((ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change trace (P * (ad D.L ℂ (_ *ᵥ _) * 1) * P) = 0
      rw [← intertwine_mat_vec (h.intertwining_ad_complex u).1, ad_antisymmetry_lie_algebra_adjoint_properties, mul_one, mul_sub, sub_mul, trace_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← p.2,
        ← p.2 u, sub_eq_zero]
      simp only [← mul_assoc]
      rw [trace_mul_comm _ P, trace_mul_comm _ P]
      simp only [← mul_assoc, p.1]
      rw [mul_assoc, trace_mul_comm, ← mul_assoc]) (unit_conjugate x))
  simp only [mul_one] at t
  have := ring_hom_agreement_on_vanishing_elements (ψ := fun t => (prod_X_sub_C P ((exp (t • ad D.L ℝ (φ *ᵥ x))).map ofReal)).det) fun u _ => ⟨_, t, fun v =>
    (congrArg (fun M => (prod_X_sub_C P M).det) (d.2.1 v u)).trans (det_block_diagonal_map p.1 (s u))⟩
  exact ⟨by simpa only [one_smul] using s 1, by simpa [prod_X_sub_C, p.1] using this⟩
theorem lift (m : g' ∈ height_growth_structure H) : ∃ g, Lift H D φ z a b g g' :=
  connected_group_induction (P := fun g' => ∃ g, Lift H D φ z a b g g') ⟨_, by simpa only [ad_zero_simultaneous_diagonalization_lie, NormedSpace.exp_zero] using h.exp_neg_bound_bounded_arithmetic_instances_3 cn bs ad_orthogonality 0⟩
    (fun _ x ⟨_, l⟩ => ⟨_, h.mul l (h.exp_neg_bound_bounded_arithmetic_instances_3 cn bs ad_orthogonality x)⟩) m
theorem inner_product_of_Z_up (hy : y ∈ H.X) : inner_product_of_Z_up D (φ *ᵥ y + z) ^ b = inner_product_of_Z_up H y ^ a := by
  obtain ⟨v, -, rfl, -⟩ := exists_g_properties zero_mem_V hy
  have l := h.exp_neg_bound_bounded_arithmetic_instances_3 cn bs ad_orthogonality v
  have p := jacobian_norm_measure_invariance l.submonoid_element_is_nonsingular.1 (h.mem _ zero_mem_V)
  have r := jacobian_norm_measure_invariance l.submonoid_element_is_nonsingular.2 zero_mem_V
  rw [lift_vector_action l.semiconj_submodule, matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up.eq_1 D (φ *ᵥ H.y₀ + z), ← bs, bilinear_form_basepoint_one cn zero_mem_V, bs, norm_one] at p
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up.eq_1 H H.y₀, bilinear_form_basepoint_one cn zero_mem_V, norm_one] at r
  rw [eq_inv_of_mul_eq_one_right p, eq_inv_of_mul_eq_one_right r, inv_pow, inv_pow, pow_right_comm, ← norm_pow, l.j _ zero_mem_V,
    norm_pow, pow_right_comm]
end intertwining_data_cone_pullback_descent
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
