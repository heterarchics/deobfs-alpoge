import Proofs.galois_span_factorization
import Proofs.polynomial_eval_bound

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
open Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra)

theorem exists_bounded_degree_polynomial_approximation {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) : ∃ (d : ℕ) (Q : sq_matrix D.n ℂ → is_mvpolynomial_family c.N), ∀ g, (Q g).totalDegree ≤ d ∧
    ∀ y ∈ D.X, D.twisted_determinant g y = eval (c.cd y) (Q g) := by
  let Φ : MvPolynomial (Fin c.N) (sq_matrix D.n ℂ → ℂ) →ₐ[ℂ] sq_matrix D.n ℂ × algebraic_element c.N → ℂ :=
    Pi.algHom _ _ fun x => aevalTower (Pi.evalAlgHom ℂ (fun _ => ℂ) x.1) x.2
  have a : matrix_entrywise_polynomial_growth_bound Φ.range fun x => x.1 := fun i j => ⟨C fun g => g i j, funext fun x => aevalTower_C _ _ _⟩
  have b : is_polynomial_function_analytic_geometry_and_lie_algebra Φ.range fun x => c.B *ᵥ x.2 := fun i => N.matrix_regularity_and_sqrt.map_finset_sum_matrix (fun j => Φ.range.algebraMap_mem (c.B i j))
    fun j => ⟨X j, funext fun x => aevalTower_X _ _ _⟩
  obtain ⟨Q, hQ⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.family_in_subalgebra (a.mul (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (D := D) b)) D.y₀
  refine ⟨Q.totalDegree, fun g => map (Pi.evalRingHom _ g) Q, fun g => ⟨Finset.sup_mono (support_map_subset _ _), fun y hy => ?_⟩⟩
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.shift_identity_analytic_inverse_branch, ← (c.bij.2 y hy).2.2, eval_map]
  exact (congrFun hQ (g, c.cd y)).symm
theorem finite_span_on_subset {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {W : Set (vec_2 D.n ℝ)} (h : W ⊆ D.X) : ∃ (ρ : ℕ) (g : Fin ρ → sq_matrix D.n ℂ),
    (∀ b : Fin ρ → ℂ, (∀ x ∈ W, ∑ a, b a * D.twisted_determinant (g a) x = 0) → b = 0) ∧
      ∀ g', ∃ b : Fin ρ → ℂ, ∀ x ∈ W, D.twisted_determinant g' x = ∑ a, b a * D.twisted_determinant (g a) x := by
  obtain ⟨d, Q, hQ⟩ := exists_bounded_degree_polynomial_approximation c
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g (x : W) => D.twisted_determinant g x)) := Submodule.finiteDimensional_of_le
    (S₂ := (restrictTotalDegree _ ℂ d).map (LinearMap.pi fun x : W => (aeval (c.cd x)).toLinearMap)) (Submodule.span_le.2
      (Set.range_subset_iff.2 fun g => ⟨Q g, (mem_restrictTotalDegree _ _ _).2 (hQ g).1, funext fun x => ((hQ g).2 x (h x.2)).symm⟩))
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range fun g (x : W) => D.twisted_determinant g x)
  choose g hg using f1
  obtain rfl := funext hg
  exact ⟨_, g, fun b z => funext (Fintype.linearIndependent_iff.1 l_fixes_vector_c b (funext fun x => (Finset.sum_apply x _ _).trans (z x x.2))),
    fun g' => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge (Submodule.subset_span ⟨g', rfl⟩))).imp fun b e x m =>
      (congrFun e ⟨x, m⟩).symm.trans (Finset.sum_apply _ _ _)⟩
theorem fin {W F T x r y κ g m : ℝ} {n ρ : ℕ} (vanishing_propagation : 0 ≤ W) (h : W ≤ F * (T * x / r) ^ n * (κ⁻¹ ^ ρ * m)) (hm : m ^ 2 = 1)
    (e : y * κ ^ 2 = g) (y0_in_domain_X : 0 < y) (one_le_y_x : y ≤ 1) (kappa_injective : 0 < κ) (product_triple_homomorphism : ρ ≠ 0) :
    W ^ 2 ≤ (F * (T / r) ^ n) ^ 2 / g ^ ρ * y * x ^ (n * 2) := by
  subst e
  refine (pow_le_pow_left₀ vanishing_propagation h 2).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one y0_in_domain_X.le one_le_y_x product_triple_homomorphism) (by positivity)) (by rw [pow_mul]; positivity)))
  rw [mul_div_right_comm, pow_mul, mul_pow y, pow_right_comm κ, inv_pow]
  simp only [mul_pow, hm]
  field_simp

set_option maxHeartbeats 400000 in
theorem swap_limit (cn : image_density_property) (mid : idempotent_exists) (jet_implies : analytic_det_one) : matrix_decomposition_property := fun D c U y₁ hU => by
  obtain ⟨d, Q, hQ⟩ := exists_bounded_degree_polynomial_approximation c
  obtain ⟨ρ, g, g1, g2⟩ := finite_span_on_subset c (W := D.shifted_set U y₁) fun _ => And.left
  refine ⟨ρ, g, g1, fun s i ρ' σ P => ?_⟩
  obtain ⟨c1, -, -, -, _, _, c2, -⟩ := cn D
  obtain ⟨n, symplectic_block_from_XZ⟩ := analytic_composition_bound_result i c.N
  have pa : ∀ (P : is_mvpolynomial_family c.N) v, AnalyticAt ℂ (eval · P) v := fun P v => AnalyticOnNhd.eval_mvPolynomial P v trivial
  obtain ⟨r, height_zero_real, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ball (c.cd y₁) r ⊆ c.Ω := by
    obtain ⟨r, a, b⟩ := isOpen_iff.1 c.op.1 _ (c.bij.2 _ hU.1).1
    exact ⟨min r 1, lt_min a one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  obtain ⟨B, germ_valuation_axioms, hB⟩ : ∃ B ≥ 1, ∀ v ∈ c.Ω, ∀ j, ‖eval v (Sum.elim (fun a => Q (g a)) P j)‖ ≤ B := by
    obtain ⟨B, h⟩ := c.op.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun j v _ => (pa (Sum.elim (fun a => Q (g a)) P j) v).continuousAt.continuousWithinAt)
    exact ⟨max B 1, le_max_right _ _, fun v m j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (h v (subset_closure m)))⟩
  have etale_lifting : B ≤ 2 ^ d * B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  generalize hk : Fintype.card (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) = k
  refine ⟨(k.factorial * (2 * (2 ^ d * B) / r) ^ (n * k)) ^ 2 / inner_product_of_Z_up D y₁ ^ ρ, n * k * 2, fun y hy => ?_⟩
  obtain ⟨t, submonoid_element_is_nonsingular, tt, rfl, iterated_power_tower_bounded_height_finiteness⟩ := mid D U y₁ hU y hy
  refine ⟨t, submonoid_element_is_nonsingular, tt, rfl, fun z w A x hz hA e ev x1 hj => ?_⟩
  have t2 : ∀ x, t *ᵥ t *ᵥ x = x := fun x => by rw [mulVec_mulVec, tt, one_mulVec]
  have co := fun x hx => c1 _ (ultraproduct_germs_and_hyperfilter.map_ofReal_preserves submonoid_element_is_nonsingular.1) x hx _ (ultraproduct_germs_and_hyperfilter.map_ofReal_preserves_action submonoid_element_is_nonsingular hx)
  choose M hM using fun a => g2 (g a * t.map ofReal)
  have M2 : of M * of M = 1 := Matrix.ext fun a => congrFun (sub_eq_zero.1 (g1 ((of M * of M) a - (1 : sq_matrix ρ ℂ) a) fun x hx => by
    have := (co x hx.1).2.1 (g a * t.map ofReal)
    rw [mul_assoc, ultraproduct_germs_and_hyperfilter.map_ofReal_inverse tt, mul_one, hM a _ (iterated_power_tower_bounded_height_finiteness x hx), Finset.sum_mul] at this
    simp only [mul_assoc, ← (co x hx.1).2.1, hM _ x hx, Finset.mul_sum] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (Finset.sum_comm.trans this.symm)))
  have good_point_struct : ‖(of M).det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, ← det_mul, M2, det_one, norm_one]
  obtain ⟨ring_int_embedding, -, delta_x_expansion_sum⟩ := co y₁ hU.1
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
    inv_eq_right_inv (ultraproduct_germs_and_hyperfilter.map_ofReal_inverse tt), ultraproduct_germs_and_hyperfilter.map_ofReal_inverse tt, mul_one] at delta_x_expansion_sum
  have product_triple_homomorphism : ρ ≠ 0 := by
    rintro rfl
    exact (g2 _).elim fun b h => ring_int_embedding (h y₁ ⟨hU.1, by simp⟩)
  have h_cover_eq := e ▸ (c.bij.2 _ hy.1).1
  have boolean_component_weight := (jet_implies D c t submonoid_element_is_nonsingular _ h_cover_eq).1.fun_comp hz
  have v0 : c.cd (t *ᵥ c.pt (z w)) = c.cd y₁ := by rw [e, (c.bij.2 _ hy.1).2.1, t2]
  have h_eventually := hz.continuousAt.eventually (c.op.1.mem_nhds h_cover_eq)
  have q0 := (hQ (t.map ofReal)).2
  generalize hκ : D.twisted_determinant (t.map ofReal) y₁ = κ at ring_int_embedding delta_x_expansion_sum
  obtain ⟨G, h_main_conjunction, G2⟩ : ∃ G : Fin ρ ⊕ Fin ρ' → algebraic_element c.N → ℂ, (∀ a, G (.inl a) = (eval · (Q (g a)))) ∧ ∀ b, G (.inr b) = fun v =>
    eval v (Q (t.map ofReal)) / κ * eval (c.cd (t *ᵥ c.pt v)) (P b) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have apply_martingale_transform : ∀ j, ∀ v ∈ ball (c.cd y₁) r, AnalyticAt ℂ (G j) v ∧ ‖G j v‖ ≤ 2 ^ d * B := by
    rintro (a | b) v m
    · exact h_main_conjunction a ▸ ⟨pa _ _, (hB v (hr m) (.inl a)).trans etale_lifting⟩
    rw [G2]
    refine ⟨(pa _ _).div_const.fun_mul ((pa _ _).fun_comp (jet_implies D c t submonoid_element_is_nonsingular v (hr m)).1), norm_mul_le_of_le ?_
      (hB _ (c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v (hr m)).1)).1 (.inr b))⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 ring_int_embedding), ← hκ, q0 _ hU.1]
    exact of_card_le_r (hQ _).1 (fun u m => by
      rw [← (c.bij.1 u (hr m)).2, ← q0 _ (c.bij.1 u (hr m)).1]; exact (co _ (c.bij.1 u (hr m)).1).1) m
  rw [← v0] at apply_martingale_transform hj
  have := analytic_linear_system_norm_bound (h := fun w' => eval (c.cd (t *ᵥ c.pt (z w'))) (Q (t.map ofReal)) / κ) (f := row_at_label c g P σ z)
    (g := fun μ w' => G (σ μ) (c.cd (t *ᵥ c.pt (z w')))) (M := (fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1).submatrix σ σ) hA
    ((pa _ _).fun_comp boolean_component_weight).div_const (by rw [v0, ← q0 _ hU.1, hκ, div_self ring_int_embedding]) (fun μ => by
      rw [row_at_label]
      rcases σ μ with a | b
      · exact ((pa (Q (g a)) _).fun_comp hz).congr (h_eventually.mono fun u m => by
          rw [Sum.elim_inl, (hQ _).2 _ (c.bij.1 _ m).1, (c.bij.1 _ m).2])
      · exact (pa _ _).fun_comp hz) (fun μ => ((apply_martingale_transform (σ μ) _ (mem_ball_self height_zero_real)).1.comp_of_eq boolean_component_weight rfl :)) ((ev.and h_eventually).mono fun u m μ => by
      have a1 := iterated_power_tower_bounded_height_finiteness _ m.1
      refine .trans ?_ (σ.sum_comp fun l => fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1 l (σ μ) * G l (c.cd (t *ᵥ c.pt (z u)))).symm
      rw [row_at_label, Fintype.sum_sum_type]
      simp only [h_main_conjunction, G2, (c.bij.2 _ a1.1).2.1, t2, (c.bij.1 _ m.2).2, ← (hQ _).2 _ a1.1]
      rcases σ μ with a | b
      · have := ((co _ a1.1).2.1 (g a)).symm.trans (hM a _ a1)
        rw [t2] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        ring
      · simp [Matrix.one_apply]) fun μ => (symplectic_block_from_XZ s A w _ r _ x hA boolean_component_weight height_zero_real r1 (etale_lifting.trans' germ_valuation_axioms) x1).1 _ (fun v m => (apply_martingale_transform _ v m).1)
        (fun v m => (apply_martingale_transform _ v m).2) hj
  rw [hk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_transpose, Fintype.card_fin, norm_mul,
    norm_pow, norm_inv, ← pow_mul] at this
  exact fin (norm_nonneg _) this good_point_struct delta_x_expansion_sum (c2 _ hy.1).1 (c2 _ hy.1).2.1 (norm_pos_iff.2 ring_int_embedding) product_triple_homomorphism

end almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
