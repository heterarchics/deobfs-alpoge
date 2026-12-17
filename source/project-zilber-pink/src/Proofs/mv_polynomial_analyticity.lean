import Proofs.smooth_fiber_existence
import Proofs.polynomial_degree_bounds_4
import Proofs.adjugate_matrix_idempotent
import Proofs.arc_relation_property

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.C.polynomial_analyticity
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure automorphic_transfer_framework automorphic_transfer_framework.N automorphic_transfer_framework.augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure fin_g_coproduct)

section
variable {σ m : Type} {a b : ℕ}
def polynomial_function_family (k : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ k ∧ ∀ w, eval w P = f w
def matrix_mv_polynomial_entries (k : ℕ) (M : (σ → ℂ) → Matrix m m ℂ) : Prop := ∀ i j, polynomial_function_family k (M · i j)
variable {f f' : (σ → ℂ) → ℂ} {M N : (σ → ℂ) → Matrix m m ℂ}
theorem polynomial_function_family.c (c : ℂ) : polynomial_function_family a fun _ : σ → ℂ => c := ⟨C c, (totalDegree_C c).trans_le a.zero_le, fun _ => eval_C _⟩
theorem polynomial_function_family.x (j : σ) : polynomial_function_family 1 fun w => w j := ⟨MvPolynomial.X j, (totalDegree_X j).le, fun _ => eval_X _⟩
theorem polynomial_function_family.up (h : polynomial_function_family a f) (l : a ≤ b) : polynomial_function_family b f := h.imp fun _ u => ⟨u.1.trans l, u.2⟩
theorem polynomial_function_family.add (h : polynomial_function_family a f) (k : polynomial_function_family a f') : polynomial_function_family a fun w => f w + f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun w => by rw [map_add, e, e']⟩
theorem polynomial_function_family.mul (h : polynomial_function_family a f) (k : polynomial_function_family b f') : polynomial_function_family (a + b) fun w => f w * f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun w => by rw [map_mul, e, e']⟩
theorem polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} [Fintype ι] {g : ι → (σ → ℂ) → ℂ} (h : ∀ i, polynomial_function_family a (g i)) : polynomial_function_family a fun w => ∑ i, g i w := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun w => by simp only [map_sum, e]⟩
theorem polynomial_function_family.linear_combination_of_evaluations [Fintype σ] (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : polynomial_function_family 1 φ := by
  classical
  exact (polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 fun j => (polynomial_function_family.x j).mul (polynomial_function_family.c (a := 0) (φ fun k => if j = k then 1 else 0))).imp fun _ u =>
    ⟨u.1, fun w => (u.2 w).trans (φ.pi_apply_eq_sum_univ w).symm⟩
theorem matrix_mv_polynomial_entries.c (A : Matrix m m ℂ) : matrix_mv_polynomial_entries 0 fun _ : σ → ℂ => A := fun _ _ => polynomial_function_family.c _
theorem matrix_mv_polynomial_entries.t (h : matrix_mv_polynomial_entries a M) : matrix_mv_polynomial_entries a fun w => (M w)ᵀ := fun i j => h j i
theorem matrix_mv_polynomial_entries.mul [Fintype m] (h : matrix_mv_polynomial_entries a M) (k : matrix_mv_polynomial_entries b N) : matrix_mv_polynomial_entries (a + b) fun w => M w * N w := fun i j => polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 fun l => (h i l).mul (k l j)
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem quadratic_form_analytic_polynomial_analyticity [Fintype σ] (Z : (σ → ℂ) →ₗ[ℂ] vec_2 D.n ℂ) (z : vec_2 D.n ℂ) : matrix_mv_polynomial_entries 2 fun w => D.e2 (Z w - z) := by
  have h : matrix_mv_polynomial_entries 1 fun w => almost_complex_lattice_automorphic.ad D.L ℂ (Z w - z) := fun i j => ((polynomial_function_family.linear_combination_of_evaluations (entryLinearMap ℂ ℂ i j ∘ₗ transcendence_degree.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ Z)).add
    (polynomial_function_family.c (almost_complex_lattice_automorphic.ad D.L ℂ (-z) i j))).imp fun _ u => ⟨u.1, fun w => (u.2 w).trans (by beta_reduce; rw [sub_eq_add_neg, transcendence_degree.ad_additive_adjoint_structure_constants]; rfl)⟩
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq]
  exact fun i j => ((polynomial_function_family.c _).add ((h i j).up one_le_two)).add ((polynomial_function_family.c (a := 0) 2⁻¹).mul (h.mul h i j))
theorem iterate_f_bound {M : (σ → ℂ) → sq_matrix D.n ℂ} (z : vec_2 D.n ℝ) (h : matrix_mv_polynomial_entries a M) : ∃ (ι : Type) (Q : ι → MvPolynomial σ ℂ), (∀ l, (Q l).totalDegree ≤ a) ∧
    ∀ w, (∀ l, eval w (Q l) = 0) ↔ D.good_matrix_predicate (M w) z := by
  choose P p e using ((matrix_mv_polynomial_entries.c (D.pm z)).mul h).mul (matrix_mv_polynomial_entries.c (1 - D.pm z))
  choose P' p' e' using ((matrix_mv_polynomial_entries.c (1 - D.filter_add_step z)).mul h).mul (matrix_mv_polynomial_entries.c (D.filter_add_step z))
  refine ⟨Fin D.n × Fin D.n ⊕ Fin D.n × Fin D.n, Sum.elim (fun q => P q.1 q.2) fun q => P' q.1 q.2,
    Sum.rec (fun q => (p _ _).trans (by omega)) fun q => (p' _ _).trans (by omega), fun w => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, e, e']
  exact and_congr Matrix.ext_iff Matrix.ext_iff
end

theorem rel : definable_lattice_transfer := fun g r B μ => by
  have property_N := almost_complex_lattice_automorphic.L.eventual_algebraicity_holds
  obtain ⟨ι, R, d, hR⟩ := theta_series_lie_algebra.lie_algebra_polynomial_separation.extended_rank_constrained_system (g + r) μ.1 μ.2 (fin_g_coproduct (g + r) × fin_g_coproduct (g + r))
  obtain ⟨n, ν⟩ := nonunit_iff_valuation_lt_one B.pi_single_one_degree_bound
  obtain ⟨τ₀, t₀, -⟩ := B.pi_single_one_degree_bound.2.2.2.2.1.2.2 (almost_complex_lattice_automorphic.N.analytic_path_existence.y0_in_domain_X (D := B.transfer_structure_transfer_structure_and_integral_closure))
  have y0_in_domain_X := almost_complex_lattice_automorphic.N.analytic_path_existence.y0_in_domain_X (D := B.D)
  let T : (separating_model_data B r ⊕ theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ) →ₗ[ℂ] triplet_structure (g + r) :=
    ⟨⟨fun w => of fun i j => w (.inr (.inl (i, j))), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Z := matrix_sum_linear_map ℂ B.e ∘ₗ (n ∘ₗ linear_projection_from_sum ∘ₗ T).prod (LinearMap.funLeft ℂ ℂ fun i => Sum.inr (Sum.inr i))
  have p := quadratic_form_analytic_polynomial_analyticity Z (vec_concat B.e (n τ₀) 0)
  have p' : matrix_mv_polynomial_entries 1 fun w : separating_model_data B r ⊕ theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ => vec_mul_matrix_col_expansion fun e => w (.inl e) := fun i j => polynomial_function_family.x (Sum.inl (Sum.inr (i, j)))
  obtain ⟨ι', Q, q, hQ⟩ := iterate_f_bound (vec_concat B.e (B.π τ₀) B.D.y₀) (((((matrix_mv_polynomial_entries.c (transpose_relation B.E.L ℂ)⁻¹).mul p.t).mul (matrix_mv_polynomial_entries.c (transpose_relation B.E.L ℂ))).mul p').mul p)
  refine ⟨ι ⊕ ι', Sum.elim (fun l => rename (Sum.map Sum.inl Sum.inl) (R l)) Q, Sum.rec (fun l => (totalDegree_rename_le _ _).trans
    ((d l).trans (by omega))) fun l => (q l).trans (by omega), fun v x m => Sum.forall.trans (and_congr
      (Iff.trans (forall_congr' fun l => ?_) (hR (fun e => v (.inl e)) x.1).1) ((hQ _).trans ?_))⟩
  · rw [Sum.elim_inl, eval_rename]
    exact Eq.congr_left (congrArg (eval · (R l)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  have c := ((almost_complex_lattice_automorphic.L.arc_relation_property_instance B.D).1 _ y0_in_domain_X).2 _ m.2
  have e : B.E.e2 (Z (Sum.elim v (to_lex_ordering x)) - vec_concat B.e (n τ₀) 0) =
      make_tuple ℂ B.e (B.transfer_structure_transfer_structure_and_integral_closure.e2 (n (theta_series_lie_algebra.delta_i x.1 - τ₀)), B.D.e2 (B.D.co B.D.y₀ x.2)) := by
    rw [← product_map_commutes_with_e2 B.prod_card_bound, map_sub, ← sub_zero (B.D.co _ _), ← sum_embedding_sub]
    rfl
  have a := pair_preserves_subalgebra_preservation_and_linear_maps_2 B.prod_card_bound ((property_N _).1 _ (ν.nil (theta_series_lie_algebra.delta_i x.1 - τ₀))) ((property_N _).1 _ (((property_N _).2.2 _ y0_in_domain_X).2.1 _ c.1))
  have t := (((property_N _).2.2 _ ((product_domain_iff B.prod_card_bound _ _).2 ⟨ν.mem _ t₀, y0_in_domain_X⟩)).2.2.2 _ _ a (pair_preserves_subalgebra_preservation_and_linear_maps_3 B.prod_card_bound (ν.tr _ t₀ _ m.1.2) c.2.1)).2.2 (vec_mul_matrix_col_expansion v)
  rw [inv_eq_right_inv (almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue.hi_expand a), ← e] at t
  exact t.symm

end diophantine_approximation_bounds_7.C.polynomial_analyticity
