import Proofs.alg_closure_adjoin_properties

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height
open approximation_growth_bounds (growth_param_conditions E definable_set_via_polynomials complex_structure_matrix Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound E_mono_left E_add_cancel)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem algebraic_element_from_polynomial_root {κ : Type} {K : Subfield ℂ} {f : (Option κ → ℂ) → ℂ} (h : is_bounded_degree_poly_eval K f) {x : κ → ℂ} (hx : ∀ i, x i ∈ K) {y t : ℂ}
    (h0 : f (fun o => o.elim y x) = 0) (h1 : f (fun o => o.elim t x) ≠ 0) : IsAlgebraic K y := by
  obtain ⟨_, o, e⟩ := h
  obtain ⟨Q, rfl⟩ := over_subfield_iff_liftable.1 o
  let u : Option κ → Polynomial K := fun o => o.elim Polynomial.X fun i => Polynomial.C ⟨x i, hx i⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t (aeval u Q) = f fun o => o.elim t x := fun t => by
    rw [e, eval_map, ← AlgHom.comp_apply, comp_aeval, aeval_def]
    congr 1
    ext (_ | i) <;> simp [u]; rfl
  exact ⟨aeval u Q, fun z => h1 (by rw [← ev, z, map_zero]), (ev y).trans h0⟩
theorem power_preserves_polynomial_property {σ : Type} {K : Subfield ℂ} {f : (σ → ℂ) → ℂ} (h : is_bounded_degree_poly_eval K f) (n : ℕ) : is_bounded_degree_poly_eval K fun x => f x ^ n := by
  simpa using is_bounded_degree_poly_eval.height_prod_le (Finset.range n) fun _ => h
theorem mv_polynomial_coefficient_expansion {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℕ} {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ δ) :
    ∃ a : (κ → Fin (δ + 1)) → ℂ, ∀ x, eval x P = ∑ m, a m * ∏ i, x i ^ (m i : ℕ) := by
  choose k matrix_right_inverse matrix_left_inverse using fun i : Fin (P.totalDegree + 1) => (⟨i, Nat.le_of_lt_succ i.2 |>.trans h,
    homogeneousComponent_isHomogeneous i P⟩ : ∃ k ≤ δ, (homogeneousComponent i P).IsHomogeneous k)
  refine ⟨fun m => ∑ i : Fin (P.totalDegree + 1), (homogeneousComponent i P).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)), fun x => ?_⟩
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum, Finset.sum_range]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => good_triples_height.siegel_parabolic_covering.aeval_expansion_finite_field (matrix_left_inverse i) (matrix_right_inverse i) x
theorem homogeneous_component_vanishing_lie_ideal_dimension_bounds {σ : Type} {Z : ℕ} {f : MvPolynomial σ ℤ} (f_i_nonzero : f ≠ 0) (b : bounded_strip_region Z f) {u : σ → ℂ}
    (h : ∀ t : ℂ, aeval (t • u) f = 0) (s : ℂ) : ∃ f : MvPolynomial σ ℤ, f ≠ 0 ∧ bounded_strip_region Z f ∧ (∃ k, f.IsHomogeneous k) ∧
      aeval (s • u) f = 0 := by
  classical
  have hs : ∀ (k : ℕ) (t : ℂ), aeval (t • u) (homogeneousComponent k f) = t ^ k * aeval u (homogeneousComponent k f) :=
    fun k t => by rw [← eval_eq_aeval_int, ← eval_eq_aeval_int, hom_preserves_smul ((homogeneousComponent_isHomogeneous k f).map _)]
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent f).trans_ne f_i_nonzero)
  have z : (∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (aeval u (homogeneousComponent i f))) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← h t]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, hs, mul_comm]
  have z' := congrArg (Polynomial.coeff · k) z
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', matrix_right_inverse, if_true,
    Polynomial.coeff_zero] at z'
  refine ⟨_, matrix_left_inverse, ⟨(homogeneousComponent_isHomogeneous k f).totalDegree_le.trans
    ((Nat.le_of_lt_succ (Finset.mem_range.1 matrix_right_inverse)).trans b.1), fun m => ?_⟩, ⟨k, homogeneousComponent_isHomogeneous k f⟩,
    by rw [hs, z', mul_zero]⟩
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [b.2 m, by rw [abs_zero]; positivity]

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem bounded_degree_definability {V : Set A} {δ R : ℕ} (h : definable_set_via_polynomials Y θ Set.univ δ V) (h1 : δ + 1 ≤ R) (h2 : (δ + 1) ^ Fintype.card κ ≤ R) :
    ∃ μ ≤ R * R, ∃ (n : ℕ) (e : Fin n → κ) (a : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin n) ℤ)),
      (∀ F ∈ 𝒢, integer_matrix_properties F R (2 ^ R)) ∧ ∀ T ∈ Y, ∀ x, valid_params_probabilistic_independence_bounds (θ T) x →
        (T ∈ V ↔ ∀ F ∈ 𝒢, aeval (Sum.elim a fun i => x (e i)) F = 0) := by
  classical
  obtain ⟨𝒢, g1, rfl⟩ := h
  obtain ⟨μ, m1, a, 𝒢', double_poly_map, -, galois_division_valuation⟩ := good_triples_height.siegel_parabolic_covering.polynomial_system_reduction_bound (Fintype.equivFin κ).symm 𝒢 (fun P h => (g1 P h).1) h1 h2
  refine ⟨μ, m1.trans (Nat.mul_le_mul h2 h2), _, _, a, 𝒢', fun F h => (double_poly_map F h).1, fun T t x ⟨s, s0, twisted_eval_hom⟩ =>
    ((and_iff_right t).trans (forall₂_congr fun P h => ?_)).trans (galois_division_valuation x).symm⟩
  obtain ⟨k, -, y⟩ := (g1 P h).1
  change _ ↔ eval x P = 0
  simp [twisted_eval_hom, hom_preserves_smul y, s0]
end

theorem zeta_pow_succ_eq_zeta {M : ℕ} (hM : 0 < M) : height_bounds_and_theta_series_approximation.epsilon_M M ^ (8 * M ^ 2) = 1 := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [height_bounds_and_theta_series_approximation.epsilon_M, ← ex_nat_mul_pow, show ((8 * M ^ 2 : ℕ) : ℂ) * (1 / (8 * M ^ 2)) = 1 by push_cast; field_simp, ex, mul_one]
  exact Complex.exp_two_pi_mul_I
def approx_star {α₀ α β : Type} {j M : ℕ} (c : coefficient_sum_type g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) (p : Fin j → triplet_structure (g + r)) :
    (α₀ ⊕ α) ⊕ β ⊕ Fin j × coefficient_sum_type g r M → ℂ := Sum.elim (Sum.elim a₀ a) (Sum.elim b fun x => F.proportional_entries_from (co M) c (p x.1) x.2)
theorem schwarz_lemma_for_polynomials (h_mu_property : ideal_extension_sum) (g_at_base : F.nullstellensatz_over_countable_field) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R j M : ℕ} (h_block_diag_support : approximation_growth_bounds.growth_param_conditions R)
    (hM : 0 < M) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M (all_valid_partitions_finset g M)) (eq : polynomial_surjectivity_property g r M R) (c0 : 8 * M ^ 2 ≤ R) (c1 : Fintype.card (α₀ ⊕ α) ≤ R)
    (c2 : Fintype.card β + j * Fintype.card (coefficient_sum_type g r M) + 1 ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (c : coefficient_sum_type g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) {p : Fin j → triplet_structure (g + r)}
    (hp : ∀ i, p i ∈ extended_siegel_domain g r ∧ co M (p i) c ≠ 0) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, integer_matrix_properties f (E 2 R) (2 ^ E 2 R) ∧
      aeval (Sum.elim a₀ a) f = 0 ∧ ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b' p', AlgebraicIndependent K a' ∧
      (∀ i, p' i ∈ extended_siegel_domain g r ∧ co M (p' i) c ≠ 0) ∧ (∀ f, derivation_frame_existence R f → f (approx_star c a₀ a b p) = 0 → f (approx_star c a₀ a' b' p') = 0) ∧
      ∀ f, is_bounded_degree_poly_eval K f → f (approx_star c a₀ a' b' p') = 0 → f (approx_star c a₀ a b p) = 0 := by
  refine (algebraic_dependence_or_transfer h_mu_property g_at_base h_block_diag_support c1 (β := Option (β ⊕ Fin j × coefficient_sum_type g r M)) (by simpa using c2) K a₀ a
    fun o => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (Sum.elim b fun x => F.proportional_entries_from (co M) c (p x.1) x.2)).imp_right ?_
  rintro ⟨a', b', h1, h2, h3⟩
  have bad_reduction_condition : 1 ≤ R := le_trans (by norm_num) h_block_diag_support
  have integer_matrix_one : b' none ^ (8 * M ^ 2) - 1 = 0 := h2 _ (derivation_frame_existence.sub_2 (((degree_d_poly_rep.projection_2 (Sum.inr none)).pow _).mono c0)
    (degree_d_poly_rep.one_2.mono (Nat.zero_le _)) bad_reduction_condition) (sub_eq_zero.2 (zeta_pow_succ_eq_zeta hM))
  have total_scale : height_bounds_and_theta_series_approximation.epsilon_M M - b' none = 0 := h3 _ ((is_bounded_degree_poly_eval.projection_2 (Sum.inr none)).sub_2 (is_bounded_degree_poly_eval.const (algebraic_closure_le_intermediate K (iff_is_algebraic.2
    (IsAlgebraic.of_pow (by positivity : 0 < 8 * M ^ 2) (by rw [sub_eq_zero.1 integer_matrix_one]; exact isAlgebraic_one)))))) (sub_self _)
  obtain ⟨𝓔, e1, e2⟩ := eq c
  choose p' p1 p2 two_pow_le_ack_three using fun i => e2 (fun k => b' (some (Sum.inr (i, k)))) (fun f hf => by
    have key := h2 _ (derivation_frame_existence.comp (d := 1) (e1 f hf).1 (σ := (α₀ ⊕ α) ⊕ Option (β ⊕ Fin j × coefficient_sum_type g r M))
      (e := fun x o => o.elim (x (Sum.inr none)) fun k => x (Sum.inr (some (Sum.inr (i, k)))))
      (fun o => by cases o <;> exact degree_d_poly_rep.projection_2 _) (by omega) le_rfl)
    simp only [Sum.elim_inr, Option.elim_none, Option.elim_some, ← sub_eq_zero.1 total_scale] at key
    exact key ((e1 f hf).2 _ (hp i).1 (hp i).2)) (by
    obtain ⟨⟨U, u1, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩ := graded_alg_hom_iterated.off _ (hp i).1
    have nz : ∀ k, co M (p i) k ≠ 0 → b' (some (Sum.inr (i, k))) ≠ 0 := fun k h z =>
      div_ne_zero h (hp i).2 (h3 _ (is_bounded_degree_poly_eval.projection_2 (Sum.inr (some (Sum.inr (i, k))))) z)
    exact ⟨⟨U, u1, Finset.prod_ne_zero_iff.2 fun x hx => nz _ (Finset.prod_ne_zero_iff.1 double_submodule_via_product x hx)⟩,
      fun o => (triple_product_of_t_minus_one_is_zero o).imp fun x => nz _⟩)
  have s1 : approx_star c a₀ a' (fun i => b' (some (Sum.inl i))) p' = fun i => Sum.elim (Sum.elim a₀ a') b' (Sum.map id some i) := by
    ext (i | i | i)
    exacts [rfl, rfl, congrFun (two_pow_le_ack_three i.1) i.2]
  have s2 : approx_star c a₀ a b p = fun i => Sum.elim (Sum.elim a₀ a) (fun o : Option _ => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M)
      (Sum.elim b fun x : Fin j × coefficient_sum_type g r M => F.proportional_entries_from (co M) c (p x.1) x.2)) (Sum.map id some i) := by
    ext (i | i) <;> rfl
  refine ⟨a', fun i => b' (some (Sum.inl i)), p', h1, fun i => ⟨p1 i, p2 i⟩, fun f hf => ?_, fun f hf => ?_⟩ <;> rw [s1, s2]
  exacts [h2 _ (hf.project_all (Sum.map id some)), h3 _ (subfield_membership_variable_substitution hf (Sum.map id some))]
end theta_series_lie_algebra.lie_ideal_dimension_bounds
