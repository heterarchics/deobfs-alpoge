import Proofs.pairwise_product_monomial

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.M
open MvPolynomial automorphic_transfer_framework.T
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation homogeneous_poly_eval_set_irreducible_component_dimension_3 presentation_data_descent_data_frobenius_lifting)
open theta_series_lie_algebra (Over hom_preserves_smul over_subfield_iff_liftable over_X over_bind1 eval_bind_eval rank_in_subset pair_action_identity)
open theta_series_lie_algebra.C (over_preserved_by_rename monomial_to_poly eval_monomial_symmetric_algebra_coefficients ratio_in_field_generated_symmetric_algebra_coefficients mem_subfield_is_algebraic)
variable {A κ κ' ι ι' : Type} {X W : Set A} {K : Subfield ℂ} {φ : A → κ → ℂ} {ψ : A → ι → ℂ}

theorem tendsto_pow_zero_of_eps {𝓕 : Set (A → ℂ)} : ring_like_structure_on_relation X 𝓕 W ↔ W ⊆ X ∧ ∀ p ∈ X, (∀ f ∈ 𝓕, (∀ q ∈ W, f q = 0) → f p = 0) → p ∈ W :=
  ⟨fun ⟨_, s, e⟩ => ⟨fun _ h => (e.le h).1, fun _ m h => e.ge ⟨m, fun f a => h f (s a) fun _ w => (e.le w).2 f a⟩⟩,
    fun ⟨s, h⟩ => ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun _ a => a.2 q m⟩)
      fun p m => h p m.1 fun f a b => m.2 f ⟨a, b⟩⟩⟩
theorem over_sum_closed {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∑ i ∈ s, f i) :=
  fun m => by rw [coeff_sum]; exact sum_mem fun i a => h i a m
theorem over_prod_closed {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Over K) (fun _ _ => theta_series_lie_algebra.Over.mul) (over_subfield_iff_liftable.2 ⟨1, map_one _⟩) h
theorem trivial_parameters {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {x y : κ → ℂ} : valid_params_probabilistic_independence_bounds x y → (eval y P = 0 ↔ eval x P = 0) := by
  rintro ⟨s, s0, rfl⟩
  rw [hom_preserves_smul h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
theorem eval_rename_col_scaling {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (j) :
    eval (top_level_sigma_equals_base u v) (rename (·, j) P) = v j ^ n * eval u P := by
  rw [eval_rename, show (top_level_sigma_equals_base u v ∘ (·, j)) = v j • u from funext fun _ => mul_comm _ _, hom_preserves_smul h]
theorem eval_rename_row_scaling {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (i) :
    eval (top_level_sigma_equals_base u v) (rename (i, ·) P) = u i ^ n * eval v P := by
  rw [eval_rename, show (top_level_sigma_equals_base u v ∘ (i, ·)) = u i • v from rfl, hom_preserves_smul h]
theorem combined_vector_ratio_identity {u : κ → ℂ} {v : ι → ℂ} {i j} (h : top_level_sigma_equals_base u v (i, j) ≠ 0) :
    (fun c => top_level_sigma_equals_base u v (Sum.elim (·, j) (i, ·) c) / top_level_sigma_equals_base u v (i, j)) = Sum.elim ((u i)⁻¹ • u) ((v j)⁻¹ • v) := by
  funext c
  rcases c with c | c
  · exact (mul_div_mul_right _ _ (right_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
  · exact (mul_div_mul_left _ _ (left_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
theorem proportional_components_decompose {u u' : κ → ℂ} {v v' : ι → ℂ} (h : valid_params_probabilistic_independence_bounds (top_level_sigma_equals_base u v) (top_level_sigma_equals_base u' v')) (a : top_level_sigma_equals_base u' v' ≠ 0) : valid_params_probabilistic_independence_bounds u u' ∧ valid_params_probabilistic_independence_bounds v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨⟨i, j⟩, a⟩ := Function.ne_iff.1 a
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  obtain ⟨hi, hj⟩ := mul_ne_zero_iff.1 a
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne a))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩
theorem bilinear_form_definable (nz : ∀ p ∈ X, φ p ≠ 0 ∧ ψ p ≠ 0) (s : W ⊆ X) (h : ∀ p ∈ X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → (∀ Q, Over K Q →
    (∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • φ q) (b • ψ q)) Q = 0) →
      eval (Sum.elim (a • φ p) (b • ψ p)) Q = 0) → p ∈ W) : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun p => top_level_sigma_equals_base (φ p) (ψ p)) K) W :=
  tendsto_pow_zero_of_eps.2 ⟨s, fun p m z => by
    obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 (univariate_slice_nonzero (nz p m).1 (nz p m).2)
    refine h p m _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c)) fun Q o w => ?_
    obtain ⟨n, G, g1, g2, eta2_over_eta3_cubed⟩ := theta_series_lie_algebra.of_constant_weight (over_preserved_by_rename o (Sum.elim (·, j) (i, ·))) (i, j)
    have e : ∀ q, top_level_sigma_equals_base (φ q) (ψ q) (i, j) ≠ 0 → (eval (top_level_sigma_equals_base (φ q) (ψ q)) G = 0 ↔
        eval (Sum.elim ((φ q i)⁻¹ • φ q) ((ψ q j)⁻¹ • ψ q)) Q = 0) := fun q c => by
      rw [eta2_over_eta3_cubed _ c, mul_eq_zero_iff_left (pow_ne_zero _ c), eval_rename, ← combined_vector_ratio_identity c]; rfl
    have := z _ ⟨_, _, (isHomogeneous_X ℂ (i, j)).mul g1, (over_X K _).mul g2, rfl⟩ fun q a => by
      simp only [map_mul, eval_X]
      exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun c => (e q c).2
        (w q a _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c))))
    simp only [map_mul, eval_X] at this
    exact (e p c).1 ((mul_eq_zero.1 this).resolve_left c)⟩
theorem eval_bind1_rename_product (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (P : MvPolynomial (κ' × ι') ℂ) (u v) :
    eval (Sum.elim u v) (bind₁ (fun c => rename Sum.inl (F c.1) * rename Sum.inr (G c.2)) P) =
      eval (top_level_sigma_equals_base (fun i => eval u (F i)) fun j => eval v (G j)) P := by
  simp only [eval_bind_eval, map_mul, eval_rename]; rfl
theorem epsilon_ratio_multiplicative {φ' : A → κ' → ℂ} {ψ' : A → ι' → ℂ} (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (o : ∀ i, Over K (F i))
    (o' : ∀ i, Over K (G i)) (h : ∀ p ∈ X, (φ p ≠ 0 ∧ ψ p ≠ 0) ∧ ∀ a : ℂ, a ≠ 0 → valid_params_probabilistic_independence_bounds (φ' p) (fun i => eval (a • φ p) (F i)) ∧
      valid_params_probabilistic_independence_bounds (ψ' p) fun i => eval (a • ψ p) (G i)) (c : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun p => top_level_sigma_equals_base (φ' p) (ψ' p)) K) W) :
    ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun p => top_level_sigma_equals_base (φ p) (ψ p)) K) W := by
  obtain ⟨s, c⟩ := tendsto_pow_zero_of_eps.1 c
  refine bilinear_form_definable (fun p m => (h p m).1) s fun p m a b a0 index_three z => c p m ?_
  rintro _ ⟨n, P, hP, h_is_pull_family, rfl⟩ w
  have e := fun q m a b a0 index_three => trivial_parameters hP (pairwise_product_proportional_integrality_embedding_bounded ((h q m).2 a a0).1 ((h q m).2 b index_three).2)
  exact (e p m a b a0 index_three).1 ((eval_bind1_rename_product F G P _ _).symm.trans (z _ (over_bind1 h_is_pull_family _ fun c => (over_preserved_by_rename (o _) _).mul
    (over_preserved_by_rename (o' _) _)) fun q u a b a0 index_three => (eval_bind1_rename_product F G P _ _).trans ((e q (s u) a b a0 index_three).2 (w q u))))
theorem nonvanishing_scaled_variable (u : κ → ℂ) {a : ℂ} (h : a ≠ 0) : valid_params_probabilistic_independence_bounds u fun i => eval (a • u) (.X i) := ⟨a, h, funext fun _ => eval_X _⟩

theorem slice_by_index : finite_set_linear_traversal := fun A A' κ κ' _ _ X X' θ θ' 𝒯 hl_bound m m' => by
  classical
  refine ⟨⟨((𝒯 ×ˢ hl_bound) ×ˢ Finset.univ).image fun t : _ × κ × κ' => insert t.2.1 t.1.1 ×ˢ insert t.2.2 t.1.2,
    fun p h => univariate_slice_nonzero (m.ne _ h.1) (m'.ne _ h.2), fun p h => ?_, fun x _ ⟨_, t, t0⟩ z => ?_⟩, fun K W s => ⟨fun c => ?_, fun ⟨𝓡, o, h⟩ =>
      bilinear_form_definable (fun p h => ⟨m.ne _ h.1, m'.ne _ h.2⟩) s fun p u a b a0 index_three z => (h _ u.1 _ u.2 a b a0 index_three).1 fun f v =>
        z f (o f v) fun q w a b a0 index_three => (h _ (s w).1 _ (s w).2 a b a0 index_three).2 w f v⟩⟩
  · obtain ⟨T, t, t0⟩ := m.Z_F_family _ h.1
    obtain ⟨T', t', t1⟩ := m'.Z_F_family _ h.2
    obtain ⟨i, a⟩ := Function.ne_iff.1 (m.ne _ h.1)
    obtain ⟨j, b⟩ := Function.ne_iff.1 (m'.ne _ h.2)
    refine ⟨_, Finset.mem_image_of_mem _ (a := ((T, T'), i, j)) (by simp [t, t']), Finset.prod_ne_zero_iff.2 fun c u => ?_⟩
    obtain ⟨u, v⟩ := Finset.mem_product.1 u
    exact mul_ne_zero ((Finset.mem_insert.1 u).elim (fun e => e ▸ a) (Finset.prod_ne_zero_iff.1 t0 _))
      ((Finset.mem_insert.1 v).elim (fun e => e ▸ b) (Finset.prod_ne_zero_iff.1 t1 _))
  · obtain ⟨⟨⟨T, T'⟩, i, j⟩, u, rfl⟩ := Finset.mem_image.1 t
    obtain ⟨u, v⟩ := Finset.mem_product.1 (Finset.mem_product.1 u).1
    replace t0 := fun a b c d => Finset.prod_ne_zero_iff.1 t0 (a, b) (Finset.mem_product.2 ⟨c, d⟩)
    have c := t0 i j (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    obtain ⟨p, hp, a⟩ := m.image (fun k => x (k, j)) (Function.ne_iff.2 ⟨i, c⟩) ⟨T, u, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 k j (Finset.mem_insert_of_mem w) (Finset.mem_insert_self _ _)⟩ fun n P hP w => (eval_rename (·, j) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (eval_rename_col_scaling hP _ _ j).trans (mul_eq_zero_of_right _ (w _ y.1)))
    obtain ⟨p', hp', b⟩ := m'.image (fun k => x (i, k)) (Function.ne_iff.2 ⟨j, c⟩) ⟨T', v, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 i k (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem w)⟩ fun n P hP w => (eval_rename (i, ·) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (eval_rename_row_scaling hP _ _ i).trans (mul_eq_zero_of_right _ (w _ y.2)))
    refine ⟨(p, p'), ⟨hp, hp'⟩, theta_series_lie_algebra.C.relation_trans_bounded_dependence_structure (pairwise_product_proportional_integrality_embedding_bounded a b) (theta_series_lie_algebra.C.frac_ring_poly_relation_is_symmetric ⟨_, c, funext fun k => ?_⟩)⟩
    have := z _ _ (((isHomogeneous_X ℂ (k.1, j)).mul (isHomogeneous_X ℂ (i, k.2))).sub
      ((isHomogeneous_X ℂ (i, j)).mul (isHomogeneous_X ℂ k))) fun q _ => by simp only [map_sub, map_mul, eval_X]; ring
    simp only [map_sub, map_mul, eval_X, sub_eq_zero] at this
    exact this
  · refine ⟨{Q | Over K Q ∧ ∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • θ q.1) (b • θ' q.2)) Q = 0}, fun _ h => h.1,
      fun p u p' v a b a0 index_three => ⟨fun z => (tendsto_pow_zero_of_eps.1 c).2 _ ⟨u, v⟩ ?_, fun w f h => h.2 _ w a b a0 index_three⟩⟩
    rintro _ ⟨n, P, hP, h_is_pull_family, rfl⟩ w
    have e := fun (q : A × A') a b a0 index_three => trivial_parameters hP (pairwise_product_proportional_integrality_embedding_bounded (nonvanishing_scaled_variable (θ q.1) (a := a) a0) (nonvanishing_scaled_variable (θ' q.2) (a := b) index_three))
    exact (e (p, p') a b a0 index_three).1 ((eval_bind1_rename_product .X .X P _ _).symm.trans (z _ ⟨over_bind1 h_is_pull_family _ fun c => (over_preserved_by_rename (over_X _ _) _).mul
      (over_preserved_by_rename (over_X _ _) _), fun q u a b a0 index_three => (eval_bind1_rename_product .X .X P _ _).trans ((e q a b a0 index_three).2 (w q u))⟩))

theorem dimension_of_sum_pair [Fintype κ] [Fintype ι] (hR : theta_series_lie_algebra.vanishing_limit_property) {x : κ → ℂ} {y : ι → ℂ} (x0 : x ≠ 0) (y0_in_domain_X : y ≠ 0) :
    rank_in_subset K (top_level_sigma_equals_base x y) = rank_in_subset K y + rank_in_subset (pair_action_identity K y) x := by
  have z0 := univariate_slice_nonzero x0 y0_in_domain_X
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  obtain ⟨j, b⟩ := Function.ne_iff.1 y0_in_domain_X
  obtain ⟨-, e1, e2, -⟩ := hR _ _ K _ _ z0 y0_in_domain_X
  replace e2 := e2.1 fun c₀ c => mem_subfield_is_algebraic ((mul_div_mul_left _ _ a).subst (motive := (· ∈ _)) (ratio_in_field_generated_symmetric_algebra_coefficients K (top_level_sigma_equals_base x y) (i, c₀) (i, c)))
  have g_inverse_lipschitz := theta_series_lie_algebra.valuation_inequality_under_relation hR (K := pair_action_identity K y) x0 z0 fun c₀ c => mem_subfield_is_algebraic (pairwise_product_ratio_in_subfield (fun _ _ => ratio_in_field_generated_symmetric_algebra_coefficients _ _ _ _)
    (fun _ _ => (le_sup_left : pair_action_identity K y ≤ _) (ratio_in_field_generated_symmetric_algebra_coefficients _ _ _ _)) c c₀)
  have eventually_property_c_at_top := theta_series_lie_algebra.valuation_inequality_under_relation hR (K := pair_action_identity K y) z0 x0 fun c₀ c =>
    mem_subfield_is_algebraic ((mul_div_mul_right _ _ b).subst (motive := (· ∈ _)) (ratio_in_field_generated_symmetric_algebra_coefficients _ (top_level_sigma_equals_base x y) (c₀, j) (c, j)))
  omega
theorem den {v : ι → ℂ} {a : ℂ} (a0 : a ≠ 0) {P : MvPolynomial κ ℂ} (o : Over (pair_action_identity K v) P) :
    ∃ R, Over K R ∧ ∀ u, eval (Sum.elim u (a • v)) R = 0 ↔ eval u P = 0 := by
  classical
  let S := ((eval (a • v)).comp (map K.subtype)).range
  have le : pair_action_identity K v ≤ Subfield.closure S := sup_le (fun t h => Subfield.subset_closure ⟨C ⟨t, h⟩, by simp⟩)
    (Subfield.closure_le.2 (by
      rintro _ ⟨c₀, c, rfl⟩
      rw [← mul_div_mul_left _ _ a0]
      exact div_mem (Subfield.subset_closure ⟨.X c, by simp⟩) (Subfield.subset_closure ⟨.X c₀, by simp⟩)))
  have : ∀ m, ∃ b ∈ S, b ≠ 0 ∧ b * P.coeff m ∈ S := fun m => by
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 (le (o m))
    rw [Subring.closure_eq] at hy hz
    by_cases h : z = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [← e, h, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨z, hz, h, by rwa [← e, mul_div_cancel₀ _ h]⟩
  choose b bound_iterated index_three k_leq_R_bound using this
  have : ∀ m ∈ P.support, (∏ n ∈ P.support, b n) * P.coeff m ∈ S := fun m h => by
    rw [← Finset.prod_erase_mul _ _ h, mul_assoc]
    exact mul_mem (prod_mem fun n _ => bound_iterated n) (k_leq_R_bound m)
  choose! q hq using this
  refine ⟨∑ m ∈ P.support, rename Sum.inr (map K.subtype (q m)) * rename Sum.inl (monomial m 1), over_sum_closed fun m _ =>
    (over_preserved_by_rename (over_subfield_iff_liftable.2 ⟨_, rfl⟩) _).mul (over_preserved_by_rename (theta_series_lie_algebra.C.monomial_over_subfield K m) _), fun u => ?_⟩
  rw [← mul_eq_zero_iff_left (b := eval u P) (Finset.prod_ne_zero_iff.2 fun n (_ : n ∈ P.support) => index_three n), eval_as_sum_monomials u, Finset.mul_sum, map_sum,
    Finset.sum_congr rfl fun m h => ?_]
  rw [map_mul, eval_rename, eval_rename, eval_monomial_symmetric_algebra_coefficients, one_mul, ← mul_assoc, ← hq m h]; rfl
theorem homogeneous_vanishing_transfer_polynomial_evaluation_and_transfer_bounds {p q : A} (h : q ∈ matrix_quadratic_form_bounds.F.unit_avoidance_subset X (fun p => top_level_sigma_equals_base (φ p) (ψ p)) K p) (e : ψ q = ψ p) (z : top_level_sigma_equals_base (φ q) (ψ q) ≠ 0)
    {P : MvPolynomial κ ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (o : Over (pair_action_identity K (ψ p)) P) (w : eval (φ p) P = 0) : eval (φ q) P = 0 := by
  obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 z
  have c' := (theta_series_lie_algebra.C.algebraic_dependence_transfer_symmetric_algebra_coefficients h c).1
  obtain ⟨R, hr1_extra_arg, modular_e6⟩ := den (inv_ne_zero (right_ne_zero_of_mul c')) o
  have := theta_series_lie_algebra.C.algebraic_dependence_transfer_generalized h c (Sum.elim (·, j) (i, ·)) hr1_extra_arg (by
    rw [combined_vector_ratio_identity c', modular_e6, hom_preserves_smul hP, w, mul_zero])
  rwa [combined_vector_ratio_identity c, e, modular_e6, trivial_parameters hP ⟨_, inv_ne_zero (left_ne_zero_of_mul c), rfl⟩] at this
end automorphic_transfer_framework.M
