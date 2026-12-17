import Proofs.fiber_degree_bound_chain_3
import Proofs.matrix_sieve_amalgamation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace coefficient_support_property

theorem sum_elim_injective_of_ne {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section valuation_pullback_relations

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_ite_eq_single {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ kernel_nonzero
    have h : top β' ≠ top β := fun h => kernel_nonzero (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem eq_on_support (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : witt_vector_over_Zp p)
    (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrix_sum_elim_construction top bot t w α = single_swap_matrix_update (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrix_sum_elim_construction, single_swap_matrix_update, sum_ite_eq_single hinj β]
    simp
  · simp [matrix_sum_elim_construction, single_swap_matrix_update, hsep]

theorem shift_on_support (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : witt_vector_over_Zp p)
    (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    single_swap_matrix_update (top β) (bot β) (t' - u) (matrix_sum_elim_construction top bot u w) α = single_swap_matrix_update (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrix_sum_elim_construction, single_swap_matrix_update, sum_ite_eq_single hinj β]
    simp [hsep]
    ring
  · simp [matrix_sum_elim_construction, single_swap_matrix_update, hsep]

theorem shift_off_support (β : B) (t' u : witt_vector_over_Zp p) (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    single_swap_matrix_update (top β) (bot β) (t' - u) (matrix_sum_elim_construction top bot u w) α = matrix_sum_elim_construction top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [single_swap_matrix_update, matrix_sum_elim_construction, h]

end valuation_pullback_relations

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → saturation_set → ZMod (p ^ n)}

theorem xi_agree_on_S (hr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (witt_vector_over_Zp p)} (hM : matrix_factorization_of_submodule M) (hM' : matrix_factorization_of_submodule M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a one_point_weighted_sum_probabilistic_independence_bounds hM hs, hr.sub Z M' (Function.Embedding.subtype S) a one_point_weighted_sum_probabilistic_independence_bounds hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

theorem xi_orthogonal_on_complement [DecidableEq σ] (hr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (witt_vector_over_Zp p)} (hM : matrix_factorization_of_submodule M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : fin_sum_inclusion (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b one_point_weighted_sum_probabilistic_independence_bounds hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [measure_minkowski_constructions.inner_product_of_Z_up, hxy]
  · simp [hb y hy]

theorem xi_pairing_eq_norm_sq [DecidableEq σ] (hr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (witt_vector_over_Zp p)} (hM : matrix_factorization_of_submodule M) (hM' : matrix_factorization_of_submodule M') {a e : σ × Fin n → ℝ≥0}
    (h_remainder_9 : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) :
    fin_sum_inclusion (ξ Z M a) (ξ Z M e) = p_adic_norm_formula (ξ Z M' e) ^ 2 := by
  have hsq : p_adic_norm_formula (ξ Z M' e) ^ 2 = fin_sum_inclusion (ξ Z M' e) (ξ Z M' e) := by simp [normed_smul_metric_space.fin_sum_inclusion]
  rw [hsq, hr.gram Z M a e one_point_weighted_sum_probabilistic_independence_bounds hM, hr.gram Z M' e e one_point_weighted_sum_probabilistic_independence_bounds hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [h_remainder_9 x (hxy ▸ hy)]
    · simp [measure_minkowski_constructions.inner_product_of_Z_up, hxy]
  · simp [he y hy]

end coefficient_support_property

open Classical in
theorem instance_fiber_degree_bound_chain_2 : coefficient_support_property := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c one_point_weighted_sum_probabilistic_independence_bounds hw hinj hP
  obtain ⟨B₀, effective_transfer_property_holds, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, matrix_factorization_of_submodule (matrix_sum_elim_construction top bot t w) := fun t => sieve_bilinear_intersection_axioms.amalgamation_step.matrix_construction_preserves_property hinj t hw
  have swap_preserves_fiber : ∀ (t : witt_vector_over_Zp p) {M : Matrix σ A (witt_vector_over_Zp p)}, matrix_factorization_of_submodule M → matrix_factorization_of_submodule (single_swap_matrix_update (top β) (bot β) t M) :=
    fun t _ hM => sieve_bilinear_intersection_axioms.amalgamation_step.matrix_construction_preserves_property (coefficient_support_property.sum_elim_injective_of_ne (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := indicator_on_two_labels (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have h_remainder_9 : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have h_swap_eq_sum : ∀ t, ξ Z (matrix_sum_elim_construction top bot t w) e = ξ Z (single_swap_matrix_update (top β) (bot β) t w) e := fun t =>
    coefficient_support_property.xi_agree_on_S hr one_point_weighted_sum_probabilistic_independence_bounds S (hframe t) (swap_preserves_fiber t hw) (coefficient_support_property.eq_on_support hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 effective_transfer_property_holds h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (h_swap_eq_sum s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra h_teichmuller_zero
    exact ht ((hB t h_teichmuller_zero _ (WittVector.teichmuller_coeff_zero p t)).1.trans (h_swap_eq_sum _).symm)
  have eigenvalue_equation_for_P_e : c.digit_weighted_with_piecewise_gamma ≤ top_bot_entropy_difference κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold top_bot_entropy_difference
    rw [Finset.sum_eq_single β]
    · intro β' _ kernel_nonzero
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact kernel_nonzero (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact kernel_nonzero (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [measure_minkowski_constructions.lift_sum_formula, h1, h2]
    · simp
  have boolean_component_weight : ∀ v, fin_sum_inclusion (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) e) ≤
      c.derivation_image (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) := by
    intro v
    set u : witt_vector_over_Zp p := (N v : witt_vector_over_Zp p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [h_remainder_9 x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have existence_special_eigenvector : embed_zmod_to_algebraic_closure (N v : ZMod p) = ((u.coeff 0 : probabilistic_independence_bounds.positive_valuation_set p) : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) := by
      simp only [embed_zmod_to_algebraic_closure, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 effective_transfer_property_holds h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : p_adic_norm_formula (ξ Z w e) ^ 2 ≤ c.derivation_image (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z (matrix_sum_elim_construction top bot u w) e) := by
      rw [existence_special_eigenvector, h_swap_eq_sum]
      exact (hB _ huB u rfl).2
    have hcst : fin_sum_inclusion (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (probabilistic_independence_bounds.positive_valuation_set p) p) (ξ Z (matrix_sum_elim_construction top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.projection_tendsto _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : probabilistic_independence_bounds.positive_valuation_set p => (t : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra h_teichmuller_zero
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : matrix_factorization_of_submodule (single_swap_matrix_update (top β) (bot β) (t' - u) (matrix_sum_elim_construction top bot u w)) := swap_preserves_fiber _ (hframe u)
        have h1 := coefficient_support_property.xi_agree_on_S hr one_point_weighted_sum_probabilistic_independence_bounds (fun α => ¬ S α) hw' (hframe u)
          (coefficient_support_property.shift_off_support β t' u w) hr0
        have h2 := coefficient_support_property.xi_agree_on_S hr one_point_weighted_sum_probabilistic_independence_bounds S hw' (swap_preserves_fiber t' hw)
          (coefficient_support_property.shift_on_support hinj β t' u w) he0
        beta_reduce
        rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_projection_identity, (hB t h_teichmuller_zero t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (coefficient_support_property.xi_orthogonal_on_complement hr one_point_weighted_sum_probabilistic_independence_bounds S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (matrix_sum_elim_construction top bot u w) a = ξ Z (matrix_sum_elim_construction top bot u w) e ⊞₂ ξ Z (matrix_sum_elim_construction top bot u w) r := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r one_point_weighted_sum_probabilistic_independence_bounds (hframe u)
    have height_product_bound_height_invariance_and_dependence := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.height_subadditivity_limit c (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z (matrix_sum_elim_construction top bot u w) e) (ξ Z (matrix_sum_elim_construction top bot u w) r)
    rw [hcst, ← hza] at height_product_bound_height_invariance_and_dependence
    rw [coefficient_support_property.xi_pairing_eq_norm_sq hr one_point_weighted_sum_probabilistic_independence_bounds S (hframe u) hw h_remainder_9 he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => boolean_component_weight v
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
