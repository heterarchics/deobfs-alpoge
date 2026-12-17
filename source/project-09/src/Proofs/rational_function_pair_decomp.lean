import Proofs.list_select_operations

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition

open MvPolynomial V.extended_scheme_height_properties Module

theorem list_map_sum_eq_finsum {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem range_map_prod_eq_finprod {M : Type} [CommMonoid M] (m : ℕ) (h : ℕ → M) :
    ((List.range m).map h).prod = ∏ k : Fin m, h k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

variable {c : certificate_type} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (boolean_component_weight : c.good_hypotheses N T η) (hT : ∀ i ∈ T, i < N)

include boolean_component_weight in
theorem second_component_nonempty : 0 < c.2.1.length := by
  by_contra h
  have h1 := boolean_component_weight.2.1
  rw [coeff_beyond_list_length_vanishes c N T η (by omega)] at h1
  exact zero_ne_one h1

variable (δ : Basis (Fin T.length) (intermediate_field_rational_function_pair_decomposition c N T η) (Derivation ℚ (intermediate_field_rational_function_pair_decomposition c N T η) (intermediate_field_rational_function_pair_decomposition c N T η)))
  (hδ : ∀ l a, δ l (eta_T_in_field boolean_component_weight hT a) = if l = a then 1 else 0)

include hδ in
theorem delta_kronecker (l : Fin T.length) (k : ℕ) : δ l (eta_T_extended boolean_component_weight hT k) = if k = l then 1 else 0 := by
  unfold eta_T_extended
  split_ifs with h1 h2 h2
  · rw [hδ]
    simp only [h2, ↓reduceIte]
  · rw [hδ]
    have h3 : ¬ (l : ℕ) = k := fun e => h2 e.symm
    simp [Fin.ext_iff, h3]
  · have := l.2
    omega
  · exact map_zero _

include hδ in
theorem via_delta (hL : eval_ring_homomorphism_properties) (l : Fin T.length) (j : ℕ) :
    pair_shift c N T η (δ l (generator_in_field c N T η j)) = c.ratio_mod_p N T η l j := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := boolean_component_weight.2.2.2.1 j hj
    set Q := c.2.2.1.getD j []
    have hQ : Q.val (cons_nat (generator_in_field c N T η j) (eta_T_extended boolean_component_weight hT)) = 0 :=
      sigma_map_injective c N T η ((polynomial_eval_commute boolean_component_weight hT _ _).trans (hs0.trans (map_zero _).symm))
    have kernel_nonzero : (Q.expand_by_count 0).val (cons_nat (generator_in_field c N T η j) (eta_T_extended boolean_component_weight hT)) ≠ 0 := fun e =>
      hs1 (by rw [← inclusion_generator, ← polynomial_eval_commute boolean_component_weight hT, e, map_zero])
    have h := derivation_chain_rule_poly_type hL (δ l) (cons_nat (generator_in_field c N T η j) (eta_T_extended boolean_component_weight hT)) (Finset.range (T.length + 1)) ?_ Q
    · rw [hQ, map_zero, Finset.sum_range_succ'] at h
      simp only [cons_succ_returns_tail, cons_zero_returns_head, delta_kronecker boolean_component_weight hT δ hδ, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, l.2, ↓reduceIte] at h
      have e : δ l (generator_in_field c N T η j) = 0 - (Q.expand_by_count (l + 1)).val (cons_nat (generator_in_field c N T η j) (eta_T_extended boolean_component_weight hT)) /
          (Q.expand_by_count 0).val (cons_nat (generator_in_field c N T η j) (eta_T_extended boolean_component_weight hT)) := by
        field_simp
        linear_combination (-1 : intermediate_field_rational_function_pair_decomposition c N T η) * h
      rw [e, map_sub, map_zero, map_div₀, polynomial_eval_commute, polynomial_eval_commute]
      rfl
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ k =>
        have hk : T.length ≤ k := by simp at hi; omega
        simp [eta_T_extended, not_lt.2 hk]
  · rw [generator_vanishes c N T η (not_lt.1 hj), map_zero, map_zero]
    have h3 : c.2.1.length ≤ j := not_lt.1 hj
    rw [← boolean_component_weight.2.2.1] at h3
    simp [certificate_type.ratio_mod_p, List.getElem?_eq_none h3]

include hδ in
theorem c_entry_as_matrix_det (hL : eval_ring_homomorphism_properties) {b : ℕ} (hb : b < c.2.1.length) (I : List ℕ) :
    c.reindexed_matrix_det N T η b I = pair_shift c N T η
      (Matrix.of fun a l : Fin T.length => δ l (generator_in_field c N T η (I.getD a 0) / generator_in_field c N T η b)).det := by
  rw [RingHom.map_det]
  unfold certificate_type.reindexed_matrix_det
  congr 1
  ext a l
  have corollary_Q : c.mv_polynomial_var_image N T η b ≠ 0 := (boolean_component_weight.2.2.2.1 b hb).1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Derivation.leibniz_div, smul_eq_mul,
    map_mul, map_sub, map_pow, map_inv₀, inclusion_generator, via_delta boolean_component_weight hT δ hδ hL]
  field_simp

include hδ in
theorem expansion_rational_function_pair_decomposition (hL : eval_ring_homomorphism_properties) {i : ℕ} (hi : i < T.length + 1) {b : ℕ} (hb : b < c.2.1.length) :
    rational_function_eval_rational_function_pair_decomposition c N T η i = ∑ a : Fin ((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2.length,
      (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : intermediate_field_rational_function_pair_decomposition c N T η) + 1)⁻¹ *
        (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => generator_in_field c N T η j / generator_in_field c N T η b) *
      ∏ k : Fin c.2.2.2.1, (Matrix.of fun a' l : Fin T.length => δ l (generator_in_field c N T η
        (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD a' 0) / generator_in_field c N T η b)).det := by
  apply sigma_map_injective c N T η
  have h7 := boolean_component_weight.2.2.2.2.2.2 i hi b hb
  simp only at h7
  have kernel_nonzero : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hf := (eq_inv_mul_iff_mul_eq₀ kernel_nonzero).2 h7
  have log_height_division_bound : pair_shift c N T η ∘ (fun j => generator_in_field c N T η j / generator_in_field c N T η b) =
      fun j => c.mv_polynomial_var_image N T η j / c.mv_polynomial_var_image N T η b := by
    funext j
    simp [map_div₀]
  rw [rational_function_eval_target, hf, map_sum, list_map_sum_eq_finsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [range_map_prod_eq_finprod, map_mul, map_mul, map_inv₀, map_add, map_natCast, map_one, map_prod, ring_hom_commutes_with_poly_eval_alt, log_height_division_bound]
  simp only [c_entry_as_matrix_det boolean_component_weight hT δ hδ hL hb, mul_assoc]

include boolean_component_weight hT in
theorem algebraic_independence_ratios (hL : eval_ring_homomorphism_properties) (hg : good_hypothesis T η) :
    AlgebraicIndependent ℚ fun i : Fin T.length => rational_function_eval_rational_function_pair_decomposition c N T η (i + 1) / rational_function_eval_rational_function_pair_decomposition c N T η 0 := by
  set ρ := fun i : Fin T.length => rational_function_eval_rational_function_pair_decomposition c N T η (i + 1) / rational_function_eval_rational_function_pair_decomposition c N T η 0
  set S := Algebra.adjoin ℚ (Set.range ρ)
  have hb := is_transcendence_basis_rational_function_pair_decomposition boolean_component_weight hT hL hg
  have ht : ∀ l, IsAlgebraic S (eta_T_in_field boolean_component_weight hT l) := by
    intro l
    obtain ⟨hs0, hs1⟩ := boolean_component_weight.2.2.2.2.2.1 l l.2
    let y : ℕ → intermediate_field_rational_function_pair_decomposition c N T η := indicator_fin2 (List.range T.length) fun i => rational_function_eval_rational_function_pair_decomposition c N T η (i + 1) / rational_function_eval_rational_function_pair_decomposition c N T η 0
    have hy : pair_shift c N T η ∘ y =
        indicator_fin2 (List.range T.length) fun i => c.submodule_x N T η (i + 1) / c.submodule_x N T η 0 := by
      rw [select_map_commute _ (map_zero _)]
      congr 1
      funext i
      simp [map_div₀, rational_function_eval_target]
    have ha : pair_shift c N T η (eta_T_in_field boolean_component_weight hT l) = indicator_fin2 T η l := by
      rw [list_lookup_in_range _ _ l.2]
      rfl
    have complex_sign_to_zmod2 : ∀ p : signed_nat_list, pair_shift c N T η (p.val (cons_nat (eta_T_in_field boolean_component_weight hT l) y)) = p.val (cons_nat (indicator_fin2 T η l)
        (indicator_fin2 (List.range T.length) fun i => c.submodule_x N T η (i + 1) / c.submodule_x N T η 0)) := by
      intro p
      rw [ring_hom_commutes_with_poly_eval_alt, prepend_map_commute, hy, ha]
    refine algebraic_from_vanishing_polynomial hL S (c.2.2.2.2.2.1.getD l []) _ y (fun i => ?_) ?_ ?_
    · simp only [y, range_eq_ite]
      split_ifs with h
      · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
      · exact zero_mem _
    · exact sigma_map_injective c N T η ((complex_sign_to_zmod2 _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← complex_sign_to_zmod2, h, map_zero]
  have halg : Algebra.IsAlgebraic S (intermediate_field_rational_function_pair_decomposition c N T η) :=
    ⟨fun x => (hb.isAlgebraic.isAlgebraic x).adjoin_of_forall_isAlgebraic fun z hz => by
      obtain ⟨l, rfl⟩ := hz.1
      exact ht l⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) ρ
    hb.cardinalMk_eq_trdeg.le).1

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition
