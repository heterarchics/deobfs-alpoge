import Proofs.teichmuller_witt_evaluation
import Proofs.polynomial_system_height
import Proofs.frobenius_valuation_ball
import Proofs.finsupp_weighted_map
import Proofs.frobenius_height_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_main.witt_vector_evaluation

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer (variable_index_type_height_function_properties polynomial_system_construction iterate_frobenius_comp_const iterate_frobenius_const_coeff_formula frobenius_eval_commute)

def witt_vector_eval_construction (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    witt_vector_family p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (computable_with_exp_bound K fun _ : variable_index_type_height_function_properties α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => teichm_ller_lift p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => n) K (l, q.2))
    (polynomial_system_construction (den q.2) (num q.2) e u a E mon q.1)

def sum_inl_pair_with_index {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → variable_index_type_height_function_properties α β μ × Fin d :=
  fun l => (.inl l, i)

theorem left_inclusion_injective {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (sum_inl_pair_with_index (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem mapped_poly_in_ideal_membership (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
             (rename (fun l => (l, q.2))
                 (map (iterate_frobenius_comp_const K m) (polynomial_system_construction (den q.2) (num q.2) e u a E mon q.1))) ∈
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K (m + 1) k (witt_vector_eval_construction p K (m + 1) den num e u a E mon) := by
  have he : (witt_vector_eval_construction p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (iterate_frobenius_comp_const K m) (polynomial_system_construction (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← iterate_frobenius_const_coeff_formula]
    exact frobenius_eval_commute m (fun l => (l, q.2)) _
  rw [← he]
  exact adelic_transcendence_setup.const_coeff_power_in_ideal m _ k q hk

theorem den_relation_in_ideal (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
             map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
               map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
                 (rename (fun l => sum_inl_pair_with_index (μ := μ) i (Sum.inl l)) (map (iterate_frobenius_comp_const K m) (den i))) ∈
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K (m + 1) k (witt_vector_eval_construction p K (m + 1) den num e u a E mon) := by
  simpa only [polynomial_system_construction, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, sum_inl_pair_with_index] using
    mapped_poly_in_ideal_membership den num e u a E mon m k hk (.inr (.inl false), i)

theorem ghost_component_relation_in_ideal (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
             map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
               map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K (m + 1) k (witt_vector_eval_construction p K (m + 1) den num e u a E mon) := by
  simpa only [polynomial_system_construction, map_sub, map_mul, map_pow, map_X, rename_X] using
    mapped_poly_in_ideal_membership den num e u a E mon m k hk (.inr (.inl true), i)

theorem ghost_component_relation_with_rename_in_ideal (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
             (map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                 map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
                   (rename (fun s => sum_inl_pair_with_index (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
               map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                 map_stab p (fun _ : variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
                          (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K (m + 1) k (witt_vector_eval_construction p K (m + 1) den num e u a E mon) := by
  simpa only [polynomial_system_construction, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, sum_inl_pair_with_index] using
    mapped_poly_in_ideal_membership den num e u a E mon m k hk (.inr (.inr (b, j)), i)

omit [CharP K p] in
private theorem wittpolymap_commutes_with_witt_polynomial {σ ι : Type} (n : ℕ) (e : σ → ι) (s : σ) :
    WittVector.map (number_field_height_closure.witt_poly_algebra_map p K n e).toRingHom (teichm_ller_lift p (fun _ : σ => n) K s) =
      teichm_ller_lift p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [teichm_ller_lift, number_field_height_closure.witt_poly_algebra_map, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [teichm_ller_lift, h]

omit [CharP K p] in
private theorem wittpolymap_commutes_with_eval2 {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (number_field_height_closure.witt_poly_algebra_map p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  · funext l
    exact wittpolymap_commutes_with_witt_polynomial n e (y l)

omit [CharP K p] in
theorem wittpolymap_on_den_num_equals_target (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (number_field_height_closure.witt_poly_algebra_map p K n (sum_inl_pair_with_index (μ := μ) i)).toRingHom
        (number_field_height_closure.witt_poly_element p K n (den i) (num i) l) =
      witt_vector_eval_construction p K n den num e u a E mon (.inl l, i) := by
  simp only [number_field_height_closure.witt_poly_element, witt_vector_eval_construction, number_field_height_closure.witt_eval_hom_number_field_height_closure, MvPolynomial.algebraMap_eq,
    coe_eval₂Hom, map_sub, map_mul, wittpolymap_commutes_with_eval2, wittpolymap_commutes_with_witt_polynomial, polynomial_system_construction, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def, sum_inl_pair_with_index]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem ideal_map_le_ideal (n k : ℕ) (h_intro_var_15 : number_field_height_closure.variable_inclusion_compat p K n) (i : Fin d) :
    (bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k (number_field_height_closure.witt_poly_element p K n (den i) (num i))).map
        (number_field_height_closure.witt_poly_algebra_map p K n (sum_inl_pair_with_index (μ := μ) i)).toLinearMap ≤
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k (witt_vector_eval_construction p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (h_intro_var_15 (sum_inl_pair_with_index i) (left_inclusion_injective i)).2.2.2.2
    (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i)) _ _ k
    (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l _ _ => by
      rw [wittpolymap_on_den_num_equals_target den num e u a E mon n i l]

omit [CharP K p] in
theorem wittpolymap_commutes_with_rename (n : ℕ) (h_intro_var_15 : number_field_height_closure.variable_inclusion_compat p K n) (i : Fin d) {γ : Type}
    (g : γ → α ⊕ β) (P : MvPolynomial γ K) :
    number_field_height_closure.witt_poly_algebra_map p K n (sum_inl_pair_with_index (μ := μ) i) (map_stab p _ K (rename g P)) =
      map_stab p _ K (rename (fun x => sum_inl_pair_with_index (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(h_intro_var_15 (sum_inl_pair_with_index i) (left_inclusion_injective i)).2.2.2.1, rename_rename]
  rfl

end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem ev_coeff_zero_pow_p_m (m : ℕ) {ι : Type} (x : witt_vector_family p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (map_stab p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (map_stab p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hX : map_stab p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
      rw [map_stab, aeval_X]
      simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.succ_pos m, Nat.add_sub_cancel]
      rfl
    rw [AlgHom.comp_apply, hX, map_pow, aeval_X, ev]
    exact congrArg (· ^ p ^ m) (aeval_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_zero_pow_p_m_eval_map (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (iterate_frobenius_comp_const K m) P) := by
  rw [← iterate_frobenius_const_coeff_formula, ← eval₂_id, eval₂_comp_left, eval_map]
  rfl

theorem homogeneous_poly_decomposition_witt_vector_eval_construction_group {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_nat_degree_bound : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_nat_degree_bound h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))

end values

end multivariate_polynomial_homogeneous.height_bound_main.witt_vector_evaluation
