import Proofs.homogeneous_poly_degree_bounds
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map witt_vector_map_rename_coeff witt_vector_rename_preserves_valuation_bound witt_vector_finsupp_map_domain_valuation)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private abbrev constant_two_function (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

private def alg_hom_rename_index (K : Type) [CommRing K] {d : ℕ} (i : Fin d) :
    computable_with_exp_bound K constant_two_weight →ₐ[K] computable_with_exp_bound K (constant_two_function d) :=
  rename (reindex_dependency_map (fun l : Fin 5 => (l, i)) (h_dep := constant_two_weight) (dep := constant_two_function d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

private theorem ball_monotone_inclusion {x y : ℝ} (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem one_in_filtered_module_at_zero : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

private theorem norm_set_submultiplicative (x y : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb

private theorem valuation_submodule_product (A B : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) :
    P * Q ∈ (A * B) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h
  exact mul_le_mul' le_rfl (norm_set_submultiplicative x y) h

private theorem submodule_ideal_mul_add (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) :
    P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (norm_set_submultiplicative x y) h

private theorem mem_valuation_mono (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P : computable_with_exp_bound K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mul_le_mul' le_rfl (ball_monotone_inclusion h) hP

private theorem product_in_valued_set {α : Type} (S : Finset α) (f : α → computable_with_exp_bound K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem valuation_scaling_root_height_bound_homogenization {c γ : ℝ} (hc : 0 ≤ c) {Q : computable_with_exp_bound K dep}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (fun l => c * ω l) (c * γ) := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have e : field_extension_degree p (fun l => c * ω l) a = c * field_extension_degree p ω a := by
    simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hQ a ha) hc

private theorem valuation_product_submodule_bound {α : Type} (M : Submodule K (computable_with_exp_bound K dep))
    (A : α → Submodule K (computable_with_exp_bound K dep)) (y : α → computable_with_exp_bound K dep) {a b c e β : ℝ} (one_le_exp_beta : e + a ≤ β)
    (h_norm_sq_2 : b ≤ β) (h_c_le_beta : c ≤ β) (hA : ∀ i, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b)
    (hc : ∀ i, y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * a) ⊔
      M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_in_filtered_module_at_zero
    · simpa using Submodule.mul_mem_mul (Submodule.one_le.mp le_rfl)
        (one_in_filtered_module_at_zero (p := p) (ω := ω) (dep := dep) (K := K))
  | insert j S hj ih =>
    obtain ⟨ih_result_3, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      ball_monotone_inclusion (by push_cast; linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hA j hx) (ih_result_3 hz)), ?_⟩
    obtain ⟨x1, hx1, C0prime_lower_bound, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨parameter_y_at_least_one, hy1, y2, hy2, h_eval_pair⟩ := Submodule.mem_sup.1 (hy j)
    have h_weight_membership_2 : x1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v boolean_component_weight => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ih_result_3 hu) boolean_component_weight) hx1
    have e1 : y j * (x1 + C0prime_lower_bound) = parameter_y_at_least_one * x1 + y2 * x1 + C0prime_lower_bound * y j := by rw [← h_eval_pair]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_valuation_mono _ (valuation_submodule_product _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_valuation_mono _ (submodule_ideal_mul_add M hy2 h_weight_membership_2)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left one_le_exp_beta hn])
    · exact mem_valuation_mono _ (submodule_ideal_mul_add M hx2 (hc j)) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

private theorem ev_rename_composition (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (z : witt_vector_family p ι S) :
    ev K h_dep (fun k => z (φ k)) = (ev K dep z).comp (rename (reindex_dependency_map φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_witt_X_is_coeff, ev_witt_X_is_coeff]
  rfl

private theorem rename_preserves_membership_root_height_bound_homogenization (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : computable_with_exp_bound K h_dep} (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K (fun k => ω (φ k)) γ) :
    rename (reindex_dependency_map φ h) Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ field_extension_degree p ω _
  rw [witt_vector_finsupp_map_domain_valuation]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem map_commutes_with_polynomial_eval {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial
    (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    pair_of_polynomials (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ
      (pair_of_polynomials G m0 q) := by
  fin_cases q
  · simp only [pair_of_polynomials, eval_rename_substitute_root_height_bound_homogenization, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [pair_of_polynomials]

private theorem witt_vector_map_comp_teichmuller (i : Fin d) :
    (WittVector.map (p := p) (alg_hom_rename_index K i : computable_with_exp_bound K constant_two_weight →+* computable_with_exp_bound K (constant_two_function d))).comp
      (WittVector.map (p := p) (C : K →+* computable_with_exp_bound K constant_two_weight)) =
      WittVector.map (p := p) (C : K →+* computable_with_exp_bound K (constant_two_function d)) := by
  ext x j
  simp [WittVector.map_coeff, alg_hom_rename_index]

variable {R : Type} [CommRing R]

private def eval_component_witt_poly (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    witt_vector_family p (Fin 2) (computable_with_exp_bound K constant_two_weight) :=
  fun q => eval₂ (WittVector.map C) (teichm_ller_lift p constant_two_weight K)
    (pair_of_polynomials (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

private def eval_combined_witt_poly (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    witt_vector_family p (Fin 2 × Fin d) (computable_with_exp_bound K (constant_two_function d)) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => teichm_ller_lift p (constant_two_function d) K (l, q.2))
    (pair_of_polynomials G m0 q.1)

private theorem map_component_eval_eq_combined (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    witt_vector_family.map (alg_hom_rename_index K i : computable_with_exp_bound K constant_two_weight →+* computable_with_exp_bound K (constant_two_function d))
      (eval_component_witt_poly σ G m0 i) = fun j => eval_combined_witt_poly σ G m0 (j, i) := by
  funext j
  simp only [witt_vector_family.map, eval_component_witt_poly, eval_combined_witt_poly]
  rw [map_commutes_with_polynomial_eval, eval₂_comp_left, eval₂_map, witt_vector_map_comp_teichmuller]
  congr 1
  funext l
  exact witt_vector_map_rename_coeff (φ := fun l : Fin 5 => (l, i)) (h_dep := constant_two_weight)
    (dep := constant_two_function d) (fun _ => rfl) l

omit [Fact p.Prime] in
private theorem ev_commutes_with_witt_map (w : witt_vector_family p (Fin 5 × Fin d) K) (i : Fin d) (P : computable_with_exp_bound K constant_two_weight) :
    ev K (constant_two_function d) w (alg_hom_rename_index K i P) = ev K constant_two_weight (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (ev_rename_composition (h_dep := constant_two_weight) (dep := constant_two_function d)
    (fun l : Fin 5 => (l, i)) (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
private theorem witt_map_preserves_norm_bound (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ}
    {Q : computable_with_exp_bound K constant_two_weight} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K (fun l => ω (l, i)) γ) :
    alg_hom_rename_index K i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_two_function d) K ω γ :=
  witt_vector_rename_preserves_valuation_bound (φ := fun l : Fin 5 => (l, i)) (h_dep := constant_two_weight) (dep := constant_two_function d)
    (fun _ => rfl) hQ

private theorem witt_map_of_variable (i : Fin d) (l : Fin 5) :
    alg_hom_rename_index K i (map_stab p constant_two_weight K (X l)) = map_stab p (constant_two_function d) K (X (l, i)) := by
  rw [map_stab, map_stab, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← witt_vector_map_rename_coeff (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (h_dep := constant_two_weight)
    (dep := constant_two_function d) (fun _ => rfl) l, WittVector.map_coeff]
  rfl

private theorem component_norm_le_combined_norm (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 k (eval_component_witt_poly σ G m0 i)).map (alg_hom_rename_index K i).toLinearMap ≤
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 k' (eval_combined_witt_poly σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (reindex_dependency_map (fun j : Fin 2 => (j, i)) (h_dep := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A, Submodule.mem_inf.2
      ⟨rename_preserves_membership_root_height_bound_homogenization (ω := 1) _ _ hA'.1,
        witt_vector_rename_preserves_valuation_bound (ω := 1) _ (ball_monotone_inclusion (by exact_mod_cast hk) hA'.2)⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_commute, map_component_eval_eq_combined]
  exact (DFunLike.congr_fun (ev_rename_composition (h_dep := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) (fun j : Fin 2 => (j, i)) (fun _ => rfl)
    (eval_combined_witt_poly σ G m0)) A).symm

private theorem span_membership_transfer_root_height_bound_homogenization (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (n k bound_upper_root_height_bounds_3 : ℕ) (hk : bound_upper_root_height_bounds_3 ≤ k) (i : Fin d)
    {P : computable_with_exp_bound K constant_two_weight}
    (hP : P ∈ (Submodule.span K {map_stab p constant_two_weight K (X 0) ^ (n + 1)} ⊔
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 bound_upper_root_height_bounds_3 (eval_component_witt_poly σ G m0 i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 bound_upper_root_height_bounds_3) :
    alg_hom_rename_index K i P ∈
      Submodule.span K {map_stab p (constant_two_function d) K (X (0, i)) ^ (n + 1)} *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_two_function d) K 1 bound_upper_root_height_bounds_3 ⊔
        bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 k (eval_combined_witt_poly σ G m0) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_two_function d) K 1 bound_upper_root_height_bounds_3 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {map_stab p constant_two_weight K (X 0) ^ (n + 1)} ⊔
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 bound_upper_root_height_bounds_3 (eval_component_witt_poly σ G m0 i) ≤
      (Submodule.span K {map_stab p (constant_two_function d) K (X (0, i)) ^ (n + 1)} ⊔
        bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 k (eval_combined_witt_poly σ G m0)).comap (alg_hom_rename_index K
            i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        AlgHom.toLinearMap_apply, map_pow, witt_map_of_variable]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (component_norm_le_combined_norm σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 := Submodule.mem_map_of_mem (f := (alg_hom_rename_index K i).toLinearMap) hP
  rw [Submodule.map_mul] at h2
  exact mul_le_mul' (Submodule.map_le_iff_le_comap.2 h1)
    (Submodule.map_le_iff_le_comap.2 fun v boolean_component_weight =>
      Submodule.mem_comap.2 (witt_map_preserves_norm_bound (ω := 1) i boolean_component_weight)) h2

end conj

theorem main_result_global_auxiliary_condition : global_auxiliary_condition := by
  intro a N d k p _ R _ σ G m0 z h_index_construction hτ hk hP
  classical
  choose P hP1 hP2 h_theta h_fourth_chosen using hP
  set bound_upper_root_height_bounds_3 := final_degree_threshold a N
  set n := expanded_degree_bound a N
  have build_W_prime_M_F_from_E : n + 1 ≤ bound_upper_root_height_bounds_3 := by simp only [bound_upper_root_height_bounds_3, n, final_degree_threshold]; omega
  have hdk : (d : ℝ) * bound_upper_root_height_bounds_3 ≤ k :=
    mod_cast (Nat.mul_le_mul_right bound_upper_root_height_bounds_3 (by omega : d ≤ 2 * d)).trans hk
  have h_lower_bound : (d : ℝ) * (2 * bound_upper_root_height_bounds_3) ≤ k := by
    exact_mod_cast (show d * (2 * bound_upper_root_height_bounds_3) ≤ k by rw [← mul_assoc, mul_comm d 2]; exact hk)
  refine ⟨∏ i, alg_hom_rename_index (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i), ?_, ?_⟩
  · have total_coeff_degree : ∏ i, alg_hom_rename_index (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_two_function d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
      ball_monotone_inclusion (by simpa using hdk) (product_in_valued_set _ _ (fun _ => (bound_upper_root_height_bounds_3 : ℝ))
        fun i _ => witt_map_preserves_norm_bound (ω := 1) i (hP1 i))
    have hwt : ∏ i, alg_hom_rename_index (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_two_function d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q => h_index_construction * weight_vector_root_height_bound_homogenization a q.1) (d * n * h_index_construction) := by
      refine ball_monotone_inclusion (le_of_eq ?_) (product_in_valued_set _ _ (fun _ => h_index_construction * (n : ℝ)) fun i _ =>
        witt_map_preserves_norm_bound (ω := fun q => h_index_construction * weight_vector_root_height_bound_homogenization a q.1) i
          (valuation_scaling_root_height_bound_homogenization hτ (hP2 i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : ∀ i : Fin d,
        Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (constant_two_function d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (0, i)) ^ (n + 1)} ≤
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_two_function d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((n + 1 : ℕ) : ℝ) := by
      intro i
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hx : map_stab p (constant_two_function d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (0, i)) ∈
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_two_function d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((1 : ℕ) : ℝ) :=
        witt_filtration_valuation_bound.weight_eq_subset_weight_le (algebra_map_homogeneous_degree_bound (fun _ => by norm_num) (isHomogeneous_X _ _))
      simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx (n + 1)
    have hy := fun i : Fin d => span_membership_transfer_root_height_bound_homogenization σ G m0 n k bound_upper_root_height_bounds_3
      ((Nat.le_mul_of_pos_left bound_upper_root_height_bounds_3 (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_theta i)
    have hβ : ((n + 1 : ℕ) : ℝ) + bound_upper_root_height_bounds_3 ≤ 2 * bound_upper_root_height_bounds_3 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ bound_upper_root_height_bounds_3 := by exact_mod_cast build_W_prime_M_F_from_E
      linarith
    have key := (valuation_product_submodule_bound _ _ _ hβ (by linarith) (by linarith) hA hy
      (fun i => witt_map_preserves_norm_bound (ω := 1) i (hP1 i)) Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
    have log_bound : ∏ i, alg_hom_rename_index (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i (P i) ∈
        (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {(∏ i : Fin d, map_stab p (constant_two_function d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (0, i))) ^
          (n + 1)} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k (eval_combined_witt_poly σ G m0)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_two_function d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
      refine SetLike.le_def.1 (sup_le ?_ ?_) key
      exacts [mul_le_mul' le_sup_left (ball_monotone_inclusion hdk), mul_le_mul' le_sup_right (ball_monotone_inclusion h_lower_bound)]
    simp only [bounded_height_framework.null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨total_coeff_degree, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ =>
      log_bound⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [ev_commutes_with_witt_map]; exact h_fourth_chosen i

end multivariate_polynomial_homogeneous.heights_valuations_kahler
