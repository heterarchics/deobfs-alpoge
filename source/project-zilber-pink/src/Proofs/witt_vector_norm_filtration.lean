import Proofs.root_height_bounds_2
import Proofs.witt_vector_rename_weight

noncomputable section
namespace bounded_height_framework.D
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map witt_vector_map_rename_compat rename_preserves_weighted_degree ghost_map_domain_rename)
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)

abbrev constant_level_map (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

def witt_vector_restriction_alg_hom (K : Type) [CommRing K] {d : ℕ} (i : Fin d) : main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d) :=
  rename (reindex_dependency_map (fun l : Fin 5 => (l, i)) (h_dep := uniform_degree_two) (dep := constant_level_map d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem norm_set_monotone_membership {x y : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem valuation_set_monotone_valuation_set_filtration_properties {x y : ℝ} (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := fun _ hQ => norm_set_monotone_membership hQ h

theorem one_in_filtered_module_at_zero : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using mem_set_mul_pow_grade (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

theorem norm_set_submultiplicative (x y : ℝ) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mem_set_mul_add_grade ha hb

theorem submodule_product_monotone_valuation_set_filtration_properties {M M' N N' : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem product_in_module_valuation (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {x y : ℝ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (norm_set_submultiplicative x y) h1

theorem product_in_module_valuation_symm (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {x y : ℝ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact product_in_module_valuation M hQ hP

theorem product_two_module_valuations (A B : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {x y : ℝ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hP : P ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ (A * B) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * (B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (norm_set_submultiplicative x y) h1

theorem mixed_submodule_monotone (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {x y : ℝ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x)
    (h : x ≤ y) : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  submodule_product_monotone_valuation_set_filtration_properties le_rfl (valuation_set_monotone_valuation_set_filtration_properties h) hP

theorem finset_prod_valuation {α : Type} (S : Finset α) (f : α → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mem_set_mul_add_grade (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_set_scaling {c γ : ℝ} (hc : 0 ≤ c) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (fun l => c * ω l) (c * γ) := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := mem_closed_sublevel_iff.1 hQ a ha
  have e : degree_2 p (fun l => c * ω l) a = c * degree_2 p ω a := by
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem product_norm_set_bound {α : Type} [DecidableEq α] (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (A : α → Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep))
    (y : α → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) {a b c e β : ℝ} (one_le_exp_beta : e + a ≤ β) (h_norm_sq : b ≤ β) (h_c_le_beta : c ≤ β)
    (hA : ∀ i, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b) (hc : ∀ i, y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * a) ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_in_filtered_module_at_zero
    · have h1 : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ (1 : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_in_filtered_module_at_zero (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ih_result_4, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => norm_set_monotone_membership (mem_set_mul_add_grade (hA j hx) (ih_result_4 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, c0_prime_bound, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨one_le_y_x, hy1, y2, hy2, h_eval_pair⟩ := Submodule.mem_sup.1 (hy j)
    have h_weight_membership : x1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v boolean_component_weight => mem_set_mul_add_grade (ih_result_4 hu) boolean_component_weight) hx1
    have e1 : y j * (x1 + c0_prime_bound) = one_le_y_x * x1 + y2 * x1 + y j * c0_prime_bound := by rw [← h_eval_pair]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mixed_submodule_monotone _ (product_two_module_valuations _ _ hy1 hx1) (by push_cast; linarith)
    · exact mixed_submodule_monotone _ (product_in_module_valuation M hy2 h_weight_membership)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left one_le_exp_beta hn])
    · exact mixed_submodule_monotone _ (product_in_module_valuation_symm M (hc j) hx2) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

theorem eval_rename_comp (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (z : triplet_structure p ι S) :
    ev K h_dep (fun k => z (φ k)) = (ev K dep z).comp (rename (reindex_dependency_map φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_coeff, ev_coeff]
  rfl

theorem rename_preserves_membership_weight_bound_inductive_estimates (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep}
    (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K (fun k => ω (φ k)) γ) : rename (reindex_dependency_map φ h) Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ degree_2 p ω _
  rw [ghost_map_domain_rename]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem coefficient_map_commutes {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    t_pow_r_eq (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (t_pow_r_eq G m0 q) := by
  fin_cases q
  · simp only [t_pow_r_eq, extend_index_to_fin7, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [t_pow_r_eq]

theorem witt_map_restriction_comp_C (i : Fin d) :
    (WittVector.map (p := p) (witt_vector_restriction_alg_hom K i : main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d))).comp
      (WittVector.map (p := p) (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two)) = WittVector.map (p := p) (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d)) := by
  ext x j
  simp [WittVector.map_coeff, witt_vector_restriction_alg_hom]

variable {R : Type} [CommRing R]

def per_component_poly_eval (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (teichm_ller_lift p uniform_degree_two K) (t_pow_r_eq (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

def combined_poly_eval (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    triplet_structure p (Fin 2 × Fin d) (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => teichm_ller_lift p (constant_level_map d) K (l, q.2)) (t_pow_r_eq G m0 q.1)

theorem map_per_component_eq_combined (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) :
    triplet_structure.map (witt_vector_restriction_alg_hom K i : main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d)) (per_component_poly_eval σ G m0 i) = fun j => combined_poly_eval σ G m0 (j, i) := by
  funext j
  simp only [triplet_structure.map, per_component_poly_eval, combined_poly_eval]
  rw [coefficient_map_commutes, eval₂_comp_left, eval₂_map, witt_map_restriction_comp_C]
  congr 1
  funext l
  exact witt_vector_map_rename_compat (φ := fun l : Fin 5 => (l, i)) (h_dep := uniform_degree_two) (dep := constant_level_map d) (fun _ => rfl) l

omit [Fact p.Prime] in
theorem ev_restriction_commutes (w : triplet_structure p (Fin 5 × Fin d) K) (i : Fin d) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two) :
    ev K (constant_level_map d) w (witt_vector_restriction_alg_hom K i P) = ev K uniform_degree_two (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (eval_rename_comp (h_dep := uniform_degree_two) (dep := constant_level_map d) (fun l : Fin 5 => (l, i))
    (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
theorem norm_set_restriction_preservation (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K (fun l => ω (l, i)) γ) : witt_vector_restriction_alg_hom K i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) K ω γ :=
  rename_preserves_weighted_degree (φ := fun l : Fin 5 => (l, i)) (h_dep := uniform_degree_two) (dep := constant_level_map d) (fun _ => rfl) hQ

theorem witt_map_index_commute (i : Fin d) (l : Fin 5) :
    witt_vector_restriction_alg_hom K i (conjugate_tau p uniform_degree_two K (X l)) = conjugate_tau p (constant_level_map d) K (X (l, i)) := by
  rw [conjugate_tau, conjugate_tau, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← witt_vector_map_rename_compat (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (h_dep := uniform_degree_two) (dep := constant_level_map d)
    (fun _ => rfl) l, WittVector.map_coeff]
  rfl

theorem witt_truncation_ideal_monotone (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (evaluation_submodule_bounded_height_framework p K 2 k (per_component_poly_eval σ G m0 i)).map (witt_vector_restriction_alg_hom K i).toLinearMap ≤ evaluation_submodule_bounded_height_framework p K 2 k' (combined_poly_eval σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (reindex_dependency_map (fun j : Fin 2 => (j, i)) (h_dep := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_preserves_membership_weight_bound_inductive_estimates (ω := 1) _ _ hA'.1, rename_preserves_weighted_degree (ω := 1) _ (norm_set_monotone_membership hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, map_per_component_eq_combined]
  exact (DFunLike.congr_fun (eval_rename_comp (h_dep := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (combined_poly_eval σ G m0)) A).symm

theorem witt_submodule_membership_transfer (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R)
    (n k bound_upper_root_height_bounds_3 : ℕ) (hk : bound_upper_root_height_bounds_3 ≤ k) (i : Fin d) {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two}
    (hP : P ∈ (Submodule.span K {conjugate_tau p uniform_degree_two K (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 bound_upper_root_height_bounds_3 (per_component_poly_eval σ G m0 i)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 bound_upper_root_height_bounds_3) :
    witt_vector_restriction_alg_hom K i P ∈ Submodule.span K {conjugate_tau p (constant_level_map d) K (X (0, i)) ^ (n + 1)} * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) K 1 bound_upper_root_height_bounds_3 ⊔
      evaluation_submodule_bounded_height_framework p K 2 k (combined_poly_eval σ G m0) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) K 1 bound_upper_root_height_bounds_3 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {conjugate_tau p uniform_degree_two K (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 bound_upper_root_height_bounds_3 (per_component_poly_eval σ G m0 i) ≤
      (Submodule.span K {conjugate_tau p (constant_level_map d) K (X (0, i)) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 k (combined_poly_eval σ G m0)).comap
        (witt_vector_restriction_alg_hom K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, witt_map_index_commute]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (witt_truncation_ideal_monotone σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {conjugate_tau p uniform_degree_two K (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 bound_upper_root_height_bounds_3 (per_component_poly_eval σ G m0 i)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 bound_upper_root_height_bounds_3 ≤ ((Submodule.span K {conjugate_tau p (constant_level_map d) K (X (0, i)) ^ (n + 1)} ⊔
        evaluation_submodule_bounded_height_framework p K 2 k (combined_poly_eval σ G m0)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) K 1 bound_upper_root_height_bounds_3).comap (witt_vector_restriction_alg_hom K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v boolean_component_weight => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (norm_set_restriction_preservation (ω := 1) i boolean_component_weight)
  exact h2 hP

end conj

theorem multi_ring_hom_criterion_proof : multi_ring_hom_criterion := by
  intro a N d k p _ R _ σ G m0 z h_index_construction hτ hk hP
  classical
  choose P hP1 hP2 h_theta_2 h_fourth_chosen using hP
  have build_W_prime_M_F_from_E : d_scaler_nonzero a N + 1 ≤ bound_upper_root_height_bounds_3 a N := by unfold bound_upper_root_height_bounds_3; omega
  have h_root_height_bound : (d : ℝ) * bound_upper_root_height_bounds_3 a N ≤ k := by
    have : d * bound_upper_root_height_bounds_3 a N ≤ k := (Nat.mul_le_mul_right (bound_upper_root_height_bounds_3 a N) (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have d_bound_le_k : (d : ℝ) * (2 * bound_upper_root_height_bounds_3 a N) ≤ k := by
    have : d * (2 * bound_upper_root_height_bounds_3 a N) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, witt_vector_restriction_alg_hom (positive_valuation_set p) i (P i), ?_, ?_⟩
  · have total_coeff_degree : ∏ i, witt_vector_restriction_alg_hom (positive_valuation_set p) i (P i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (positive_valuation_set p) 1 k := by
      refine norm_set_monotone_membership (finset_prod_valuation _ _ (fun _ => (bound_upper_root_height_bounds_3 a N : ℝ)) fun i _ => norm_set_restriction_preservation (ω := 1) i (hP1 i)) ?_
      simpa using h_root_height_bound
    have hwt : ∏ i, witt_vector_restriction_alg_hom (positive_valuation_set p) i (P i) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (positive_valuation_set p) (fun q => h_index_construction * wt a q.1) (d * d_scaler_nonzero a N * h_index_construction) := by
      refine norm_set_monotone_membership (finset_prod_valuation _ _ (fun _ => h_index_construction * (d_scaler_nonzero a N : ℝ)) fun i _ =>
        norm_set_restriction_preservation (ω := fun q => h_index_construction * wt a q.1) i (norm_set_scaling hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have log_bound_2 : ∏ i, witt_vector_restriction_alg_hom (positive_valuation_set p) i (P i) ∈
        (Submodule.span (positive_valuation_set p) {(∏ i : Fin d, conjugate_tau p (constant_level_map d) (positive_valuation_set p) (X (0, i))) ^ (d_scaler_nonzero a N + 1)} ⊔
          evaluation_submodule_bounded_height_framework p (positive_valuation_set p) 2 k (combined_poly_eval σ G m0)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (positive_valuation_set p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (positive_valuation_set p) {conjugate_tau p (constant_level_map d) (positive_valuation_set p) (X (0, i)) ^ (d_scaler_nonzero a N + 1)} ≤
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (positive_valuation_set p) 1 ((d_scaler_nonzero a N + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : conjugate_tau p (constant_level_map d) (positive_valuation_set p) (X (0, i)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (positive_valuation_set p) 1 ((1 : ℕ) : ℝ) :=
          witt_filtration_valuation_bound.subset_inclusion (frobenius_preserves_homogeneity (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using mem_set_mul_pow_grade hx (d_scaler_nonzero a N + 1)
      have hy := fun i : Fin d => witt_submodule_membership_transfer σ G m0 (d_scaler_nonzero a N) k (bound_upper_root_height_bounds_3 a N)
        ((Nat.le_mul_of_pos_left (bound_upper_root_height_bounds_3 a N) (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_theta_2 i)
      have hc : ∀ i : Fin d, witt_vector_restriction_alg_hom (positive_valuation_set p) i (P i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d) (positive_valuation_set p) 1 (bound_upper_root_height_bounds_3 a N : ℝ) :=
        fun i => norm_set_restriction_preservation (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ bound_upper_root_height_bounds_3 a N := Nat.cast_nonneg _
      have one_le_exp_beta : ((d_scaler_nonzero a N + 1 : ℕ) : ℝ) + bound_upper_root_height_bounds_3 a N ≤ 2 * bound_upper_root_height_bounds_3 a N := by
        have : ((d_scaler_nonzero a N + 1 : ℕ) : ℝ) ≤ bound_upper_root_height_bounds_3 a N := by exact_mod_cast build_W_prime_M_F_from_E
        linarith
      have key := (product_norm_set_bound _ _ _ one_le_exp_beta (by linarith : (bound_upper_root_height_bounds_3 a N : ℝ) ≤ 2 * bound_upper_root_height_bounds_3 a N)
        (by linarith : (bound_upper_root_height_bounds_3 a N : ℝ) ≤ 2 * bound_upper_root_height_bounds_3 a N) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v boolean_component_weight => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (valuation_set_monotone_valuation_set_filtration_properties h_root_height_bound boolean_component_weight))
        (Submodule.mul_le.2 fun u hu v boolean_component_weight => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (valuation_set_monotone_valuation_set_filtration_properties d_bound_le_k boolean_component_weight))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨total_coeff_degree, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => log_bound_2⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [ev_restriction_commutes]; exact h_fourth_chosen i

end bounded_height_framework.D
