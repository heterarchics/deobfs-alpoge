module
public import Proofs.diophantine_approx_bounds_6
public import Proofs.witt_weighted_homogeneous

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def witt_vector_rename_option_fin3 (n : ℕ) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (Fin 3) => n) :=
  rename fun v => (⟨(some (Fin.castSucc v.1.1), v.1.2), v.2⟩ : tree_node_tree_pullback_submodule (fun _ : Option (Fin 3) => n))

def witt_vector_frobenius_minus_teichmuller (n : ℕ) : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (Fin 3) => n)) :=
  teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (some 2) - teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) none

def weighted_degree_assignment (R d : ℕ) : index_type_a_diophantine_approximation_bounds_3 R → ℕ := fun l => if l = Sum.inl 2 then d else 1

def indicator_option_fin3 : Option (Fin 3) → ℕ := fun l => if l = some 2 ∨ l = none then 1 else 0

theorem coeff_of_monomial_basis {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ} (h : j < dep l) :
    (teichm_ller_lift p dep K l).coeff j = X (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule dep) := by
  rw [teichm_ller_lift, WittVector.coeff_mk, dif_pos h]
  rfl

theorem teichmuller_coeff_above_dep {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ}
    (h : ¬ j < dep l) : (teichm_ller_lift p dep K l).coeff j = 0 := by
  simp [teichm_ller_lift, h]

theorem ghost_component_membership {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) :
    (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω (ω v.1.1 * monomial_weight p v) := by
  rw [mem_valuation_set_iff_val_eq]
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [field_extension_degree, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem monomial_weight_preservation {ι ι' : Type} {dep : ι → ℕ} {h_dep : ι' → ℕ} {K : Type} [Field K]
    (φ : computable_with_exp_bound K dep →ₐ[K] computable_with_exp_bound K h_dep) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : tree_node_tree_pullback_submodule dep, φ (X v) ∈ weight_eq_submodule p h_dep K ω' (ω v.1.1 * monomial_weight p v)) (a : grid_index_type dep) (c : K) :
    φ (monomial a c) ∈ weight_eq_submodule p h_dep K ω' (field_extension_degree p ω a) := by
  classical
  have hC : φ (C c) ∈ weight_eq_submodule p h_dep K ω' 0 := by
    have e : φ (C c) = C c := by simpa [algebraMap_eq] using φ.commutes c
    rw [e, mem_valuation_set_iff_val_eq]
    intro b hb
    rw [mem_support_iff, coeff_C] at hb
    split_ifs at hb with h0
    · subst h0
      simp [field_extension_degree]
    · exact absurd rfl hb
  have h1 : (1 : computable_with_exp_bound K h_dep) ∈ weight_eq_submodule p h_dep K ω' 0 := by
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_4 (Submodule.zero_mem _ : (0 : computable_with_exp_bound K h_dep) ∈ weight_eq_submodule p h_dep K ω' 0) 0
  have key : ∀ s : Finset (tree_node_tree_pullback_submodule dep), (∏ v ∈ s, φ (X v ^ a v)) ∈
      weight_eq_submodule p h_dep K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * monomial_weight p v)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h1
    · intro v s boolean_component_weight ih
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 (by rw [map_pow]; exact pow_mem_valuation_set_graded_ideal_witt_constructions_4 (h v) _) ih
  have total_coeff_degree : field_extension_degree p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
    simp [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, total_coeff_degree, ← zero_add (∑ v ∈ a.support, _)]
  exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 hC (key _)

theorem algebra_hom_weight_preservation {ι ι' : Type} {dep : ι → ℕ} {h_dep : ι' → ℕ} {K : Type} [Field K]
    (φ : computable_with_exp_bound K dep →ₐ[K] computable_with_exp_bound K h_dep) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : tree_node_tree_pullback_submodule dep, φ (X v) ∈ weight_eq_submodule p h_dep K ω' (ω v.1.1 * monomial_weight p v)) {Q : computable_with_exp_bound K dep} {γ : ℝ}
    (hQ : Q ∈ weight_eq_submodule p dep K ω γ) : φ Q ∈ weight_eq_submodule p h_dep K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mem_valuation_set_iff_val_eq.1 hQ a ha]
  exact monomial_weight_preservation p φ h a _

end


section
variable (p : ℕ) [Fact p.Prime]

theorem rename_eq_aeval_diophantine_approximation_bounds_3 {σ τ : Type} (f : σ → τ) (G : MvPolynomial σ ℤ) :
    rename f G = aeval (fun i => (X (f i) : MvPolynomial τ ℤ)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

theorem homogeneous_weighted_homogeneous (R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d) :
    IsWeightedHomogeneous (weighted_degree_assignment R d) (constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inl 0)) d := by
  simp only [constraint_polynomials_diophantine_approximation_bounds_3, Sum.elim_inl, Matrix.cons_val_zero]
  refine IsWeightedHomogeneous.sub ?_ ?_
  · simpa [weighted_degree_assignment] using isWeightedHomogeneous_X ℤ (weighted_degree_assignment R d) (Sum.inl 2 : index_type_a_diophantine_approximation_bounds_3 R)
  · rw [rename_eq_aeval_diophantine_approximation_bounds_3]
    refine witt_vector_weighted_homogeneity.aeval_preserves_weighted_homogeneity_graded_kernel_cone hF fun i => ?_
    have hi : embed_fin2 R i ≠ Sum.inl 2 := by fin_cases i <;> simp [embed_fin2, Fin.ext_iff]
    simpa [weighted_degree_assignment, hi] using isWeightedHomogeneous_X ℤ (weighted_degree_assignment R d) (embed_fin2 R i)

theorem witt_vector_weighted_membership (n R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d)
    (v : tree_node_tree_pullback_submodule (fun _ : Option (Fin 3) => n)) :
    lift_homogeneous_polynomial_map p n R F (X v) ∈ weight_eq_submodule p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (weighted_degree_assignment R d l : ℝ))
      (degree_weight_function_diophantine_approximation_bounds_3 d v.1.1 * monomial_weight p v) := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  cases l with
  | none =>
    have h := weighted_homogeneous_coefficient_bound_diophantine_approximation_bounds_3_2 p (index_type_a_diophantine_approximation_bounds_3 R) (weighted_degree_assignment R d) n d j (constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inl 0))
      (homogeneous_weighted_homogeneous R d F hF) hj
    have e : degree_weight_function_diophantine_approximation_bounds_3 d (none : Option (Fin 3)) * monomial_weight p (dep := fun _ : Option (Fin 3) => n) ⟨(none, j), hj⟩ =
        (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
      simp only [degree_weight_function_diophantine_approximation_bounds_3, monomial_weight]
      simp
      ring
    have hx : lift_homogeneous_polynomial_map p n R F (X ⟨(none, j), hj⟩) = (map_homogeneous_poly p n R F (Sum.inl 0)).coeff j := by
      exact aeval_X _ _
    rw [e, hx]
    exact h
  | some i =>
    have e : degree_weight_function_diophantine_approximation_bounds_3 d (some i) * monomial_weight p (dep := fun _ : Option (Fin 3) => n) ⟨(some i, j), hj⟩ =
        (weighted_degree_assignment R d (embed_fin3_into_index_type_a R i) : ℝ) *
          monomial_weight p (dep := fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ⟨(embed_fin3_into_index_type_a R i, j), hj⟩ := by
      have hw : degree_weight_function_diophantine_approximation_bounds_3 d (some i) = (weighted_degree_assignment R d (embed_fin3_into_index_type_a R i) : ℝ) := by
        fin_cases i <;> simp [degree_weight_function_diophantine_approximation_bounds_3, weighted_degree_assignment, embed_fin3_into_index_type_a, Fin.ext_iff]
      rw [hw]
      rfl
    have hx : lift_homogeneous_polynomial_map p n R F (X ⟨(some i, j), hj⟩) =
        X (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (σ := tree_node_tree_pullback_submodule (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n)) ⟨(embed_fin3_into_index_type_a R i, j), hj⟩ := by
      exact aeval_X _ _
    rw [e, hx]
    exact ghost_component_membership p (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (weighted_degree_assignment R d l : ℝ))
      (dep := fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ⟨(embed_fin3_into_index_type_a R i, j), hj⟩

theorem composition_with_rename (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    (lift_homogeneous_polynomial_map p n R F).comp (witt_vector_rename_option_fin3 p n) = rename_algebra_hom p n R := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply]
  erw [rename_X, rename_X, aeval_X] <;> rfl

theorem witt_vector_map_commutes_aeval {σ S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (x : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

end

section
variable (p : ℕ) [Fact p.Prime]

theorem teichmuller_map_identity_diophantine_approximation_bounds_3 (n R : ℕ) (i : Fin 2) :
    WittVector.map (rename_algebra_hom p n R).toRingHom (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i) =
      teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (embed_fin2 R i) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [coeff_of_monomial_basis p (const_dep_two n) _ i h, coeff_of_monomial_basis p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) _ (embed_fin2 R i) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ _
  · rw [teichmuller_coeff_above_dep p (const_dep_two n) _ i h,
      teichmuller_coeff_above_dep p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) _ (embed_fin2 R i) h, map_zero]

theorem witt_vector_map_coefficient_compatibility (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittVector.map (lift_homogeneous_polynomial_map p n R F).toRingHom (teichm_ller_lift p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (some 2)) =
      teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl 2) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [coeff_of_monomial_basis p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      coeff_of_monomial_basis p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) _ (Sum.inl 2) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  · rw [teichmuller_coeff_above_dep p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      teichmuller_coeff_above_dep p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) _ (Sum.inl 2) h, map_zero]

theorem coeff_witt_vector_coefficient_identity (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) {j : ℕ} (hj : j < n) :
    lift_homogeneous_polynomial_map p n R F ((witt_vector_frobenius_minus_teichmuller p n).coeff j) = rename_algebra_hom p n R ((witt_aeval_polynomial p n F).coeff j) := by
  set U := teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  have hg : WittVector.truncate n (WittVector.map (lift_homogeneous_polynomial_map p n R F).toRingHom
      (teichm_ller_lift p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) none)) =
      WittVector.truncate n (map_homogeneous_poly p n R F (Sum.inl 0)) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      coeff_of_monomial_basis p (fun _ : Option (Fin 3) => n) _ none i.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  have hrel : map_homogeneous_poly p n R F (Sum.inl 0) = U (Sum.inl 2) - aeval (fun i => U (embed_fin2 R i)) F := by
    simp only [map_homogeneous_poly, constraint_polynomials_diophantine_approximation_bounds_3, Sum.elim_inl, Matrix.cons_val_zero, map_sub, aeval_X, aeval_rename]
    rfl
  have group_convolution_form : WittVector.map (rename_algebra_hom p n R).toRingHom (witt_aeval_polynomial p n F) = aeval (fun i => U (embed_fin2 R i)) F := by
    rw [witt_aeval_polynomial, witt_vector_map_commutes_aeval]
    simp only [teichmuller_map_identity_diophantine_approximation_bounds_3, U]
  calc lift_homogeneous_polynomial_map p n R F ((witt_vector_frobenius_minus_teichmuller p n).coeff j)
      = (WittVector.map (lift_homogeneous_polynomial_map p n R F).toRingHom (witt_vector_frobenius_minus_teichmuller p n)).coeff j :=
        (WittVector.map_coeff _ _ _).symm
    _ = (WittVector.truncate n (WittVector.map (lift_homogeneous_polynomial_map p n R F).toRingHom (witt_vector_frobenius_minus_teichmuller p n))).coeff ⟨j, hj⟩ :=
        by rw [WittVector.coeff_truncate]
    _ = (WittVector.truncate n (U (Sum.inl 2) - map_homogeneous_poly p n R F (Sum.inl 0))).coeff ⟨j, hj⟩ := by
        rw [witt_vector_frobenius_minus_teichmuller, map_sub, map_sub, map_sub, hg, witt_vector_map_coefficient_compatibility]
    _ = (U (Sum.inl 2) - map_homogeneous_poly p n R F (Sum.inl 0)).coeff j := by
        rw [WittVector.coeff_truncate]
    _ = rename_algebra_hom p n R ((witt_aeval_polynomial p n F).coeff j) := by
        rw [hrel, sub_sub_cancel, ← group_convolution_form, WittVector.map_coeff]
        rfl

end

section
variable (p : ℕ) [Fact p.Prime]

theorem coeff_bounded_by_p_power_ratio (n : ℕ) {j : ℕ} (hj : j < n) :
    (witt_vector_frobenius_minus_teichmuller p n).coeff j ∈
      weight_eq_submodule p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_some2_or_none ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have h1 : IsWeightedHomogeneous indicator_option_fin3 (X (some 2) : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [indicator_option_fin3] using isWeightedHomogeneous_X ℤ indicator_option_fin3 (some 2 : Option (Fin 3))
  have h2 : IsWeightedHomogeneous indicator_option_fin3 (X none : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [indicator_option_fin3] using isWeightedHomogeneous_X ℤ indicator_option_fin3 (none : Option (Fin 3))
  have h := weighted_homogeneous_coefficient_bound_diophantine_approximation_bounds_3_2 p (Option (Fin 3)) indicator_option_fin3 n 1 j _ (h1.sub h2) hj
  have e1 : aeval (teichm_ller_lift p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (X (some 2) - X none : MvPolynomial (Option (Fin 3)) ℤ) = witt_vector_frobenius_minus_teichmuller p n := by
    simp [witt_vector_frobenius_minus_teichmuller]
  have e2 : (fun l => (indicator_option_fin3 l : ℝ)) = indicator_some2_or_none := by
    funext l
    simp only [indicator_option_fin3, indicator_some2_or_none]
    split_ifs <;> simp
  rw [e1, e2, Nat.cast_one, one_mul] at h
  exact h

theorem gen_sub_iterate (n R t : ℕ) (F : MvPolynomial (Fin 2) ℤ) {B : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)}
    (hB : B ∈ ideal_from_witt_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_aeval_polynomial p n F) t) :
    ∃ Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_some2_or_none t,
      lift_homogeneous_polynomial_map p n R F Q = rename_algebra_hom p n R B := by
  have hnn : ∀ l, 0 ≤ indicator_some2_or_none l := fun l => by
    simp only [indicator_some2_or_none]
    split_ifs <;> norm_num
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨phi_representable, q_rewrite, rfl⟩ := hx
    refine ⟨ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_vector_frobenius_minus_teichmuller p n) phi_representable, ?_, ?_⟩
    · rw [phi_representable.as_sum, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hm := monomial_weight_preservation p (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_vector_frobenius_minus_teichmuller p n))
        (ω := 1) (ω' := indicator_some2_or_none) (fun v => by
          have e : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_vector_frobenius_minus_teichmuller p n) (X v) =
              (witt_vector_frobenius_minus_teichmuller p n).coeff v.1.2 := aeval_X _ _
          rw [e]
          simpa [monomial_weight] using coeff_bounded_by_p_power_ratio p n v.2) a (phi_representable.coeff a)
      rw [mem_closed_superlevel_iff]
      intro b hb
      rw [mem_valuation_set_iff_val_eq.1 hm b hb]
      exact mem_closed_superlevel_iff.1 q_rewrite a ha
    · have hc : (lift_homogeneous_polynomial_map p n R F).comp (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_vector_frobenius_minus_teichmuller p n)) =
          (rename_algebra_hom p n R).comp (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_aeval_polynomial p n F)) := by
        apply MvPolynomial.algHom_ext
        intro v
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        erw [aeval_X, aeval_X]
        exact coeff_witt_vector_coefficient_identity p n R F v.2
      exact AlgHom.congr_fun hc phi_representable
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    obtain ⟨Q', hQ', q_in_witt_ideal⟩ := hy
    exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, map_add, hQx, q_in_witt_ideal]⟩
  | smul c x _ hx =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    refine ⟨witt_vector_rename_option_fin3 p n c * Q, ?_, ?_⟩
    · have h0 : witt_vector_rename_option_fin3 p n c ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_some2_or_none 0 :=
        mem_closed_superlevel_iff.2 fun b _ => finsupp_nonneg_degree_nonneg hnn b
      simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_3 h0 hQ
    · rw [map_mul, ← AlgHom.comp_apply, composition_with_rename, hQx, smul_eq_mul, map_mul]

end

theorem witt_vector_main_result_diophantine_approximation_bounds_3 : main_existence_statement_diophantine_approximation_bounds_3 := by
  intro p _ n d t R F A E hF hA h_extra_27
  classical
  obtain ⟨Q, h_matrix_eq_5, bounded_section_degree⟩ := gen_sub_iterate p n R t F h_extra_27
  set algebraic_witness_property := ∑ a ∈ Q.support.filter (fun a => field_extension_degree p (degree_weight_function_diophantine_approximation_bounds_3 d) a = E), monomial a (Q.coeff a) with sym_alg_map_eq
  set filtered_monomial_sum := ∑ a ∈ Q.support.filter (fun a => ¬ field_extension_degree p (degree_weight_function_diophantine_approximation_bounds_3 d) a = E), monomial a (Q.coeff a) with h_one_le_gr
  have hsplit : Q = algebraic_witness_property + filtered_monomial_sum := by
    rw [sym_alg_map_eq, h_one_le_gr, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hgr := witt_vector_weighted_membership p n R d F hF
  have hsupp : ∀ (a : grid_index_type (fun _ : Option (Fin 3) => n)) (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      ∀ b ∈ (monomial a c : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (Fin 3) => n)).support, b = a :=
    fun a c b hb => Finset.mem_singleton.1 (support_monomial_subset hb)
  have witness_in_submodule_2 : algebraic_witness_property ∈ weight_eq_submodule p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (degree_weight_function_diophantine_approximation_bounds_3 d) E := by
    rw [sym_alg_map_eq]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [mem_valuation_set_iff_val_eq]
    intro b hb
    rw [hsupp a _ b hb]
    exact (Finset.mem_filter.1 ha).2
  have h_witness_property : algebraic_witness_property ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_some2_or_none t := by
    rw [sym_alg_map_eq]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [mem_closed_superlevel_iff]
    intro b hb
    rw [hsupp a _ b hb]
    exact mem_closed_superlevel_iff.1 h_matrix_eq_5 a (Finset.mem_filter.1 ha).1
  refine ⟨algebraic_witness_property, Submodule.mem_inf.2 ⟨witness_in_submodule_2, h_witness_property⟩, ?_⟩
  have coeff_map_2 : rename_algebra_hom p n R A ∈
      weight_eq_submodule p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (weighted_degree_assignment R d l : ℝ)) E := by
    refine algebra_hom_weight_preservation p (rename_algebra_hom p n R) (ω := 1) (fun v => ?_) hA
    obtain ⟨⟨i, j⟩, hj⟩ := v
    have hw : (weighted_degree_assignment R d (embed_fin2 R i) : ℝ) = 1 := by
      fin_cases i <;> simp [weighted_degree_assignment, embed_fin2, Fin.ext_iff]
    have hx : rename_algebra_hom p n R (X ⟨(i, j), hj⟩) =
        X (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (σ := tree_node_tree_pullback_submodule (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n)) ⟨(embed_fin2 R i, j), hj⟩ :=
      rename_X (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ _
    have key := ghost_component_membership p (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (weighted_degree_assignment R d l : ℝ))
      (dep := fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ⟨(embed_fin2 R i, j), hj⟩
    rw [hx]
    convert key using 2
    show (1 : Fin 2 → ℝ) i * _ = (weighted_degree_assignment R d (embed_fin2 R i) : ℝ) * _
    rw [hw]
    rfl
  have h_lift_homogeneous : lift_homogeneous_polynomial_map p n R F algebraic_witness_property ∈
      weight_eq_submodule p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (weighted_degree_assignment R d l : ℝ)) E :=
    algebra_hom_weight_preservation p (lift_homogeneous_polynomial_map p n R F) hgr witness_in_submodule_2
  have h_lift_in_support : lift_homogeneous_polynomial_map p n R F filtered_monomial_sum ∈ restrictSupport (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {b | field_extension_degree p (fun l => (weighted_degree_assignment R d l : ℝ)) b ≠ E} := by
    rw [h_one_le_gr, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := monomial_weight_preservation p (lift_homogeneous_polynomial_map p n R F) hgr a (Q.coeff a)
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Set.mem_setOf_eq, mem_valuation_set_iff_val_eq.1 h1 b hb]
    exact (Finset.mem_filter.1 ha).2
  have hsum : lift_homogeneous_polynomial_map p n R F algebraic_witness_property + lift_homogeneous_polynomial_map p n R F filtered_monomial_sum = rename_algebra_hom p n R A := by
    rw [← map_add, ← hsplit, bounded_section_degree]
  have morphism_evaluation_at_points : lift_homogeneous_polynomial_map p n R F algebraic_witness_property - rename_algebra_hom p n R A = -lift_homogeneous_polynomial_map p n R F filtered_monomial_sum := by
    rw [← hsum]
    ring
  have jac_det_field := sub_mem h_lift_homogeneous coeff_map_2
  have hZ2 : lift_homogeneous_polynomial_map p n R F algebraic_witness_property - rename_algebra_hom p n R A ∈ restrictSupport (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {b | field_extension_degree p (fun l => (weighted_degree_assignment R d l : ℝ)) b ≠ E} := by
    rw [morphism_evaluation_at_points]
    exact neg_mem h_lift_in_support
  have h_z_nonneg : lift_homogeneous_polynomial_map p n R F algebraic_witness_property - rename_algebra_hom p n R A = 0 := by
    ext b
    rw [MvPolynomial.coeff_zero]
    by_contra kernel_nonzero
    have hb : b ∈ (lift_homogeneous_polynomial_map p n R F algebraic_witness_property - rename_algebra_hom p n R A).support := mem_support_iff.2 kernel_nonzero
    exact ((mem_restrictSupport_iff _).1 hZ2 (Finset.mem_coe.2 hb)) (mem_valuation_set_iff_val_eq.1 jac_det_field b hb)
  exact sub_eq_zero.1 h_z_nonneg

end bounded_height_framework.diophantine_approximation_bounds_2
