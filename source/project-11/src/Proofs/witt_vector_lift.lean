import Proofs.witt_vector_eval
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_variables
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem witt_map_composition {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f
    : A →+* B)
    (z : witt_vector_family p ι A) : witt_vector_family.map g (witt_vector_family.map f z) = witt_vector_family.map (g.comp f) z := by
  funext l
  ext j
  simp only [witt_vector_family.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem map_teichmuller_ringHom {A B : Type} [CommRing A] [CommRing B] (f : computable_with_exp_bound A dep →+* computable_with_exp_bound B dep)
    (hf : ∀ v, f (X v) = X v) : witt_vector_family.map f (teichm_ller_lift p dep A) = teichm_ller_lift p dep B := by
  funext l
  ext1 j
  rw [witt_vector_family.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj, hf]
  · simp [teichm_ller_lift, hj]

private theorem coeff_eval_derivative_identity (x : witt_vector_family p ι S) (I : grid_index_type dep) (Q : computable_with_exp_bound K dep) :
    (ev K dep (witt_vector_family.map (C : S →+* computable_with_exp_bound S dep) x + teichm_ller_lift p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (frobenius_composition p dep K Q) =
      ev K dep (witt_vector_family.map (C : S →+* computable_with_exp_bound S dep) x + teichm_ller_lift p dep S) Q := by
    rw [frobenius_composition, ev_map_commute, witt_vector_family.witt_map_add, witt_map_composition,
      map_teichmuller_ringHom (A := computable_with_exp_bound K dep) (B := S) _ fun v => by
          rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (ev_witt_truncation_invariant fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
    rw [witt_vector_family.map, witt_vector_family.map, WittVector.map_coeff, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hj]
    exact (map_C _ _).trans (congrArg C (ev_witt_X_is_coeff x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor

section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N :
    ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

private def witt_special_element : witt_vector_family p (Fin N) (computable_with_exp_bound S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then teichm_ller_lift p (fun _ : Fin N => m + 1) S l else 0

private def lifted_polynomial_map (z : witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S)) :
    witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound S fun _ : Fin N => m + 1)) :=
  witt_vector_family.map ((mapAlgHom (IsScalarTower.toAlgHom K S (computable_with_exp_bound S fun _ : Fin N => m + 1)) :
      MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound S fun _ : Fin N => m + 1)) : _ →+* _) z +
    witt_vector_family.map ((IsScalarTower.toAlgHom K (computable_with_exp_bound S fun _ : Fin N => m + 1)
      (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound S fun _ : Fin N => m + 1)) :
      (computable_with_exp_bound S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound S fun _ :
          Fin N => m + 1)) :
        _ →+* _) (witt_special_element p S m j₁ j₂)

private def lifted_witt_vector_pair (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (computable_with_exp_bound S fun _ : Fin N => m +
    1) :=
  fun i => WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Fin N => m + 1) (u
      i) + witt_special_element p S m j₁ j₂ (![j₁, j₂] i)
end Shift

section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

omit [Fact (Nat.Prime p)] in
private theorem filter_preserves_weight (a : grid_index_type fun _ : Fin N => m + 1) :
    restricted_finsupp_weight m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = restricted_finsupp_weight m j₁ j₂ p a :=
        by
  have h0 : restricted_finsupp_weight m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [restricted_finsupp_weight, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v boolean_component_weight => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at boolean_component_weight
    rw [restricted_weight, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold restricted_finsupp_weight at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem weight_function_vanishes_implies_zero {f : grid_index_type fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : restricted_finsupp_weight m j₁ j₂ p f = 0) : f = 0 := by
  rw [restricted_finsupp_weight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra kernel_nonzero
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.ne_iff.1 kernel_nonzero
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 boolean_component_weight
  have h := h0 v hmem
  rw [restricted_weight, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact boolean_component_weight ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact (Nat.Prime p)] in
private theorem eval_monomial_coefficient_formula {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S))
    (hz : ∀ v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : grid_index_type fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * restricted_finsupp_weight m j₁
        j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v boolean_component_weight
    rw [hz v (ha v boolean_component_weight).1 (ha v boolean_component_weight).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, restricted_finsupp_weight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
  rw [restricted_weight, if_neg (not_or.2 (ha v boolean_component_weight)), smul_eq_mul]
  ring

private theorem projection_fixes_monomial (a : grid_index_type fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    aeval_variable_splitting_homomorphism m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [aeval_variable_splitting_homomorphism, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v boolean_component_weight => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v boolean_component_weight).1, if_neg (ha v boolean_component_weight).2]

private theorem exists_lift_for_monomial {S : Type} [CommRing S] [Algebra K S] (kernel_nonzero : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (a : grid_index_type fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : computable_with_exp_bound K fun _ : Fin 2 => m + 1, aeval_variable_splitting_homomorphism m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial
          a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : Fin 2 => m
      + 1) ^ a v,
    ?_, ?_⟩
  · rw [aeval_variable_splitting_homomorphism, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v boolean_component_weight => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v boolean_component_weight)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff
      v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v boolean_component_weight => ?_).trans
        (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (ev_witt_X_is_coeff u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v boolean_component_weight; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => kernel_nonzero (e.symm.trans h)
      rw [if_neg h', h, h2]

private theorem coeff_evaluation_factorization {S : Type} [CommRing S] [Algebra K S] (kernel_nonzero : j₁ ≠ j₂)
    (P : computable_with_exp_bound K fun _ : Fin N => m + 1) (b : grid_index_type fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (exists_orthogonal_nilpotent_element : ∀ a ∈ P.support, restricted_finsupp_weight m j₁ j₂ p b ≤ restricted_finsupp_weight m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m +
        1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (hz : ∀ v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * restricted_finsupp_weight m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (coefficient_extraction_via_aeval m j₁ j₂
          K b P) := by
  rw [coefficient_extraction_via_aeval]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have aeval_homogeneous_scaling_span_integrality_transcendence : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂
      := by
    intro v boolean_component_weight
    rw [Finsupp.support_filter, Finset.mem_filter] at boolean_component_weight
    exact boolean_component_weight.2
  have opaque_X_property_from_group_data : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠
      j₂) := by
    intro v boolean_component_weight
    rw [Finsupp.support_filter, Finset.mem_filter] at boolean_component_weight
    exact boolean_component_weight.2
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_lift_for_monomial (K := K) kernel_nonzero u z h1 h2 _ opaque_X_property_from_group_data
  have hw : restricted_finsupp_weight m j₁ j₂ p b ≤ restricted_finsupp_weight m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1
      ≠ j₂) := by
    rw [filter_preserves_weight]
    exact exists_orthogonal_nilpotent_element α hα
  rw [hsplit, map_mul, map_mul, eval_monomial_coefficient_formula t z hz _ hout, projection_fixes_monomial _
      hout, integral_valued_implies_bounded_denominator,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine weight_function_vanishes_implies_zero (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v boolean_component_weight => hb v (Finsupp.support_tsub boolean_component_weight)) ?_
      have h4 : restricted_finsupp_weight m j₁ j₂ p b = restricted_finsupp_weight m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧
          v.1.1 ≠ j₂) +
          restricted_finsupp_weight m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (restricted_weight m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, norm_inv_two_rat_le_one]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]

private theorem ghost_map_coefficient_at_distinguished_indices {S : Type} [CommRing S] (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) :
    (witt_special_element p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [witt_special_element]
  split_ifs
  · exact variable_filtration_witt_coefficient.coeff_of_witt_poly v
  · exact WittVector.zero_coeff _ _ _

private theorem coeff_map_domain_monomial {S : Type} [CommRing S] [Algebra K S]
    (J : grid_index_type fun _ : Fin N => m + 1) (I : grid_index_type fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (witt_special_element p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I) =
      if J = Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [ghost_map_coefficient_at_distinguished_indices]
  by_cases left_kernel_of_one_minus_eps : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v boolean_component_weight => by rw [if_pos (left_kernel_of_one_minus_eps v boolean_component_weight)]
    rw [e, coeff_monomial]
  · push_neg at left_kernel_of_one_minus_eps
    obtain ⟨v, boolean_component_weight, hv'⟩ := left_kernel_of_one_minus_eps
    have hrange : v ∉ Set.range (reindex_to_two_vars m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero boolean_component_weight (by
          rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 boolean_component_weight)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 boolean_component_weight (by
        rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem injective_of_distinct_indices (kernel_nonzero : j₁ ≠ j₂) :
    Function.Injective (reindex_to_two_vars m j₁ j₂ : tree_node_tree_pullback_submodule (fun _ : Fin 2 => m + 1) → tree_node_tree_pullback_submodule fun _ : Fin N =>
        m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [reindex_to_two_vars, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact kernel_nonzero e | exact kernel_nonzero e.symm
  exact key _ _ h'.1

private theorem coeff_lifted_eval_equals_derivative_eval {S : Type} [CommRing S] [Algebra K S]
    (z : witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S)) (P : computable_with_exp_bound K fun _ : Fin N => m +
        1)
    (b : grid_index_type fun _ : Fin N => m + 1) (I : grid_index_type fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (lifted_polynomial_map p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I)
          P)).coeff b := by
  have key : ∀ (F : MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S) (c : computable_with_exp_bound S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (computable_with_exp_bound S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (computable_with_exp_bound S fun _ : Fin N => m + 1)
          (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply,
        coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [lifted_polynomial_map, truncated_binomial_matrix _ _ P (s := insert (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I) (frobenius_composition p _ K
      P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← ev_map_commute, ← ev_map_commute, key, coeff_map_domain_monomial, if_pos rfl, mul_one]
  · intro J _ left_kernel_of_one_minus_eps
    rw [← ev_map_commute, ← ev_map_commute, key, coeff_map_domain_monomial, if_neg left_kernel_of_one_minus_eps, mul_zero]

private theorem coeff_lifted_witt_eval_equals_derivative {S : Type} [CommRing S] [Algebra K S] (kernel_nonzero : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : grid_index_type fun _ : Fin 2 => m + 1) (Q : computable_with_exp_bound K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (lifted_witt_vector_pair p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← coeff_eval_derivative_identity u I Q, ← coeff_rename_mapDomain _ (injective_of_distinct_indices kernel_nonzero)]
  refine congrArg (fun F : computable_with_exp_bound S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (reindex_to_two_vars
      m j₁ j₂) I)) ?_
  have h := ev_map_commute ((rename (reindex_to_two_vars m j₁ j₂)).restrictScalars K :
    (computable_with_exp_bound S fun _ : Fin 2 => m + 1) →ₐ[K] computable_with_exp_bound S fun _ : Fin N => m + 1)
    (witt_vector_family.map (C : S →+* computable_with_exp_bound S fun _ : Fin 2 => m + 1) u + teichm_ller_lift p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (ev_witt_truncation_invariant (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := computable_with_exp_bound S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [lifted_witt_vector_pair, witt_vector_family.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun k hk => ?_
    have hσ : witt_special_element p S m j₁ j₂ (![j₁, j₂] i) = teichm_ller_lift p (fun _ : Fin N => m + 1) S (![j₁, j₂]
        i) := by
      simp only [witt_special_element]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : Fin N => m + 1) (l :=
        ![j₁, j₂] i) hk,
      variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem ghost_map_decomposition_height_and_lattice_definitions {S : Type} [CommRing S] [Algebra K S]
    (z : witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (lifted_polynomial_map p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        witt_special_element p S m j₁ j₂ l := by
  simp only [lifted_polynomial_map, Pi.add_apply, witt_vector_family.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]

private theorem ghost_map_coefficient_away_from_distinguished {S : Type} [CommRing S] [Algebra K S]
    (z : witt_vector_family p (Fin N) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (lifted_polynomial_map p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : computable_with_exp_bound S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : witt_special_element p S m j₁ j₂ v.1.1 = 0 := by
    simp only [witt_special_element]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [lifted_polynomial_map, Pi.add_apply, witt_vector_family.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract

theorem variable_splitting_coefficient_identity_polynomial_system_degree_bounds_3 : variable_splitting_coefficient_identity_polynomial_system_degree_bounds_2 := by
  intro p _ K _ S _ _ N m j₁ j₂ kernel_nonzero P b hb exists_orthogonal_nilpotent_element u t z coordinate_satisfies_H hz2 hz I
  have log_house_bound_6 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := coeff_evaluation_factorization (S := computable_with_exp_bound S fun _ : Fin N => m + 1) kernel_nonzero P b hb exists_orthogonal_nilpotent_element
    (lifted_witt_vector_pair p S m j₁ j₂ u) (C t) (lifted_polynomial_map p K S m j₁ j₂ z)
    (by rw [ghost_map_decomposition_height_and_lattice_definitions, coordinate_satisfies_H]; simp [lifted_witt_vector_pair])
    (by rw [ghost_map_decomposition_height_and_lattice_definitions, log_house_bound_6]; simp [lifted_witt_vector_pair])
    (fun v h1 h2 => ghost_map_coefficient_away_from_distinguished z t hz v h1 h2)
  rw [← coeff_lifted_eval_equals_derivative_eval z P b I, hE, ← map_pow, coeff_C_mul, coeff_lifted_witt_eval_equals_derivative kernel_nonzero u I]

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
