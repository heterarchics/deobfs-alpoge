import Proofs.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.witt_filtration_ideal_properties
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev truncated_witt_vector_type (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  computable_with_exp_bound (computable_with_exp_bound S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def truncated_witt_vector_from_coeff (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (computable_with_exp_bound S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C ((jacobian_derivative_form p ρ x v A q).coeff j)

def eval_poly_ring_hom (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (computable_with_exp_bound S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (jacobian_derivative_form p ρ x v A q.1.1).coeff q.1.2

def matrix_column_witt_sum (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (truncated_witt_vector_type m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * teichm_ller_lift p (fun _ : κ => m + 1) _ a

def main_witt_vector_construction (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    valuation_ring_structure p (σ ⊕ ν) (truncated_witt_vector_type m S ν κ A) :=
  Sum.elim (fun s => matrix_column_witt_sum v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        matrix_column_witt_sum v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * matrix_column_witt_sum v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * teichm_ller_lift p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (truncated_witt_vector_from_coeff (m := m) ρ x v A (i, a)) *
      teichm_ller_lift p (fun _ : κ => m + 1) _ a


private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1

private theorem constant_map_composes_with_algebra_map :
    (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]

private theorem ring_hom_constant_map (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (eval_poly_ring_hom (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_poly_ring_hom, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

private theorem map_alg_map_compat (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (eval_poly_ring_hom (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (truncated_witt_vector_type m S ν κ A)) = algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    ring_hom_constant_map, MvPolynomial.algebraMap_apply]

private theorem map_witt_vector_compat (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (eval_poly_ring_hom (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, ring_hom_constant_map, WittVector.map_coeff]

private theorem map_frobenius_compat (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (eval_poly_ring_hom (m := m) ρ x v A).toRingHom)
      (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) =
        teichm_ller_lift p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem map_coefficient_witt_compat (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (eval_poly_ring_hom (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (computable_with_exp_bound S fun _ : ν × A => m + 1) →+* truncated_witt_vector_type m S ν κ A)
        (truncated_witt_vector_from_coeff (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) (jacobian_derivative_form p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, truncated_witt_vector_from_coeff, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_poly_ring_hom]
    exact aeval_X _ _
  · rw [ring_hom_constant_map]

private theorem map_matrix_entry_witt (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (eval_poly_ring_hom (m := m) ρ x v A).toRingHom)
      (matrix_column_witt_sum (m := m) v A l) = witt_vector_map_definition p m v l := by
  simp only [matrix_column_witt_sum, witt_vector_map_definition, map_sum, map_mul, map_witt_vector_compat, map_frobenius_compat]

private theorem eval_witt_map_poly (x : valuation_ring_structure p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) (witt_eval_hom_witt_vector_polynomial_idioms p K x P) =
      eval₂ (WittVector.map (algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [bounded_height_framework_2.height_bound_implications.ratio_in_submodule.witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, map_eval₂, constant_map_composes_with_algebra_map]

private theorem left_component_simplification (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v (.inl s) = witt_vector_map_definition p m v (.inl s) := by
  simp [evaluate_polynomial_system_witt_vector_valuation_filtration_3, substituted_polynomial_map]

private theorem right_component_formula (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + witt_vector_map_definition p m v l) (ρ i) -
      WittVector.map C (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)) (witt_vector_map_definition p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + witt_vector_map_definition p m v l)) ?_ ?_)
  · simp only [evaluate_polynomial_system_witt_vector_valuation_filtration_3, substituted_polynomial_map, Sum.elim_inr, eval₂_sub, eval₂_C]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom] at key
    rw [key]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, map_C, AlgHom.coe_toRingHom, aeval_C,
      coe_eval₂Hom, eval₂_C, algebraMap_eq]
    refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  · intro l
    simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂Hom, eval₂_X, eval₂_add, eval₂_C]

private theorem weight_one_div_p_pow_m {ι : Type} (d : spanning_communicator_condition fun _ : ι => m + 1) :
    degree_2 p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [degree_2, adjugate_times_eval, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem map_witt_poly_to (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (eval_poly_ring_hom (m := m) ρ x v A).toRingHom)
      (main_witt_vector_construction ρ x v A l) = evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [main_witt_vector_construction, Sum.elim_inl]
    rw [map_matrix_entry_witt, left_component_simplification]
  | inr i =>
    rw [right_component_formula]
    simp only [main_witt_vector_construction, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      map_alg_map_compat, map_witt_vector_compat, map_matrix_entry_witt, map_frobenius_compat, map_coefficient_witt_compat,
      ← eval_witt_map_poly, jacobian_derivative_form]
    have hsum : ∑ l, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)
          (witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i))) * witt_vector_map_definition p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)
          (witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            teichm_ller_lift p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)
          (witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            teichm_ller_lift p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)
          (witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            teichm_ller_lift p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [witt_vector_map_definition, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem coeff_monomial_witt_poly (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v) (monomial I' 1)).coeff I =
      eval_poly_ring_hom ρ x v A ((ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (main_witt_vector_construction ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (map_witt_poly_to (m := m) ρ x v A)
  rw [← hN]
  have aeval_homogeneous_scaling_independence_valuation : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (eval_poly_ring_hom (m := m) ρ x v A).toRingHom)
        (main_witt_vector_construction (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (eval_poly_ring_hom (m := m) ρ x v A).toRingHom
        (ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (main_witt_vector_construction ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [aeval_homogeneous_scaling_independence_valuation, coeff_map]
  rfl

theorem coeff_in_supremum_submodule (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : computable_with_exp_bound S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    eval_poly_ring_hom ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), bounded_submodule_from_evaluation p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, left_kernel_of_one_minus_eps⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have h_nat_degree_bound_3 : eval_poly_ring_hom ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (jacobian_derivative_form p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [eval_poly_ring_hom, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [h_nat_degree_bound_3]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) left_kernel_of_one_minus_eps
  have total_coeff_degree := weight_one_div_p_pow_m (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, total_coeff_degree]
  · rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, total_coeff_degree]
end Frame

end bounded_height_framework_2.witt_vector_valuation_filtration.witt_filtration_ideal_properties
