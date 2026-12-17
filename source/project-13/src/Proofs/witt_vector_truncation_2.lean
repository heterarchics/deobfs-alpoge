import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.witt_filtration_ideal_properties
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev truncated_witt_vector_type (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  computable_with_exp_bound (computable_with_exp_bound S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def witt_vector_truncation_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (computable_with_exp_bound S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C
      ((partial_derivative_matrix_product p ρ x v A q).coeff j)

def aeval_to_truncated_witt (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (computable_with_exp_bound S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (partial_derivative_matrix_product p ρ x v A q.1.1).coeff q.1.2

def matrix_column_witt_sum (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (truncated_witt_vector_type m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * teichm_ller_lift p (fun _ : κ => m + 1) _ a

def witt_jacobian_correction (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    tree_lift_data p (σ ⊕ ν) (truncated_witt_vector_type m S ν κ A) :=
  Sum.elim (fun s => matrix_column_witt_sum v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        matrix_column_witt_sum v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _))
          (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * matrix_column_witt_sum v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * teichm_ller_lift p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (witt_vector_truncation_2 (m := m) ρ x v A (i, a)) *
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

private theorem witt_ring_hom_sends_constant (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_to_truncated_witt, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]

private theorem map_alg_map_compat (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (truncated_witt_vector_type m S ν κ A)) = algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    witt_ring_hom_sends_constant, MvPolynomial.algebraMap_apply]

private theorem map_witt_vector_compat (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, witt_ring_hom_sends_constant, WittVector.map_coeff]

private theorem map_frobenius_compat (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom)
      (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) =
        teichm_ller_lift p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem map_coefficient_witt_compat (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (computable_with_exp_bound S fun _ : ν × A => m + 1) →+* truncated_witt_vector_type m S ν κ A)
        (witt_vector_truncation_2 (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) (partial_derivative_matrix_product p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, witt_vector_truncation_2, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_to_truncated_witt]
    exact aeval_X _ _
  · rw [witt_ring_hom_sends_constant]

private theorem map_matrix_entry_witt (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom)
      (matrix_column_witt_sum (m := m) v A l) = witt_vector_map_definition p m v l := by
  simp only [matrix_column_witt_sum, witt_vector_map_definition, map_sum, map_mul, map_witt_vector_compat, map_frobenius_compat]

private theorem eval_witt_map_poly (x : tree_lift_data p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) (witt_vector_eval_hom p K x P) =
      eval₂ (WittVector.map (algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_vector_eval_hom, coe_eval₂Hom, map_eval₂, constant_map_composes_with_algebra_map]

private theorem left_component_simplification (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v (.inl s) = witt_vector_map_definition p m v (.inl s) := by
  simp [evaluate_polynomial_system_witt_vector_valuation_filtration_3, substituted_polynomial_map]

private theorem right_component_formula (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + witt_vector_map_definition p m v l) (ρ i) -
      WittVector.map C (witt_vector_eval_hom p K x (ρ i)) := by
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

private theorem weight_one_div_p_pow_m {ι : Type} (d : grid_index_type fun _ : ι => m + 1) :
    degree_2 p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [degree_2, monomial_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem map_witt_poly_to (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom)
      (witt_jacobian_correction ρ x v A l) = evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [witt_jacobian_correction, Sum.elim_inl]
    rw [map_matrix_entry_witt, left_component_simplification]
  | inr i =>
    rw [right_component_formula]
    simp only [witt_jacobian_correction, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      map_alg_map_compat, map_witt_vector_compat, map_matrix_entry_witt, map_frobenius_compat, map_coefficient_witt_compat,
      ← eval_witt_map_poly, partial_derivative_matrix_product]
    have hsum : ∑ l, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)
          (witt_vector_eval_hom p K x (pderiv l (ρ i))) * witt_vector_map_definition p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)
          (witt_vector_eval_hom p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            teichm_ller_lift p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)
          (witt_vector_eval_hom p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            teichm_ller_lift p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1)
          (witt_vector_eval_hom p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            teichm_ller_lift p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [witt_vector_map_definition, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem coeff_monomial_witt_poly (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : grid_index_type fun _ : σ ⊕ ν => m + 1) (I : grid_index_type fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v) (monomial I' 1)).coeff I =
      aeval_to_truncated_witt ρ x v A ((ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (witt_jacobian_correction ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (map_witt_poly_to (m := m) ρ x v A)
  rw [← hN]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom)
        (witt_jacobian_correction (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (aeval_to_truncated_witt (m := m) ρ x v A).toRingHom
        (ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (witt_jacobian_correction ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [homogeneous_form_eval_diophantine_approximation_main_2, coeff_map]
  rfl

theorem coeff_in_supremum_submodule (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : computable_with_exp_bound S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    aeval_to_truncated_witt ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), bounded_submodule_from_evaluation p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, left_kernel_of_one_minus_eps⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have h_nat_degree_bound : aeval_to_truncated_witt ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (partial_derivative_matrix_product p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [aeval_to_truncated_witt, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [h_nat_degree_bound]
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

end bounded_height_framework.witt_vector_valuation_filtration.witt_filtration_ideal_properties

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.witt_filtration_ideal_properties
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

private def filtr_submodule (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section section_name_14
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem filtration_module_property (p m : ℕ) (μ : Type) :
    filtration_structure_witt_filtration_ideal_properties (graded_ring_from_filtration (μ := μ) p m (filtr_submodule K S)) := by
  apply mv_poly_filtration_is_admissible
  · intro U a b hab
    unfold filtr_submodule
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [filtr_submodule]
  · intro a b U U'
    unfold filtr_submodule
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem monomial_in_filtration_witt_filtration_ideal_properties_2 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : computable_with_exp_bound S fun _ : μ => m + 1) : f ∈ graded_ring_from_filtration p m (filtr_submodule K S) n := by
  refine fun d => ?_
  unfold filtr_submodule
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem coeff_weight_bound_witt_filtration_ideal_properties {p m : ℕ} {μ : Type} {n : ℤ} {f : computable_with_exp_bound S fun _ : μ => m + 1}
    (hf : f ∈ graded_ring_from_filtration p m (filtr_submodule K S) n) {d : grid_index_type fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold filtr_submodule at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem monomial_X_in_filtration {p m : ℕ} {μ : Type} (w : tree_node_tree_pullback_submodule fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : computable_with_exp_bound S fun _ : μ => m + 1) ∈ graded_ring_from_filtration p m (filtr_submodule K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold filtr_submodule
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end section_name_14

private theorem weight_index_decomposition {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : grid_index_type fun _ : κ => m + 1) :
    Finsupp.weight (fun w : tree_node_tree_pullback_submodule fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, level_weight p I a : ℕ) : ℤ) := by
  simp only [index, level_weight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem weight_index_sum_decomposition {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : grid_index_type fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, level_weight p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, level_weight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem count_with_offset [DecidableEq σ] [DecidableEq ν] (hSub : matrix_proportionality) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : grid_index_type fun _ : σ ⊕ ν => m + 1)
    (I : grid_index_type fun _ : κ => m + 1) (d : grid_index_type fun _ : ν × A => m + 1)
    (h : ((ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (witt_jacobian_correction ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, level_weight p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, level_weight p I a +
      Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (computable_with_exp_bound S fun _ : ν × A => m + 1) := graded_ring_from_filtration p m (filtr_submodule K S)
  have hΦ : filtration_structure_witt_filtration_ideal_properties Φ := filtration_module_property p m (ν × A)
  let ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (computable_with_exp_bound S fun _ : ν × A => m + 1),
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω 0 (WittVector.map (C : _ →+* truncated_witt_vector_type m S ν κ A) s) := fun s =>
    witt_vector_filtration_condition_witt_filtration_ideal_properties.witt_vector_coeff_bound s fun j _ => monomial_in_filtration_witt_filtration_ideal_properties_2 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω 0
      (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (computable_with_exp_bound S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω 0
      (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (computable_with_exp_bound S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have h_fast_growing : ∀ a ∈ A, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω Γ (teichm_ller_lift p (fun _ : κ => m + 1)
      (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine witt_vector_filtration_condition_witt_filtration_ideal_properties.teichm_ller_lift hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have h_fast_growing_3 : ∀ a ∉ A, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω (Γ + 1)
      (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine witt_vector_filtration_condition_witt_filtration_ideal_properties.teichm_ller_lift hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have h_fast_growing_2 : ∀ a, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω Γ (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact h_fast_growing a ha
    · exact witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by omega) (h_fast_growing_3 a ha)
  have h_main_2 : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω Γ (matrix_column_witt_sum v A l) := by
    intro l
    refine witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a _ => ?_
    exact witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by omega) (witt_vector_filtration_condition_witt_filtration_ideal_properties.mul hSub hΦ (hS (v l a)) (h_fast_growing_2 a))
  have hx : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω 0 (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) :=
      fun l => hS _
  have h_w_exists : ∀ q, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω 1 (WittVector.map (C : _ →+* truncated_witt_vector_type m S ν κ A)
      (witt_vector_truncation_2 (m := m) ρ x v A q)) := by
    intro q
    refine witt_vector_filtration_condition_witt_filtration_ideal_properties.witt_vector_coeff_bound _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [witt_vector_truncation_2, WittVector.coeff_mk, dif_pos hj']
    refine monomial_X_in_filtration _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have h_bound_18 : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω (γ l) (witt_jacobian_correction ρ x v A l) := by
    rintro (s | i)
    · exact h_main_2 (.inl s)
    · have hT := (witt_vector_filtration_condition_witt_filtration_ideal_properties.truncated_binomial_matrix hSub hΦ (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) (matrix_column_witt_sum v A) hK hx
        (Int.natCast_nonneg Γ) h_main_2 (ρ i)).2
      show witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (witt_vector_filtration_condition_witt_filtration_ideal_properties.add hSub hΦ (witt_vector_filtration_condition_witt_filtration_ideal_properties.add hSub hΦ (witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a ha => ?_
        have h0 : witt_vector_filtration_condition_witt_filtration_ideal_properties p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (v l a)) :=
          witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun l _ =>
            witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by omega) (witt_vector_filtration_condition_witt_filtration_ideal_properties.mul hSub hΦ (witt_vector_filtration_condition_witt_filtration_ideal_properties.eval hSub hΦ _ _ hK hx _) (hS _))
        exact witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by omega) (witt_vector_filtration_condition_witt_filtration_ideal_properties.mul hSub hΦ h0 (h_fast_growing_3 a (Finset.mem_compl.1 ha)))
      · refine witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a _ => ?_
        exact witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by omega) (witt_vector_filtration_condition_witt_filtration_ideal_properties.mul hSub hΦ (h_w_exists (i, a)) (h_fast_growing a a.2))
  have hM := witt_vector_filtration_condition_witt_filtration_ideal_properties.coeff_of_eval_in_filter hSub hΦ γ (witt_jacobian_correction ρ x v A) h_bound_18 I' I
  have h0 := coeff_weight_bound_witt_filtration_ideal_properties hM h
  rw [weight_index_decomposition hΓ A I, weight_index_sum_decomposition hΓ I'] at h0
  omega

end bounded_height_framework.witt_vector_valuation_filtration.witt_filtration_ideal_properties

end
