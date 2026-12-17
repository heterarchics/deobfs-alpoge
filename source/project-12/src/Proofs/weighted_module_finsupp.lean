module

public import Proofs.unitary_approximation_setup
public import Proofs.witt_filtration_zeta_map

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (alg_closure_zmod_p_unitary_approximation_setup p) A]

variable (p j A) in
def polynomial_evaluation_and_height (w : B → ℤ) : AddSubmonoid (graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) → A) where
  carrier := {F | ∃ co : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ A, (∀ I ∈ co.support, ∀ β, (graded_ideal_witt_constructions.level_weight p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = triple_from_xy co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [graded_ideal_witt_constructions.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨weighted_homog_coeff_homogeneous, hw', hF'⟩
    refine ⟨co + weighted_homog_coeff_homogeneous, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem monomial_eval_smul_in_weighted_module {w : B → ℤ} {I : graded_ideal_witt_constructions.grid_index_type (shifted_j j)} (hI : ∀ β, (graded_ideal_witt_constructions.level_weight p I β : ℤ) = w β) (a : A) :
    (fun ξ => graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ξ (MvPolynomial.monomial I 1) • a) ∈ polynomial_evaluation_and_height p j A w := by
  refine ⟨Finsupp.single I a, fun J left_kernel_of_one_minus_eps => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset left_kernel_of_one_minus_eps)]
  · rw [triple_from_xy, graded_ideal_witt_constructions.val, Finsupp.sum_single_index (by exact smul_zero _)]

theorem zero_in_weighted_module : 1 ∈ polynomial_evaluation_and_height p j A 0 := by
  have := monomial_eval_smul_in_weighted_module (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [graded_ideal_witt_constructions.level_weight]) (1 : A)
  simpa [Pi.one_def] using this

theorem mul_in_weighted_module {w w' : B → ℤ} {F F' : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) → A} (h : F ∈ polynomial_evaluation_and_height p j A w) (h' : F' ∈ polynomial_evaluation_and_height p j A w') :
    F * F' ∈ polynomial_evaluation_and_height p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨weighted_homog_coeff_homogeneous, hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ weighted_homog_coeff_homogeneous.support,
      fun ξ => graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * weighted_homog_coeff_homogeneous J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', graded_ideal_witt_constructions.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J left_kernel_of_one_minus_eps => monomial_eval_smul_in_weighted_module (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J left_kernel_of_one_minus_eps, graded_ideal_witt_constructions.level_weight, map_add, Nat.cast_add]
  rfl

theorem list_prod_in_weighted_module {w : B → B → ℤ} {F : B → graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) → A} (h : ∀ β, F β ∈ polynomial_evaluation_and_height p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ polynomial_evaluation_and_height p j A (l.map w).sum := by
  induction l with
  | nil => exact zero_in_weighted_module
  | cons β l ih => exact mul_in_weighted_module (h β) ih
end Algebra

def index_pair_embedding_unitary_approximation_setup (β : B) (i : Fin (j β + 1)) : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (shifted_j j) := ⟨(β, i), i.2⟩

variable (p) in
def weighted_degree_map_unitary_approximation_setup (β : B) (I : Fin (j β + 1) →₀ ℕ) : graded_ideal_witt_constructions.grid_index_type (shifted_j j) :=
  ∑ i, Finsupp.single (index_pair_embedding_unitary_approximation_setup β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem monomial_eval_weighted_degree (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    graded_ideal_witt_constructions.ev (alg_closure_zmod_p_unitary_approximation_setup p) (shifted_j j) ξ (MvPolynomial.monomial (weighted_degree_map_unitary_approximation_setup p β I) 1) = witt_coefficient_product (ξ β) I := by
  rw [weighted_degree_map_unitary_approximation_setup, MvPolynomial.monomial_sum_one, map_prod, witt_coefficient_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, graded_ideal_witt_constructions.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem coefficient_extraction_weighted_degree (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    graded_ideal_witt_constructions.level_weight p (weighted_degree_map_unitary_approximation_setup p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      graded_ideal_witt_constructions.level_weight p (Finsupp.single (index_pair_embedding_unitary_approximation_setup β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [graded_ideal_witt_constructions.level_weight, weighted_degree_map_unitary_approximation_setup, map_sum]
  simp only [← graded_ideal_witt_constructions.level_weight.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.filtration_data_structure_module_map_teichmuller.witt_vector_product_weighted {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {β : B} {N : filtration_pair M} {D : ℕ}
    {f : WittVector p (alg_closure_zmod_p_unitary_approximation_setup p) → weighted_family M} {co : (Fin (j β + 1) →₀ ℕ) → weighted_family M} (h : filtration_data_structure_module_map_teichmuller N D f co) (a b : ℤ) :
    (fun ξ => N.probability_x p D a * f (ξ β) * N.probability_x p D b) ∈ polynomial_evaluation_and_height p j (weighted_family M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← monomial_eval_weighted_degree]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => monomial_eval_smul_in_weighted_module (fun β' => ?_) _
  rw [coefficient_extraction_weighted_degree, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
