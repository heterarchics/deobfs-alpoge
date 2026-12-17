module

public import Proofs.unitary_approximation_setup
public import Proofs.teichmuller_filtration_lift

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (peirce_condition p) A]

variable (p j A) in
def hermitian_complex_structure (w : B → ℤ) : AddSubmonoid (graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) → A) where
  carrier := {F | ∃ co : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ A,
    (∀ I ∈ co.support, ∀ β, (graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = predicate_from_base_condition co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [graded_ideal_witt_constructions.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨weighted_homog_coeff_homogeneous, hw', hF'⟩
    refine ⟨co + weighted_homog_coeff_homogeneous, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I),
      fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem monomial_in_weighted_submonoid {w : B → ℤ} {I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)}
    (hI : ∀ β, (graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β : ℤ) = w β) (a : A) :
    (fun ξ => graded_ideal_witt_constructions.ev (peirce_condition p) (shifted_j j) ξ (MvPolynomial.monomial I 1) • a) ∈ hermitian_complex_structure p j A w :=
  ⟨.single I a, fun I' h' => Finset.mem_singleton.1 (Finsupp.support_single_subset h') ▸ hI,
    fun _ => by simp [graded_ideal_witt_constructions.val]⟩

theorem one_in_weighted_submonoid_zero : 1 ∈ hermitian_complex_structure p j A 0 := by
  convert monomial_in_weighted_submonoid (p := p) (j := j) (w := 0) (I := 0) (fun _ => by simp [graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness])
    (1 : A)
  simp [MvPolynomial.monomial_zero', MvPolynomial.C_1]

theorem product_in_weighted_submonoid {w w' : B → ℤ} {F F' : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) → A} (h : F ∈ hermitian_complex_structure p j A w)
    (h' : F' ∈ hermitian_complex_structure p j A w') :
    F * F' ∈ hermitian_complex_structure p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨weighted_homog_coeff_homogeneous, hw', hF'⟩ := h'
  rw [funext hF, funext hF']
  simp only [Pi.mul_def, predicate_from_base_condition, graded_ideal_witt_constructions.val, Finsupp.sum, Finset.sum_mul_sum,
    smul_mul_smul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => ?_
  rw [← Finset.sum_fn]
  refine sum_mem fun I' hI' => monomial_in_weighted_submonoid (fun β => ?_) _
  simpa [graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness] using congrArg₂ (· + ·) (hw I hI β) (hw' I' hI' β)

theorem list_product_weighted_submonoid {w : B → B → ℤ} {F : B → graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) → A}
    (h : ∀ β, F β ∈ hermitian_complex_structure p j A (w β)) (l : List B) :
    (fun ξ => (l.map fun β => F β ξ).prod) ∈ hermitian_complex_structure p j A (l.map w).sum := by
  induction l with
  | nil => exact one_in_weighted_submonoid_zero
  | cons β l ih => exact (List.sum_cons (a := w β) ▸ product_in_weighted_submonoid (h β) ih :)
end Algebra

def index_pair_embedding_unitary_approximation_setup (β : B) (i : Fin (j β + 1)) : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (shifted_j j) := ⟨(β, i), i.2⟩

variable (p) in
def weighted_degree_map_unitary_approximation_setup (β : B) (I : Fin (j β + 1) →₀ ℕ) : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) :=
  ∑ i, Finsupp.single (index_pair_embedding_unitary_approximation_setup β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem monomial_evaluation_formula_unitary_approximation_setup (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    graded_ideal_witt_constructions.ev (peirce_condition p) (shifted_j j) ξ (MvPolynomial.monomial (weighted_degree_map_unitary_approximation_setup p β I) 1) =
      monomial_product_module_map_teichmuller (ξ β) I := by
  simp only [weighted_degree_map_unitary_approximation_setup, MvPolynomial.monomial_sum_one, map_prod, graded_ideal_witt_constructions.ev, index_pair_embedding_unitary_approximation_setup, monomial_product_module_map_teichmuller,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]
  exact (Finsupp.prod_single_index (by simp)).trans (pow_mul _ _ _)

omit [Fact p.Prime] in
theorem degree_computation_formula (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p (weighted_degree_map_unitary_approximation_setup p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  simp only [graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness, weighted_degree_map_unitary_approximation_setup, map_sum]
  rcases eq_or_ne β β' with rfl | h
  · rw [if_pos rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finsupp.weight_single _ _ _).trans ?_
    simp only [smul_eq_mul, index_pair_embedding_unitary_approximation_setup, if_true]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2), mul_comm]
  · exact (if_neg h).symm ▸ Finset.sum_eq_zero fun i _ =>
      (Finsupp.weight_single _ _ _).trans (by simp [index_pair_embedding_unitary_approximation_setup, h])

theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.growth_data_exponential_sum_lattice_energy.witt_vector_scalar_membership {M : finite_strict_complete_distance.{0} (peirce_condition p)} {β : B} {N : filtration_pair M} {D : ℕ}
    {f : WittVector p (peirce_condition p) → weighted_family M} {co : (Fin (j β + 1) →₀ ℕ) → weighted_family M} (h : growth_data_exponential_sum_lattice_energy N D f co)
    (a b : ℤ) :
    (fun ξ => N.probability_x p D a * f (ξ β) * N.probability_x p D b) ∈
      hermitian_complex_structure p j (weighted_family M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hba | hab
  · convert zero_mem (hermitian_complex_structure p j (weighted_family M) _)
    exact h.up _ _ _ hba
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  simp_rw [h.poly, ← monomial_evaluation_formula_unitary_approximation_setup (j := j), ← Finset.sum_fn]
  refine sum_mem fun I hI => monomial_in_weighted_submonoid (fun β' => ?_) _
  rw [degree_computation_formula]
  rcases eq_or_ne β β' with rfl | kernel_nonzero
  · rw [if_pos rfl, (Finset.mem_finsuppAntidiag.1 hI).1]
    simp
  · simp [kernel_nonzero, kernel_nonzero.symm]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
