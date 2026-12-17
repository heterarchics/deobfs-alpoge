module

public import Proofs.prime_reduction_compat
public import Proofs.lattice_step_range_map
public import Proofs.adapted_element_properties

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

theorem pl_preserves_distance {A : matroid_structure_entropy_decomposition_determinant_3} (h : sup_preservation_prop A) (ℓ : Nat.Primes) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product)
    (hx' : x'.is_admissible_path_admissible_path_inner_product) : dist ((A.pl ℓ).base_point (A.F x)) ((A.pl ℓ).base_point (A.F x')) = dist (A.F x).is_rat_of (A.F x').is_rat_of := by
  have hex : ∀ {a b : A.M.F}, adapted_step_submodule_bounds.is_adapted A a → adapted_step_submodule_bounds.is_adapted A b → ∀ c c',
      (A.pl ℓ).stab_preserved_under (a.step c ⊔ b.step c') = (A.pl ℓ).stab_preserved_under (a.step c) ⊔ (A.pl ℓ).stab_preserved_under (b.step c') := by
    intro a b ha hb c c'
    have e := h ℓ _ (ha c) _ (hb c')
    simpa only [A.uniform_avg_eq] using e
  have ha : adapted_step_submodule_bounds.is_adapted A (A.F x).is_rat_of := fun c => adapted_step_submodule_bounds.canonical_is_adapted hx _
  have hb : adapted_step_submodule_bounds.is_adapted A (A.F x').is_rat_of := fun c => adapted_step_submodule_bounds.canonical_is_adapted hx' _
  show dist ((A.pl ℓ).step_function_map (A.F x).is_rat_of) ((A.pl ℓ).step_function_map (A.F x').is_rat_of) = _
  have minimizer_stability : ∀ y z : A.M.F, dist ((A.pl ℓ).step_function_map y) ((A.pl ℓ).step_function_map z) ≤ dist y z := fun y z => by
    simpa using (A.pl ℓ).lipschitz_one.dist_le_mul y z
  refine le_antisymm (minimizer_stability _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden⟩ := adapted_step_submodule_bounds.finite_step_dense_approximation (A.pl ℓ).sub_unit_trivial ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, fourier_transform_sum_b_identity⟩ := adapted_step_submodule_bounds.finite_step_dense_approximation (A.pl ℓ).sub_unit_trivial hb (ε := ε / 4) (by positivity)
  have e := adapted_step_submodule_bounds.dist_preserved_under_map (A.pl ℓ) fa fb (hex pa pb)
  have l1 := minimizer_stability (A.F x).is_rat_of a'
  have choice_q_H_pi_bound := minimizer_stability (A.F x').is_rat_of b'
  have t1 := dist_triangle4 (A.F x).is_rat_of a' b' (A.F x').is_rat_of
  have t2 := dist_triangle4 ((A.pl ℓ).step_function_map a') ((A.pl ℓ).step_function_map (A.F x).is_rat_of) ((A.pl ℓ).step_function_map (A.F x').is_rat_of)
    ((A.pl ℓ).step_function_map b')
  have c1 := dist_comm ((A.pl ℓ).step_function_map a') ((A.pl ℓ).step_function_map (A.F x).is_rat_of)
  have c2 := dist_comm b' (A.F x').is_rat_of
  linarith

end additive_combinatorics_sieve
