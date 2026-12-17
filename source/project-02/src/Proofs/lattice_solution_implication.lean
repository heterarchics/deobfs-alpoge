import Proofs.lattice_reduction_core

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem lattice_to_solution_existence_implication : prop_h_lattice_reduction_core := by
  intro cl co la pointwise_eq_of_family_eq d_tau_bound_inequality sg L ι _ S f π D z N hD hp
  have := (S.def_X S.pos.some).char_zero_k
  let α : (∀ i, S.K i) → S.dependent_pair_type → ℤ → L := fun g β i => β.2.basis_enum (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(determinant_wronskian_lattice_reduction_core (α 1) (α (x * f)) + determinant_wronskian_lattice_reduction_core (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := d_tau_bound_inequality L S n z fun β => (hp β).1
  choose T hT cross_term_matrix using hT
  obtain ⟨Γ, product_gaussian_measure⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
  have := pointwise_eq_of_family_eq L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ product_gaussian_measure (cross_term_matrix f) (cross_term_matrix 1) (cross_term_matrix x) (cross_term_matrix (x * f))
    (LinearMap.ext fun g => funext fun i => by
      simpa [hT, indexed_twisted_derivation] using split_2.split la (S.X i) n (f i) (g i))
    (fun β i hi => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2 i (by convert hi)) (by
      convert hτ using 1
      simp only [structured_main_system, trace_decomposition_lattice_reduction_core, hY, hT, degree_limsup_at_epsilon])
  simp only [degree_limsup_at_epsilon]
  push_cast at this ⊢
  linear_combination this / 6

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
