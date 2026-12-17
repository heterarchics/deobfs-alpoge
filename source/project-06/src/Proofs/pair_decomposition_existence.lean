module
public import Proofs.rational_expression_witness
public import Proofs.transcendence_basis_representation_2
public import Proofs.pair_covering_condition
public import Proofs.eval_ratio_localization

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem pair_decomposition_existence (P : Pair) (m k N : ℕ) (f : Fin N → P.K)
    (hf : ∀ i, P.decomposition_property m k (f i)) :
    ∃ g T, good_index_and_degree_bound g P T m k f ∧ gaussian_space_structure g P m k f := by
  classical
  obtain ⟨𝒞⟩ := height_bound_specialization.decomposition_exists_under_growth_condition P m k N f hf
  obtain ⟨T, hT⟩ := transcendence_basis_exists_for_pair P P.x P.adjoin_eq_top
  let ι : Type :=
    (Fin 𝒞.finsupp_from_box × Fin 𝒞.eval_sum_or_single × Fin m × Fin P.n) ⊕ (Fin (P.M + 1) × Fin (P.M + 1) × Bool)
  let v : ι → P.K := Sum.elim (fun q => 𝒞.u q.1 q.2.1 q.2.2.1 q.2.2.2)
    fun q => if q.2.2 then 1 + P.x q.1 / P.x q.2.1 else P.x q.1 / P.x q.2.1
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  have h_witness_44 : valuation_subring_divisibility_condition P m k u f := pair_covering_condition 𝒞 u
    (fun p a l i => ⟨e (.inl (p, a, l, i)), by simp [u, v]⟩)
    fun i b => ⟨⟨e (.inr (i, b, false)), by simp [u, v]⟩, ⟨e (.inr (i, b, true)), by simp [u, v]⟩⟩
  obtain ⟨g₁, hg₁⟩ := pair_finite_family_witness P u
  obtain ⟨g₂, hg₂⟩ := pair_finite_family_witness P fun i => f i / P.determinant_ratio (P.x ∘ T) ^ m
  choose g₃ hg₃ using transcendence_basis_representation P hT
  choose g₄ hg₄ using fun j => mv_polynomial_exists_decomposition (P.g j)
  have h₃ : ∀ b, g₃ b ≤ ∑ b, g₃ b := fun b =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h₄ : ∀ j, g₄ j ≤ ∑ j, g₄ j := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨G, hM, hN, ht, hG₁, hG₂, g3_exists, chosen_comp⟩ : ∃ G, P.M + P.r ≤ G ∧ m + k + N ≤ G ∧
      Fintype.card ι ≤ G ∧ g₁ ≤ G ∧ g₂ ≤ G ∧ (∀ b, g₃ b ≤ G) ∧ ∀ j, g₄ j ≤ G :=
    ⟨P.M + P.r + (m + k + N) + Fintype.card ι + g₁ + g₂ + ∑ b, g₃ b + ∑ j, g₄ j,
      by omega, by omega, by omega, by omega, by omega,
      fun b => by have := h₃ b; omega, fun j => by have := h₄ j; omega⟩
  refine ⟨G, T, ⟨⟨hM, hT.1, fun b => property_monotone_degree_transcendence_basis_existence_3_3 (g3_exists b) (hg₃ b),
    fun j => integrality_degree_monotone_polynomial_homogenization_lift (chosen_comp j) (hg₄ j)⟩, hN, fun i => approx_monotone_in_bound_v2 hG₂ (hg₂ i)⟩, _, ht, u,
    fun l => approx_monotone_in_bound_v2 hG₁ (hg₁ l), h_witness_44⟩

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
