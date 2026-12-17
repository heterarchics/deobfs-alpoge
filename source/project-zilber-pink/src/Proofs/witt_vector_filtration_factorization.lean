module
public import Proofs.witt_vector_filtration_3

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : compatible_family_truncated_gauge_approximation K A (tree_node_tree_pullback_submodule dep → ℕ)} {D : ℕ} {n : tree_node_tree_pullback_submodule dep → ℕ → A}


variable (p c) in
structure filtration_factorization_data (F : compatible_family_truncated_gauge_approximation K A (tree_node_tree_pullback_submodule dep → ℕ)) (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) (M : ℕ)
    (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.preimage_2 (shift p D)).G (coeff_ratio_eq p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : weighted_trace p c D n = ∏ l, ∏ i ∈ Finset.range M, bounded_factorial_instance p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem inverse_error_bounded [DecidableEq ι] (T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ iterated_power_tower_bounded_height_finiteness p I l → T.coeff I = 0 := by
  obtain ⟨N, hN⟩ := (T.support.image fun I => ∑ l, iterated_power_tower_bounded_height_finiteness p I l).exists_le
  refine ⟨N + ∑ l, dep l, fun l => le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ l)),
    fun I l h => by_contra fun hI => ?_⟩
  have := (Finset.single_le_sum (f := iterated_power_tower_bounded_height_finiteness p I) (by simp) (Finset.mem_univ l)).trans
    (hN _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hI)))
  have := Nat.lt_pow_self (n := N + ∑ l, dep l) (Fact.out : p.Prime).one_lt
  omega

theorem partition_block.filtration_factorization_exists (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) : ∃ M ν, filtration_factorization_data p c F D n M ν := by
  obtain ⟨M, hd, hM⟩ := inverse_error_bounded (p := p) (weighted_trace p c D n)
  obtain ⟨ν, hm, hn, e⟩ := (h.main_product_is_witt_vector hc).bounded_factorization hc K M hM
  exact ⟨M, ν, hd, fun l i => h.ghost_cone_inequality _ (hm l i), hn, e⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem filtration_factorization_data.filtration_single_index_membership (g : filtration_factorization_data p c F D n M ν) (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) (β : tree_node_tree_pullback_submodule dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈
      (F.preimage_2 (shift p D)).G (coeff_le_and_norm_lt p (Finsupp.single β 1)) := by
  have hl : 0 < dep β.1.1 := (Nat.zero_le _).trans_lt β.2
  have hi : dep β.1.1 - 1 - β.1.2 < M := by have := β.2; have := g.le β.1.1; omega
  have h1 := coeff_subtraction_product (c := c) hc (projection_zero_on_disjoint K) coeff_ratio_eq_is_well_founded coeff_ratio_eq_add
    (F := F.preimage_2 (shift p D)) (Finset.univ ×ˢ Finset.range M)
    (fun a _ => g.mem a.1 a.2) (fun a _ => g.nil a.1 a.2) hl
    (dep β.1.1 - 1 - β.1.2)
  simp only [Finset.prod_product, ← g.eq, Finset.sum_product_right, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.mem_range, hi, if_true] at h1
  have h2 := sub_mem (h.coeff_minus_component_in_cone hc β hl) h1
  rw [sub_sub_sub_cancel_left] at h2
  exact (F.preimage_2 _).mono (fun _ hs => weighted_degree_condition_with_degree_bound.implies_coeff_le_norm_lt_single hs) h2

theorem filtration_factorization_data.lead (g : filtration_factorization_data p c F D n M ν) (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) (a : spanning_communicator_condition dep) :
    ∏ β : tree_node_tree_pullback_submodule dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.preimage_2 (shift p D)).G (coeff_le_and_norm_lt p a) := by
  have hy : ∀ β, n β D ∈ (F.preimage_2 (shift p D)).G (bounded_valuation_data p (Finsupp.single β 1)) := fun β =>
    (F.preimage_2 _).mono (fun s hs => by rw [hs, pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩)
      (h.shifted_ghost_single β 0)
  have key := (F.preimage_2 (shift p D)).product_difference_in_graded (R' := coeff_le_and_norm_lt p) coeff_le_and_norm_le_is_well_founded (fun _ _ h => ⟨h.1, h.2.le⟩)
    coeff_le_norm_lt_add Finset.univ (a := fun β => a β • Finsupp.single β 1)
    (x := fun β => ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β) (y := fun β => n β D ^ a β)
    (fun β _ => (F.preimage_2 _).pow_mem_closed coeff_le_and_norm_le_is_well_founded (hy β) _) fun β _ =>
      (F.preimage_2 _).power_difference_in_graded (R' := coeff_le_and_norm_lt p) coeff_le_and_norm_le_is_well_founded (fun _ _ h => ⟨h.1, h.2.le⟩) coeff_le_norm_lt_add (hy β)
        (g.filtration_single_index_membership h hc β) _
  simpa only [Finsupp.smul_single_one, Finsupp.univ_sum_single] using key

omit [DecidableEq ι] in
theorem reindex_double_product {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : tree_node_tree_pullback_submodule dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  refine Eq.trans ?_ (Finset.prod_sigma Finset.univ (fun l => Finset.range (dep l))
    (fun x => g x.1 x.2))
  exact Finset.prod_bij' (fun β _ => ⟨β.1.1, β.1.2⟩) (fun x hx => ⟨(x.1, x.2), by simpa using hx⟩)
    (fun β _ => by simpa using β.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

private theorem filtration_product_difference_membership {S : (tree_node_tree_pullback_submodule dep → ℕ) → Prop} (hS : ∀ w w', S w → S (w + w'))
    (E : ι → ℕ → A) (hE : ∀ l i, E l i ∈ F.G fun _ => True)
    (h_k_exists_3 : ∀ l i, dep l ≤ i → E l i - 1 ∈ F.G S) (hM : ∀ l, dep l ≤ M) :
    ∏ β : tree_node_tree_pullback_submodule dep, E β.1.1 (dep β.1.1 - 1 - β.1.2) - ∏ l, ∏ i ∈ Finset.range M, E l i ∈ F.G S := by
  have e : ∀ l, ∏ i ∈ Finset.range M, E l i =
      (∏ k ∈ Finset.range (dep l), E l (dep l - 1 - k)) * ∏ i ∈ Finset.Ico (dep l) M, E l i :=
    fun l => by rw [Finset.prod_range_reflect (E l), Finset.prod_range_mul_prod_Ico _ (hM l)]
  rw [reindex_double_product fun l k => E l (dep l - 1 - k), Finset.prod_congr rfl fun l _ => e l,
    Finset.prod_mul_distrib, show ∀ x q : A, x - x * q = -((q - 1) * x) from fun _ _ => by ring]
  exact neg_mem (F.mul (fun w w' hw _ => hS w w' hw)
    (F.product_minus_one_in_graded hS _ fun l _ => F.product_minus_one_in_graded hS _ fun i hi =>
      h_k_exists_3 l i (Finset.mem_Ico.1 hi).1)
    (F.product_in_trivial_graded _ fun l _ => F.product_in_trivial_graded _ fun i _ => hE l _))

theorem filtration_factorization_data.pointwise_algebraic_independence_and_height_bound (g : filtration_factorization_data p c F D n M ν) (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) (z : ι → ℤ) :
    ∏ β : tree_node_tree_pullback_submodule dep, witt_vector_product_expression c (dep β.1.1) (z β.1.1 : WittVector p A)
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : tree_node_tree_pullback_submodule dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        witt_vector_product_expression c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  rw [← h.evaluation_product_formula_witt_vector_filtration_construction_3 hc z, g.eq]
  simp only [map_prod, evaluation_of_witt_ghost (projection_zero_on_disjoint (A := A) K)]
  refine filtration_product_difference_membership (fun w w' hw => hw.trans (Finset.sum_le_sum fun β _ => by gcongr; simp))
    (fun l i => witt_vector_product_expression c (dep l) (z l : WittVector p A) (ν l i))
    (fun l i => ghost_component_in_submodule (p := p) hc.zero
      (F.power_in_trivial_graded (F.mono (fun _ _ => trivial) (g.mem l i))) _ _)
    (fun l i hi => ghost_component_minus_one_in_submodule (p := p) hc.zero (fun s => ?_) _ _) g.le
  have := (F.preimage_2 (shift p D)).pow_mem_closed coeff_ratio_eq_is_well_founded (g.mem l i) (s + 1)
  rw [← Pi.single_smul, smul_eq_mul] at this
  refine F.mono ?_ this
  rintro w ⟨s', hs', rfl⟩
  exact hs'.sum_bounded_by ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi).trans
    (Nat.le_mul_of_pos_left _ s.succ_pos)) D

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
