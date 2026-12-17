module
public import Proofs.witt_vector_ghost_components
public import Proofs.witt_vector_weight_bounds

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure partition_block (F : compatible_family_truncated_gauge_approximation K A (tree_node_tree_pullback_submodule dep → ℕ)) (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : tree_node_tree_pullback_submodule dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem projection_zero_on_disjoint (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] :
    (p : A) = 0 :=
  (map_natCast (algebraMap K A) p).symm.trans (by rw [CharP.cast_eq_zero, map_zero])

variable {F : compatible_family_truncated_gauge_approximation K A (tree_node_tree_pullback_submodule dep → ℕ)} {D : ℕ} {n : tree_node_tree_pullback_submodule dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem partition_block.pow_mem_closed (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) (i s : ℕ) :
    n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) :=
  F.mono (fun _ hw => hw.trans (by rw [← Pi.single_smul, smul_eq_mul]))
    (F.pow_mem_closed singleton_predicate_is_admissible (h.mem β i) s)

omit [Fintype ι] [CharP K p] in
theorem partition_block.prime_pow_exceeds_modulus_is_zero (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 :=
  h.cut β _ <| F.mono (fun w hw => by
    rw [hw, Pi.single_eq_same, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi) (h.pow_mem_closed β i _)

variable (p c) in
def def_witt_product_neg_z (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) (β : tree_node_tree_pullback_submodule dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, witt_vector_product_expression c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem partition_block.ghost_support_bound (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) (β : tree_node_tree_pullback_submodule dep) (z : ℤ) :
    def_witt_product_neg_z p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : additive_relation fun (m : ℕ) (w : tree_node_tree_pullback_submodule dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ h₁ h₂ => ⟨Nat.add_le_add h₁.1 h₂.1, fun β' hβ' => by
      simp [h₁.2 β' hβ', h₂.2 β' hβ']⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (geometric_sum_bound_witt_vector_filtration_construction_3 D β.1.2), hw.2⟩)
    (F.mem_filtration_prod hR _ fun i _ => ?_)
  refine ghost_component_in_submodule hc.zero (fun s => ?_) _ _
  rcases lt_or_ge s (p ^ (β.1.2 + 1)) with hs | hs
  · refine F.mono (fun w hw => ?_) (h.pow_mem_closed β i s)
    subst hw
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ hs.le,
      fun β' hβ' => Pi.single_eq_of_ne hβ' _⟩
  · rw [pow_eq_zero_of_le hs (h.nil β i)]; exact zero_mem _

omit [Fintype ι] in
theorem partition_block.product_telescoping_identity (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) (β : tree_node_tree_pullback_submodule dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (z : WittVector p A) (n β i)) * def_witt_product_neg_z p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), witt_vector_product_expression c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have hinv : (∏ i ∈ Finset.range D, witt_vector_product_expression c (β.1.2 + 1) (z : WittVector p A) (n β i)) *
      def_witt_product_neg_z p c D n β z = 1 := by
    rw [def_witt_product_neg_z, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Int.cast_neg]; exact witt_char_poly_unit_product hc (projection_zero_on_disjoint K) (h.nil β i) _
  rw [← Finset.prod_subset (Finset.range_mono (by omega : D + (β.1.2 + 1) ≤ M)) fun i _ hi => ?_,
    Finset.prod_range_add, mul_right_comm, hinv, one_mul]
  rw [Finset.mem_range, not_lt] at hi
  have h0 : n β i = 0 := by simpa using h.prime_pow_exceeds_modulus_is_zero β (i := i) (k := 0) (by omega)
  rw [h0, witt_char_poly_at_zero_element hc.zero]

omit [Fintype ι] in
theorem partition_block.monic_polynomial_factorization_witt_vector_filtration_construction (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) (β : tree_node_tree_pullback_submodule dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      witt_vector_product_expression c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), Polynomial.C (c i : K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.eval_finsetSum] using
      bind_const_zero (S := K) hc.zero (prime_power_nonzero_witt_vector_filtration_construction_3 (p := p) (β.1.2 + 1))
  rw [Finset.prod_eq_single_of_mem 0 (by simp) fun k _ hk => ?_,
    ghost_component_of_p_power_expansion K hc.zero (Nat.lt_succ_self _)]
  · simp
  rw [ghost_component_of_p_power_expansion K hc.zero (Nat.lt_succ_self _),
    h.prime_pow_exceeds_modulus_is_zero β (i := D + k) (k := β.1.2) (by omega)]
  exact bind_const_zero hc.zero (prime_power_nonzero_witt_vector_filtration_construction_3 _)

variable (p) in
def shift (D : ℕ) : spanning_communicator_condition dep →+ (tree_node_tree_pullback_submodule dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := funext fun _ => by simp
  map_add' s s' := funext fun _ => by simp [mul_add]

variable (dep) in
def rule_pair_list : Finset (Σ _ : tree_node_tree_pullback_submodule dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem membership_in_bounded_set_witt_vector_filtration_construction {a : Σ _ : tree_node_tree_pullback_submodule dep, ℕ} : a ∈ rule_pair_list dep ↔ a.2 ≤ a.1.1.2 := by
  rw [rule_pair_list, Finset.mem_sigma, Finset.mem_range, Nat.lt_add_one_iff]
  exact and_iff_right (Finset.mem_univ _)

variable (p c) in
def weighted_trace (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep :=
  ∏ a ∈ rule_pair_list dep, bounded_factorial_instance p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem partition_block.shifted_ghost_single (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) (e : ℕ) :
    n β (D + e) ∈ (F.preimage_2 (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono (fun w hw => ⟨_, rfl, hw.trans (funext fun γ => ?_)⟩) (h.mem β (D + e))
  by_cases hγ : γ = β <;> simp [shift, hγ, pow_add]

omit [Fintype ι] [CharP K p] in
theorem partition_block.shifted_ghost_bounded_entry (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈
      (F.preimage_2 (shift p D)).G (coeff_ratio_eq p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.preimage_2 _).mono (fun _ hs => by rw [hs]; exact coeff_ratio_eq_single β hk) (h.shifted_ghost_single β _)

omit [Fintype ι] [CharP K p] in
theorem partition_block.nil' (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem partition_block.main_product_is_witt_vector (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p (weighted_trace p c D n) :=
  is_integral_prod_witt_vector_filtration_construction _ fun a _ => satisfies_graded_ideal_witt_constructions hc (projection_zero_on_disjoint K) _ _ (h.nil' a.1 _)

theorem partition_block.ghost_cone_inequality (h : partition_block p F D n) (u : ι → ℕ) :
    coefficient_submodule p K (weighted_trace p c D n) u ≤ (F.preimage_2 (shift p D)).G (coeff_ratio_eq p u) := by
  have hg : (F.preimage_2 (shift p D)).growth_data_exponential_sum_lattice_energy (fun I => coeff_ratio_eq p (iterated_power_tower_bounded_height_finiteness p I)) (weighted_trace p c D n) :=
    compatible_family_truncated_gauge_approximation.growth_data_exponential_sum_lattice_energy.height_prod_le (multiplicative_composition_witt_vector_filtration_construction coeff_ratio_eq_is_well_founded) _
      fun a ha => is_witt_vector_of (projection_zero_on_disjoint K) coeff_ratio_eq_is_well_founded (h.shifted_ghost_bounded_entry a.1 (membership_in_bounded_set_witt_vector_filtration_construction.1 ha))
  rw [coefficient_submodule, Submodule.span_le]
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem partition_block.evaluation_product_formula_witt_vector_filtration_construction_3 (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) (z : ι → ℤ) :
    ev A dep (int_to_witt_vector p A z) (weighted_trace p c D n) =
      ∏ β : tree_node_tree_pullback_submodule dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        witt_vector_product_expression c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [weighted_trace, map_prod, rule_pair_list, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect
    (fun k => witt_vector_product_expression c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [evaluation_of_witt_ghost (projection_zero_on_disjoint K), witt_char_poly_stabilizes hc.zero β.2 _ (h.nil β _), Nat.add_sub_cancel]

theorem partition_block.coeff_minus_component_in_cone (h : partition_block p F D n) (hc : witt_vector_multiplicative_function p c) (β : tree_node_tree_pullback_submodule dep) (hl : 0 < dep β.1.1) :
    (weighted_trace p c D n).coeff (Finsupp.single (extract_pl_or_u β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.preimage_2 (shift p D)).G (weighted_degree_condition_with_degree_bound p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  have hm : (⟨β, β.1.2⟩ : Σ _ : tree_node_tree_pullback_submodule dep, ℕ) ∈ rule_pair_list dep := membership_in_bounded_set_witt_vector_filtration_construction.2 le_rfl
  have key : (weighted_trace p c D n).coeff _ - _ ∈ _ :=
    coeff_subtraction_product hc (projection_zero_on_disjoint K) coeff_ratio_eq_is_well_founded coeff_ratio_eq_add (rule_pair_list dep) (L := fun a => a.1.1.1)
      (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
      (fun a ha => h.shifted_ghost_bounded_entry a.1 (membership_in_bounded_set_witt_vector_filtration_construction.1 ha)) (fun a _ => h.nil' a.1 _) hl
      (dep β.1.1 - 1 - β.1.2)
  rw [← Finset.add_sum_erase _ _ hm, ← sub_sub] at key
  have := (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 key
  · convert this using 3; simp
  rintro ⟨γ, k⟩ ha
  obtain ⟨kernel_nonzero, hk⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := membership_in_bounded_set_witt_vector_filtration_construction.1 hk
  dsimp only
  split_ifs with h_house_bound_3
  · obtain ⟨hl', he⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := h_house_bound_3
    have hkj : k = β.1.2 := by have := γ.2; have := β.2; have := congrArg dep hl'; omega
    have hpos : γ.1.2 - k ≠ 0 := fun h0 => kernel_nonzero (by
      obtain rfl : γ = β := Subtype.ext (Prod.ext hl' (by omega))
      rw [hkj])
    refine (F.preimage_2 _).mono (fun s hs => ?_) (h.shifted_ghost_single γ _)
    rw [hs, weighted_degree_condition_with_degree_bound, Finsupp.degree_single, ← he, ← hl']
    exact ⟨coeff_ratio_eq_single γ hk, Nat.one_lt_pow hpos (Fact.out : p.Prime).one_lt⟩
  · exact zero_mem _

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
