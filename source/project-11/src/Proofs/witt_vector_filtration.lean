module
public import Proofs.witt_vector_frobenius_2
public import Proofs.witt_vector_filtration_3

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure partition_block (F : good_tuple_structure_truncated_gauge_approximation K A (tree_node_tree_pullback_submodule dep → ℕ)) (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : tree_node_tree_pullback_submodule dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem proj_zero_on_disjoint (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]

variable {F : good_tuple_structure_truncated_gauge_approximation K A (tree_node_tree_pullback_submodule dep → ℕ)} {D : ℕ} {n : tree_node_tree_pullback_submodule dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem partition_block.graded_algebra_pow (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) (i s : ℕ) : n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) := by
  have := F.graded_algebra_pow graph_is_additive_relation (h.mem β i) s
  rwa [← Pi.single_smul, smul_eq_mul] at this

omit [Fintype ι] [CharP K p] in
theorem partition_block.prime_pow_exceeds_modulus_is_zero (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 := by
  refine h.cut β _ (F.mono ?_ (h.graded_algebra_pow β i _))
  rintro w rfl
  rw [Pi.single_eq_same, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi

variable (p c) in
def def_witt_product_neg_z (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) (β : tree_node_tree_pullback_submodule dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, witt_vector_product_expression c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem partition_block.def_witt_product_neg_z_filtration (h : partition_block p F D n) (hc : additive_polynomial_condition p c) (β : tree_node_tree_pullback_submodule dep) (z : ℤ) :
    def_witt_product_neg_z p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : additive_relation fun (m : ℕ) (w : tree_node_tree_pullback_submodule dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (geometric_sum_bound_witt_vector_filtration_construction_2 D β.1.2), hw.2⟩) (F.graded_algebra_finset_prod hR _ fun i _ => ?_)
  refine ghost_of_integer_in_submodule hc.zero (fun s => ?_) _ _
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.graded_algebra_pow β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

omit [Fintype ι] in
theorem partition_block.witt_product_cancellation (h : partition_block p F D n) (hc : additive_polynomial_condition p c) (β : tree_node_tree_pullback_submodule dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (z : WittVector p A) (n β i)) * def_witt_product_neg_z p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), witt_vector_product_expression c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)), witt_vector_product_expression c (β.1.2 + 1) (z : WittVector p A) (n β i) =
      ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (z : WittVector p A) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono hM) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.prime_pow_exceeds_modulus_is_zero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, ghost_coeff_zeroth_is_one hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, def_witt_product_neg_z, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [Int.cast_neg]
  exact ghost_inverse_pair_mod_p hc (proj_zero_on_disjoint K) (h.nil β i) _

omit [Fintype ι] in
theorem partition_block.witt_product_polynomial_eval (h : partition_block p F D n) (hc : additive_polynomial_condition p c) (β : tree_node_tree_pullback_submodule dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      witt_vector_product_expression c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), (c i : Polynomial K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa using finset_sum_const (S := K) hc.zero (prime_power_nonzero_witt_vector_filtration_construction_2 (p := p) (β.1.2 + 1))
  · rw [Finset.prod_range_succ', Finset.prod_eq_one, one_mul, add_zero, ghost_of_p_power_witt_vector K hc.zero (Nat.lt_succ_self _)]
    · simp
    · intro k _
      rw [ghost_of_p_power_witt_vector K hc.zero (Nat.lt_succ_self _), h.prime_pow_exceeds_modulus_is_zero β (by omega)]
      exact finset_sum_const hc.zero (prime_power_nonzero_witt_vector_filtration_construction_2 _)

variable (p) in
def shift (D : ℕ) : grid_index_type dep →+ (tree_node_tree_pullback_submodule dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [mul_add]

variable (dep) in
def fiber_sum_over_index : Finset (Σ _ : tree_node_tree_pullback_submodule dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem index_finset_membership {a : Σ _ : tree_node_tree_pullback_submodule dep, ℕ} : a ∈ fiber_sum_over_index dep ↔ a.2 ≤ a.1.1.2 := by
  simp [fiber_sum_over_index]

variable (p c) in
def main_product_construction (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) : computable_with_exp_bound A dep :=
  ∏ a ∈ fiber_sum_over_index dep, bool_case_object p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem partition_block.shifted_filtration_single (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) (e : ℕ) :
    n β (D + e) ∈ (F.reindex_T (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono ?_ (h.mem β _)
  rintro w rfl
  refine ⟨_, rfl, funext fun γ => ?_⟩
  by_cases hγ : γ = β
  · simp [shift, hγ, pow_add]
  · simp [shift, hγ]

omit [Fintype ι] [CharP K p] in
theorem partition_block.shifted_filtration_witt_bound (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈ (F.reindex_T (shift p D)).G (filtration_submodule_transfer p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.reindex_T _).mono (fun _ hs => hs ▸ single_index_relation β hk) (h.shifted_filtration_single β _)

omit [Fintype ι] [CharP K p] in
theorem partition_block.nil' (h : partition_block p F D n) (β : tree_node_tree_pullback_submodule dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem partition_block.main_product_is_witt_vector (h : partition_block p F D n) (hc : additive_polynomial_condition p c) : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p (main_product_construction p c D n) :=
  product_of_weier_elements_is_weier _ fun a _ => witt_is_witt_element hc (proj_zero_on_disjoint K) _ _ (h.nil' a.1 _)

theorem partition_block.main_product_degree_bound (h : partition_block p F D n) (u : ι → ℕ) :
    divided_power_coefficient_submodule p K (main_product_construction p c D n) u ≤ (F.reindex_T (shift p D)).G (filtration_submodule_transfer p u) := by
  have hg : (F.reindex_T (shift p D)).filtration_data_structure_module_map_teichmuller (fun I => filtration_submodule_transfer p (level_weight p I)) (main_product_construction p c D n) :=
    good_tuple_structure_truncated_gauge_approximation.filtration_data_structure_module_map_teichmuller.finset_prod_x (compose_valuation_with_map weighted_degree_condition_zero_case) _
      fun a ha => teichmuller_coeff_in_hom (proj_zero_on_disjoint K) weighted_degree_condition_zero_case (h.shifted_filtration_witt_bound a.1 (index_finset_membership.1 ha))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem partition_block.evaluation_product_formula_witt_vector_filtration_construction_2 (h : partition_block p F D n) (hc : additive_polynomial_condition p c) (z : ι → ℤ) :
    ev A dep (int_to_witt_vector p A z) (main_product_construction p c D n) =
      ∏ β : tree_node_tree_pullback_submodule dep, ∏ k ∈ Finset.range (β.1.2 + 1), witt_vector_product_expression c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [main_product_construction, map_prod, fiber_sum_over_index, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by
    rw [Finset.mem_range] at hk
    omega
  rw [weier_element_evaluation_formula (proj_zero_on_disjoint K), ghost_stabilizes_for_nilpotent hc.zero β.2 _ (h.nil β _), e]

theorem partition_block.coefficient_filtration_bound_witt_vector_filtration_construction (h : partition_block p F D n) (hc : additive_polynomial_condition p c) (β : tree_node_tree_pullback_submodule dep) (hl : 0 < dep β.1.1) :
    (main_product_construction p c D n).coeff (Finsupp.single (extract_pl_or_u β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.reindex_T (shift p D)).G (weighted_degree_condition_with_degree_bound p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  classical
  have h1 := coeff_diff_in_filter_product hc (proj_zero_on_disjoint K) weighted_degree_condition_zero_case relation_additive_witt_vector_filtration_construction (fiber_sum_over_index dep) (L := fun a => a.1.1.1)
    (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
    (fun a ha => h.shifted_filtration_witt_bound a.1 (index_finset_membership.1 ha)) (fun a _ => h.nil' a.1 _) hl (dep β.1.1 - 1 - β.1.2)
  have hm : (⟨β, β.1.2⟩ : Σ _ : tree_node_tree_pullback_submodule dep, ℕ) ∈ fiber_sum_over_index dep := index_finset_membership.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hm, ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self, add_zero, ← sub_sub] at h1
  refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 h1
  rintro ⟨γ, k⟩ ha
  obtain ⟨kernel_nonzero, ha⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := index_finset_membership.1 ha
  split_ifs with he
  swap
  · exact zero_mem _
  obtain ⟨he, coroot_commutes_with_other_e⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := he
  have hγ := γ.2
  have hβ := β.2
  have hd : dep γ.1.1 = dep β.1.1 := by rw [he]
  have h_k_eq_beta : k = β.1.2 := by omega
  have hlt : γ.1.2 - k ≠ 0 := fun e0 => kernel_nonzero (by
    have : γ = β := Subtype.ext (Prod.ext he (by omega))
    rw [this, h_k_eq_beta])
  refine (F.reindex_T _).mono ?_ (h.shifted_filtration_single γ _)
  rintro s rfl
  refine ⟨by rw [← coroot_commutes_with_other_e, ← he]; exact single_index_relation γ hk, ?_⟩
  rw [Finsupp.degree_single]
  exact Nat.one_lt_pow hlt (Fact.out : p.Prime).one_lt

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
