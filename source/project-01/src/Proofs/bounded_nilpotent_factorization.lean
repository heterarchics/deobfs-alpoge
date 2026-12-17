module
public import Proofs.witt_vector_filtration_4

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : smooth_nonvanishing_theta_structure K A (tree_node_tree_pullback_submodule dep → ℕ)} {D : ℕ} {n : tree_node_tree_pullback_submodule dep → ℕ → A}

variable (p c) in
structure bounded_nilpotent_factorization_data (F : smooth_nonvanishing_theta_structure K A (tree_node_tree_pullback_submodule dep → ℕ)) (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.reindex_T (shift p D)).G (filtration_submodule_transfer p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : main_product_construction p c D n = ∏ l, ∏ i ∈ Finset.range M, factorization_into_roots p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem uniform_bound_exists_multivariable_power_series_bounds [DecidableEq ι] (T : computable_with_exp_bound A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ iterated_power_tower_bounded_height_finiteness p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => iterated_power_tower_bounded_height_finiteness p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem partition_block.exists_factorization_data (h : partition_block p F D n) (hc : additive_polynomial_condition p c) : ∃ M ν, bounded_nilpotent_factorization_data p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := uniform_bound_exists_multivariable_power_series_bounds (p := p) (main_product_construction p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.main_product_is_witt_vector hc).gen_from_step_converse hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.main_product_degree_bound _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem bounded_nilpotent_factorization_data.gen_aeval_eq_mul (g : bounded_nilpotent_factorization_data p c F D n M ν) (h : partition_block p F D n) (hc : additive_polynomial_condition p c) (β : tree_node_tree_pullback_submodule dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.reindex_T (shift p D)).G (same_coeff_lt_degree p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := coeff_diff_in_filter_product hc (proj_zero_on_disjoint K) weighted_degree_condition_zero_case relation_additive_witt_vector_filtration_construction (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.reindex_T _).mono (fun _ => weighted_degree_condition_with_degree_bound.single_strict_dominance) ?_
  simpa using sub_mem (h.coefficient_filtration_bound_witt_vector_filtration_construction hc β hl) h1

theorem bounded_nilpotent_factorization_data.lead (g : bounded_nilpotent_factorization_data p c F D n M ν) (h : partition_block p F D n) (hc : additive_polynomial_condition p c) (a : spanning_communicator_condition dep) :
    ∏ β : tree_node_tree_pullback_submodule dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.reindex_T (shift p D)).G (same_coeff_lt_degree p a) := by
  have hle : ∀ a s : spanning_communicator_condition dep, same_coeff_lt_degree p a s → unique_min_weight_coeff p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.reindex_T (shift p D)).G (unique_min_weight_coeff p (Finsupp.single β 1)) := fun β =>
    (F.reindex_T _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.shifted_filtration_single β 0)
  have := (F.reindex_T (shift p D)).product_sum same_coeff_le_degree_zero hle strict_dominance_additive Finset.univ
    (fun β _ => (F.reindex_T _).graded_algebra_pow same_coeff_le_degree_zero (hn β) (a β))
    fun β _ => (F.reindex_T _).pow_diff_in_filtration same_coeff_le_degree_zero hle strict_dominance_additive (hn β) (g.gen_aeval_eq_mul h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem prod_reindex_range {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : tree_node_tree_pullback_submodule dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨family_restrict_to_inr a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem bounded_nilpotent_factorization_data.evaluation_2 (g : bounded_nilpotent_factorization_data p c F D n M ν) (h : partition_block p F D n) (hc : additive_polynomial_condition p c) (z : ι → ℤ) :
    ∏ β : tree_node_tree_pullback_submodule dep, witt_vector_product_expression c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : tree_node_tree_pullback_submodule dep, ∏ k ∈ Finset.range (β.1.2 + 1), witt_vector_product_expression c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := prime_pos (p := p)
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ w w' : tree_node_tree_pullback_submodule dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => witt_vector_product_expression c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : tree_node_tree_pullback_submodule dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [prod_reindex_range fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (int_to_witt_vector p A z) (main_product_construction p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => weier_element_evaluation_formula (proj_zero_on_disjoint K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.graded_algebra_prod_trivial _ fun l _ => F.graded_algebra_prod_trivial _ fun i _ =>
      ghost_of_integer_in_submodule hc.zero (F.graded_algebra_pow_trivial (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.graded_algebra_prod_minus_one homogeneous_poly_norm_bound_variety_ideal_tools _ fun l _ => F.graded_algebra_prod_minus_one homogeneous_poly_norm_bound_variety_ideal_tools _ fun i hi => ?_
    refine ghost_of_integer_minus_one_in_submodule hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.graded_algebra_pow_trivial (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact homogeneous_poly_norm_bound_variety_ideal_tools _ _ (hs.sum_lower_bound_witt_vector_filtration_construction (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.evaluation_product_formula_witt_vector_filtration_construction_2 hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => homogeneous_poly_norm_bound_variety_ideal_tools w w' hw) h4 h3

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
