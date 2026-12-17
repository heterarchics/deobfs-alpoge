module

public import Proofs.modular_pair_indicators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def shear_map (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : transfer_structure_congruence p j :=
  let t : finsupp_zmod_p_pow p j →ₗ[ZMod (p ^ (j + 1))] finsupp_zmod_p_pow p j :=
    (Finsupp.lapply a).smulRight (single_finsupp_probabilistic_independence_bounds b) + (Finsupp.lapply c).smulRight (single_finsupp_probabilistic_independence_bounds d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem unipotent_transvection_apply {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : finsupp_zmod_p_pow p j) :
    (shear_map p j h).1 x = x + (x a • single_finsupp_probabilistic_independence_bounds b + x c • single_finsupp_probabilistic_independence_bounds d) := rfl
def swap_indices (p j a b : ℕ) : transfer_structure_congruence p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem swap_indices_single (a b l : ℕ) : (swap_indices p j a b).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap a b l) := by simp [swap_indices]

def transvection_even_odd (p j i : ℕ) : transfer_structure_congruence p j := shear_map p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def transvection_zero_one (p j i : ℕ) : transfer_structure_congruence p j := shear_map p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def double_swap_composite (p j i : ℕ) : transfer_structure_congruence p j := swap_indices p j 0 (2 * i + 2) * swap_indices p j 1 (2 * i + 3)

theorem operator_mul_apply (g h : transfer_structure_congruence p j) (l : ℕ) : step_update (g * h) l = g.1 (step_update h l) := rfl
theorem transvection_even_odd_action (i : ℕ) : step_update (transvection_even_odd p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧
    step_update (transvection_even_odd p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → step_update (transvection_even_odd p j i) l = single_finsupp_probabilistic_independence_bounds l :=
  ⟨by rw [add_comm (single_finsupp_probabilistic_independence_bounds 0)]; simp [transvection_even_odd, unipotent_transvection_apply], by rw [add_comm (single_finsupp_probabilistic_independence_bounds 1)]; simp [transvection_even_odd, unipotent_transvection_apply], fun l h h' => by
    simp [transvection_even_odd, unipotent_transvection_apply, h.symm, h'.symm]⟩
theorem transvection_zero_one_action (i : ℕ) : step_update (transvection_zero_one p j i) 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧ step_update (transvection_zero_one p j i) 1 = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → step_update (transvection_zero_one p j i) l = single_finsupp_probabilistic_independence_bounds l :=
  ⟨by simp [transvection_zero_one, unipotent_transvection_apply], by simp [transvection_zero_one, unipotent_transvection_apply], fun l h h' => by
    simp [transvection_zero_one, unipotent_transvection_apply, h.symm, h'.symm]⟩
theorem double_swap_action (i : ℕ) : step_update (double_swap_composite p j i) 0 = single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧ step_update (double_swap_composite p j i) 1 = single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    step_update (double_swap_composite p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds 0 ∧ step_update (double_swap_composite p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → step_update (double_swap_composite p j i) l = single_finsupp_probabilistic_independence_bounds l := by
  simp +contextual [double_swap_composite, operator_mul_apply, swap_indices_single, Equiv.swap_apply_def]
end Frames

theorem module_equiv_commutes (g : transfer_structure_congruence p j) (a : finsupp_zmod_p_pow p j) : loc_rename (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g) (lift_to_zmod_p_pow a) = lift_to_zmod_p_pow (g.1 a) := renaming_hom_commutes_with_eval even_embedding (prime_pow_ge_two p j) g a
def pair_construction_modular_pair_constructions (g : transfer_structure_congruence p j) (a b : ℕ) : partition_block := ⟨valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g, pair_index_finset p j a b⟩
theorem pair_is_relation (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) : (pair_construction_modular_pair_constructions g a b).Is (prod_mk_2 (lift_to_zmod_p_pow (step_update g a)) (lift_to_zmod_p_pow (step_update g b))) := by
  rw [partition_block.Is, ← module_equiv_commutes, ← module_equiv_commutes]
  exact (rename_ker_eq_move (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g) (pair_zmod_lift p j a b)).trans (congrArg _ (pair_relation_modular_pair_constructions h).is)
theorem pair_valuation_decomposition (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) :
    (pair_construction_modular_pair_constructions g a b).neg_mem_2 W = (mk_pair_via_embedding even_embedding g a).neg_mem_2 W ⊞₂ (mk_pair_via_embedding even_embedding g b).neg_mem_2 W :=
  (disjoint_union_orthogonality (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g) (by simpa [index_injective_modular_pair_constructions] using h)).two_element_finset.2.1
theorem lattice_condition_holds (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) : uniform_random_variable (prod_mk_2 (lift_to_zmod_p_pow (step_update g a)) (lift_to_zmod_p_pow (step_update g b))) := by
  rw [← module_equiv_commutes, ← module_equiv_commutes]
  exact (pair_relation_modular_pair_constructions h).pair_AD_satisfies.loc_rename _

theorem pair_index_formula (i : ℕ) : (pair_construction_modular_pair_constructions (transvection_even_odd p j i) 0 1).neg_mem_2 W = zmod_pair_indicator W j (2 * i + 2) (2 * i + 3) := by
  have reindex_chain : Renaming (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (transvection_even_odd p j i)).1 (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) := by
    refine (renaming_preservation_under_finsupp_fixed_points even_embedding (prime_pow_ge_two p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (transvection_even_odd_action i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j)) (g₂ := single_finsupp_probabilistic_independence_bounds (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p j)) (g₂ := single_finsupp_probabilistic_independence_bounds (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (transvection_even_odd_action i).1] at s₁
    rw [← (transvection_even_odd_action i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [pair_index_finset]
    · simp [pair_index_finset]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [pair_index_finset, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [pair_index_finset, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (disjoint_union_orthogonality (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (transvection_even_odd p j i))
    (disjoint_pair_finsets (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).two_element_finset (W := W)
  rw [pair_construction_modular_pair_constructions, s.2.2, ← pair_construction_modular_pair_constructions, (pair_is_relation _ (by omega)).top,
    partition_block.depends_on_block_move_decomposition (B := ⟨_, _⟩) (B' := partition_block.identity_basis _) reindex_chain.perm_moves_index_set.2,
    eq_modular_pair_constructions, (transvection_even_odd_action i).1, (transvection_even_odd_action i).2.1, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, eval_poly_add_gl2_transform_polynomials]
  rfl
theorem pair_is_property (i : ℕ) : (pair_construction_modular_pair_constructions (transvection_even_odd p j i) 0 1).Is (pair_zmod_lift p j 0 1) := by
  have := pair_is_relation (transvection_even_odd p j i) zero_ne_one
  rwa [(transvection_even_odd_action i).2.2 0 (by omega) (by omega), (transvection_even_odd_action i).2.2 1 (by omega) (by omega)] at this

theorem eq_iff_eval_eq {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : product_finite_type) : mv_polynomial_var_image q l x = mv_polynomial_var_image q l y ↔ x (index_shift_fn q l) = y (index_shift_fn q l) := by
  have : Setoid.ker (mv_polynomial_var_image q l) x y ↔ submodule_family_from_aux {index_shift_fn q l} x y := by rw [specific_block_is_configuration hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem swap_preserves_span {g : transfer_structure_congruence p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : step_update g m = single_finsupp_probabilistic_independence_bounds 0) (h₁ : step_update g m' = single_finsupp_probabilistic_independence_bounds 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → step_update g l = single_finsupp_probabilistic_independence_bounds l) : (pair_construction_modular_pair_constructions g 0 1).block_to_move_alt = sqrt_2 (pair_index_finset p j m m') := by
  obtain ⟨d, hd⟩ := (eventually_stabilizing_equiv.stabilized_up_to_eventually g).exists
  have reindex_chain := (renaming_hom_respects_renaming even_embedding (prime_pow_ge_two p j) hd).one_inv_x
  ext x y
  have named : ∀ l l', step_update g l = single_finsupp_probabilistic_independence_bounds l' → ((valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g).1.symm x (param_b_k p j l) = (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g).1.symm y (param_b_k p j l) ↔
      x (param_b_k p j l') = y (param_b_k p j l')) := fun l l' e => by
    rw [← eq_iff_eval_eq (prime_pow_ge_two p j), ← eq_iff_eval_eq (prime_pow_ge_two p j), ← modular_function_expansion, ← modular_function_expansion]
    have := module_equiv_commutes g (single_finsupp_probabilistic_independence_bounds l)
    rw [show g.1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l' from e] at this
    rw [modular_function_lifted_from_index, modular_function_lifted_from_index, ← this]
    rfl
  have other : ∀ n, (∀ l, param_b_k p j l ≠ n) → ∀ z, (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g).1.symm z n = z n := fun n hn z =>
    congrFun (reindex_chain.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have tail_span : ∀ a b n, (∀ l, param_b_k p j l ≠ n) → n ∉ pair_index_finset p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, param_b_k p j l ∉ pair_index_finset p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [pair_index_finset, index_injective_modular_pair_constructions]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, param_b_k p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, tail_span 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, param_b_k p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, tail_span m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, param_b_k p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem exists_new_index_pair (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ m, ∀ i ≥ m, Disjoint (pair_index_finset p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → param_b_k p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [pair_index_finset, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem single_neg_scalar_action (g : transfer_structure_congruence p j) (a : ℕ) (θ : ℝ≥0) :
    V_sum W even_embedding g (Finsupp.single a (-(θ : ℝ))) = θ • (mk_pair_via_embedding even_embedding g a).neg_mem_2 W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [V_sum, box_finset_sum]
  · rw [V_sum, Finsupp.support_single _ (by simpa using h), finsum_single_eq (Finset.mem_singleton_self a) (by simp)]
    simp [tag_of, Real.toNNReal_of_nonpos]

def finsupp_sum_single (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem finsupp_sum_single_eval (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : finsupp_sum_single s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [finsupp_sum_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem finsupp_sum_pair_split {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : finsupp_sum_single {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev multiplicative_submultiplicative (g : transfer_structure_congruence p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (step_update g '' s)
omit [Fact p.Prime] in
theorem span_pair_equality {g g' : transfer_structure_congruence p j} {a b a' b' : ℕ} (h : step_update g a = step_update g' a') (h' : step_update g b = step_update g' b') :
    multiplicative_submultiplicative g {a, b} = multiplicative_submultiplicative g' {a', b'} := by simp only [multiplicative_submultiplicative, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem smul_mem_scaled_span (g : transfer_structure_congruence p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : step_update g l ∈ multiplicative_submultiplicative g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem mutual_span_equality {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, step_update g l ∈ multiplicative_submultiplicative g' s') (h' : ∀ l ∈ s', step_update g' l ∈ multiplicative_submultiplicative g s) :
    multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def closure_of_finsupp_set (G : modular_function_space W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | eventually_approximation_probabilistic_independence_bounds G g (finsupp_sum_single s ϱ) x}

theorem closure_of_finsupp_set.closure_subset_range {G : modular_function_space W j} {g : transfer_structure_congruence p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ closure_of_finsupp_set G g s ϱ) : x ∈ closure_approximable_set G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem membership_implies_in_set {G : modular_function_space W j} {g : transfer_structure_congruence p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : eventually_approximation_probabilistic_independence_bounds G g β x) : x ∈ closure_approximable_set G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem predicate_invariant_under_equiv_modular_pair_constructions (e : multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s') (hx : eventually_approximation_probabilistic_independence_bounds G g (finsupp_sum_single s ϱ) x) : eventually_approximation_probabilistic_independence_bounds G g' (finsupp_sum_single s' ϱ) x :=
  hx.congr h hG (span_equal_implies_map_equal h hG g g' s s' e ϱ _ _ (finsupp_sum_single_eval s ϱ) (finsupp_sum_single_eval s' ϱ))
theorem closure_of_finsupp_set.span_scaled_image (e : multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s') (hx : x ∈ closure_of_finsupp_set G g s ϱ) : x ∈ closure_of_finsupp_set G g' s' ϱ :=
  closure_mono (fun _ hx => predicate_invariant_under_equiv_modular_pair_constructions h hG e hx) hx
theorem closure_of_finsupp_set.move (hx : x ∈ closure_of_finsupp_set G g s ϱ) (g' : transfer_structure_congruence p j) : valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g' • x ∈ closure_of_finsupp_set G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g')).continuous hx fun _ hx => hx.move h hG g'
theorem closure_of_finsupp_set.box (hd : Disjoint s s') (hx : x ∈ closure_of_finsupp_set G g s ϱ) (hy : y ∈ closure_of_finsupp_set G g s' ϱ) : x ⊞₂ y ∈ closure_of_finsupp_set G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) infop_continuous hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, finsupp_sum_single, Finset.sum_union hd]
    exact hx.box h hG hy

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
