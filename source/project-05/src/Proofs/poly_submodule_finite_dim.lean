module

public import Proofs.dual_module_eventually_fixing

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
variable {p : ℕ} [Fact p.Prime]

abbrev multiplicative_submultiplicative (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (finsupp_zmod_p p)
abbrev span_single (d : finsupp_zmod_p p) : multiplicative_submultiplicative p := span (ZMod p) {d}
abbrev mv_polynomial_var_image (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : multiplicative_submultiplicative p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : multiplicative_submultiplicative p := mv_polynomial_var_image p (Finset.range n)

theorem mem_supported_iff_coeff_zero {s : Finset ℕ} {v : finsupp_zmod_p p} : v ∈ mv_polynomial_var_image p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem mem_bounded_degree_iff_epsilon_choice_greedy_basis {n : ℕ} {v : finsupp_zmod_p p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [mem_supported_iff_coeff_zero]
theorem coeff_map_id (i : ℕ) (v : finsupp_zmod_p p) : dual_eval_map p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (mv_polynomial_var_image p s) := by
  rw [mv_polynomial_var_image, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem supported_empty_is_bot_epsilon_choice_greedy_basis_2 : mv_polynomial_var_image p ∅ = ⊥ := by simp [mv_polynomial_var_image]
theorem supported_insert_decompose (i : ℕ) (s : Finset ℕ) : mv_polynomial_var_image p (insert i s) = span_single (e p i) ⊔ mv_polynomial_var_image p s := by
  rw [mv_polynomial_var_image, mv_polynomial_var_image, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem mem_span_single_iff_mem_finset {i : ℕ} {s : Finset ℕ} : e p i ∈ mv_polynomial_var_image p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => mem_supported_iff_coeff_zero.2 fun j hj => ?_⟩
  · simpa [e] using mem_supported_iff_coeff_zero.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem span_erase_meet_kernel_eq_span_erase (s : Finset ℕ) (i : ℕ) : mv_polynomial_var_image p s ⊓ LinearMap.ker (dual_eval_map p i) = mv_polynomial_var_image p (s.erase i) := by
  ext v
  simp only [mem_inf, mem_supported_iff_coeff_zero, LinearMap.mem_ker, coeff_map_id, Finset.mem_erase]
  grind

theorem eventually_in_approximating_subspace (v : finsupp_zmod_p p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine mem_bounded_degree_iff_epsilon_choice_greedy_basis.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem eventually_contains_finite_dim_subspace_epsilon_choice_greedy_basis_2 (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => eventually_in_approximating_subspace v] with n hn using span_le.2 hn

theorem span_outside_dim_increases_by_one {B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] {d : finsupp_zmod_p p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(span_single d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (span_single d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem span_inside_meet_kernel_eq_subspace {B : multiplicative_submultiplicative p} {d : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hd : d ∈ B) (h : φ d ≠ 0) :
    span_single d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v boolean_component_weight => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem boolean_component_weight (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_2 {B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] {d : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← span_outside_dim_increases_by_one (d := d) fun h' => h (mem_inf.1 h').2, span_inside_meet_kernel_eq_subspace hd h]
theorem span_membership_symmetry {C : multiplicative_submultiplicative p} {u v : finsupp_zmod_p p} (hu : u ∉ C) (boolean_component_weight : v ∉ span_single u ⊔ C) : u ∉ span_single v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine boolean_component_weight (((span_single u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem weight_induction_step {P : multiplicative_submultiplicative p → Prop} {C B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (span_single d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (finsupp_zmod_p p), (t : Set (finsupp_zmod_p p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (finsupp_zmod_p p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem zmodq_module_extension {B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] {d : finsupp_zmod_p p} (hd : d ∉ B) :
    ∃ φ : monic_homogeneous_degree_condition p, is_nonzero_vanishing_eventually p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((eventually_contains_finite_dim_subspace_epsilon_choice_greedy_basis_2 B).and (eventually_in_approximating_subspace d)).exists
  let φ : monic_homogeneous_degree_condition p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v boolean_component_weight => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, boolean_component_weight⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, boolean_component_weight⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v boolean_component_weight => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB boolean_component_weight), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem boolean_component_weight), mul_zero]
theorem exists_periodic_extremal_path {B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] {d : finsupp_zmod_p p} (hd : d ∉ B) : ∃ g : eventually_basis_fixing_subgroup p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (swap_as_eventually_basis_fixing_element p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := zmodq_module_extension hd
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [eventually_contains_finite_dim_subspace_epsilon_choice_greedy_basis_2 (B.map (g⁻¹).1.toLinearMap)] with n hn v boolean_component_weight
  have tail_span : v n = 0 := mem_bounded_degree_iff_epsilon_choice_greedy_basis.1 (hn boolean_component_weight) n le_rfl
  have of_target : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := boolean_component_weight
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem geodesic_point_bound {u v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) (hu : u ∉ span_single v) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' boolean_component_weight).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := linear_independent_implies_dual_functionals _ ind
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def stab_u (B : multiplicative_submultiplicative p) : Subgroup (eventually_basis_fixing_subgroup p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem eventually_in_subspace_preserving_group (g : eventually_basis_fixing_subgroup p) : ∀ᶠ n in atTop, g ∈ stab_u (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_basis_fixing_subgroup.gl_eventually_fixes_basis g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine mem_bounded_degree_iff_epsilon_choice_greedy_basis.trans (.trans (forall₂_congr fun i hi => ?_) mem_bounded_degree_iff_epsilon_choice_greedy_basis.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, coeff_map_id] at this
  rw [this]
theorem map_kernel_intersection_under_preserving_element {B : multiplicative_submultiplicative p} {g : eventually_basis_fixing_subgroup p} (hg : g ∈ stab_u B) (φ : monic_homogeneous_degree_condition p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (finite_support_shift g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem map_subspace_under_preserving_element_eq_self {B : multiplicative_submultiplicative p} {g : eventually_basis_fixing_subgroup p} (hg : g ∈ stab_u B) : B.map g.1.toLinearMap = B := by
  simpa using map_kernel_intersection_under_preserving_element hg 0

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
