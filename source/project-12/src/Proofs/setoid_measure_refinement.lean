module

public import Proofs.setoid_quotient_group_action

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem fiber_ratio_factorization [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : setoid_group_action_compatible Γ σ) (hσ' : setoid_group_action_compatible Γ σ') (ht : setoid_transitive_under_group Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ function_from_p ρ + function_from_p σ' ≤ function_from_p σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.bounded_equiv g a) = hσ'.bounded_equiv g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have homogeneous_component_preserved_under_move : ∀ b : Quotient σ', ∃ g, hσ'.bounded_equiv g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using homogeneous_component_preserved_under_move
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.bounded_equiv (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.bounded_equiv (g p.1)⁻¹ p.2
  have h_rk_apply : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← h_rk_apply p, hp, h_rk_apply]
    refine Prod.ext h1 (Subtype.ext ((hσ.bounded_equiv (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [function_from_p, function_from_p, function_from_p, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem top_setoid_measure_zero [Nonempty Ω] : function_from_p (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [function_from_p, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem separable_sum_product_decomposition (y : V → euclidean_plane) (k : A → euclidean_plane) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    atom_2 (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = atom_2 y D + atom_2 k M := by
  rw [atom_2, atom_2, atom_2, ← diameter_minkowski_sum (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def module_morphism_id (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → euclidean_plane) (k : A ⊕ C → euclidean_plane) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem inl_composition_measure_le : eval_subst_valuation (k ∘ .inl) ≤ eval_subst_valuation k :=
  convex_hull_monotone_indexed_norm_entropy_fiber_2 _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem setoid_swap_inequality [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : setoid_group_action_compatible Γ (s u))
    (hσ' : setoid_group_action_compatible Γ σ') (ht : setoid_transitive_under_group Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    flat_evaluation G w (fun p => y p.1 + k p.2) (module_morphism_id s B (s u)) + (eval_subst_valuation k - eval_subst_valuation (k ∘ .inl)) * function_from_p σ' ≤
      flat_evaluation G w (fun p => y p.1 + k p.2) (module_morphism_id s B σ') + (eval_subst_valuation k - eval_subst_valuation (k ∘ .inl)) * function_from_p (s u) := by
  classical
  obtain ⟨ρ, hρ, h_one_le_rho, fiber_ratio_result⟩ := fiber_ratio_factorization hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let project_from_sum : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have germ_weighted_count : project_from_sum.Nonempty := univ_nonempty.map
  have tell := finset_union_bound G w (fun p => y p.1 + k p.2) (κ := module_morphism_id s B σ') (σ := ρ) (hD.product germ_weighted_count)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : atom_2 k project_from_sum = eval_subst_valuation (k ∘ .inl) := by
      rw [schmidt_bound_equals_mean_width_of_range, atom_2, Set.range_comp]
      simp [project_from_sum]
    have h_lub_eq_eval : atom_2 k univ = eval_subst_valuation k := by rw [schmidt_bound_equals_mean_width_of_range, atom_2, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), separable_sum_product_decomposition y k hD germ_weighted_count,
      separable_sum_product_decomposition y k hD (germ_weighted_count.mono (subset_univ _)), hvol, h_lub_eq_eval] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have extract_state := weight_monotone_in_setoid G w (fun p => y p.1 + k p.2) (κ := setoid_refine_at (module_morphism_id s B σ') (D ×ˢ univ) ρ)
      (κ' := module_morphism_id s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left fiber_ratio_result (sub_nonneg.2 (inl_composition_measure_le k))]
    rintro ⟨v, a | c⟩
    · exact setoid_refine_at_le ..
    by_cases boolean_component_weight : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [setoid_refine_at_mem _ _ (by simp [D, boolean_component_weight, hvu])]
        simp only [module_morphism_id, boolean_component_weight, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact h_one_le_rho
      · refine (setoid_refine_at_le ..).trans ?_
        simp only [module_morphism_id, boolean_component_weight, ite_true, sup_eq_left.2 ((hnext v boolean_component_weight).resolve_left hvu)]
        exact le_sup_left
    · simp [module_morphism_id, boolean_component_weight]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem setoid_bound_via_top [Nonempty Ω] [Nonempty A] (hs : ∀ v, setoid_group_action_compatible Γ (s v)) (ht : ∀ v ∈ B, setoid_transitive_under_group Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    flat_evaluation G w (fun p => y p.1 + k p.2) (module_morphism_id s B (s u)) ≤
      flat_evaluation G w (fun p => y p.1 + k p.2) (module_morphism_id s B ⊤) + (eval_subst_valuation k - eval_subst_valuation (k ∘ .inl)) * function_from_p (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | kernel_nonzero_3
  · have step := setoid_swap_inequality G w y k hu (hs u) top_setoid_transitive_under_group ((ht u hu).mono le_top) le_top
      fun v boolean_component_weight => .inl (by simpa using filter_eq_empty_iff.1 h0 boolean_component_weight)
    rwa [top_setoid_measure_zero, mul_zero, add_zero] at step
  · obtain ⟨u', hu', exists_orthogonal_nilpotent_element⟩ := exists_min_image _ ξ kernel_nonzero_3
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := setoid_swap_inequality G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v boolean_component_weight =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v boolean_component_weight (exists_orthogonal_nilpotent_element v (mem_filter.2 ⟨boolean_component_weight, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
