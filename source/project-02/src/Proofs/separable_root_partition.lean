import Proofs.composite_algebraic_frame

noncomputable section

open Set Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open root_continuation_monodromy

private lemma root_map_injective {D : ℕ} (R : braid_monodromy_data D) (b : finite_dg_structure D) : Function.Injective (R.y b) := by
  intro p q h
  apply (R.sorted b).injective
  simp [h]

private lemma prod_eval_zero_iff_root {D : ℕ} (y : Fin D → ℂ) (z : ℂ) :
    (∏ p, (X - C (y p))).eval z = 0 ↔ ∃ p, y p = z := by
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma factored_product_root_partition {D e n : ℕ} {y : Fin D → ℂ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ∏ p, (X - C (y p)) = (∏ i, (X - C (a i))) * ∏ l, (X - C (x l))) (z : ℂ) :
    (∃ p, y p = z) ↔ (∃ i, a i = z) ∨ ∃ l, x l = z := by
  rw [← prod_eval_zero_iff_root, h, eval_mul, mul_eq_zero, prod_eval_zero_iff_root, prod_eval_zero_iff_root]

private lemma separable_implies_disjoint_roots {e n : ℕ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ((∏ i, (X - C (a i))) * ∏ l, (X - C (x l))).Separable) (i : Fin e) (l : Fin n) :
    a i ≠ x l := by
  intro zero_set_degree_bound_degree_bounds_and_linear_dependence
  obtain ⟨f, g, hfg⟩ := h.isCoprime
  have h1 := congrArg (eval (a i)) hfg
  have ha : (∏ i, (X - C (a i))).eval (a i) = 0 := (prod_eval_zero_iff_root a _).2 ⟨i, rfl⟩
  have hx : (∏ l, (X - C (x l))).eval (a i) = 0 := (prod_eval_zero_iff_root x _).2 ⟨l, zero_set_degree_bound_degree_bounds_and_linear_dependence.symm⟩
  simp [eval_add, eval_mul, ha, hx] at h1

theorem cond_a_b_d_implies_e : composite_algebraic_and_analytic_and_limit_imply_extended_frame_existence := by
  intro hc hj frame_derivative_formula k d n hk factorial_divisibility_preservation
  classical
  obtain ⟨R⟩ := hc.braid_data_exists_2 (d + 2)
  obtain ⟨R'⟩ := hc.braid_data_exists_2 (d + n + 2)
  obtain ⟨S⟩ := hc.exists_derivation_unit k (d + 2) hk
  choose ε hε using fun u : root_continuation_monodromy.good_function_structure_probabilistic_independence_bounds k (d + 2) => hc.ramification_existence_2 k d R S u hk
  have hjl := hj k (d + 2) n (d + n + 2) hk (by omega)
  let joined : approximation_conditions_one_point_action_gl_transform k (d + 2) n → finite_dg_structure (d + n + 2) := fun u => ⟨pair_multiset_count _ u.1, (hjl.2 u.1).2.1 u.2⟩
  have H_product_rule : ∀ u : approximation_conditions_one_point_action_gl_transform k (d + 2) n, ∏ p, (X - C (R'.y (joined u) p)) =
      (∏ i, (X - C (R.y u.def_X.valid_frame_to_embedding i))) * ∏ l, (X - C ((u.1.2 l).1)) := by
    intro u
    have h1 : pad_with_N (joined u).1 = _ := R'.prod (joined u)
    have h2 : pad_with_N u.1.1.2 = _ := R.prod u.def_X.valid_frame_to_embedding
    rw [← h1, ← h2]
    exact (hjl.2 u.1).1
  have hsep : ∀ u : approximation_conditions_one_point_action_gl_transform k (d + 2) n,
      ((∏ i, (X - C (R.y u.def_X.valid_frame_to_embedding i))) * ∏ l, (X - C ((u.1.2 l).1))).Separable := by
    intro u
    rw [← H_product_rule u, ← R'.prod (joined u)]
    exact (joined u).2
  have h_weighted_family : ∀ (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) i, ∃ p, R'.y (joined u) p = R.y u.def_X.valid_frame_to_embedding i :=
    fun u i => (factored_product_root_partition (H_product_rule u) _).2 (Or.inl ⟨i, rfl⟩)
  have exists_point_eq : ∀ (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) l, ∃ p, R'.y (joined u) p = (u.1.2 l).1 :=
    fun u l => (factored_product_root_partition (H_product_rule u) _).2 (Or.inr ⟨l, rfl⟩)
  choose j₀ sieve_bound using h_weighted_family
  choose m hm using exists_point_eq
  have hmono : ∀ u, StrictMono (j₀ u) := by
    intro u i i' hii'
    have := R.sorted u.def_X.valid_frame_to_embedding hii'
    simp only at this
    rw [← sieve_bound u i, ← sieve_bound u i'] at this
    exact (R'.sorted (joined u)).lt_iff_lt.1 this
  choose sup_valuation_of_finite_family hvx using fun (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) l =>
    (frame_derivative_formula k (d + 2) S u.1.1 hk (u.1.2 l) (u.2.2.1 l)).1.exists
  let ε' : approximation_conditions_one_point_action_gl_transform k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k) := fun u p =>
    if h : ∃ i, j₀ u i = p then ε u.def_X h.choose
    else if h' : ∃ l, m u l = p then s(sup_valuation_of_finite_family u h'.choose, sup_valuation_of_finite_family u h'.choose) else s(⟨0, hk⟩, ⟨0, hk⟩)
  have hjm : ∀ u i l, j₀ u i ≠ m u l := by
    intro u i l h
    apply separable_implies_disjoint_roots (hsep u) i l
    rw [← sieve_bound, ← hm, h]
  have hm_bound : ∀ u, Function.Injective (m u) := by
    intro u l l' h
    apply u.2.2.2
    simp only [← hm, h]
  have h_eps_eq : ∀ u i, ε' u (j₀ u i) = ε u.def_X i := by
    intro u i
    have h : ∃ i', j₀ u i' = j₀ u i := ⟨i, rfl⟩
    simp only [ε', h, ↓reduceDIte]
    rw [(hmono u).injective h.choose_spec]
  have epsilon_eq_sup_val : ∀ u l, ε' u (m u l) = s(sup_valuation_of_finite_family u l, sup_valuation_of_finite_family u l) := by
    intro u l
    have h : ¬∃ i, j₀ u i = m u l := fun ⟨i, hi⟩ => hjm u i l hi
    have h' : ∃ l', m u l' = m u l := ⟨l, rfl⟩
    simp only [ε', h, h', ↓reduceDIte]
    rw [hm_bound u h'.choose_spec]
  refine ⟨{
    R := R, S := S, ε := ε, edges := hε, pos := hk, genus_2 := factorial_divisibility_preservation, R' := R', «all» := joined,
    all_eq := fun u => rfl, j := fun u => OrderEmbedding.ofStrictMono (j₀ u) (hmono u), m := m,
    ε' := ε', branch := fun u i => sieve_bound u i, point := ?_, cover := ?_, extend := ?_ }⟩
  · intro u l
    exact ⟨hm u l, sup_valuation_of_finite_family u l, hvx u l, epsilon_eq_sup_val u l⟩
  · intro u p
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range]
    constructor
    · intro hp
      rcases (factored_product_root_partition (H_product_rule u) (R'.y (joined u) p)).1 ⟨p, rfl⟩ with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact absurd ⟨i, root_map_injective R' _ ((sieve_bound u i).trans hi)⟩ hp
      · exact ⟨l, root_map_injective R' _ ((hm u l).trans hl)⟩
    · rintro ⟨l, rfl⟩ ⟨i, hi⟩
      exact hjm u i l hi
  · intro u
    refine ⟨fun i => ⟨h_eps_eq u i, (hε u.def_X).1.1 i⟩, ?_⟩
    intro p hp
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range] at hp
    by_cases h' : ∃ l, m u l = p
    · obtain ⟨l, rfl⟩ := h'
      rw [epsilon_eq_sup_val]
      exact Sym2.mk_isDiag_iff.2 rfl
    · simp only [ε', hp, h', ↓reduceDIte]
      exact Sym2.mk_isDiag_iff.2 rfl

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
