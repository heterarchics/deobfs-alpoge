import Proofs.bounded_cocycle_span
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)

theorem span_monotone_in_submodule_span_decomposition_and_domain_preservation {G : Type} [Group G] {A : Set G} {k m : ℕ} {γ : G} (h : sub_module_closure_inductive A k γ) (hk : k ≤ m) : sub_module_closure_inductive A m γ := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1.trans hk, h2, h3⟩

theorem word_membership_extend {G : Type} [Group G] {A : Set G} {k : ℕ} {a γ : G} (ha : a ∈ A) (h : sub_module_closure_inductive A k γ) :
    sub_module_closure_inductive A (k + 1) (a * γ) := by
  obtain ⟨L, h1, h2, h3⟩ := h
  refine ⟨a :: L, by simpa using h1, ?_, by simp [h3]⟩
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ha
  · exact h2 b hb

theorem identity_is_word_zero {G : Type} [Group G] (A : Set G) (k : ℕ) : sub_module_closure_inductive A k 1 := ⟨[], by simp, by simp, rfl⟩

theorem descending_submodule_stabilizes {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : ℕ → Submodule K V) (hW : ∀ k, W (k + 1) ≤ W k) : ∃ k ≤ Module.finrank K V, W (k + 1) = W k := by
  by_contra hc
  have hc' : ∀ k ≤ Module.finrank K V, W (k + 1) ≠ W k := fun k hk e => hc ⟨k, hk, e⟩
  have : ∀ k ≤ Module.finrank K V + 1, Module.finrank K (W k) + k ≤ Module.finrank K V := by
    intro k
    induction k with
    | zero => intro _; simpa using Submodule.finrank_le (W 0)
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hW k) (hc' k (by omega)))
      omega
  have := this _ le_rfl
  omega

theorem vanishing_on_submonoid_closure {K G : Type} [Field K] [Group G] (A : Set G) (F : Submodule K (G → K)) [FiniteDimensional K F]
    (hF : ∀ a ∈ A, ∀ f ∈ F, (fun δ => f (a * δ)) ∈ F) (n : ℕ) (hn : Module.finrank K F ≤ n) (f : G → K) (hf : f ∈ F)
    (h0 : ∀ γ, sub_module_closure_inductive A n γ → f γ = 0) : ∀ γ ∈ Submonoid.closure A, f γ = 0 := by
  let W : ℕ → Submodule K F := fun k =>
    { carrier := {f | ∀ γ, sub_module_closure_inductive A k γ → f.1 γ = 0}
      add_mem' := fun {a b} ha hb γ hγ => by simp [ha γ hγ, hb γ hγ]
      zero_mem' := fun γ _ => rfl
      smul_mem' := fun c a ha γ hγ => by simp [ha γ hγ] }
  obtain ⟨k, hk, hW⟩ := descending_submodule_stabilizes W fun k f hf γ hγ => hf γ (span_monotone_in_submodule_span_decomposition_and_domain_preservation hγ (Nat.le_succ k))
  have key : ∀ L : List G, (∀ a ∈ L, a ∈ A) → ∀ f ∈ W k, f.1 L.prod = 0 := by
    intro L
    induction L with
    | nil => exact fun _ f hf => hf _ (identity_is_word_zero A k)
    | cons a L ih =>
      intro hL f hf
      have ha := hL a List.mem_cons_self
      rw [← hW] at hf
      have := ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)) ⟨_, hF a ha f.1 f.2⟩
        fun γ hγ => hf _ (word_membership_extend ha hγ)
      simpa using this
  intro γ hγ
  obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hγ
  exact key L hL ⟨f, hf⟩ fun γ hγ => h0 γ (span_monotone_in_submodule_span_decomposition_and_domain_preservation hγ (hk.trans hn))

theorem aeval_total_degree_bound_number_theoretic_transfer {p : Type} (q : p → MvPolynomial p ℚ) (hq : ∀ i, (q i).totalDegree ≤ 1) (P : MvPolynomial p ℚ) :
    (MvPolynomial.aeval q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (s i) (hq i)

theorem linear_action_on_integer_indexed_family {G p : Type} [Group G] [Fintype p] {y : G → p → ℤ} (hy : cocycle_like_condition y) (a : G) :
    ∃ c : p → p → ℤ, ∀ δ i, y (a * δ) i = ∑ j, c i j * y δ j := by
  classical
  obtain ⟨M, hM⟩ := hy a
  refine ⟨LinearMap.toMatrix' (LinearMap.id + (4 : ℕ) • M.toIntLinearMap), fun δ i => ?_⟩
  have := congrFun (LinearMap.toMatrix'_mulVec (LinearMap.id + (4 : ℕ) • M.toIntLinearMap) (y δ)) i
  rw [hM]
  exact this.symm

theorem one_point_determinant_nonzero : nonvanishing_eval_bound := by
  classical
  intro G p _ _ y A m P hA hy hP ⟨γ, hγ⟩
  let E : MvPolynomial p ℚ →ₐ[ℚ] (G → ℚ) := MvPolynomial.aeval fun i δ => (y δ i : ℚ)
  have hE : ∀ Q δ, E Q δ = eval (int_to_rat_coe (y δ)) Q := by
    intro Q δ
    induction Q using MvPolynomial.induction_on with
    | C a => simp [E]
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, Pi.mul_apply, ha]; simp [E, int_to_rat_coe]
  let F := (MvPolynomial.restrictTotalDegree p ℚ m).map E.toLinearMap
  let b : (p → Fin (m + 1)) → G → ℚ := fun e δ => ∏ i, (y δ i : ℚ) ^ (e i : ℕ)
  have hle : F ≤ Submodule.span ℚ (Set.range b) := by
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ' := (MvPolynomial.mem_restrictDegree _ _ _).1 (MvPolynomial.restrictTotalDegree_le_restrictDegree _ _ m hQ)
    rw [Q.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have : E.toLinearMap (MvPolynomial.monomial s (Q.coeff s)) =
        Q.coeff s • b fun i => ⟨s i, Nat.lt_succ_of_le (hQ' s hs i)⟩ := by
      funext δ
      rw [AlgHom.toLinearMap_apply, hE, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      simp [b, int_to_rat_coe]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  haveI : FiniteDimensional ℚ (Submodule.span ℚ (Set.range b)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range b)
  haveI : FiniteDimensional ℚ F := Submodule.finiteDimensional_of_le hle
  have hn : Module.finrank ℚ F ≤ (m + 1) ^ Fintype.card p := by
    refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card b).trans ?_)
    simp
  by_contra hc
  apply hγ
  rw [← hE]
  refine vanishing_on_submonoid_closure A F ?_ _ hn (E P) ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hP, rfl⟩ ?_ γ
    (hA ▸ Submonoid.mem_top γ)
  · rintro a _ _ ⟨Q, hQ, rfl⟩
    obtain ⟨c, hc⟩ := linear_action_on_integer_indexed_family hy a
    let q : p → MvPolynomial p ℚ := fun i => ∑ j, MvPolynomial.C (c i j : ℚ) * MvPolynomial.X j
    have hq : ∀ i, (q i).totalDegree ≤ 1 := by
      intro i
      refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    refine ⟨MvPolynomial.aeval q Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).2
      ((aeval_total_degree_bound_number_theoretic_transfer q hq Q).trans ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hQ)), ?_⟩
    funext δ
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hE, hE]
    clear hQ
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      simp [q, int_to_rat_coe, hc]
  · intro δ hδ
    by_contra h0
    exact hc ⟨δ, hδ, by rwa [← hE]⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer
