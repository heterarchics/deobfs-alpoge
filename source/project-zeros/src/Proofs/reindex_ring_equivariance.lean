module

public import Proofs.foldl_distance_bound
public import Proofs.independence_factorization
public import Proofs.uniform_random_var_equiv
public import Proofs.equidistribution_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem reindex_via_ring_equiv (F₀ : Fin (r + 1) × ν → product_finite_type → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → product_finite_type → D → Fin (q₁ / p ^ n)) {T : product_finite_type → Θ}
    (affine_theta_formula : uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) :
    uniform_random_variable (shifted_pair (fun o (i : (Fin (r + 1) × ν) × Λ) => R (F₀ i.1 o) i.2) fun o => (T o, fun x j => Q x o j)) := by
  classical
  set Φ : ((Fin (r + 1) × ν → D → ZMod (p ^ n)) × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) × Θ →
      ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) :=
    fun z => (fun i => R (z.1.1 i.1) i.2, (z.2, z.1.2)) with hΦ
  have hb : Function.Bijective Φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hf : a.1.1 = b.1.1 := funext fun x => R.injective (funext fun k => congrFun h1 (x, k))
      exact Prod.ext (Prod.ext hf h3) h2
    · refine ⟨((fun x => R.symm fun k => y.1 (x, k), y.2.2), y.2.1), ?_⟩
      simp only [hΦ, Equiv.apply_symm_apply]
  exact modular_pair_constructions.bijective_map_preserves_independent affine_theta_formula hb

theorem reindex_truncated_via_ring_equiv (F₀ : Fin (r + 1) × ν → product_finite_type → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → product_finite_type → D → Fin (q₁ / p ^ n)) {T : product_finite_type → Θ}
    (affine_theta_formula : uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (l : Fin (r + 1)) :
    uniform_random_variable (shifted_pair (fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (F₀ i.1.1 o) i.1.2)
      (shifted_pair T (shifted_pair (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
        fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))) := by
  classical
  set Φ : ((Fin (r + 1) × ν → D → ZMod (p ^ n)) × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) × Θ →
      (({i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1} → ZMod (p ^ n)) ×
        (Θ × (({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod (p ^ n)) ×
          ({x : Fin (r + 1) × ν // x.1 < l} → D → Fin (q₁ / p ^ n))))) ×
      ({x : Fin (r + 1) × ν // ¬x.1 < l} → D → Fin (q₁ / p ^ n)) :=
    fun z => ((fun i => R (z.1.1 i.1.1) i.1.2, (z.2, ((fun x => z.1.1 x), fun x => z.1.2 x))), fun x => z.1.2 x)
    with hΦ
  have hb : Function.Bijective Φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
      have hf : a.1.1 = b.1.1 := by
        funext x
        by_cases hx : x.1 < l
        · exact congrFun h3 ⟨x, hx⟩
        · exact R.injective (funext fun k => congrFun h1 ⟨(x, k), not_lt.1 hx⟩)
      have hq : a.1.2 = b.1.2 := by
        funext x
        by_cases hx : x.1 < l
        · exact congrFun h4 ⟨x, hx⟩
        · exact congrFun h5 ⟨x, hx⟩
      exact Prod.ext (Prod.ext hf hq) h2
    · refine ⟨((fun x => if hx : x.1 < l then y.1.2.2.1 ⟨x, hx⟩ else R.symm fun k => y.1.1 ⟨(x, k), not_lt.1 hx⟩,
        fun x => if hx : x.1 < l then y.1.2.2.2 ⟨x, hx⟩ else y.2 ⟨x, hx⟩), y.1.2.1), ?_⟩
      obtain ⟨⟨g, t, fl, ql⟩, to_rat_alg_hom⟩ := y
      refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext rfl (Prod.ext (funext fun x => ?_) (funext fun x => ?_))))
        (funext fun x => ?_)
      · have hi : ¬i.1.1.1 < l := not_lt.2 i.2
        simp only [hΦ, dif_neg hi, Equiv.apply_symm_apply]
      · simp only [hΦ, dif_pos x.2]
      · simp only [hΦ, dif_pos x.2]
      · simp only [hΦ, dif_neg x.2]
  have threshold_bound_indexing_construction : uniform_random_variable (Φ ∘ fun o => ((fun x => F₀ x o, fun x => Q x o), T o)) := modular_pair_constructions.bijective_map_preserves_independent affine_theta_formula hb
  exact uniform_random_variable.fst_2 (E' := fun o => (Φ ((fun x => F₀ x o, fun x => Q x o), T o)).2) threshold_bound_indexing_construction

theorem reindex_with_unit_scaling_and_phi (F₀ : Fin (r + 1) × ν → product_finite_type → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → product_finite_type → D → Fin (q₁ / p ^ n)) {T : product_finite_type → Θ}
    (affine_theta_formula : uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (dependent_on_subset_2 dependent_on_subset : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → dependent_on_subset_2 x = dependent_on_subset x) → φ i t Y dependent_on_subset_2 = φ i t Y' dependent_on_subset)
    (l : Fin (r + 1)) :
    uniform_random_variable (fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
      (u i : ZMod (p ^ n)) * R (F₀ i.1.1 o) i.1.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o) := by
  classical
  have h0 := reindex_via_ring_equiv F₀ Q affine_theta_formula R
  set Ψ : ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) →
      ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) :=
    fun z => (fun i => if i.1.1 < l then (u i : ZMod (p ^ n)) * z.1 i + φ i z.2.1 z.1 z.2.2 else z.1 i, z.2)
    with hΨ
  have hinj : Function.Injective Ψ := by
    intro a b h
    simp only [hΨ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    suffices H : ∀ m : ℕ, ∀ i : (Fin (r + 1) × ν) × Λ, (i.1.1 : ℕ) < m → a.1 i = b.1 i by
      exact Prod.ext (funext fun i => H _ i (Nat.lt_succ_self _)) h2
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have ideal_restriction_norm_bound : ∀ j : (Fin (r + 1) × ν) × Λ, j.1.1 < i.1.1 → a.1 j = b.1 j := fun j hj =>
        ih j (lt_of_lt_of_le (Fin.lt_def.1 hj) (Nat.lt_succ_iff.1 hi))
      have hi' := congrFun h1 i
      split_ifs at hi' with hk
      · rw [hφ i a.2.1 a.1 b.1 a.2.2 a.2.2 ideal_restriction_norm_bound (fun _ _ => rfl), h2] at hi'
        exact (Units.mul_right_inj (u i)).1 (add_right_cancel hi')
      · exact hi'
  have hb : Function.Bijective Ψ := Finite.injective_iff_bijective.1 hinj
  have h_cubic : uniform_random_variable (Ψ ∘ fun o => ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))) :=
    modular_pair_constructions.bijective_map_preserves_independent h0 hb
  have h1 := uniform_random_variable.fst_2 (E := fun o => (Ψ ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).1)
    (E' := fun o => (Ψ ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).2) h_cubic
  have h2 := uniform_random_variable.fst_2 (split_preserves_property (e := fun i o => (Ψ ((fun i => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).1 i) h1
    fun i : (Fin (r + 1) × ν) × Λ => i.1.1 < l)
  refine uniform_random_variable.indep_respects_indistinguishability h2 fun ω ω' => ?_
  have e : ∀ ω, (fun (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
      (Ψ ((fun i => R (F₀ i.1 ω) i.2), (T ω, fun x j => Q x ω j))).1 i) =
      fun (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1.1 ω) i.1.2 + φ i (T ω) (fun j => R (F₀ j.1 ω) j.2) fun x => Q x ω := by
    intro ω
    funext i
    simp only [hΨ, if_pos i.2]
  rw [e ω, e ω']

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing
