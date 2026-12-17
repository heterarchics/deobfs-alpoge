module

public import Proofs.fiber_supported_function

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
open Flat (eval_subst_valuation)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : flat_instance_indexed_norm_entropy_fiber}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem t_is_supported_on_phi_image.ext_entropy_upper_bound [Nonempty M] (ha : t_is_supported_on_phi_image a μ φ) (approximation_step_frobenius_approximation_convergence : S → M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → euclidean_plane) (hk : ∀ u, well_defined_on_phi_fibers a φ (y₀ u) approximation_step_frobenius_approximation_convergence) (q : Q → euclidean_plane) (hG : 0 < G) :
    (ext a μ φ approximation_step_frobenius_approximation_convergence q).ex F G ≤
      a.ex F G * Real.exp ((eval_subst_valuation (Sum.elim y₀ q) - eval_subst_valuation y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ approximation_step_frobenius_approximation_convergence y₀
  have h₁ : t_is_supported_on_phi_image a₁ μ (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence y₀) := ext_satisfies_predicate approximation_step_frobenius_approximation_convergence y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.mapped_sub ha ?_ fun s => (ext_eval approximation_step_frobenius_approximation_convergence y₀ s).le).ex_upper_bound_probabilistic_independence_bounds_2 F hG
    rintro (v | u)
    exacts [y_satisfies_relation v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v boolean_component_weight => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 boolean_component_weight
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have h_psi_injective : a₁.consistent_coloring T c := fun x hx u hu v boolean_component_weight => by
    obtain ⟨s, rfl⟩ := h₁.sorted_enumeration_surjective hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v boolean_component_weight
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, boolean_component_weight⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v boolean_component_weight
    exact ⟨u, rfl⟩
  have h_bounded_bound := flat_instance_indexed_norm_entropy_fiber.fiber_entropy_upper_bound F a₁ T c h_psi_injective (hmem u₀) q hG
  rw [length_range_invariant _ y₀ hrange, length_range_invariant _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at h_bounded_bound
  have h_zero_locus_prop : (ext a μ φ approximation_step_frobenius_approximation_convergence q).structure_dominance_transitive_closure (a₁.flat_glue_vertex (.inr u₀) (c (.inr u₀)) q) := by
    refine (ext_satisfies_predicate approximation_step_frobenius_approximation_convergence q).mapped_sub (h₁.flat_glue_vertex _ _ q) ?_ fun s =>
      ((ext_eval approximation_step_frobenius_approximation_convergence q s).trans ((extend_eval _ _ q s).trans (ext_eval approximation_step_frobenius_approximation_convergence y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (h_zero_locus_prop.ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans (h_bounded_bound.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem equivariant_factor_action_exists {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem t_is_supported_on_phi_image.ext_entropy_lower_bound [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : t_is_supported_on_phi_image a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : well_defined_on_phi_fibers a φ (a.y v₀) Prod.snd) (q : Q → euclidean_plane) (hG : 0 < G) :
    a.ex F G * Real.exp ((eval_subst_valuation (Sum.elim a.y q) - eval_subst_valuation a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.ex_zero_on_empty, zero_mul]
    exact flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F G _
  let y₀ : Unit → euclidean_plane := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := ext_index_map a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : t_is_supported_on_phi_image a₁ (fun s => μ s.1) φ₁ := ext_satisfies_predicate _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.mapped_sub h₁ (fun v => (y_satisfies_relation v).ext _ _) fun s => (ext_eval _ y₀ s).ge).ex_upper_bound_probabilistic_independence_bounds_2 F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ h_one_le_rho using fun v => equivariant_factor_action_exists (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [h_one_le_rho v g x (not_exists.1 hx)]
  have hC := flat_instance_indexed_norm_entropy_fiber.fiber_entropy_lower_bound F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [length_range_invariant a₁.y a.y hrange, length_range_invariant (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have h_zero_locus_prop : (a₁.flat_glue_vertex (.inr ()) (fun m : M => m) q).structure_dominance_transitive_closure (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.flat_glue_vertex _ _ q).mapped_sub (ext_satisfies_predicate _ q) ?_ fun s =>
      (((extend_eval _ _ q s).trans (ext_eval _ y₀ s)).trans (ext_eval _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(y_satisfies_relation v).ext _ _, hk.ext _ _, ext_relation_at_q _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (h_zero_locus_prop.ex_upper_bound_probabilistic_independence_bounds_2 F hG))

end action
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
