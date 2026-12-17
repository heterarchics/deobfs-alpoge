module

public import Proofs.fiber_supported_function

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
open Flat (eval_subst_valuation)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : flat_instance_indexed_norm_entropy_fiber}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem t_is_supported_on_phi_image.extension_upper_bound [Nonempty M] (ha : t_is_supported_on_phi_image a μ φ) (approximation_step_frobenius_approximation_convergence : S → M) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (y₀ : U → euclidean_plane) (hk : ∀ u, well_defined_on_phi_fibers a φ (y₀ u) approximation_step_frobenius_approximation_convergence) (q : Q → euclidean_plane)
    (hG : 0 < G) :
    (ext a μ φ approximation_step_frobenius_approximation_convergence q).ex F G ≤
      a.ex F G * Real.exp ((eval_subst_valuation (Sum.elim y₀ q) - eval_subst_valuation y₀) * Real.log (Fintype.card M) / G) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hp := ext_satisfies_property (μ := μ) (φ := φ) approximation_step_frobenius_approximation_convergence y₀
  have h1 := (hp.g_S_bound ha (by rintro (w | u); exacts [kernel_holds_for_y w, hk u])
    fun s => (ext_eq approximation_step_frobenius_approximation_convergence y₀ s).le).dominates_ex_le F hG
  let c : ∀ v, (ext a μ φ approximation_step_frobenius_approximation_convergence y₀).X v → M :=
    fun | .inl _, _ => Classical.arbitrary M | .inr _, m => m
  have hc : (ext a μ φ approximation_step_frobenius_approximation_convergence y₀).consistent_coloring (univ.map .inr) c := by
    intro x hx u hu v boolean_component_weight
    obtain ⟨s, rfl⟩ := hp.enumeration_covers_set hx
    obtain ⟨u, -, rfl⟩ := mem_map.1 hu
    obtain ⟨v, -, rfl⟩ := mem_map.1 boolean_component_weight
    rfl
  have hr : Set.range (fun v : (univ.map .inr : Finset (ext a μ φ approximation_step_frobenius_approximation_convergence y₀).V) =>
      (ext a μ φ approximation_step_frobenius_approximation_convergence y₀).y v) = Set.range y₀ := by
    ext p; constructor
    · rintro ⟨⟨v, boolean_component_weight⟩, rfl⟩; obtain ⟨u, -, rfl⟩ := mem_map.1 boolean_component_weight; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨⟨.inr u, mem_map_of_mem _ (mem_univ u)⟩, rfl⟩
  have h2 := flat_instance_indexed_norm_entropy_fiber.extend_exponential_upper_bound F _ _ c hc (v₀ := .inr u₀) (mem_map_of_mem _ (mem_univ u₀)) q hG
  rw [range_eq_2 _ _ hr, range_eq_2 _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (ext_satisfies_property (μ := μ) (φ := φ) approximation_step_frobenius_approximation_convergence q).g_S_bound (hp.tensor_X_extension (.inr u₀) (c (.inr u₀)) q)
    (by rintro (w | p) s s' h; exacts [h (Sum.inl (Sum.inl w)) rfl, h (Sum.inr p) rfl])
    fun s => ((ext_eq (μ := μ) (φ := φ) approximation_step_frobenius_approximation_convergence q s).trans
      ((ext_eq (μ := μ) (φ := φ) approximation_step_frobenius_approximation_convergence y₀ s).symm.trans
        (extend_of (φ := ext_index_map a μ φ approximation_step_frobenius_approximation_convergence y₀) _ _ _ s).symm)).le
  exact (h3.dominates_ex_le F hG).trans (h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem equivariant_permutation_representation {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X,
      (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act (g : Γ) (x : X) : X := if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have hact (g : Γ) (s) : act g (f s) = f (s.1, g • s.2) := by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    simp only [act, dite_eq_left_of_eq_true (eq_true h)]; exact hf g _ _ h.choose_spec.symm
  have hout (g : Γ) (x) (h : ¬ ∃ s, x = f s) : act g x = x := dite_eq_right_of_eq_false (eq_false h)
  let _ : MulAction Γ X :=
    { smul := act
      one_smul x := by
        by_cases h : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := h; exact (hact 1 s).trans (by rw [one_smul])
        · exact hout 1 x h
      mul_smul g h x := by
        change act _ _ = act _ (act _ _)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx; rw [hact, hact, hact, mul_smul]
        · rw [hout _ _ hx, hout _ _ hx, hout _ _ hx] }
  exact ⟨MulAction.toPermHom Γ X, hact, fun g x hx => hout g x fun ⟨s, hs⟩ => hx s hs⟩

theorem t_is_supported_on_phi_image.extension_lower_bound [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ}
    {φ : I × M → ∀ v, a.X v}
    (ha : t_is_supported_on_phi_image a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : well_defined_on_phi_fibers a φ (a.y v₀) Prod.snd) (q : Q → euclidean_plane) (hG : 0 < G) :
    a.ex F G * Real.exp ((eval_subst_valuation (Sum.elim a.y q) - eval_subst_valuation a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  have hp := ext_satisfies_property (μ := fun s : I × M => μ s.1) (φ := φ) Prod.snd fun _ : Unit => a.y v₀
  have h1 :=
    (ha.g_S_bound hp (fun v => (kernel_holds_for_y v).ext _ _) fun s => (ext_eq _ _ s).ge).dominates_ex_le F hG
  choose ρ hρ h_one_le_rho_2 using fun w => equivariant_permutation_representation (Γ := Γ) (fun s : I × M => φ s w) (hφ w)
  let ρ₁ : ∀ v, Γ →* Equiv.Perm ((ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X v) :=
    fun | .inl w => ρ w | .inr _ => MulAction.toPermHom Γ M
  have key (g : Γ) (s) : (fun v => ρ₁ v g (ext_index_map a _ φ Prod.snd (fun _ : Unit => a.y v₀) s v)) =
      ext_index_map a (fun s => μ s.1) φ Prod.snd (fun _ : Unit => a.y v₀) (s.1, g • s.2) := by
    funext v; rcases v with w | _; exacts [hρ w g s, rfl]
  let c : (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X (Sum.inr ()) → M := id
  have h2 := flat_instance_indexed_norm_entropy_fiber.extend_exponential_lower_bound (Γ := Γ) (M := M) F
    (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀) ρ₁ (fun g x => by
      have hq := hp; unfold t_is_supported_on_phi_image at hq; rw [hq, hq]; symm
      refine Fintype.sum_equiv ((Equiv.refl I).prodCongr (MulAction.toPerm g : Equiv.Perm M)) _ _
        fun s => ?_
      exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
        ⟨fun h => by subst h; exact key g s, fun h => by
        exact funext fun v => (ρ₁ v g).injective (congrFun (h.trans (key g s).symm) v)⟩ rfl rfl)
    (by
      rintro (w | _) g x
      · by_cases h : ∃ s, x = φ s w
        · obtain ⟨s, rfl⟩ := h; exact (congrArg (a.wt w) (hρ w g s)).trans (hw w g s)
        · exact congrArg (a.wt w) (h_one_le_rho_2 w g x fun s hs => h ⟨s, hs⟩)
      · rfl) (Sum.inr ()) c (by intros; rfl) q hG
  have hr :
      Set.range (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).y = Set.range a.y := by
    change Set.range (Sum.elim a.y fun _ : Unit => a.y v₀) = _
    rw [Set.Sum.elim_range, Set.range_const, Set.union_eq_left, Set.singleton_subset_iff]
    exact ⟨v₀, rfl⟩
  rw [range_eq_2 _ _ hr, range_eq_2 _ (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (hp.tensor_X_extension (Sum.inr ()) c q).g_S_bound
    (ext_satisfies_property (μ := fun s => μ s.1) (φ := φ) Prod.snd q)
    (by rintro ((w | _) | p); exacts [(kernel_holds_for_y w).ext _ _, hk.ext _ _, ext_relation_at_q _ _ p])
    fun s => by
      have t1 := extend_of (φ := ext_index_map a _ φ Prod.snd fun _ : Unit => a.y v₀) (Sum.inr ()) c q s
      have t2 := ext_eq (μ := fun s => μ s.1) (φ := φ) Prod.snd (fun _ : Unit => a.y v₀) s
      have bound_on_bind_one_pow_lie_lattice_entry_bounds := ext_eq (μ := fun s => μ s.1) (φ := φ) Prod.snd q s
      exact ((t1.trans t2).trans bound_on_bind_one_pow_lie_lattice_entry_bounds.symm).le
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h2.trans (h3.dominates_ex_le F hG))

end action
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
