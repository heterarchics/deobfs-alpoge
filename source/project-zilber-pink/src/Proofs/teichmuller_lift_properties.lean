module
public import Proofs.teichmuller_rep_linear_map
import Proofs.locally_computable_product_measure

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ × Bool → saturation_set → ZMod (p ^ n)}

theorem truncation_preserves_property_module_map_teichmuller {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) :
    proper_analytic_action_data fun ω α => truncated_composition_in_kernel p (k α) (E α ω) :=
  hE.comp <| surjective_add_hom_is_measurable (AddMonoidHom.mk' (fun (x : τ → ZMod (p ^ n)) α => truncated_composition_in_kernel p (k α) (x α))
    fun _ _ => funext fun α => reduction_additive (hk α) _ _) fun c => ⟨fun α => (c α).val, funext fun α => by
      simp [equals_cast_hom (hk α)]⟩

theorem linear_combination_preserves_property_module_map_teichmuller (hE : proper_analytic_action_data fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    proper_analytic_action_data fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω :=
  hE.comp <| surjective_add_hom_is_measurable (AddMonoidHom.mk'
    (fun (x : σ × Bool → ZMod (p ^ n)) (_ : Unit) => x (β, false) + y • x (β, true))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, smul_add]; abel)
    fun c => ⟨Pi.single (β, false) (c ()), funext fun _ => by simp⟩

theorem component_preserves_property (hE : proper_analytic_action_data fun ω α => E α ω) (β : σ) : proper_analytic_action_data fun ω (_ : Unit) => E (β, true) ω :=
  ((indep_pi_iff.1 hE).1 (β, true)).comp (equiv_is_measurable (Equiv.funUnique Unit _).symm)

theorem exists_disjoint_pair {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : proper_analytic_action_data fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : equiv_relabeling_as_monodromy_matrix), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, loc_action g (submodule_finite_support_basis (p ^ (j β + 1)) (ι β (Bool.toNat b))) = truncated_composition_in_kernel p (j β + 1) ∘ E (β, b) := by
  let c := Fintype.equivFin σ
  have hc : ∀ {β β'}, (c β : ℕ) = c β' → β = β' := fun h => c.injective (Fin.ext h)
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun ⟨_, b⟩ ⟨_, b'⟩ h => by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h; cases hc h₁; cases b <;> cases b' <;> simp_all⟩
  have names := measure_minkowski_constructions.transport_measure_bounds.exists_local_function_product (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)) idx
  have uniform_height_bound_for_genus_at_least_two := truncation_preserves_property_module_map_teichmuller hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 uniform_height_bound_for_genus_at_least_two.1 (independent_family_measure.independent_implies names uniform_height_bound_for_genus_at_least_two)
  exact ⟨ι, g, fun _ _ _ _ h => hc (Nat.pair_eq_pair.1 h).1,
    fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_of_avoiding {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (character_set_range q ι d) (character_set_range q' ι' d') :=
  Finset.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
    exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem unit_digit_implies_property {a : localization_at_prime_derivation_existence_localization p m} {l : ℕ} (h : a l = 1) : is_initial_value a :=
  is_unit_iff_nonzero_invariant.2 fun zero => by
    have := DFunLike.congr_fun zero l
    simp [reduce_mod_p_probabilistic_independence_bounds_3, h, distribution_concentration_property, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt)] at this

theorem teichmuller_lift_add_smul (y : ZMod (p ^ (m + 1))) : is_initial_value (single_finsupp_probabilistic_independence_bounds 0 + y • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) :=
  unit_digit_implies_property (l := 0) (by simp [single_finsupp_probabilistic_independence_bounds])

theorem teichmuller_lift_one_module_map_teichmuller : is_initial_value (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) :=
  unit_digit_implies_property (l := 1) (by simp [single_finsupp_probabilistic_independence_bounds])

end entropy_decomposition_determinant.module_map_teichmuller
