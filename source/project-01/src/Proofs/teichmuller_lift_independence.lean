module
public import Proofs.teichmuller_representative
import Proofs.product_measure_coprime

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ × Bool → product_finite_type → ZMod (p ^ n)}

theorem teichmuller_lift_preserves_independence {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → product_finite_type → ZMod (p ^ n)}
    (hE : proper_analytic_action_data fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) : proper_analytic_action_data fun ω α => subgroup_map p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p ^ k α))
  have := hE.comp (surj_hom_preserves_independence
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : τ => ZMod (p ^ n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [cast_zmod_eq_cast_hom (hk _)]
  exact this

theorem linear_combination_preserves_independence_module_map_teichmuller (hE : proper_analytic_action_data fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    proper_analytic_action_data fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ n)) α
  refine hE.comp (surj_hom_preserves_independence (AddMonoidHom.pi fun _ : Unit => ev (β, false) + y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩

theorem projection_preserves_independence_module_map_teichmuller (hE : proper_analytic_action_data fun ω α => E α ω) (β : σ) : proper_analytic_action_data fun ω (_ : Unit) => E (β, true) ω :=
  hE.comp (surj_hom_preserves_independence (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)

theorem pairwise_disjoint_renamings {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : proper_analytic_action_data fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : equiv_relabeling_as_monodromy_matrix), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, loc_rename g (coeff_in_W_of_sum_mem (p ^ (j β + 1)) (ι β (Bool.toNat b))) = subgroup_map p (j β + 1) ∘ E (β, b) := by
  let c : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep : ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := measure_minkowski_constructions.transport_measure_bounds.product_measure_construction_transport_measure_bounds (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt) idx
  have uniform_height_bound_for_genus_at_least_two := teichmuller_lift_preserves_independence hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 uniform_height_bound_for_genus_at_least_two.1 (independent_family_measure.sigma_finite_independence_unique names uniform_height_bound_for_genus_at_least_two)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_supports_for_distinct_embeddings {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (variable_set_upto_n q ι d) (variable_set_upto_n q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem unit_entry_implies_initial_value {a : localization_at_prime_derivation_existence_localization p m} {l : ℕ} (h : a l = 1) : is_initial_value a := by
  refine iff_ne_zero_x.2 fun e => (is_unit_iff_digit_zero_ne_zero (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l

theorem linear_element_satisfies_property (y : ZMod (p ^ (m + 1))) : is_initial_value (single_finsupp_probabilistic_independence_bounds 0 + y • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) :=
  unit_entry_implies_initial_value (l := 0) (by simp)
theorem one_satisfies_property_module_map_teichmuller : is_initial_value (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) := unit_entry_implies_initial_value (l := 1) (by simp)

end entropy_decomposition_determinant.module_map_teichmuller
