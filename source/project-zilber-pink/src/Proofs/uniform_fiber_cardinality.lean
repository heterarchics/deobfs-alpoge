module
public import Proofs.sieve_truncated_sequence
public import Proofs.renaming_dependent_functions
public import Proofs.entropy_dependence_restriction
public import Proofs.independent_family_props
public import Proofs.coordinate_dependence_reindex
public import Proofs.zmod_approximation_equidistribution
public import Proofs.event_probability_bounds
public import Proofs.kernel_equivariance_local
public import Proofs.finite_probability_entropy

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem product_map_preserves_property_additive_combinatorics_sieve {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, uniform_fiber_cardinality (f α)) :
    uniform_fiber_cardinality (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {a : ∀ α, Γ α // (fun α => f α (a α)) = c} ≃ ∀ α, {b : Γ α // f α b = c α} :=
    (Equiv.subtypeEquivRight fun a => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun α b => f α b = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

theorem zmod_division_map_property {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) :
    uniform_fiber_cardinality (fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) := by
  intro c
  have sym_implies : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · exact absurd (by rw [hq, h, zero_mul]) (NeZero.ne q)
    · exact h
  have h_s_c_ne_zero : c.val < v := ZMod.val_lt c
  have hlt : ∀ k < Ω, c.val * Ω + k < q := fun k hk => by
    rw [hq]; nlinarith
  have e : {a : ZMod q // (((a.val / Ω : ℕ)) : ZMod v) = c} ≃ Fin Ω :=
    { toFun := fun a => ⟨a.1.val % Ω, Nat.mod_lt _ sym_implies⟩
      invFun := fun k => ⟨((c.val * Ω + k.val : ℕ) : ZMod q), by
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_div_right _ _ sym_implies,
          Nat.div_eq_of_lt k.2, zero_add, ZMod.natCast_zmod_val]⟩
      left_inv := fun a => by
        obtain ⟨a, ha⟩ := a
        apply Subtype.ext
        have hav : a.val / Ω < v := by
          rw [Nat.div_lt_iff_lt_mul sym_implies, mul_comm, ← hq]; exact ZMod.val_lt a
        have hc : c.val = a.val / Ω := by
          rw [← ha, ZMod.val_natCast_of_lt hav]
        show ((c.val * Ω + a.val % Ω : ℕ) : ZMod q) = a
        rw [hc, Nat.div_add_mod', ZMod.natCast_zmod_val]
      right_inv := fun k => by
        apply Fin.ext
        show (((c.val * Ω + k.val : ℕ) : ZMod q)).val % Ω = k.val
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt k.2] }
  rw [Nat.card_congr e, Nat.card_fin, ZMod.card, ZMod.card, hq]

theorem composition_preserves_property_additive_combinatorics_sieve {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, saturation_set → Γ α} (h : mutually_independent Z)
    (f : ∀ α, Γ α → Δ α) : mutually_independent fun α => f α ∘ Z α := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_disjoint_pair
  have hloc : ∀ α, Loc (f α ∘ Z α) := fun α => (h.1 α).comp (f α)
  have h1 : mutually_independent fun α => loc_action g (f α ∘ Z α) := by
    refine mutually_indep_of_disjoint_supports (I := I) (fun α => ?_) hd
    intro x y hxy
    exact congrArg (f α) (hI α hxy)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have homogeneous_form_eval_diophantine_approximation_main_2 : Loc fun ω => ∀ α, (f α ∘ Z α) ω = c α :=
    (Loc.iInf_mem_x hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, loc_action g (f α ∘ Z α) ω = c α) = loc_action g (fun ω => ∀ α, (f α ∘ Z α) ω = c α) from rfl,
    prob_action_invariant g homogeneous_form_eval_diophantine_approximation_main_2] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => loc_action g (f α ∘ Z α) ω = c α) = loc_action g (fun ω => (f α ∘ Z α) ω = c α) from rfl]
  exact prob_action_invariant g (show Loc fun ω => (f α ∘ Z α) ω = c α from (hloc α).comp (fun y => y = c α))

end additive_combinatorics_sieve
