import Proofs.transcendence_degree_ideal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem integral_preserved_by_fixing_aut {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (y i) = y i) {b : Ω}
    (hb : IsIntegral (Algebra.adjoin k (Set.range y)) b) : IsIntegral (Algebra.adjoin k (Set.range y)) (τ b) := by
  have hfix : ∀ a : Algebra.adjoin k (Set.range y), τ a = a := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction (p := fun a _ => τ a = a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact h i
    · intro r; exact τ.commutes r
    · intro a b _ _ h1 h2; rw [map_add, h1, h2]
    · intro a b _ _ h1 h2; rw [map_mul, h1, h2]
  let τ' : Ω →ₐ[Algebra.adjoin k (Set.range y)] Ω := { (τ : Ω →+* Ω) with commutes' := hfix }
  exact hb.map τ'

def inertia_subgroup_reduction_valuation_roth (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {τ | (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1}
  one_mem' := ⟨fun _ => rfl, fun b _ => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => by rw [AlgEquiv.mul_apply, h3, h1], fun b hb => ?_⟩
    have : (σ * τ) b - b = (σ (τ b) - τ b) + (τ b - b) := by rw [AlgEquiv.mul_apply]; ring
    rw [this]
    exact O.valuation.map_add_lt (h2 _ (integral_preserved_by_fixing_aut h3 hb)) (h4 b hb)
  inv_mem' := by
    rintro τ ⟨h1, h2⟩
    have h3 : ∀ i, τ⁻¹ (y i) = y i := fun i => by
      conv_lhs => rw [← h1 i]
      exact τ.symm_apply_apply _
    refine ⟨h3, fun b hb => ?_⟩
    have := h2 _ (integral_preserved_by_fixing_aut h3 hb)
    rw [show τ (τ⁻¹ b) = b from τ.apply_symm_apply b] at this
    rwa [Valuation.map_sub_swap]

theorem inertia_subgroup_mem_iff {O : ValuationSubring Ω} {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} : τ ∈ inertia_subgroup_reduction_valuation_roth k O y ↔ (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1 := Iff.rfl

def valuation_congruence_condition_reduction_valuation_roth (O : ValuationSubring Ω) (Ψ : IntermediateField k Ω) (x : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι Ψ, (∀ α, (P.coeff α : Ω) ∈ O) → O.valuation (aeval x P) < 1 →
    ∀ α, O.valuation (P.coeff α : Ω) < 1

namespace geometric_setup_reduction_valuation_roth
variable (S : geometric_setup_reduction_valuation_roth k)
def frame_point_map (y : S.ι → Ω) : Fin S.n → Ω := fun i => y (.inl i)
def valuation_compatibility_ideal_transform (y y' : S.ι → Ω) (D : Ideal S.R) : Prop := ∀ (O : ValuationSubring Ω) (D' : Ideal S.R), S.is_good_prime D' → D' ≤ D →
  valuation_ideal_condition O y D' → ∀ a ∈ S.subfield_gen y', ∃ (r : ℕ) (b : Ω), b ∈ S.subfield_gen y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b
end geometric_setup_reduction_valuation_roth

def orbit_characterization_reduction_valuation_roth : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : geometric_setup_reduction_valuation_roth k) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω) (l : ℕ), S.span_relation_weighted_sum_generators y → Algebra.IsAlgebraic (S.subfield_gen y) Ω → Over k O → (∀ i, y i ∈ O) →
  S.of_target O l y = {w | ∃ τ ∈ inertia_subgroup_reduction_valuation_roth k O (S.ack_le_add_iter^[l] y), w = τ ∘ y}

def existence_of_distinguished_element : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : geometric_setup_reduction_valuation_roth k), S.chain_and_tails_property → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D : Ideal S.R) (l : ℕ),
  S.span_relation_weighted_sum_generators y → Algebra.IsAlgebraic (S.subfield_gen y) Ω → S.is_pull_family y' → S.ack_le_add_iter^[l] y' = S.ack_le_add_iter^[l] y → valuation_ideal_condition O y D → Δ ∉ D → S.valuation_compatibility_ideal_transform y y' D →
  ∀ τ ∈ inertia_subgroup_reduction_valuation_roth k O y, τ ∘ y' = y'

def localization_exponent_uniqueness : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : geometric_setup_reduction_valuation_roth k), S.chain_and_tails_property → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D D' : Ideal S.R)
  (l e e' : ℕ), S.span_relation_weighted_sum_generators y → Algebra.IsAlgebraic (S.subfield_gen y) Ω → S.is_pull_family y' → S.ack_le_add_iter^[l] y' = S.ack_le_add_iter^[l] y → valuation_ideal_condition O y D →
  valuation_ideal_condition O y' D' → Δ ∉ D → Δ ∉ D' → S.valuation_compatibility_ideal_transform y y' D → S.valuation_compatibility_ideal_transform y' y D' → S.Loc l D e → S.Loc l D' e' → e = e'

def valuation_extension_obstruction : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : geometric_setup_reduction_valuation_roth k), S.chain_and_tails_property → ∀ g ∉ S.I, ∃ g' ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (G : Subgroup (Ω ≃ₐ[k] Ω)) (m : ℕ)
  (P : Ideal S.R) (h : S.R), S.span_relation_weighted_sum_generators y → Algebra.IsAlgebraic (S.subfield_gen y) Ω →
  (∀ σ ∈ G, ∃ l, S.ack_le_add_iter^[l] (σ ∘ y) = S.ack_le_add_iter^[l] y) → trace_and_rank_formula (fixedField G) (Set.range y) = m →
  P.IsPrime → S.I ≤ P → g' ∉ P →
  (∀ (i : ℕ) (O : ValuationSubring Ω) (D : Ideal S.R), valuation_ideal_condition O y D → S.push^[i] D = P → g ∉ D →
    (∀ σ ∈ G, O.valuation (aeval (S.ack_le_add_iter^[i] (σ ∘ y)) h) < 1 ∧ S.valuation_compatibility_ideal_transform y (σ ∘ y) D) ∧
    ∃ (O' : ValuationSubring Ω) (w : Fin m → S.R), (∀ a ∈ fixedField G, a ∈ O' ↔ a ∈ O) ∧ (∀ j, y j ∈ O') ∧
      O'.valuation (aeval (S.ack_le_add_iter^[i] y) h) = 1 ∧ valuation_congruence_condition_reduction_valuation_roth O' (fixedField G) fun a => aeval y (w a)) → False

end
end reduction_valuation_roth
