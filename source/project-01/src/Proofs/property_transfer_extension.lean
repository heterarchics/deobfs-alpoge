import Proofs.definable_valuation_fields
import Proofs.finite_valuation_extensions
set_option autoImplicit false

theorem derivation_frame_existence.theorem_x : derivation_frame_existence.property_transfer_finite_extension := by
  intro K₀ K _ _ _ _ _ h Ω _ _ _ T r param_power
  let : Algebra K₀ Ω := ((algebraMap K Ω).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K₀ Ω := .ofAlgebraic K₀ K Ω
  have : Algebra.IsAlgebraic K₀ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨W, h_finitely_generated, hW⟩ := derivation_frame_existence.asymptotic_height_bound.holds_operator_norm_indicator_properties K₀ K (Ω := Ω)
  obtain ⟨T₀, f₀, h₀⟩ := derivation_frame_existence.asymptotic_height_bound.basis_enum K₀ (h_finitely_generated.union (param_power.image (algebraMap K Ω)))
  obtain ⟨M₀, _, m⟩ := h Ω T₀ (Module.finrank K₀ K * r) f₀
  obtain ⟨M, fd, l⟩ := derivation_frame_existence.asymptotic_height_bound.up K₀ K M₀
  refine ⟨M, fd, fun y d u => l y (m y ((derivation_frame_existence.asymptotic_height_bound.degree_2 K₀ K y).trans (Nat.mul_le_mul_left _ d)) fun O o σ i => ?_)⟩
  obtain ⟨τ, e⟩ := hW O (fun x a => h₀ O o x (.inl a)) σ i
  rw [← e] at i ⊢
  exact u O (fun t a => h₀ O o _ (.inr ⟨t, a, rfl⟩)) τ i
