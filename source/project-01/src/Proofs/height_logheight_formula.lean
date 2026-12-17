import Proofs.abelian_variety_heights
import Proofs.abs_val_extension
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.r_log_bound (he : theta_abelian_variety_heights.height_logheight_formula) : theta_abelian_variety_heights.height_inequality_from_valuation_bound_theta_abelian_variety_heights := by
  intro ι κ μ _ _ _ x y z Δ a b C delta_ne_zero hy hz C0 h
  obtain ⟨F, _, hF⟩ := theta_abelian_variety_heights.P.delta_integrality_condition.subfield_gen (insert Δ (Set.range x ∪ Set.range y ∪ Set.range z))
    ((((Set.finite_range x).union (Set.finite_range y)).union (Set.finite_range z)).insert Δ)
  obtain ⟨x, rfl⟩ : ∃ x' : ι → F, x = algebraMap F theta_abelian_variety_heights.Q ∘ x' := ⟨fun i => ⟨x i, hF _ (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y' : κ → F, y = algebraMap F theta_abelian_variety_heights.Q ∘ y' := ⟨fun i => ⟨y i, hF _ (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z' : μ → F, z = algebraMap F theta_abelian_variety_heights.Q ∘ z' := ⟨fun i => ⟨z i, hF _ (Or.inr (Or.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨Δ, rfl⟩ : ∃ d : F, Δ = algebraMap F theta_abelian_variety_heights.Q d := ⟨⟨Δ, hF _ (Or.inl rfl)⟩, rfl⟩
  rw [he ι F _ x, he κ F _ y, he μ F _ z]
  exact theta_abelian_variety_heights.P.delta_integrality_condition.from_avg (L := theta_abelian_variety_heights.Q) x a b C (fun e => delta_ne_zero (by rw [e, map_zero])) (fun e => hy (by rw [e]; exact funext fun _ => map_zero _))
    (fun e => hz (by rw [e]; exact funext fun _ => map_zero _)) C0 h
