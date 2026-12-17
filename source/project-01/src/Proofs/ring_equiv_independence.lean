import Proofs.theta_abelian_heights
import Proofs.homogeneous_poly_eval
set_option autoImplicit false

open theta_abelian_variety_heights.P.homogeneous_zero_locus MvPolynomial in
theorem theta_abelian_variety_heights.P.independence_preservation_under_ring_equivalence : theta_abelian_variety_heights.independence_preservation_under_equiv := by
  intro G I I' _ _ _ y z s ρ ne inj reg iterated_power_tower_bounded_height_finiteness
  have p1 : ∀ {J : Type} (c : theta_abelian_variety_heights.Q) (x : J → theta_abelian_variety_heights.Q), c ≠ 0 → theta_abelian_variety_heights.sieve_parameter_conditions (c • x) x := fun c x c0 => ⟨c, c0, rfl⟩
  have g : graded_submodule_family y z := fun b c η c0 eta_pos m => by
    obtain ⟨a, ⟨d, d0, e⟩, c', -, e'⟩ := (reg _ (smul_ne_zero c0 (ne b).1) η eta_pos).1 fun P o => m P (by
      rintro _ ⟨a, d, d', d0, h_finrank_nonneg_2, rfl⟩
      exact (reg _ (smul_ne_zero d0 (ne a).1) _ (smul_ne_zero h_finrank_nonneg_2 (ne a).2)).2 ⟨a, p1 d _ d0, p1 d' _ h_finrank_nonneg_2⟩ P o)
    obtain rfl := inj b a ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero c0) d0, by rw [mul_smul, ← e, inv_smul_smul₀ c0]⟩
    exact ⟨c', e'⟩
  have s0 : ∀ a, s ∘ z a ≠ 0 := fun a o => (ne a).2 (funext fun i => (map_eq_zero s).1 (congrFun o i))
  have two : ∀ S, theta_abelian_variety_heights.epsilon_closure y S ⊆ theta_abelian_variety_heights.epsilon_closure (fun a => theta_abelian_variety_heights.to_function (z (ρ a)) (s ∘ z a)) S := fun S b m =>
    (F_b_relation (b := b) (g.sigma_fst_is_type_fn ρ iterated_power_tower_bounded_height_finiteness) (g.iterated_power_tower_bounded_height_finiteness s) (fun a => (ne _).2) s0 (zero_locus_homogeneous_zero_locus.iterated_power_tower_bounded_height_finiteness (span_set m) s (by
      rintro _ ⟨a, o, c, c0, rfl⟩
      exact ⟨a, o, s c, (map_ne_zero s).2 c0, funext fun i => map_mul s _ _⟩))).2
  refine ⟨fun S => ⟨fun b m => (F_b_relation g g (fun a => (ne a).2) (fun a => (ne a).2) (span_set m)).1, two S⟩, fun h b => ?_⟩
  have m : b ∈ theta_abelian_variety_heights.epsilon_closure y {a | IsOfFinAddOrder a} := fun e p o => by
    obtain ⟨P, hP⟩ := map_aeval_2 (σ := I ⊕ I') p fun i => X (.inl i)
    simp only [eval_X] at hP
    refine (hP (Sum.elim (y b) (z b))).symm.trans ((reg _ (ne b).1 _ (ne b).2).2
      ⟨b, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩ P fun a n c c' n0 q => ?_)
    exact (hP _).trans ((dot_product_scaling p c (y a)).trans (mul_eq_zero_of_right _ (o a (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero n0, q⟩))))
  exact G_base_constant (ne _).2 (s0 b) (linear_map_preserves_reduction (u := fun a => z (ρ a)) (w := fun a => s ∘ z a) (two _ m 1) h)
