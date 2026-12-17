module
public import Proofs.dual_valuation_props
public import Proofs.prime_index_and_dual_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open Filter

theorem dual_implication_chain_to : dual_implication_to_fixed_point_automorphism := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have omega1_relation : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (M : ℂ) ^ 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ pow_ne_zero _ omega1_relation
  have hs : Tendsto (fun z : Unit → Fin g → ℂ => c • z) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap (continuous_const_smul c) (isOpenMap_smul₀ hc0)
  obtain ⟨z, ⟨ev, aeval_homogeneous_scaling_independence_valuation, -⟩, eval2_vanishing_specialized, eval_diophantine_fn, -⟩ :=
    (dense_of_mem_residual ((gen Unit).and (hs.eventually (gen Unit)))).nonempty
  replace aeval_homogeneous_scaling_independence_valuation : theta_evaluation_condition τ x (z ()) (ev ()) := aeval_homogeneous_scaling_independence_valuation ()
  replace eval_diophantine_fn : theta_evaluation_condition τ x (c • z ()) (eval2_vanishing_specialized ()) := eval_diophantine_fn ()
  have h_gauge_scalar : ∀ {w : Fin g → ℂ}, star_analytic_gauge_data τ M w → star_analytic_gauge_data τ M (c • w) := by
    rintro w ⟨n, rfl⟩
    refine ⟨fun j => (M : ℤ) ^ 2 * n j, ?_⟩
    rw [affine_transform, affine_transform, ← Matrix.mulVec_smul]
    congr 1
    ext j
    simp [hc]
    ring
  obtain ⟨T, hT⟩ : ∃ T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = c • y () :=
    ⟨{ toFun := fun y => c • y ()
       map_add' := fun y y' => smul_add _ _ _
       map_smul' := fun a y => by
         simp only [Pi.smul_apply, RingHom.id_apply]
         exact smul_comm _ _ _ }, fun _ => rfl⟩
  have hper : ∀ y : Unit → Fin g → ℂ, (∀ j, star_analytic_gauge_data τ M (y j)) → star_analytic_gauge_data τ M (T y) := fun y hy => by
    rw [hT]
    exact h_gauge_scalar (hy ())
  have scale : ∀ {σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ} {w w' : Fin g → ℂ}, row_op_closed_property τ M σ w w' → row_op_closed_property τ M σ (c • w) (c • w') := by
    intro σ w w' hm
    have key := hL g M hM τ he hτ g M τ Unit T hM he hτ hper σ (fun _ => w) (fun _ => w') fun _ => hm
    rwa [hT, hT] at key
  have hrange : ∀ y, eval2_vanishing_specialized () y ∈ Set.range (ev ()) := fun y =>
    ((V _ _ aeval_homogeneous_scaling_independence_valuation).2.2.2 _).2 fun σ hm => by
      have h1 := ((V _ _ eval_diophantine_fn).2.1 σ _).1 (scale hm)
      have h2 := (V _ _ eval_diophantine_fn).1 _ h1
      exact congrArg (fun f : E →ₐ[dual_algebraic_closure_Q] ℂ => f y) h2
  obtain ⟨ν, hν⟩ := alg_hom_factorization_through_range (ev ()) (eval2_vanishing_specialized ()) hrange
  refine ⟨ν, fun a y => ?_⟩
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  obtain ⟨n, rfl⟩ : ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a :=
    ⟨fun j => (a j).val, funext fun j => by simp⟩
  have hva := hΘ.value n (z ()) (ev ()) aeval_homogeneous_scaling_independence_valuation
  obtain ⟨σ, hσ⟩ := (hG E (ev ())).2 ((ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  have h_sigma_10 : (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp (ev ()) = (ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))) :=
    AlgHom.ext hσ
  have hm : row_op_closed_property τ M σ (z ()) (z () + affine_transform τ fun j => n j / M) := by
    refine ((V _ _ aeval_homogeneous_scaling_independence_valuation).2.1 σ _).2 ?_
    rw [h_sigma_10]
    exact hva
  have h1 := ((V _ _ eval_diophantine_fn).2.1 σ _).1 (scale hm)
  have h2 : theta_evaluation_condition τ x (c • (z () + affine_transform τ fun j => n j / M)) (eval2_vanishing_specialized ()) := by
    refine ((V _ _ eval_diophantine_fn).2.2.1 _).2 ⟨fun j => -n j, ?_⟩
    have hsub : c • z () - c • (z () + affine_transform τ fun j => n j / M) = -(c • affine_transform τ fun j => n j / M) := by
      rw [smul_add]
      abel
    rw [hsub, affine_transform, affine_transform, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
    congr 1
    ext j
    simp [hc]
    field_simp
  have h3 := (V _ _ h2).1 _ h1
  apply (ev ()).injective
  calc (ev ()) (Θ.t _ (ν y)) = σ (ev () (ν y)) := (hσ (ν y)).symm
    _ = σ (eval2_vanishing_specialized () y) := by rw [hν]
    _ = eval2_vanishing_specialized () y := congrArg (fun f : E →ₐ[dual_algebraic_closure_Q] ℂ => f y) h3
    _ = ev () (ν y) := (hν y).symm

end bounded_height_framework_2.gaussian_theta_transformations.Dual
