import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace torsion_subgroup_finiteness

lemma torsion_finite_via_hom {M N : Type*} [Group M] [Group N] (hc : ∀ x y : M, x * y = y * x)
    (f : M →* N) (n : ℕ) (S : Set N) (hS : S.Finite) (hX : ∀ x : M, x ^ n = 1 → f x ∈ S)
    (hK : {z : M | f z = 1 ∧ z ^ n = 1}.Finite) : {x : M | x ^ n = 1}.Finite := by
  have hsub : {x : M | x ^ n = 1} ⊆ ⋃ b ∈ S, {x : M | x ^ n = 1 ∧ f x = b} := by
    intro x hx
    exact Set.mem_biUnion (hX x hx) ⟨hx, rfl⟩
  refine (hS.biUnion fun b _ => ?_).subset hsub
  by_cases h : ∃ x₀, x₀ ^ n = 1 ∧ f x₀ = b
  · obtain ⟨x₀, h₀, hb⟩ := h
    refine (hK.image (x₀ * ·)).subset ?_
    rintro y ⟨hy, hfy⟩
    refine ⟨x₀⁻¹ * y, ⟨?_, ?_⟩, by simp⟩
    · simp [map_mul, map_inv, hb, hfy]
    · rw [Commute.mul_pow (hc _ _), inv_pow, h₀, hy, inv_one, _root_.one_mul]
  · refine Set.finite_empty.subset ?_
    rintro y ⟨hy, hfy⟩
    exact h ⟨y, hy, hfy⟩

lemma torsion_product_finite {M : Type*} [Group M] (hc : ∀ x y : M, x * y = y * x) (m q : ℕ)
    (hm : {x : M | x ^ m = 1}.Finite) (hq : {x : M | x ^ q = 1}.Finite) :
    {x : M | x ^ (m * q) = 1}.Finite := by
  let f : M →* M :=
    { toFun := (· ^ q), map_one' := one_pow q
      map_mul' := fun x y => Commute.mul_pow (hc x y) q }
  refine torsion_finite_via_hom hc f (m * q) _ hm (fun x hx => ?_) (hq.subset fun z hz => hz.1)
  change (x ^ q) ^ m = 1
  rw [← pow_mul, mul_comm, hx]

lemma torsion_power_finite {M : Type*} [Group M] (hc : ∀ x y : M, x * y = y * x) (p : ℕ)
    (hp : {x : M | x ^ p = 1}.Finite) (a : ℕ) : {x : M | x ^ (p ^ a) = 1}.Finite := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; exact torsion_product_finite hc _ _ ih hp

end torsion_subgroup_finiteness

theorem opaque_prop_implication_chain_1_result : multi_hypothesis_frobenius_finiteness := by
  intro h_applied_lemma prod_in_weight_submodule h_second_component_16 h_main_5 k _ _ G _ n hG h_semiconj_of_real hn
  obtain ⟨G₀, j, hj, T, B, i, π, hT, -, hpb⟩ := h_semiconj_of_real
  let _ := Fintype.ofFinite k
  obtain ⟨p, hch⟩ := CharP.exists k
  have hp : p.Prime := CharP.char_is_prime k p
  have := Fact.mk hp
  obtain ⟨a, m, pm_intertwining, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hm : (m : k) ≠ 0 := fun h => pm_intertwining ((CharP.cast_eq_zero_iff k p m).mp h)
  have key : finite_n_torsion_points G₀ (p ^ a) := by
    intro Ω _ _
    have hinj : Function.Injective (IsMonHom.monoidHom j.hom.hom (spec k Ω)) := by
      intro x y hxy
      simp only [IsMonHom.monoidHom_apply] at hxy
      apply Over.OverMorphism.ext
      have := congrArg (fun f => f.left) hxy
      simp only [Over.comp_left] at this
      exact (cancel_mono _).mp this
    have hc₀ : ∀ x y : spec k Ω ⟶ G₀.X, x * y = y * x := fun x y =>
      hinj (by rw [map_mul, map_mul, mul_comm])
    have hK : {z : spec k Ω ⟶ G₀.X |
        IsMonHom.monoidHom π.hom.hom (spec k Ω) z = 1 ∧ z ^ p = 1}.Finite := by
      have h_injective_7 : Function.Injective (IsMonHom.monoidHom i.hom.hom (spec k Ω)) := by
        intro t t' h_norm_sq_nonneg
        simp only [IsMonHom.monoidHom_apply] at h_norm_sq_nonneg
        exact hpb.hom_ext h_norm_sq_nonneg (Subsingleton.elim _ _)
      refine ((h_second_component_16 k T p hT hp.ne_zero Ω).image
        (IsMonHom.monoidHom i.hom.hom (spec k Ω))).subset ?_
      rintro z ⟨hz, h_z_pow_eq⟩
      simp only [IsMonHom.monoidHom_apply, Hom.one_def] at hz
      refine ⟨hpb.lift z (CartesianMonoidalCategory.toUnit _) hz, ?_, by simp⟩
      apply h_injective_7
      rw [map_pow, map_one]
      simpa using h_z_pow_eq
    have hG₀ : {x : spec k Ω ⟶ G₀.X | x ^ p = 1}.Finite :=
      torsion_subgroup_finiteness.torsion_finite_via_hom hc₀ (IsMonHom.monoidHom π.hom.hom (spec k Ω)) p _
        (prod_in_weight_submodule k p B Ω) (fun x hx => by simp only [Set.mem_ofPred_eq, ← map_pow, hx, map_one]) hK
    exact torsion_subgroup_finiteness.torsion_power_finite hc₀ p hG₀ a
  intro Ω _ _
  exact torsion_subgroup_finiteness.torsion_product_finite (fun x y => mul_comm x y) _ _
    (h_main_5 k G₀ G j (p ^ a) hG hj key Ω) (h_applied_lemma k G m hG hm Ω)

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
