module

public import Proofs.ultrafilter_limit_structure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.ultraproduct_module_limits
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem ratio_in_group_mod_N {N : I → finite_strict_complete_distance.{0} K} {Ω : finite_strict_complete_distance.{0} K} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N Ω) (h : ∀ i, (N i).lift_sum_formula = 1)
    {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.exists_limit_object_matching_cls_and_lim h
  simpa only [← cls] using V.quotient_congruence e
structure ultraproduct_action_structure (𝒰 : Ultrafilter I) (O : I → equivariant_module K G) (P : equivariant_module K G)
    extends ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A,
    (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem ultraproduct_action_exists (𝒰 : Ultrafilter I) (O : I → equivariant_module K G) : ∃ P, Nonempty (ultraproduct_action_structure 𝒰 O P) := by
  have one := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := limit_exists_for_unit_rank 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.pi_group_action_lift one (fun _ => ⊤) (fun _ => by simp)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.lift_sum_formula one⟩, ⟨{ U with
    act := fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm }⟩⟩
theorem base_change_nonempty {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical
  exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩
namespace ultraproduct_action_structure
variable {O : I → equivariant_module K G} {P : equivariant_module K G} (U : ultraproduct_action_structure 𝒰 O P)

theorem quotient_congruence {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι}
    (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T :=
  ratio_in_group_mod_N U.toultrafilter_limit_structure_probabilistic_independence_bounds_3 (fun i => (O i).one) e
theorem ultraproduct_action_commutes_with_hom {Q : equivariant_module K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T)
    (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A))
    (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := base_change_nonempty s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]
theorem ultraproduct_limit_via_morphism {Q : equivariant_module K G} {s : Set I} (hs : s ∈ 𝒰)
    (d : ∀ i ∈ s, equivariant_matroid_morphism Q.a (O i).a) :
    ∃ D : equivariant_matroid_morphism Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F),
      (∀ i (hi : i ∈ s), y i = (d i hi).to_module_map x) →
      stewart_theorem_identity 𝒰 y ∧ D.to_module_map x = U.lim y := by
  obtain ⟨D, to_onnf_abbrev, to_module_map⟩ := U.toultrafilter_limit_structure_probabilistic_independence_bounds_3.exists_ultra_limit_morphism (fun i => (O i).one) s hs fun i hi => (d i hi).tochain_transfer_class
  exact ⟨⟨D, fun g ι _ S => U.ultraproduct_action_commutes_with_hom _ _ (to_onnf_abbrev ι) g (fun i hi => (d i hi).r_equivariance_under_sl2z g ι) S⟩, to_module_map⟩
end ultraproduct_action_structure

theorem ultraproduct_hom_limit_existence {M Ω : finite_strict_complete_distance.{0} K} {N : I → finite_strict_complete_distance.{0} K} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N Ω)
    (h : ∀ i, (N i).lift_sum_formula = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.tomatroid_structure_entropy_decomposition_determinant_4.Hom (N i).tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι),
      finite_strict_complete_distance.theta_log_map (M := N i) ((φ i hi).app ι S) = finite_strict_complete_distance.theta_log_map S) :
    ∃ (Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom Ω.tomatroid_structure_entropy_decomposition_determinant_4)
      (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := Ω) (Φ.app ι S) = finite_strict_complete_distance.theta_log_map S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F),
        (∀ i (hi : i ∈ s), y i = finite_strict_complete_distance.lift_filter_from_submodule (φ i hi) (hφ i hi Unit) x) →
        stewart_theorem_identity 𝒰 y ∧ finite_strict_complete_distance.lift_filter_from_submodule Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.ultrapower_hom_exists h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have exists_intermediate_set : stewart_theorem_identity 𝒰 y := fun ε hε =>
    (stewart_theorem_identity.const (𝒰 := 𝒰) x ε hε).imp fun A hA => by
    filter_upwards [hA, hs] with i hi hi'
    rwa [e i hi', ← isometry_commutes_with, (linear_map_is_isometry _ _).dist_eq]
  refine ⟨exists_intermediate_set, step_function_structure_entropy_decomposition_determinant.ext (funext fun t => (step_function_structure_entropy_decomposition_determinant.left _ t).trans ?_)⟩
  rw [U.ultralimit_step_eq y exists_intermediate_set]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi, finite_strict_complete_distance.isometry_step_commutes]
theorem ultraproduct_action_structure.ultraproduct_morphism_transfer {O : I → equivariant_module K G} {P Q : equivariant_module K G} (U : ultraproduct_action_structure 𝒰 O P) {s : Set I}
    (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, equivariant_morphism_structure Q.a (O i).a) : ∃ J : equivariant_morphism_structure Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι),
        (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).to_module_map x) →
        stewart_theorem_identity 𝒰 y ∧ J.to_module_map x = U.lim y := by
  obtain ⟨Φ, hΦ, cls, to_module_map⟩ :=
    ultraproduct_hom_limit_existence U.toultrafilter_limit_structure_probabilistic_independence_bounds_3 (fun i => (O i).one) hs (fun i hi => (j i hi).hom) fun i hi => (j i hi).theta_log_map
  exact ⟨⟨Φ, hΦ, fun g ι _ S => U.ultraproduct_action_commutes_with_hom _ _ (cls ι) g (fun i hi => (j i hi).r_equivariance_under_sl2z g ι) S⟩,
    cls, to_module_map⟩
theorem ultraproduct_twisted_action_limit {O P : equivariant_module K G} (U : ultraproduct_action_structure 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : equivariant_morphism_structure O.a (P.a.comp ρ), ∀ x, stewart_theorem_identity 𝒰 (N := fun _ => O.M) (fun n => O.a.to_module_map (c n) x) ∧
      j.to_module_map x = U.lim fun n => O.a.to_module_map (c n) x := by
  obtain ⟨Φ, hΦ, cls, to_module_map⟩ := ultraproduct_hom_limit_existence U.toultrafilter_limit_structure_probabilistic_independence_bounds_3 (fun _ => O.one) univ_mem
    (fun n _ => O.a.hom (c n)) fun n _ => O.a.theta_log_map (c n)
  refine ⟨⟨Φ, hΦ, fun g ι _ A => ?_⟩, fun x => to_module_map x _ fun _ _ => rfl⟩
  show _ = (P.a.hom (ρ g)).app ι _
  rw [cls ι _ _ fun _ _ => rfl, cls ι _ _ fun _ _ => rfl, U.act]
  refine U.quotient_congruence ((hc g).mono fun n hn => ?_)
  simp only [← O.a.mul, ← hn, inv_mul_cancel_right]
end entropy_decomposition_determinant.probabilistic_independence_bounds.ultraproduct_module_limits
