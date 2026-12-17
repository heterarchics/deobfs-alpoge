module

public import Proofs.ultrafilter_limit_submodules

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.ultraproduct_module_limits
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem ultrafilter_cls_well_defined {N : I → finite_strict_complete_distance.{0} K} {Ω : finite_strict_complete_distance.{0} K} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N Ω) (h : ∀ i, (N i).top_val = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.cls_and_lim_compatible_with h
  rw [← cls, ← cls]
  exact V.mk_word_eq_of_eq e

structure ultraproduct_module_structure_ultraproduct_module_limits (𝒰 : Ultrafilter I) (O : I → equivariant_module K G) (P : equivariant_module K G) extends ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem ultraproduct_module_exists (𝒰 : Ultrafilter I) (O : I → equivariant_module K G) : ∃ P, Nonempty (ultraproduct_module_structure_ultraproduct_module_limits 𝒰 O P) := by
  have one : ∀ i, (O i).M.top_val = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := existence_of_ultrafilter_limit 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.exists_action_lift one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.top_val one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem partial_choice_extension {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace ultraproduct_module_structure_ultraproduct_module_limits
variable {O : I → equivariant_module K G} {P : equivariant_module K G} (U : ultraproduct_module_structure_ultraproduct_module_limits 𝒰 O P)

theorem mk_word_eq_of_eq {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := ultrafilter_cls_well_defined U.toultrafilter_limit_structure_probabilistic_independence_bounds_2 (fun i => (O i).one) e

theorem ultraproduct_homomorphism_equivariance {Q : equivariant_module K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := partial_choice_extension (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem ultraproduct_morphism_limit_compatibility {Q : equivariant_module K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s, equivariant_matroid_morphism Q.a (O i).a) :
    ∃ D : equivariant_matroid_morphism Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).to_module_map x) →
      stewart_theorem_identity 𝒰 y ∧ D.to_module_map x = U.lim y := by
  obtain ⟨D, full_step_window_sub, to_module_map⟩ := U.toultrafilter_limit_structure_probabilistic_independence_bounds_2.morphism_preserves_relation (fun i => (O i).one) s hs fun i hi => (d i hi).tosubmodule_morphism
  exact ⟨⟨D, fun g ι _ => U.ultraproduct_homomorphism_equivariance (fun i hi => (d i hi).full_step_window_sub ι) (D.full_step_window_sub ι) (full_step_window_sub ι) g
    fun i hi => (d i hi).r_equivariance_under_sl2z g ι⟩, to_module_map⟩
end ultraproduct_module_structure_ultraproduct_module_limits

theorem ultraproduct_rank_preserving_morphism {M Ω : finite_strict_complete_distance.{0} K} {N : I → finite_strict_complete_distance.{0} K} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N Ω) (h : ∀ i, (N i).top_val = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.tomatroid_structure_entropy_decomposition_determinant_2.Hom (N i).tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := N i) ((φ i hi).app ι S) = finite_strict_complete_distance.log_cubed_bound S) :
    ∃ (Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom Ω.tomatroid_structure_entropy_decomposition_determinant_2) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := Ω) (Φ.app ι S) = finite_strict_complete_distance.log_cubed_bound S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = finite_strict_complete_distance.cone_maps_to_cone (φ i hi) (hφ i hi Unit) x) →
        stewart_theorem_identity 𝒰 y ∧ finite_strict_complete_distance.cone_maps_to_cone Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.ultraproduct_hom_extension h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have kernel_trivial_on_subspace : stewart_theorem_identity 𝒰 y := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.constant_measure_implies_cauchy (μ := x.C_measure_equals) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, finite_strict_complete_distance.map_preserves_first_component])
  refine ⟨kernel_trivial_on_subspace, step_function_structure_entropy_decomposition_determinant.ext (funext fun t => ?_)⟩
  rw [U.ultrafilter_limit_step_eq_iInf y kernel_trivial_on_subspace, step_function_structure_entropy_decomposition_determinant.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem ultraproduct_module_structure_ultraproduct_module_limits.ultraproduct_morphism_from_pointwise {O : I → equivariant_module K G} {P Q : equivariant_module K G} (U : ultraproduct_module_structure_ultraproduct_module_limits 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, group_compatible_matroid_morphism Q.a (O i).a) : ∃ J : group_compatible_matroid_morphism Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).to_module_map x) →
        stewart_theorem_identity 𝒰 y ∧ J.to_module_map x = U.lim y := by
  obtain ⟨Φ, log_cubed_bound, app, to_module_map⟩ := ultraproduct_rank_preserving_morphism U.toultrafilter_limit_structure_probabilistic_independence_bounds_2 (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).log_cubed_bound
  exact ⟨⟨Φ, log_cubed_bound, fun g ι _ => U.ultraproduct_homomorphism_equivariance (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).r_equivariance_under_sl2z g ι⟩, app, to_module_map⟩

theorem optimal_coprime_lift_exists {O P : equivariant_module K G} (U : ultraproduct_module_structure_ultraproduct_module_limits 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : group_compatible_matroid_morphism O.a (P.a.comp ρ), ∀ x, stewart_theorem_identity 𝒰 (N := fun _ => O.M) (fun n => O.a.to_module_map (c n) x) ∧
      j.to_module_map x = U.lim fun n => O.a.to_module_map (c n) x := by
  obtain ⟨Φ, log_cubed_bound, app, to_module_map⟩ := ultraproduct_rank_preserving_morphism U.toultrafilter_limit_structure_probabilistic_independence_bounds_2 (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.log_cubed_bound (c n)
  refine ⟨⟨Φ, log_cubed_bound, fun g ι _ A => ?_⟩, fun x => to_module_map x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.mk_word_eq_of_eq ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end entropy_decomposition_determinant.probabilistic_independence_bounds.ultraproduct_module_limits
