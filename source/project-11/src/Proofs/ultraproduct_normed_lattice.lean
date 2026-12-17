module

public import Proofs.modular_lattice_metric
public import Proofs.ultrafilter_limit_diagonalization
import Proofs.asymptotic_negligibility

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, valued_complete_lattice (L i)] (N : Type u) [valued_complete_lattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  val_cls_eq_limit : ∀ a, val (cls a) = ultrafilter_limit_ennreal 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), top_val (L i) ≤ C
theorem valued_complete_lattice.exists_ultralimit_bounded_eventually {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, valued_complete_lattice (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), top_val (L i) ≤ C) :
    ∃ (N : Type u) (_ : valued_complete_lattice N), Nonempty (valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N) :=
  letI := ultrapower_asymptotic_quotient.asymptotic_quotient.to_riesz_norm h
  ⟨ultrapower_asymptotic_quotient.asymptotic_quotient 𝒰 L, this, ⟨⟨ultrapower_asymptotic_quotient.asymptotic_quotient.mk_word 𝒰 L, ultrapower_asymptotic_quotient.asymptotic_quotient.quotient_mk_surjective, fun _ => rfl, C, h⟩⟩⟩
theorem valued_complete_lattice.exists_nonempty_module_structure {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, valued_complete_lattice (L i)] (C : ℝ)
    (h : ∀ i, top_val (L i) ≤ C) : ∃ (N : Type u) (_ : valued_complete_lattice N), Nonempty (valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N) :=
  valued_complete_lattice.exists_ultralimit_bounded_eventually 𝒰 L C (.of_forall h)
namespace valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  (U : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N)
theorem tendsto_val (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.val_cls_eq_limit a ▸ ultrapower_asymptotic_quotient.val_tendsto_ultrafilter_limit hC a
theorem tendsto_rel_of_tendsto_submodule_emetric_space_2 (a b : ∀ i, L i) :
    Tendsto (fun i => valued_lattice.rel (a i) (b i)) 𝒰 (𝓝 (valued_lattice.rel (U.cls a) (U.cls b))) := by
  rw [valued_lattice.rel, ← InfHomClass.map_inf]
  exact (U.tendsto_val a).sub (U.tendsto_val (a ⊓ b))
theorem tendsto_val_of_ultraproduct (a b : ∀ i, L i) :
    Tendsto (fun i => valued_lattice.join_meet_val_diff (a i) (b i)) 𝒰 (𝓝 (valued_lattice.join_meet_val_diff (U.cls a) (U.cls b))) := by
  simpa only [valued_lattice.symmetric_rel_decomposition] using (U.tendsto_rel_of_tendsto_submodule_emetric_space_2 a b).add (U.tendsto_rel_of_tendsto_submodule_emetric_space_2 b a)
theorem cls_le_iff_tendsto_rel_zero {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => valued_lattice.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric h ▸ U.tendsto_rel_of_tendsto_submodule_emetric_space_2 a b,
    fun h => valued_lattice.le_of_rel_nonpos_modular_lattice_metric_2 (tendsto_nhds_unique (U.tendsto_rel_of_tendsto_submodule_emetric_space_2 a b) h).le⟩
theorem mk_word_eq_of_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  valued_lattice.eq_of_rel_sum_zero (tendsto_nhds_unique (U.tendsto_val_of_ultraproduct a b) (ultrapower_asymptotic_quotient.witt_congruence_pair.asymptotically_negligible_of_eventually_eq h))
theorem cls_top_eq_top : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem cls_bot_eq_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem rank_tendsto_limit : Tendsto (fun i => top_val (L i)) 𝒰 (𝓝 (top_val N)) := by
  have h := U.tendsto_val ⊤
  rwa [U.cls_top_eq_top] at h
theorem exists_map_indexed {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {N' : Type u} [valued_complete_lattice N'] (U' : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.cls_le_iff_tendsto_rel_zero.2 (squeeze_zero' (.of_forall fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_2 ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.cls_le_iff_tendsto_rel_zero.1 hab).const_mul C))
    exact (sub_le_sub_left (valued_lattice.val_monotone_modular_lattice_metric_2 (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendsto_val _).sub (U'.tendsto_val _))
    (((U.tendsto_val a).sub (U.tendsto_val (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation

end entropy_decomposition_determinant
