module

public import Proofs.modular_lattice_metric
public import Proofs.ultrafilter_limit_selection
import Proofs.almost_equality_setoid

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, valued_complete_lattice (L i)]
    (N : Type u) [valued_complete_lattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  val_cls_eq_limit : ∀ a, val (cls a) = ultrafilter_limit_ennreal 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), lift_sum_formula (L i) ≤ C

theorem valued_complete_lattice.ultraproduct_exists_if_bounded {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, valued_complete_lattice (L i)]
    (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), lift_sum_formula (L i) ≤ C) :
    ∃ (N : Type u) (_ : valued_complete_lattice N), Nonempty (valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N) := by
  let _ := ultrapower_asymptotic_quotient.asymptotic_quotient.to_riesz_norm h
  exact ⟨_, inferInstance, ⟨⟨ultrapower_asymptotic_quotient.asymptotic_quotient.zmod_char_group_homomorphism 𝒰 L, ultrapower_asymptotic_quotient.asymptotic_quotient.quotient_mk_surjective,
    fun _ => rfl, C, h⟩⟩⟩

theorem valued_complete_lattice.ultraproduct_existence {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, valued_complete_lattice (L i)]
    (C : ℝ)
    (h : ∀ i, lift_sum_formula (L i) ≤ C) : ∃ (N : Type u) (_ : valued_complete_lattice N), Nonempty (valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N) :=
  valued_complete_lattice.ultraproduct_exists_if_bounded 𝒰 L C (.of_forall h)

namespace valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  (U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N)

theorem tendsto_val_of_rep (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) := by
  obtain ⟨C, hC⟩ := U.bdd
  exact U.val_cls_eq_limit a ▸ tendsto_to_supremum 𝒰 (hC.mono fun i hi =>
    (abs_of_nonneg (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 _)).trans_le ((valued_complete_lattice.val_le_diameter _).trans hi))

theorem ultraproduct_rel_tendsto (a b : ∀ i, L i) :
    Tendsto (fun i => valued_lattice.rel (a i) (b i)) 𝒰 (𝓝 (valued_lattice.rel (U.cls a) (U.cls b))) := by
  simpa only [valued_lattice.rel, InfHomClass.map_inf, Pi.inf_apply] using
    (U.tendsto_val_of_rep a).sub (U.tendsto_val_of_rep (a ⊓ b))

theorem dist_continuous (a b : ∀ i, L i) :
    Tendsto (fun i => valued_lattice.D1_lt_d (a i) (b i)) 𝒰 (𝓝 (valued_lattice.D1_lt_d (U.cls a) (U.cls b))) := by
  simpa only [valued_lattice.D1_lt_d, InfHomClass.map_inf, SupHomClass.map_sup, Pi.inf_apply,
    Pi.sup_apply] using
    (U.tendsto_val_of_rep (a ⊔ b)).sub (U.tendsto_val_of_rep (a ⊓ b))

theorem ultraproduct_le_iff_tendsto_zero {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => valued_lattice.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => by simpa [valued_lattice.rel_zero_of_le h] using U.ultraproduct_rel_tendsto a b,
    fun h => valued_lattice.le_of_rel_nonpos_modular_lattice_metric_3 (tendsto_nhds_unique (U.ultraproduct_rel_tendsto a b) h).le⟩

theorem quotient_congruence {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  valued_lattice.edist_eq_zero_implies_eq <| tendsto_nhds_unique (U.dist_continuous a b) <|
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi, valued_lattice.dist_self_eq_zero_modular_lattice_metric])

theorem ultraproduct_cls_top : U.cls ⊤ = ⊤ :=
  let ⟨_, hb⟩ := U.surj ⊤
  top_unique (hb ▸ OrderHomClass.mono U.cls le_top)

theorem ultraproduct_cls_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, hb⟩ := U.surj ⊥
  bot_unique (hb ▸ OrderHomClass.mono U.cls bot_le)

include U in
theorem ultraproduct_tendsto : Tendsto (fun i => lift_sum_formula (L i)) 𝒰 (𝓝 (lift_sum_formula N)) := by
  simpa [lift_sum_formula, U.ultraproduct_cls_top] using U.tendsto_val_of_rep ⊤

theorem exists_lifted_phi {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {N' : Type u} [valued_complete_lattice N']
    (U' : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  choose rep hrep using U.surj
  have key a b : valued_lattice.rel (U'.cls fun i => f i (a i)) (U'.cls fun i => f i (b i)) ≤
      C * valued_lattice.rel (U.cls a) (U.cls b) :=
    le_of_tendsto_of_tendsto (U'.ultraproduct_rel_tendsto _ _) ((U.ultraproduct_rel_tendsto a b).const_mul C)
      (hf.mono fun i hi => by
        unfold valued_lattice.rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) : U'.cls (fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) :=
    valued_lattice.le_of_rel_nonpos_modular_lattice_metric_3 ((key a b).trans (by rw [valued_lattice.rel_zero_of_le h, mul_zero]))
  have mono : Monotone fun x => U'.cls fun i => f i (rep x i) :=
    fun y x h => le (rep y) (rep x) (by rwa [hrep, hrep])
  refine ⟨⟨_, mono⟩, fun a => le_antisymm (le _ _ (hrep _).le) (le _ _ (hrep _).ge),
    fun x y h => ?_⟩
  simpa only [OrderHom.coe_mk, hrep, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_eq_left.2 h, sup_eq_left.2 (mono h)]
    using key (rep x) (rep y)

end valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation

end entropy_decomposition_determinant
