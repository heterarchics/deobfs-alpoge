module

public import Proofs.submodule_invariance

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem sub_mem_iff {f : M.algEndoSubalgebra} {A B : M.Sub ι} :
    A.map_algEndo f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem sub_map_sup_submodule_lattice_operations_2 (f : M.algEndoSubalgebra) (A B : M.Sub ι) : (A ⊔ B).map_algEndo f = A.map_algEndo f ⊔ B.map_algEndo f :=
  (gc_map_comap_algEndo f).l_sup

theorem sub_map_bot_submodule_lattice_operations_2 (f : M.algEndoSubalgebra) : (⊥ : M.Sub ι).map_algEndo f = ⊥ := (gc_map_comap_algEndo f).l_bot

theorem sub_map_smul_le_submodule_lattice_operations_2 (c : R) (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.map_algEndo (c • f) ≤ A.map_algEndo f :=
  sub_mem_iff.2 fun x hx => (A.map_algEndo f).1.smul_mem c ⟨x, hx, rfl⟩

theorem sub_map_neg (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.map_algEndo (-f) = A.map_algEndo f := by
  have le : ∀ g : M.algEndoSubalgebra, A.map_algEndo (-g) ≤ A.map_algEndo g := fun g => by simpa using sub_map_smul_le_submodule_lattice_operations_2 (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem sub_map_sub_le (f g : M.algEndoSubalgebra) (A : M.Sub ι) : A.map_algEndo (f - g) ≤ A.map_algEndo f ⊔ A.map_algEndo g := by
  rw [sub_eq_add_neg, ← sub_map_neg g]
  exact map_algEndo_add_le f (-g) A

theorem sub_map_finset_sum_le {J : Type*} {s : Finset J} {f : J → M.algEndoSubalgebra} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.map_algEndo (f j) ≤ B) : A.map_algEndo (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.map_algEndo g ≤ B) (fun g g' hg hg' => (map_algEndo_add_le g g' A).trans (sup_le hg hg'))
    ((map_algEndo_zero A).trans_le bot_le) h

theorem support_product_le_left (f g : M.algEndoSubalgebra) : (⊤ : M.Sub ι).map_algEndo (f * g) ≤ (⊤ : M.Sub ι).map_algEndo f := by
  rw [map_algEndo_mul]
  exact sub_map_le_of_le f le_top

theorem sub_map_top_iff_eq_zero {f : M.algEndoSubalgebra} : (⊤ : M.Sub Unit).map_algEndo f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ map_algEndo_zero ⊤⟩
  exact congrFun (mem_submodule_bot_iff.1 (sub_mem_iff.1 h.le (fun _ => w) trivial)) ()

theorem sub_map_unit_smul_inv_smul (u : M.algEndoSubalgebraˣ) (A : M.Sub ι) : (A.map_algEndo u.1).map_algEndo u⁻¹.1 = A := by
  rw [← map_algEndo_mul, Units.inv_mul, map_algEndo_one]

theorem sub_map_unit_inv_smul_smul (u : M.algEndoSubalgebraˣ) (A : M.Sub ι) : (A.map_algEndo u⁻¹.1).map_algEndo u.1 = A := by
  rw [← map_algEndo_mul, Units.mul_inv, map_algEndo_one]

theorem sub_map_top_idempotent_mem_iff {e : M.algEndoSubalgebra} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).map_algEndo e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem sub_map_top_idempotent_le_iff {e f : M.algEndoSubalgebra} (he : e * e = e) :
    (⊤ : M.Sub Unit).map_algEndo f ≤ (⊤ : M.Sub Unit).map_algEndo e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ support_product_le_left e f⟩
  exact (sub_map_top_idempotent_mem_iff he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem sub_map_top_idempotent_inf {e e' : M.algEndoSubalgebra} (he : e * e = e) (coroot_commutes_with_other_e : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).map_algEndo e ⊓ (⊤ : M.Sub ι).map_algEndo e' = (⊤ : M.Sub ι).map_algEndo (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (support_product_le_left e e') (h ▸ support_product_le_left e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(sub_map_top_idempotent_mem_iff coroot_commutes_with_other_e).1 hx.2, (sub_map_top_idempotent_mem_iff he).1 hx.1]

theorem sub_map_top_idempotent_compl {e : M.algEndoSubalgebra} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).map_algEndo e) ((⊤ : M.Sub ι).map_algEndo (1 - e)) := by
  have coroot_commutes_with_other_e : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [sub_map_top_idempotent_inf he coroot_commutes_with_other_e.one_sub (by noncomm_ring), coroot_commutes_with_other_e.mul_one_sub_self, map_algEndo_zero]
  · simpa only [add_sub_cancel, map_algEndo_one] using map_algEndo_add_le e (1 - e) (⊤ : M.Sub ι)

end Sub
end matroid_structure_entropy_decomposition_determinant_2

namespace finite_strict_complete_distance
open matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]

theorem rank_comap_le_rank (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (S : M.Sub ι) : log_cubed_bound (M := M) (S.map_algEndo f) ≤ log_cubed_bound S := by
  linarith [entropy_comap_add f S, rank_nonneg_matrix_rank_submodule (M := M) (S ⊓ Sub.comap_algEndo f ⊥)]

theorem rank_map_sub_le (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) {S T : M.Sub ι} (h : T ≤ S) :
    log_cubed_bound (M := M) (S.map_algEndo f) - log_cubed_bound (M := M) (T.map_algEndo f) ≤ log_cubed_bound S - log_cubed_bound T := by
  linarith [entropy_comap_add f S, entropy_comap_add f T, rank_mono_x (M := M) (inf_le_inf_right (Sub.comap_algEndo f ⊥) h)]

theorem sub_map_iSup {J : Sort*} (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).map_algEndo f = ⨆ j, (A j).map_algEndo f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.gc_map_comap_algEndo f)

theorem rank_sup_le_sum (A B : M.Sub ι) : log_cubed_bound (A ⊔ B) ≤ log_cubed_bound A + log_cubed_bound B := by
  linarith [modular_law A B, rank_nonneg_matrix_rank_submodule (A ⊓ B)]

theorem compl_measure_additivity {A B : M.Sub Unit} (h : IsCompl A B) : log_cubed_bound A + log_cubed_bound B = M.top_val := by
  rw [← modular_law, h.sup_eq_top, h.inf_eq_bot, val_bot_eq_zero_matroid_filtration_valuation, add_zero, top_val]

theorem measure_limit_le {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => log_cubed_bound (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (rank_antisymm_matroid_filtration_valuation_2 le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (log_cubed_bound B)) (h.mono fun n hn => ?_)
  exact (rank_mono_x (sup_le hn le_sup_left)).trans (rank_sup_le_sum B (T n))
end finite_strict_complete_distance

end entropy_decomposition_determinant
