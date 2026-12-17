module

public import Proofs.submodule_invariant_endomorphism

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub

theorem submodule_map_le_iff {f : M.algEndoSubalgebra} {A B : M.Sub ι} :
    A.sub_map_by_endomorphism f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 := by
  rw [Sub.le_iff_forall_b_le]
  refine ⟨fun h x hx => h (Sub.mem_map_algEndo.2 ⟨x, hx, rfl⟩), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Sub.mem_map_algEndo.1 hy
  exact h x hx

theorem submodule_map_preserves_sup (f : M.algEndoSubalgebra) (A B : M.Sub ι) : (A ⊔ B).sub_map_by_endomorphism f = A.sub_map_by_endomorphism f ⊔ B.sub_map_by_endomorphism f :=
  (Sub.gc_map_comap_algEndo f).l_sup

theorem submodule_map_bot_is_bot (f : M.algEndoSubalgebra) : (⊥ : M.Sub ι).sub_map_by_endomorphism f = ⊥ :=
  (Sub.gc_map_comap_algEndo f).l_bot

theorem submodule_map_smul_le_submodule_lattice_operations_2 (c : R) (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.sub_map_by_endomorphism (c • f) ≤ A.sub_map_by_endomorphism f :=
  submodule_map_le_iff.2 fun x hx => (A.sub_map_by_endomorphism f).1.smul_mem c (Sub.mem_map_algEndo.2 ⟨x, hx, rfl⟩)

theorem annihilator_neg_eq (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.sub_map_by_endomorphism (-f) = A.sub_map_by_endomorphism f := by
  refine le_antisymm ?_ (by simpa using submodule_map_smul_le_submodule_lattice_operations_2 (-1) (-f) A)
  simpa using submodule_map_smul_le_submodule_lattice_operations_2 (-1) f A

theorem seminorm_sub_le_add (f g : M.algEndoSubalgebra) (A : M.Sub ι) :
    A.sub_map_by_endomorphism (f - g) ≤ A.sub_map_by_endomorphism f ⊔ A.sub_map_by_endomorphism g := by
  simpa only [sub_eq_add_neg, annihilator_neg_eq] using Sub.sub_map_by_endomorphism_add_le f (-g) A

theorem seminorm_finset_sum_le {J : Type*} {s : Finset J} {f : J → M.algEndoSubalgebra} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.sub_map_by_endomorphism (f j) ≤ B) : A.sub_map_by_endomorphism (∑ j ∈ s, f j) ≤ B := by
  refine Finset.sum_induction f (fun g => A.sub_map_by_endomorphism g ≤ B)
    (fun a b ha hb => (Sub.sub_map_by_endomorphism_add_le _ _ _).trans (sup_le ha hb)) ?_ h
  simp [Sub.sub_map_by_endomorphism_zero]

theorem top_seminorm_mul_le_fst (f g : M.algEndoSubalgebra) :
    (⊤ : M.Sub ι).sub_map_by_endomorphism (f * g) ≤ (⊤ : M.Sub ι).sub_map_by_endomorphism f := by
  rw [Sub.sub_map_by_endomorphism_mul]
  exact Sub.monotone_in_sub_submodule_rank_support f le_top

theorem annihilator_top_eq_bot_iff {f : M.algEndoSubalgebra} : (⊤ : M.Sub Unit).sub_map_by_endomorphism f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ Sub.sub_map_by_endomorphism_zero _⟩
  have hw : (fun _ : Unit => f.1 w) ∈ ((⊤ : M.Sub Unit).sub_map_by_endomorphism f).1 :=
    Sub.mem_map_algEndo.2 ⟨fun _ => w, by simp, rfl⟩
  rw [h, Sub.sub_bot_coe, Submodule.mem_bot] at hw
  exact congrFun hw ()

theorem seminorm_map_unit_smul (u : M.algEndoSubalgebraˣ) (A : M.Sub ι) : (A.sub_map_by_endomorphism u.1).sub_map_by_endomorphism u⁻¹.1 = A := by
  rw [← Sub.sub_map_by_endomorphism_mul, Units.inv_mul, Sub.sub_map_by_endomorphism_one]

theorem seminorm_map_unit_inv_smul (u : M.algEndoSubalgebraˣ) (A : M.Sub ι) : (A.sub_map_by_endomorphism u⁻¹.1).sub_map_by_endomorphism u.1 = A := by
  rw [← Sub.sub_map_by_endomorphism_mul, Units.mul_inv, Sub.sub_map_by_endomorphism_one]

theorem top_seminorm_idempotent_mem_iff {e : M.algEndoSubalgebra} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).sub_map_by_endomorphism e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨fun hx => ?_, fun h => Sub.mem_map_algEndo.2 ⟨x, by simp, funext h⟩⟩
  obtain ⟨y, -, rfl⟩ := Sub.mem_map_algEndo.1 hx
  exact fun i => LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem top_seminorm_le_iff_mul_eq {e f : M.algEndoSubalgebra} (he : e * e = e) :
    (⊤ : M.Sub Unit).sub_map_by_endomorphism f ≤ (⊤ : M.Sub Unit).sub_map_by_endomorphism e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ top_seminorm_mul_le_fst e f⟩
  have hw := h (Sub.mem_map_algEndo.2 ⟨fun _ : Unit => w, by simp, rfl⟩)
  exact (top_seminorm_idempotent_mem_iff he).1 hw ()

theorem top_seminorm_inf_idempotent {e e' : M.algEndoSubalgebra} (he : e * e = e) (coroot_commutes_with_other_e : e' * e' = e')
    (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).sub_map_by_endomorphism e ⊓ (⊤ : M.Sub ι).sub_map_by_endomorphism e' = (⊤ : M.Sub ι).sub_map_by_endomorphism (e * e') := by
  refine le_antisymm (Sub.le_iff_forall_b_le.2 fun x hx => ?_)
    (le_inf (top_seminorm_mul_le_fst e e') (by rw [h]; exact top_seminorm_mul_le_fst e' e))
  rw [Sub.submodule_inf_carrier, Submodule.mem_inf, top_seminorm_idempotent_mem_iff he, top_seminorm_idempotent_mem_iff coroot_commutes_with_other_e] at hx
  exact Sub.mem_map_algEndo.2
    ⟨x, by simp, funext fun i => show e.1 (e'.1 (x i)) = x i by rw [hx.2, hx.1]⟩

theorem top_seminorm_is_compl {e : M.algEndoSubalgebra} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).sub_map_by_endomorphism e) ((⊤ : M.Sub ι).sub_map_by_endomorphism (1 - e)) := by
  refine ⟨disjoint_iff_inf_le.2 (Sub.le_iff_forall_b_le.2 fun x hx => ?_),
    codisjoint_iff_le_sup.2 (Sub.le_iff_forall_b_le.2 fun x _ => ?_)⟩
  · rw [Sub.submodule_inf_carrier, Submodule.mem_inf, top_seminorm_idempotent_mem_iff he,
      top_seminorm_idempotent_mem_iff (IsIdempotentElem.one_sub he)] at hx
    rw [Sub.sub_bot_coe, Submodule.mem_bot]
    exact funext fun i => by simpa [hx.1 i] using (hx.2 i).symm
  · rw [Sub.submodule_sup_carrier]
    exact Submodule.mem_sup.2 ⟨_, Sub.mem_map_algEndo.2 ⟨x, by simp, rfl⟩,
      _, Sub.mem_map_algEndo.2 ⟨x, by simp, rfl⟩, funext fun i => by simp⟩

end Sub
end matroid_structure_entropy_decomposition_determinant_4

namespace finite_strict_complete_distance
open matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]

theorem rank_annihilator_le_rank (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (S : M.Sub ι) : is_pow_of_succ (M := M) (S.sub_map_by_endomorphism f) ≤ is_pow_of_succ S := by
  linarith [rank_decompose_via_hom f S, rank_nonneg_matrix_rank_submodule (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism f ⊥)]

theorem rank_preimage_sub_le_rank_sub (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) {S T : M.Sub ι} (h : T ≤ S) :
    is_pow_of_succ (M := M) (S.sub_map_by_endomorphism f) - is_pow_of_succ (M := M) (T.sub_map_by_endomorphism f) ≤ is_pow_of_succ S - is_pow_of_succ T := by
  linarith [rank_decompose_via_hom f S, rank_decompose_via_hom f T,
    val_strictMono_x.monotone (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism f ⊥) h)]

theorem seminorm_iSup_eq_iSup {J : Sort*} (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).sub_map_by_endomorphism f = ⨆ j, (A j).sub_map_by_endomorphism f :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo f).l_iSup

theorem rank_sup_le_sum (A B : M.Sub ι) : is_pow_of_succ (A ⊔ B) ≤ is_pow_of_succ A + is_pow_of_succ B := by
  linarith [rank_modular_law_matroid_filtration_valuation A B, rank_nonneg_matrix_rank_submodule (A ⊓ B)]

theorem rank_add_rank_eq_total_of_compl {A B : M.Sub Unit} (h : IsCompl A B) : is_pow_of_succ A + is_pow_of_succ B = M.top_val := by
  have := rank_modular_law_matroid_filtration_valuation A B
  rw [h.sup_eq_top, h.inf_eq_bot, rank_bot_zero, add_zero] at this
  exact this.symm

theorem rank_le_of_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => is_pow_of_succ (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  have hle : is_pow_of_succ (A ⊔ B) ≤ is_pow_of_succ B := ge_of_tendsto (by simpa using hT.const_add (is_pow_of_succ B)) (h.mono
    fun n hn => (val_strictMono_x.monotone (sup_le hn le_sup_left)).trans (rank_sup_le_sum B (T n)))
  exact sup_eq_right.1
    (by_contra fun kernel_nonzero_2 => not_le.2 (val_strictMono_x (le_sup_right.lt_of_ne' kernel_nonzero_2)) hle)
end finite_strict_complete_distance

end entropy_decomposition_determinant
