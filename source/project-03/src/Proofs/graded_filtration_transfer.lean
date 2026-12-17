module

public import Proofs.submodule_relation_properties
public import Proofs.submodule_pow_relations

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.filtration_submodule_transfer
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
universe u
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def psi_bot_comap (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev prod_sub_rank_multiplicative : Type u := ∀ q, M.W ⧸ psi_bot_comap P q

def val_tendsto_inf (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → prod_sub_rank_multiplicative P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem graded_map_surjective : Function.Surjective (val_tendsto_inf P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (psi_bot_comap P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩

def filtration_of_submodules (A : ℕ → M.Sub ι) : Submodule R (ι → prod_sub_rank_multiplicative P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (val_tendsto_inf P ι)

theorem mem_filtration_of_submodules_intro {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : val_tendsto_inf P ι y ∈ filtration_of_submodules P A :=
  ⟨y, fun q _ => h q, rfl⟩

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem graded_map_commutes_matrix (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    base_tag_true (prod_sub_rank_multiplicative P) t (val_tendsto_inf P ι y) = val_tendsto_inf P κ fun q => base_tag_true M.W t (y q) := by
  funext k q
  simp only [mulVec_apply_x, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (psi_bot_comap P q).mkQ (fun i => t k i • y q i) Finset.univ).symm

theorem graded_map_eq_iff {y z : ℕ → ι → M.W} : val_tendsto_inf P ι y = val_tendsto_inf P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, mem_sub_pow]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)

theorem mem_filtration_of_submodules_iff {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    val_tendsto_inf P ι y ∈ filtration_of_submodules P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact submodule_sup_mem_iff.2 ⟨z q, hz q trivial, _, (graded_map_eq_iff P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => submodule_sup_mem_iff.1 (h q)
    refine ⟨a, fun q _ => ha q, ((graded_map_eq_iff P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q

theorem filtration_of_submodules_le_iff {A B : ℕ → M.Sub ι} : filtration_of_submodules P A ≤ filtration_of_submodules P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA : ∀ q', (Pi.single q y : ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e : q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (mem_filtration_of_submodules_iff P).1 (h (mem_filtration_of_submodules_intro P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (mem_filtration_of_submodules_iff P).2 fun q => h q (hy q trivial)

theorem filtration_of_submodules_absorb (A : ℕ → M.Sub ι) : filtration_of_submodules P (fun q => A q ⊔ (P q).pow ι) = filtration_of_submodules P A :=
  le_antisymm ((filtration_of_submodules_le_iff P).2 fun _ => le_rfl) ((filtration_of_submodules_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)

theorem filtration_of_bot_is_bot : filtration_of_submodules P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.mem_submodule_bot_iff.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _

theorem filtration_of_submodules_sup (A B : ℕ → M.Sub ι) : filtration_of_submodules P (fun q => A q ⊔ B q) = filtration_of_submodules P A ⊔ filtration_of_submodules P B := by
  refine le_antisymm ?_ (sup_le ((filtration_of_submodules_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)
    ((filtration_of_submodules_le_iff P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => submodule_sup_mem_iff.1 (hy q trivial)
  rw [show y = a + b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (mem_filtration_of_submodules_intro P ha) (mem_filtration_of_submodules_intro P hb)

theorem filtration_of_submodules_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    filtration_of_submodules P (fun q => (A q).map t) = (filtration_of_submodules P A).map (base_tag_true (prod_sub_rank_multiplicative P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => mem_sub_map.1 (hy q trivial)
    exact ⟨_, mem_filtration_of_submodules_intro P ha, by rw [graded_map_commutes_matrix, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [graded_map_commutes_matrix]
    exact mem_filtration_of_submodules_intro P fun q => ⟨_, hy q trivial, rfl⟩

structure AntitoneAboveFiltration (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem AntitoneAboveFiltration.lim_sup_pow_eq_lim (hA : AntitoneAboveFiltration P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)

theorem AntitoneAboveFiltration.combine_x (hA : AntitoneAboveFiltration P A) (hB : AntitoneAboveFiltration P B) : AntitoneAboveFiltration P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩

theorem AntitoneAboveFiltration.reindex_T (t : Matrix κ ι R) (hC : AntitoneAboveFiltration P C) : AntitoneAboveFiltration P fun q => (C q).reindex_T t :=
  ⟨fun _ _ h => sub_comap_mono t (hC.anti h), fun q => sub_map_le_iff_le_comap.1 ((sub_pow_map_le t _).trans (hC.ge q))⟩

theorem filtration_join_pow (hP : Antitone P) (hA : Antitone A) : AntitoneAboveFiltration P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (submodule_unit_pow_mono (hP h)), fun _ => le_sup_right⟩

theorem limit_inf_distributes (hA : AntitoneAboveFiltration P A) (hB : AntitoneAboveFiltration P B) :
    filtration_of_submodules P (fun q => A q ⊓ B q) = filtration_of_submodules P A ⊓ filtration_of_submodules P B := by
  ext x
  obtain ⟨y, rfl⟩ := graded_map_surjective P x
  simp only [Submodule.mem_inf, mem_filtration_of_submodules_iff, (hA.combine_x hB).lim_sup_pow_eq_lim, hA.lim_sup_pow_eq_lim, hB.lim_sup_pow_eq_lim, mem_submodule_inf_iff, forall_and]

theorem limit_matrix_comap_eq (t : Matrix κ ι R) (hC : AntitoneAboveFiltration P C) :
    filtration_of_submodules P (fun q => (C q).reindex_T t) = (filtration_of_submodules P C).comap (base_tag_true (prod_sub_rank_multiplicative P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := graded_map_surjective P x
  simp only [Submodule.mem_comap, graded_map_commutes_matrix, mem_filtration_of_submodules_iff, (hC.reindex_T t).lim_sup_pow_eq_lim, hC.lim_sup_pow_eq_lim, mem_sub_comap]

variable (P) in
def is_constructible_predicate (ι : Type) : Set (Submodule R (ι → prod_sub_rank_multiplicative P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ filtration_of_submodules P A = S}

theorem filtration_submodule_exists (hP : Antitone P) {S : Submodule R (ι → prod_sub_rank_multiplicative P)} (h : S ∈ is_constructible_predicate P ι) :
    ∃ A, AntitoneAboveFiltration P A ∧ filtration_of_submodules P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, filtration_join_pow hP hA, filtration_of_submodules_absorb P A⟩

theorem phi_bot_mem (hP : Antitone P) : submodule_family_closed R (prod_sub_rank_multiplicative P) (is_constructible_predicate P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, filtration_of_bot_is_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := filtration_submodule_exists hP hS
    obtain ⟨B, hB, rfl⟩ := filtration_submodule_exists hP hT
    exact ⟨_, (hA.combine_x hB).anti, limit_inf_distributes hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, filtration_of_submodules_sup P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => sub_map_mono t (hA h), filtration_of_submodules_map P t A⟩
  mem_comap_of_mem_valuation_subring t _ hT := by
    obtain ⟨B, hB, rfl⟩ := filtration_submodule_exists hP hT
    exact ⟨_, (hB.reindex_T t).anti, limit_matrix_comap_eq t hB⟩

abbrev filtration_matroid (hP : Antitone P) : matroid_structure_entropy_decomposition_determinant_2.{u} R := matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum (prod_sub_rank_multiplicative P) (is_constructible_predicate P) (phi_bot_mem hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (filtration_matroid hP).Sub ι := ⟨filtration_of_submodules P A, A, hA, rfl⟩

def tow (S : (filtration_matroid hP).Sub ι) : ℕ → M.Sub ι := (filtration_submodule_exists hP S.2).choose

theorem tow_is_filtration (S : (filtration_matroid hP).Sub ι) : AntitoneAboveFiltration P (tow hP S) := (filtration_submodule_exists hP S.2).choose_spec.1

theorem tow_limit_eq (S : (filtration_matroid hP).Sub ι) : filtration_of_submodules P (tow hP S) = S.1 := (filtration_submodule_exists hP S.2).choose_spec.2

theorem tow_formula {S : (filtration_matroid hP).Sub ι} (h : filtration_of_submodules P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← tow_limit_eq] at h
  refine le_antisymm ((filtration_of_submodules_le_iff P).1 h.ge q) (sup_le ?_ ((tow_is_filtration hP S).ge q))
  exact ((filtration_of_submodules_le_iff P).1 h.le q).trans ((tow_is_filtration hP S).lim_sup_pow_eq_lim q).le

theorem tow_monotone {S T : (filtration_matroid hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  have h' : filtration_of_submodules P (tow hP S) ≤ filtration_of_submodules P (tow hP T) := by rwa [tow_limit_eq, tow_limit_eq]
  exact ((filtration_of_submodules_le_iff P).1 h' q).trans ((tow_is_filtration hP T).lim_sup_pow_eq_lim q).le

theorem tow_inf (S T : (filtration_matroid hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := tow_is_filtration hP S
  have hT := tow_is_filtration hP T
  rw [tow_formula hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [limit_inf_distributes hS hT, tow_limit_eq, tow_limit_eq]; rfl),
    (hS.combine_x hT).lim_sup_pow_eq_lim]

theorem tow_map_commute (t : Matrix κ ι R) (T : (filtration_matroid hP).Sub κ) (q : ℕ) :
    tow hP (T.reindex_T t) q = (tow hP T q).reindex_T t := by
  have hT := tow_is_filtration hP T
  rw [tow_formula hP (A := fun q => (tow hP T q).reindex_T t) (by rw [limit_matrix_comap_eq t hT, tow_limit_eq]; rfl),
    (hT.reindex_T t).lim_sup_pow_eq_lim]

theorem tow_map_sup_distributes_filtration_submodule_transfer_2 (t : Matrix κ ι R) (S : (filtration_matroid hP).Sub ι) (T : (filtration_matroid hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tow_formula hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [filtration_of_submodules_sup, filtration_of_submodules_map, tow_limit_eq, tow_limit_eq]; rfl), sup_assoc, (tow_is_filtration hP T).lim_sup_pow_eq_lim]

end entropy_decomposition_determinant.filtration_submodule_transfer
