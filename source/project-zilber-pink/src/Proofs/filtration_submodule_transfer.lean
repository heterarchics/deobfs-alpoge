module
public import Proofs.submodule_relation_cauchy
public import Proofs.pow_submodule_relation

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.coeff_ratio_eq
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
universe u
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def equiv_extension_pointwise_iff (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev prod_sub_rank_multiplicative : Type u := ∀ q, M.W ⧸ equiv_extension_pointwise_iff P q

def teichmuller_downward (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → prod_sub_rank_multiplicative P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotient_map_surjective_filtration_submodule_transfer : Function.Surjective (teichmuller_downward P ι) := fun x => by
  choose y hy using fun k q => Submodule.Quotient.mk_surjective (equiv_extension_pointwise_iff P q) (x k q)
  exact ⟨fun q k => y k q, funext₂ hy⟩

def filtration_of_submodules (A : ℕ → M.Sub ι) : Submodule R (ι → prod_sub_rank_multiplicative P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (teichmuller_downward P ι)

theorem quotient_mem_of_membership {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : teichmuller_downward P ι y ∈ filtration_of_submodules P A :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun q _ => h q)

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem quotient_map_matrix_commutes (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    multiplicative_action_instance (prod_sub_rank_multiplicative P) t (teichmuller_downward P ι y) = teichmuller_downward P κ fun q => multiplicative_action_instance M.W t (y q) := by
  funext k q
  simp [teichmuller_downward, mulVec_apply_x, ← Submodule.mkQ_apply, map_sum]

theorem quotient_eq_iff_mod {y z : ℕ → ι → M.W} : teichmuller_downward P ι y = teichmuller_downward P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  refine ⟨fun h q => mem_sub_pow.2 fun k => (Submodule.Quotient.eq (equiv_extension_pointwise_iff P q)).1 (congrFun (congrFun h k) q),
    fun h => funext₂ fun k q => (Submodule.Quotient.eq (equiv_extension_pointwise_iff P q)).2 (mem_sub_pow.1 (h q) k)⟩

theorem quotient_mem_iff_component {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    teichmuller_downward P ι y ∈ filtration_of_submodules P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  refine ⟨fun ⟨x, hx, e⟩ q => ?_, fun h => ?_⟩
  · exact Submodule.mem_sup.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, y q - x q,
       (quotient_eq_iff_mod P).1 e.symm q, add_sub_cancel _ _⟩
  · choose a ha b hb e using fun q => Submodule.mem_sup.1 (h q)
    refine ⟨a, Submodule.mem_pi.2 fun q _ => ha q, ((quotient_eq_iff_mod P).2 fun q => ?_).symm⟩
    simpa only [← e q, add_sub_cancel_left] using hb q

theorem quotient_le_iff_component {A B : ℕ → M.Sub ι} : filtration_of_submodules P A ≤ filtration_of_submodules P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q a ha
    simpa using (quotient_mem_iff_component P).1 (h (quotient_mem_of_membership P (y := Pi.single q a) fun q' => by
      by_cases e : q' = q <;> simp [e, ha])) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (quotient_mem_iff_component P).2 fun q => h q (Submodule.mem_pi.1 hy q trivial)

theorem filtration_of_submodules_absorb (A : ℕ → M.Sub ι) : filtration_of_submodules P (fun q => A q ⊔ (P q).pow ι) = filtration_of_submodules P A :=
  le_antisymm ((quotient_le_iff_component P).2 fun _ => le_rfl) ((quotient_le_iff_component P).2 fun _ => le_sup_left.trans le_sup_left)

theorem quotient_of_bot_is_bot : filtration_of_submodules P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by simp [filtration_of_submodules]

theorem quotient_preserves_sup (A B : ℕ → M.Sub ι) : filtration_of_submodules P (fun q => A q ⊔ B q) = filtration_of_submodules P A ⊔ filtration_of_submodules P B := by
  refine le_antisymm ?_ (sup_le ((quotient_le_iff_component P).2 fun _ => le_sup_left.trans le_sup_left)
    ((quotient_le_iff_component P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => Submodule.mem_sup.1 (Submodule.mem_pi.1 hy q trivial)
  obtain rfl : a + b = y := funext e
  rw [map_add]
  exact Submodule.add_mem_sup (quotient_mem_of_membership P ha) (quotient_mem_of_membership P hb)

theorem quotient_commutes_with_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    filtration_of_submodules P (fun q => (A q).map t) = (filtration_of_submodules P A).map (multiplicative_action_instance (prod_sub_rank_multiplicative P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose x hx e using fun q => Sub.mem_map_iff_exists.1 (Submodule.mem_pi.1 hy q trivial)
    rw [← funext e, ← quotient_map_matrix_commutes]
    exact Submodule.mem_map_of_mem (quotient_mem_of_membership P hx)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [quotient_map_matrix_commutes]
    exact quotient_mem_of_membership P fun q => Sub.mem_map_iff_exists.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, rfl⟩

structure AntitoneAboveFiltration (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem AntitoneAboveFiltration.lim_sup_pow_eq_lim (hA : AntitoneAboveFiltration P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
theorem AntitoneAboveFiltration.good_map_inter (hA : AntitoneAboveFiltration P A) (hB : AntitoneAboveFiltration P B) : AntitoneAboveFiltration P fun q => A q ⊓ B q :=
  ⟨fun _ _ h => inf_le_inf (hA.anti h) (hB.anti h), fun q => le_inf (hA.ge q) (hB.ge q)⟩
theorem AntitoneAboveFiltration.preimage_2 (t : Matrix κ ι R) (hC : AntitoneAboveFiltration P C) : AntitoneAboveFiltration P fun q => (C q).preimage_2 t :=
  ⟨fun _ _ h => Sub.sub_comap_mono t (hC.anti h), fun q => map_le_iff_le_comap_2.1 ((pow_map_le_pow_interval_module_maps t _).trans (hC.ge q))⟩
theorem antitone_join_pow_is_filtration (hP : Antitone P) (hA : Antitone A) : AntitoneAboveFiltration P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (Sub.sub_pow_mono (hP h)), fun _ => le_sup_right⟩

private theorem filtration_le_iff_pointwise (hB : AntitoneAboveFiltration P B) : filtration_of_submodules P A ≤ filtration_of_submodules P B ↔ ∀ q, A q ≤ B q := by
  simp only [quotient_le_iff_component, hB.lim_sup_pow_eq_lim]

private theorem mem_filtration_iff_pointwise_mem (hA : AntitoneAboveFiltration P A) {y : ℕ → ι → M.W} : teichmuller_downward P ι y ∈ filtration_of_submodules P A ↔ ∀ q, y q ∈ (A q).1 := by
  simp only [quotient_mem_iff_component, hA.lim_sup_pow_eq_lim]

theorem filtration_inf_distributes (hA : AntitoneAboveFiltration P A) (hB : AntitoneAboveFiltration P B) :
    filtration_of_submodules P (fun q => A q ⊓ B q) = filtration_of_submodules P A ⊓ filtration_of_submodules P B := by
  refine le_antisymm (le_inf ((filtration_le_iff_pointwise hA).2 fun _ => inf_le_left)
    ((filtration_le_iff_pointwise hB).2 fun _ => inf_le_right)) ?_
  rintro x ⟨h₁, h₂⟩
  obtain ⟨y, rfl⟩ := quotient_map_surjective_filtration_submodule_transfer P x
  exact quotient_mem_of_membership P fun q => Submodule.mem_inf.2 ⟨(mem_filtration_iff_pointwise_mem hA).1 h₁ q, (mem_filtration_iff_pointwise_mem hB).1 h₂ q⟩

theorem filtration_matrix_pullback_eq_comap (t : Matrix κ ι R) (hC : AntitoneAboveFiltration P C) :
    filtration_of_submodules P (fun q => (C q).preimage_2 t) = (filtration_of_submodules P C).comap (multiplicative_action_instance (prod_sub_rank_multiplicative P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_comap, quotient_map_matrix_commutes]
    exact quotient_mem_of_membership P fun q => Submodule.mem_pi.1 hy q trivial
  · intro x hx
    obtain ⟨y, rfl⟩ := quotient_map_surjective_filtration_submodule_transfer P x
    rw [Submodule.mem_comap, quotient_map_matrix_commutes, mem_filtration_iff_pointwise_mem hC] at hx
    exact quotient_mem_of_membership P hx

variable (P) in
def filtration_submodule_set (ι : Type) : Set (Submodule R (ι → prod_sub_rank_multiplicative P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ filtration_of_submodules P A = S}

theorem submodule_exists_filtration (hP : Antitone P) {S : Submodule R (ι → prod_sub_rank_multiplicative P)} (h : S ∈ filtration_submodule_set P ι) :
    ∃ A, AntitoneAboveFiltration P A ∧ filtration_of_submodules P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, antitone_join_pow_is_filtration hP fun _ _ h => hA h, filtration_of_submodules_absorb P A⟩

theorem closure_bot_mem (hP : Antitone P) : DistinguishedSubmoduleSet R (prod_sub_rank_multiplicative P) (filtration_submodule_set P) where
  bot_mem ι _ := ⟨fun _ => ⊥, antitone_const, quotient_of_bot_is_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := submodule_exists_filtration hP hS
    obtain ⟨B, hB, rfl⟩ := submodule_exists_filtration hP hT
    exact ⟨_, fun _ _ h => (hA.good_map_inter hB).anti h, filtration_inf_distributes hA hB⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun _ _ h => sup_le_sup (hA h) (hB h), quotient_preserves_sup P A B⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => Sub.sub_map_mono t (hA h), quotient_commutes_with_map P t A⟩
  mem_comap_of_mem_valuation_subring t _ hS := by
    obtain ⟨C, hC, rfl⟩ := submodule_exists_filtration hP hS
    exact ⟨_, fun _ _ h => (hC.preimage_2 t).anti h, filtration_matrix_pullback_eq_comap t hC⟩

abbrev filtration_matroid (hP : Antitone P) : matroid_structure_entropy_decomposition_determinant_4.{u} R := matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound (prod_sub_rank_multiplicative P) (filtration_submodule_set P) (closure_bot_mem hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (filtration_matroid hP).Sub ι := ⟨filtration_of_submodules P A, A, hA, rfl⟩

def tow (S : (filtration_matroid hP).Sub ι) : ℕ → M.Sub ι := (submodule_exists_filtration hP S.2).choose

theorem tower_is_filtration (S : (filtration_matroid hP).Sub ι) : AntitoneAboveFiltration P (tow hP S) := (submodule_exists_filtration hP S.2).choose_spec.1
theorem tower_filtration_eq_submodule (S : (filtration_matroid hP).Sub ι) : filtration_of_submodules P (tow hP S) = S.1 := (submodule_exists_filtration hP S.2).choose_spec.2
theorem tower_eq_join_pow_when_filtration_matches {S : (filtration_matroid hP).Sub ι} (h : filtration_of_submodules P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  have hT := tower_is_filtration hP S
  exact le_antisymm ((quotient_le_iff_component P).1 ((tower_filtration_eq_submodule hP S).trans h.symm).le q)
    (sup_le ((filtration_le_iff_pointwise hT).1 (h.trans (tower_filtration_eq_submodule hP S).symm).le q) (hT.ge q))
theorem tower_monotone_in_submodule {S T : (filtration_matroid hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  exact (filtration_le_iff_pointwise (tower_is_filtration hP T)).1 (by rwa [tower_filtration_eq_submodule, tower_filtration_eq_submodule]) q
private theorem tower_eq_filtration_when_filtration_matches (hA : AntitoneAboveFiltration P A) {S : (filtration_matroid hP).Sub ι} (h : filtration_of_submodules P A = S.1) (q : ℕ) : tow hP S q = A q :=
  (tower_eq_join_pow_when_filtration_matches hP h q).trans (hA.lim_sup_pow_eq_lim q)
theorem tower_inf_distributes (S T : (filtration_matroid hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q :=
  tower_eq_filtration_when_filtration_matches hP ((tower_is_filtration hP S).good_map_inter (tower_is_filtration hP T))
    (by rw [filtration_inf_distributes (tower_is_filtration hP S) (tower_is_filtration hP T), tower_filtration_eq_submodule, tower_filtration_eq_submodule]; rfl) q
theorem tower_matrix_pullback_commutes (t : Matrix κ ι R) (T : (filtration_matroid hP).Sub κ) (q : ℕ) :
    tow hP (T.preimage_2 t) q = (tow hP T q).preimage_2 t :=
  tower_eq_filtration_when_filtration_matches hP ((tower_is_filtration hP T).preimage_2 t) (by rw [filtration_matrix_pullback_eq_comap t (tower_is_filtration hP T), tower_filtration_eq_submodule]; rfl) q
theorem tow_map_sup_distributes_filtration_submodule_transfer_3 (t : Matrix κ ι R) (S : (filtration_matroid hP).Sub ι) (T : (filtration_matroid hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tower_eq_join_pow_when_filtration_matches hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [quotient_preserves_sup, quotient_commutes_with_map, tower_filtration_eq_submodule, tower_filtration_eq_submodule]; rfl) q,
    sup_assoc, (tower_is_filtration hP T).lim_sup_pow_eq_lim]

end entropy_decomposition_determinant.coeff_ratio_eq
