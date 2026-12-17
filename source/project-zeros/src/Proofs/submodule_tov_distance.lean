module
public import Proofs.filtration_submodule_transfer
public import Proofs.submodule_relation_properties

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.filtration_submodule_transfer
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
universe u
variable {R : Type} [CommRing R] {M : distance_structure_entropy_decomposition_determinant.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem antitone_inf_eq_of_eventually_eq_filtration_submodule_transfer_3 {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n := by
  rw [← hf.iInf_nat_add q, ← hg.iInf_nat_add q]
  exact iInf_congr fun n => h _ (Nat.le_add_left q n)

variable (M) in
def edge_length (A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}

theorem tov_distance_zero_of_dominated (h : ∀ q, ∃ q', A q' ≤ B q) : edge_length M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.rel_zero_of_le hq).le)

theorem submodule_distance_congr {A' B' : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : edge_length M A B = edge_length M A' B' :=
  iSup_congr fun q => antitone_inf_eq_of_eventually_eq_filtration_submodule_transfer_3 (fun _ _ h => M.rel_monotone_left (hA h) _)
    (fun _ _ h => M.rel_monotone_left (hA' h) _) q (h q)

theorem tov_distance_triangle_inequality (A B C : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : edge_length M A C ≤ edge_length M A B + edge_length M B C := by
  refine iSup_le fun q => ?_
  calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (edge_length M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
        (iInf_mono fun n => M.rel_triangle_ineq _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
          add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
    _ = edge_length M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
    _ ≤ _ := by gcongr; exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q

theorem ceil_div_offset_succ_mul (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : edge_length M A C = edge_length M A B + edge_length M B C := by
  refine le_antisymm (tov_distance_triangle_inequality A B C) ?_
  unfold edge_length
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.rel_antitone_right_submodule_relation_properties (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.rel_antitone_right_submodule_relation_properties (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.rel_inf_eq_rel _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.rel_inf_eq_rel]
    congr 1
    exact M.rel_meet_congr (by
      rw [inf_eq_right.2 (inf_le_inf_left _ (hCB q)), inf_assoc, inf_eq_right.2 (hCB q)])
  refine le_trans ?_ (M.rel_monotone_left (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.rel_monotone_left (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hP : Antitone P)

theorem l_as_valuation : distance_axioms_entropy_decomposition_determinant (filtration_matroid hP) fun S T => edge_length M (tow hP S) (tow hP T) where
  rel_zero_of_le h := tov_distance_zero_of_dominated fun q => ⟨q, tower_monotone_in_submodule hP h q⟩
  rel_inf_eq_rel S T := by
    have hS := (tower_is_filtration hP S).anti
    rw [funext (tower_inf_distributes hP S T)]
    exact submodule_distance_congr hS hS fun q q' h => M.rel_meet_congr (by rw [← inf_assoc, inf_eq_left.2 (hS h)])
  rel_add hCB hBA := ceil_div_offset_succ_mul (tower_is_filtration hP _).anti (tower_is_filtration hP _).anti (tower_is_filtration hP _).anti
    (tower_monotone_in_submodule hP hCB) (tower_monotone_in_submodule hP hBA)
  rel_map t S T := by
    have hS := (tower_is_filtration hP S).anti
    have hT := (tower_is_filtration hP T).anti
    rw [funext (tow_map_sup_distributes_filtration_submodule_transfer_3 hP t S T), funext (tower_matrix_pullback_commutes hP t T)]
    refine (submodule_distance_congr hS (fun _ _ h => sup_le_sup (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.rel_sup_right_eq_submodule_relation_properties, ← M.rel_sup_of_le_right (hT h), sup_comm]

variable (M P) in
structure homogeneous_eval_membership_relation where
  N : strict_complete_distance.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = edge_length M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}, AntitoneAboveFiltration P A → AntitoneAboveFiltration P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}, AntitoneAboveFiltration P B →
    lim (fun q => (B q).preimage_2 t) = (lim B).preimage_2 t

open Classical in
def mk' (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : (filtration_matroid hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem mk_fst_eq_filtration_submodule_transfer (hA : Antitone A) : (mk' hP A).1 = filtration_of_submodules P A := by
  simp only [mk', hA, dite_true]
  rfl

omit [Fintype κ] in
private theorem mk_unique_of_fst {S : (filtration_matroid hP).Sub ι} (hA : Antitone A) (h : filtration_of_submodules P A = S.1) : mk' hP A = S :=
  Subtype.ext ((mk_fst_eq_filtration_submodule_transfer hP hA).trans h)

include hP in
theorem tov_nonempty : Nonempty (homogeneous_eval_membership_relation M P) := by
  obtain ⟨N, φ, hφ⟩ := (distance_structure_entropy_decomposition_determinant.intro_2 (filtration_matroid hP) _ (l_as_valuation hP)).exists_hom_preserving_rel_simple
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show edge_length M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (tower_eq_join_pow_when_filtration_matches hP (mk_fst_eq_filtration_submodule_transfer hP hA).symm), funext (tower_eq_join_pow_when_filtration_matches hP (mk_fst_eq_filtration_submodule_transfer hP hB).symm)]
    refine submodule_distance_congr (antitone_join_pow_is_filtration hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.rel_sup_of_le_right ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [mk_unique_of_fst (S := ⊥) hP antitone_const (quotient_of_bot_is_bot P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [mk_unique_of_fst (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [quotient_preserves_sup, ← mk_fst_eq_filtration_submodule_transfer hP hA, ← mk_fst_eq_filtration_submodule_transfer hP hB]; rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [mk_unique_of_fst (S := (mk' hP A).map t) hP (fun _ _ h => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t (hA h))
      (by rw [quotient_commutes_with_map, ← mk_fst_eq_filtration_submodule_transfer hP hA]; rfl), φ.graded_component_homomorphism_compat]
  · intro ι _ A B hA hB
    rw [mk_unique_of_fst (S := mk' hP A ⊓ mk' hP B) hP (hA.inf_2 hB).anti
      (by rw [filtration_inf_distributes hA hB, ← mk_fst_eq_filtration_submodule_transfer hP hA.anti, ← mk_fst_eq_filtration_submodule_transfer hP hB.anti]; rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [mk_unique_of_fst (S := (mk' hP B).preimage_2 t) hP (hB.preimage_2 t).anti
      (by rw [filtration_matrix_pullback_eq_comap t hB, ← mk_fst_eq_filtration_submodule_transfer hP hB.anti]; rfl), φ.reindex_t_app]

namespace homogeneous_eval_membership_relation
variable (r : homogeneous_eval_membership_relation M P)

theorem almost_leq_limit (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tov_tendsto_of_lim_le (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.rel_zero_of_le h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.rel_monotone_left (hA h) _

theorem lim_le_of_pointwise_bound (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (tov_distance_zero_of_dominated h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.lim_le_of_pointwise_bound hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem tov_lim_eq_of_eventually_eq (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.lim_le_of_pointwise_bound hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.lim_le_of_pointwise_bound hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem lim_sup_pow_eq_lim (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.lim_le_of_pointwise_bound (antitone_join_pow_is_filtration hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (antitone_join_pow_is_filtration hP hA).anti fun _ => le_sup_left)
end homogeneous_eval_membership_relation

end entropy_decomposition_determinant.filtration_submodule_transfer
