module

public import Proofs.graded_filtration_transfer
public import Proofs.submodule_rel_tendsto

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.filtration_submodule_transfer
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
universe u
variable {R : Type} [CommRing R] {M : distance_structure_entropy_decomposition_determinant.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem antitone_inf_eq_of_eventually_eq_filtration_submodule_transfer_2 {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def edge_length (A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}

theorem submodule_distance_zero_of_cofinal (h : ∀ q, ∃ q', A q' ≤ B q) : edge_length M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.rel_eq_zero_of_le_modular_lattice_metric hq).le)

theorem submodule_distance_congr {A' B' : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : edge_length M A B = edge_length M A' B' :=
  iSup_congr fun q => antitone_inf_eq_of_eventually_eq_filtration_submodule_transfer_2 (fun _ _ h => M.rel_mono_left_modular_lattice_metric_2 (hA h) _)
    (fun _ _ h => M.rel_mono_left_modular_lattice_metric_2 (hA' h) _) q (h q)

theorem submodule_distance_triangle (A B C : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : edge_length M A C ≤ edge_length M A B + edge_length M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)

theorem ceil_div_offset_succ_mul (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : edge_length M A C = edge_length M A B + edge_length M B C := by
  refine le_antisymm (submodule_distance_triangle A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.rel_antimono_right _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.rel_antimono_right _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.rel_mono_left_modular_lattice_metric_2 (hA (le_max_right q n)) _))
  rw [← M.rel_sup_right (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.rel_inf_eq_rel]
  exact add_le_add (M.rel_mono_left_modular_lattice_metric_2 le_sup_left _)
    (M.rel_mono_left_modular_lattice_metric_2 (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hP : Antitone P)

theorem length_is_matroid_rank : distance_axioms_entropy_decomposition_determinant (filtration_matroid hP) fun S T => edge_length M (tow hP S) (tow hP T) where
  rel_eq_zero_of_le_modular_lattice_metric h := submodule_distance_zero_of_cofinal fun q => ⟨q, tow_monotone hP h q⟩
  rel_inf_eq_rel S T := submodule_distance_congr (tow_is_filtration hP S).anti (tow_is_filtration hP S).anti fun q q' h => by
    rw [tow_inf]
    exact M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 ((tow_is_filtration hP S).anti h)])
  rel_add {_ _ S T U} h h' := ceil_div_offset_succ_mul (tow_is_filtration hP S).anti (tow_is_filtration hP T).anti (tow_is_filtration hP U).anti
    (tow_monotone hP h) (tow_monotone hP h')
  rel_map t S T := submodule_distance_congr (tow_is_filtration hP _).anti (tow_is_filtration hP S).anti fun q q' h => by
    rw [tow_map_sup_distributes_filtration_submodule_transfer_2, tow_map_commute, sup_comm, M.rel_sup_left_simplify ((tow_is_filtration hP T).anti h), M.rel_map_adjunction]

variable (M P) in
structure homogeneous_eval_membership_relation where
  N : strict_complete_distance.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = edge_length M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, AntitoneAboveFiltration P A → AntitoneAboveFiltration P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}, AntitoneAboveFiltration P B →
    lim (fun q => (B q).reindex_T t) = (lim B).reindex_T t

open Classical in
def mk' (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : (filtration_matroid hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem mk_prime_first_component_equals_filtration (hA : Antitone A) : (mk' hP A).1 = conditional_extension P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem adjoin_root_element_decomposition : Nonempty (homogeneous_eval_membership_relation M P) := by
  obtain ⟨N, φ, hφ⟩ := (distance_structure_entropy_decomposition_determinant.of_fintype_sum _ _ (length_is_matroid_rank hP)).matrix_spanning_det_nonzero
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (submodule_distance_congr (tow_is_filtration hP _).anti hA fun q q' h => ?_)
    rw [tow_formula hP (mk_prime_first_component_equals_filtration hP hA).symm, tow_formula hP (mk_prime_first_component_equals_filtration hP hB).symm, sup_comm,
      M.rel_sup_left_simplify ((submodule_unit_pow_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.hom_map_bot_hom_submodule_lattice_action_2]
    exact congrArg _ (Subtype.ext ((mk_prime_first_component_equals_filtration hP antitone_const).trans (filtration_of_bot_is_bot P)))
  · intro ι _ A B hA hB
    rw [← φ.hom_map_sup_hom_submodule_lattice_action_2]
    refine congrArg _ (Subtype.ext ?_)
    rw [submodule_sup_carrier, mk_prime_first_component_equals_filtration hP hA, mk_prime_first_component_equals_filtration hP hB, ← filtration_of_submodules_sup]
    exact mk_prime_first_component_equals_filtration hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.graded_component_homomorphism_compat]
    refine congrArg _ (Subtype.ext ?_)
    rw [sub_map_coe, mk_prime_first_component_equals_filtration hP hA, mk_prime_first_component_equals_filtration hP fun _ _ h => sub_map_mono t (hA h), filtration_of_submodules_map]
  · intro ι _ A B hA hB
    rw [← φ.hom_map_inf_hom_submodule_lattice_action_2]
    refine congrArg _ (Subtype.ext ?_)
    rw [submodule_inf_carrier, mk_prime_first_component_equals_filtration hP hA.anti, mk_prime_first_component_equals_filtration hP hB.anti, mk_prime_first_component_equals_filtration hP (hA.combine_2 hB).anti, limit_inf_distributes hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.reindex_t_app]
    refine congrArg _ (Subtype.ext ?_)
    rw [sub_comap_coe, mk_prime_first_component_equals_filtration hP hB.anti, mk_prime_first_component_equals_filtration hP (hB.reindex_T t).anti, limit_matrix_comap_eq t hB]

namespace homogeneous_eval_membership_relation
variable (r : homogeneous_eval_membership_relation M P)

theorem almost_leq_limit (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem lim_le_implies_tendsto_rel (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le_modular_lattice_metric h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.rel_mono_left_modular_lattice_metric_2 (hA h) _

theorem lim_le_of_pointwise_bound (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (submodule_distance_zero_of_cofinal h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.lim_le_of_pointwise_bound hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem lim_eq_of_eventually_eq (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.lim_le_of_pointwise_bound hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.lim_le_of_pointwise_bound hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem sup_pow_eq_sup_pow (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.lim_le_of_pointwise_bound (filtration_join_pow hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (filtration_join_pow hP hA).anti fun _ => le_sup_left)
end homogeneous_eval_membership_relation

end entropy_decomposition_determinant.filtration_submodule_transfer
