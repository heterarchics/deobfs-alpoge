module

public import Proofs.matroid_filtration_valuation
public import Proofs.matrix_norm_axioms
public import Proofs.constrained_kernel_image_submodule
public import Proofs.submodule_rank_valuation

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_annihilator

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : matrix_norm_class R T) {ι κ : Type}
  [Fintype ι] [Fintype κ]

def valuation_matrix_data.edge_length (w : valuation_matrix_data R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem valuation_matrix_data.volume_monotone_in_submodule {w w' : valuation_matrix_data R T ι} (h : w.val (filtered_quotient_submodule R) ≤ w'.val (filtered_quotient_submodule R)) :
    w.edge_length r ≤ w'.edge_length r := by
  obtain ⟨y, hy⟩ := exists_lifting_for (R := R) w.a w.k
  have hmem : base_tag_true (span_relation_cone_pairing_decomposition R T) w.p y ∈ w'.val (filtered_quotient_submodule R) :=
    h (membership_char_exists.2 ⟨y, hy.mem, hy.ker, rfl⟩)
  obtain ⟨z, hz, h_k_lt_z, hpz⟩ := membership_char_exists.1 hmem
  obtain ⟨θ, hθ, hlift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := hlift w'.k 0 (by rw [h_k_lt_z, zero_matrix_split_and_selection])
  obtain ⟨l', hl'⟩ := hlift w'.p w.p hpz
  exact r.norm_subadditivity_under_commutation hθ (l := l) (l' := l') (by rw [hl, zero_add]) hl'

variable (R T) in
@[reducible] def filtration_matroid : matroid_structure_entropy_decomposition_determinant_4.{0} R :=
  matroid_structure_entropy_decomposition_determinant_4.intro_2 (span_relation_cone_pairing_decomposition R T) (fun ι => Set.range (valuation_matrix_data.val (filtered_quotient_submodule R) : valuation_matrix_data R T ι → _)) (range_surjective_property top_eq_top_submodule_rank_annihilator_2)

def edge_length (A : (filtration_matroid R T).Sub ι) : ℝ := A.2.choose.edge_length r

theorem rank_eq_of_val_eq (A : (filtration_matroid R T).Sub ι) (w : valuation_matrix_data R T ι) (h : w.val (filtered_quotient_submodule R) = A.1) :
    edge_length r A = w.edge_length r :=
  le_antisymm (valuation_matrix_data.volume_monotone_in_submodule r (A.2.choose_spec.trans h.symm).le)
    (valuation_matrix_data.volume_monotone_in_submodule r (h.trans A.2.choose_spec.symm).le)

theorem rank_is_monotone_submodule_rank_annihilator_3 : global_zeta_properties (M := filtration_matroid R T) (edge_length r) where
  mono {ι} _ A B hAB := valuation_matrix_data.volume_monotone_in_submodule r (by rwa [A.2.choose_spec, B.2.choose_spec])
  zeta_submodule_rank {ι κ} _ _ t A := by
    obtain ⟨w, hw⟩ := A.2
    rw [rank_eq_of_val_eq r A w hw, rank_eq_of_val_eq r (A.map t) ⟨w.a, w.k, t * w.p⟩ (by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, ← hw]; exact (map_composition_matrix _ _ _ _).symm),
      rank_eq_of_val_eq r _ ⟨w.a, fromRows w.k (t * w.p), w.p⟩ (by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_of_matrix_submodule, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, ← hw]
        exact (comap_kernel_intersection_eq_kernel_from_rows _ _ _ _).symm)]
    simp only [valuation_matrix_data.edge_length, r.norm_from_rows_row_op_invariance]
    ring

variable (R) in
def singleton_submodule (t : T) : (filtration_matroid R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_iff_unit_eval {t : T} {x : Unit → span_relation_cone_pairing_decomposition R T} : x ∈ (singleton_submodule R t).1 ↔ x () ∈ filtered_quotient_submodule R t := by
  change x ∈ constrained_kernel_image_submodule _ _ _ _ ↔ _
  simpa [membership_char_exists] using ⟨fun h => h (), fun h _ => h⟩

theorem is_monotone_submodule_rank_annihilator : Monotone (singleton_submodule R : T → _) := fun _ _ h =>
  matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun _ hx => mem_iff_unit_eval.2 (monotone_submodule_rank_annihilator h (mem_iff_unit_eval.1 hx))

theorem top_eq_top_submodule_rank_annihilator_3 : singleton_submodule R (⊤ : T) = ⊤ :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by simp [mem_iff_unit_eval, top_eq_top_submodule_rank_annihilator_2]

theorem sup_rank_eq_N (a : ι → T) (t : Matrix κ ι R) :
    edge_length r (Finset.univ.sup fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => t k i) (singleton_submodule R (a i))) = r.N a t := by
  rw [rank_eq_of_val_eq r _ ⟨a, (0 : Matrix Empty ι R), t⟩ ?_]
  · simp only [valuation_matrix_data.edge_length, r.norm_from_rows_zero_prefix, r.zero, sub_zero]
  · change constrained_kernel_image_submodule _ _ _ _ = _
    rw [kernel_empty_rows_sup_formula, matroid_structure_entropy_decomposition_determinant_4.Sub.finset_sup_carrier, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i => Submodule.ext fun y => ?_
    simp [matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled, mem_iff_unit_eval, funext_iff, mulVec_apply_x]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨fun _ => w, hw, e⟩, fun ⟨x, hx, e⟩ => ⟨x (), hx, e⟩⟩

theorem sup_step_eq_between_M {M : finite_strict_complete_distance.{0} R} (A : ι → M.Sub κ) :
    finite_strict_complete_distance.is_pow_of_succ (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [finite_strict_complete_distance.is_pow_of_succ, Finset.sup_univ_eq_iSup]

theorem matrix_norm_class.exists_faithful_embedding : ∃ (M : finite_strict_complete_distance.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      finite_strict_complete_distance.is_pow_of_succ (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => t k i) (U (a i))) = r.N a t := by
  have hx := rank_is_monotone_submodule_rank_annihilator_3 r
  obtain ⟨N, φ, hφ⟩ := distance_structure_entropy_decomposition_determinant.exists_hom_preserving_rel_simple (distance_structure_entropy_decomposition_determinant.intro_2 (filtration_matroid R T) _ hx.l_as_valuation)
  have key : ∀ {ι : Type} [Fintype ι] (A : (filtration_matroid R T).Sub ι),
      N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (edge_length r A) := fun A => by
    rw [← φ.hom_map_bot_hom_submodule_lattice_action_3, hφ]
    change ENNReal.ofReal (_ - edge_length r (A ⊓ ⊥)) = _
    simp [hx.bot_2]
  refine ⟨⟨N, ?_⟩, fun s => φ.app Unit (singleton_submodule R s), fun _ _ h => φ.mono (is_monotone_submodule_rank_annihilator h),
    by simp only [top_eq_top_submodule_rank_annihilator_3, φ.hom_map_top_hom_submodule_lattice_action_3], ?_⟩
  · rw [← φ.hom_map_top_hom_submodule_lattice_action_3, key]; exact ENNReal.ofReal_ne_top
  intro ι κ _ _ a t
  rw [sup_step_eq_between_M]
  change (N.rel _ ⊥).toReal = _
  simp only [← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_smul_family, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_finset_sup_hom_submodule_lattice_action_3]
  rw [key, ENNReal.toReal_ofReal (hx.bot_2.symm.le.trans (hx.mono bot_le)), sup_rank_eq_N]

end entropy_decomposition_determinant.submodule_rank_annihilator
