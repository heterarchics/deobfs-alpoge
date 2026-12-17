module

public import Proofs.matroid_valuation_modular
public import Proofs.submodule_rank_norm
public import Proofs.constrained_kernel_annihilator
public import Proofs.submodule_rank_matroid

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_annihilator

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : matrix_norm_structure_submodule_rank_annihilator R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def valuation_matrix_data.edge_length (w : valuation_matrix_data R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem valuation_matrix_data.rank_monotone_base_changed {w w' : valuation_matrix_data R T ι} (h : w.val (filtered_quotient_submodule R) ≤ w'.val (filtered_quotient_submodule R)) : w.edge_length r ≤ w'.edge_length r := by
  obtain ⟨y, hy⟩ := surj_units_and_elements w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := constrained_kernel_image_membership.1 (h (constrained_kernel_image_membership.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (mulVec_zero_2 y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.norm_from_rows_subtraction_inequality hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def filtration_matroid : matroid_structure_entropy_decomposition_determinant_2.{0} R :=
  matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum (good_element_structure_derivation_valuation_approximation R T) (fun ι => Set.range (valuation_matrix_data.val (filtered_quotient_submodule R) : valuation_matrix_data R T ι → _)) (annihilator_data_bot_mem filtered_quotient_top_is_top)

def edge_length (A : (filtration_matroid R T).Sub ι) : ℝ := A.2.choose.edge_length r

theorem rank_eq_witness_rank (A : (filtration_matroid R T).Sub ι) (w : valuation_matrix_data R T ι) (h : w.val (filtered_quotient_submodule R) = A.1) : edge_length r A = w.edge_length r :=
  le_antisymm (valuation_matrix_data.rank_monotone_base_changed r (A.2.choose_spec.trans h.symm).le) (valuation_matrix_data.rank_monotone_base_changed r (A.2.choose_spec.trans h.symm).ge)

theorem rank_is_monotone_submodule_rank_annihilator_2 : global_zeta_properties (M := filtration_matroid R T) (edge_length r) where
  mono {_ _ A B} h := valuation_matrix_data.rank_monotone_base_changed r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  zeta_submodule_rank t A := by
    obtain ⟨w, hw⟩ := A.2
    have existence_of_differentiable_determinant_function : valuation_matrix_data.val (filtered_quotient_submodule R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥).1 := by
      rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_inf_carrier, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_coe, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_bot_coe, ← hw]
      exact (annihilator_inter_comap_eq_annihilator_fromRows w.a w.k w.p t).symm
    have hasFDeriv_im_of_hasDerivAt : valuation_matrix_data.val (filtered_quotient_submodule R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_coe, ← hw]
      exact (annihilator_map_composition w.a w.k w.p t).symm
    rw [rank_eq_witness_rank r A w hw, rank_eq_witness_rank r _ _ existence_of_differentiable_determinant_function, rank_eq_witness_rank r _ _ hasFDeriv_im_of_hasDerivAt]
    simp only [valuation_matrix_data.edge_length, r.norm_from_rows_mul_collapse]
    ring

variable (R) in
def singleton_submodule (t : T) : (filtration_matroid R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem singleton_submodule_membership {t : T} {x : Unit → good_element_structure_derivation_valuation_approximation R T} : x ∈ (singleton_submodule R t).1 ↔ x () ∈ filtered_quotient_submodule R t := by
  refine constrained_kernel_image_membership.trans ⟨?_, fun h => ⟨x, fun _ => h, mulVec_zero_2 _, mulVec_one_x _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [mulVec_one_x]
  exact hy ()

theorem singleton_submodule_monotone : Monotone (singleton_submodule R : T → _) := fun _ _ h _ hx => singleton_submodule_membership.2 (filtered_quotient_monotone h (singleton_submodule_membership.1 hx))

theorem singleton_submodule_top : singleton_submodule R (⊤ : T) = ⊤ := top_unique fun _ _ => singleton_submodule_membership.2 (filtered_quotient_top_is_top (R := R) (T := T) ▸ trivial)

theorem rank_sup_equals_N (a : ι → T) (t : Matrix κ ι R) :
    edge_length r (Finset.univ.sup fun i => matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun k => t k i) (singleton_submodule R (a i))) = r.N a t := by
  rw [rank_eq_witness_rank r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [valuation_matrix_data.edge_length, r.norm_from_rows_zero_top, r.zero, sub_zero]
  · rw [matroid_structure_entropy_decomposition_determinant_2.Sub.finset_sup_sub_coe, Finset.sup_univ_eq_iSup]
    refine (annihilator_empty_rows_sup_formula a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_vector_image_iff, singleton_submodule_membership, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem iSup_rel_toReal {M : finite_strict_complete_distance.{0} R} (A : ι → M.Sub κ) :
    finite_strict_complete_distance.neg_log (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem matrix_norm_structure_submodule_rank_annihilator.uniform_rank_formula : ∃ (M : finite_strict_complete_distance.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      finite_strict_complete_distance.neg_log (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun k => t k i) (U (a i))) = r.N a t := by
  have h := rank_is_monotone_submodule_rank_annihilator_2 r
  obtain ⟨N, φ, hφ⟩ := (distance_structure_entropy_decomposition_determinant.of_fintype_sum (filtration_matroid R T) _ h.length_is_matroid_rank).matrix_spanning_det_nonzero
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (filtration_matroid R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (edge_length r A) := by
    intro ι _ A
    rw [← φ.hom_map_bot_hom_submodule_lattice_action_2, hφ]
    simp only [inf_bot_eq, h.app_bot, sub_zero]
  have hfin : N.rel (⊤ : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.hom_map_top_hom_submodule_lattice_action_2, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (singleton_submodule R t), fun _ _ e => φ.mono (singleton_submodule_monotone e), ?_, fun a t => ?_⟩
  · simp only [singleton_submodule_top, φ.hom_map_top_hom_submodule_lattice_action_2]
  · rw [iSup_rel_toReal, ← rank_sup_equals_N, ← ENNReal.toReal_ofReal (r := edge_length r _) (h.app_bot.ge.trans (h.mono bot_le)), ← hlen,
      φ.hom_map_finset_sup_hom_submodule_lattice_action_2]
    simp only [φ.hom_commutes_with_smul_span]

end entropy_decomposition_determinant.submodule_rank_annihilator
