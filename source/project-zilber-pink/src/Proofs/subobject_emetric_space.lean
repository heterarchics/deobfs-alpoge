module

public import Proofs.submodule_relation_properties

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace submodule_emetric_space
variable {R : Type} [CommRing R] {M : strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem edist_triangle_inequality (A B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (M.rel_triangle_ineq _ _ _) (M.rel_triangle_ineq _ _ _)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

theorem edist_eq_zero_implies_eq {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance subobject_emetric_space_instance : EMetricSpace (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.rel_zero_of_le le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := edist_triangle_inequality
  eq_of_edist_eq_zero := edist_eq_zero_implies_eq

theorem edist_def_unfold (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem rel_le_edist_submodule_emetric_space_3 (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem rel_le_edist_symm (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3 {α : Type*} {l : Filter α} {A : α → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem rel_continuous_submodule_emetric_space : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι => M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q => ?_
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_triangle_ineq _ q.1 _).trans (by gcongr; exact M.rel_triangle_ineq _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(rel_le_edist_submodule_emetric_space_3 _ _).trans h1, (rel_le_edist_symm _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem lipschitz_map_continuous_submodule_emetric_space {f : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B => add_le_add (h A B) (h B A)).continuous

theorem binary_lipschitz_continuous_submodule_emetric_space {μ : Type} [Fintype μ]
    {f : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ => f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q => ?_).continuous
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
        rw [edist_def_unfold, edist_def_unfold, edist_def_unfold]
        calc _ ≤ M.rel p.1 q.1 + M.rel p.2 q.2 + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
              add_le_add (h _ _ _ _) (h _ _ _ _)
          _ = _ := by ring
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = (2 : NNReal) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

theorem matrix_map_continuous (t : Matrix κ ι R) : Continuous (matroid_structure_entropy_decomposition_determinant_4.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_4) t) :=
  lipschitz_map_continuous_submodule_emetric_space fun A B => M.rel_monotone_map_le t A B

theorem matrix_dual_map_continuous (t : Matrix κ ι R) : Continuous (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) t) :=
  lipschitz_map_continuous_submodule_emetric_space fun A B => M.rel_monotone_under_map t A B

theorem inf_continuous : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι => p.1 ⊓ p.2 :=
  binary_lipschitz_continuous_submodule_emetric_space (f := fun A B => A ⊓ B) fun _ _ _ _ => M.rel_inf_add_le _ _ _ _

theorem sup_continuous : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι => p.1 ⊔ p.2 :=
  binary_lipschitz_continuous_submodule_emetric_space (f := fun A B => A ⊔ B) fun _ _ _ _ => M.rel_sup_add_le _ _ _ _

theorem continuous_sub_mul : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ => p.1.sum_submodule p.2 :=
  binary_lipschitz_continuous_submodule_emetric_space (f := fun A B => A.sum_submodule B) fun _ _ _ _ => (M.rel_comap_additive _ _ _ _).le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {S S' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
  {B : α → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} {T : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}

theorem ultraproduct_rel_tendsto (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (rel_continuous_submodule_emetric_space.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem map_matrix_continuous (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((matrix_map_continuous t).tendsto S).comp h

theorem tendsto_mul_matrix (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).preimage_2 t) l (𝓝 (T.preimage_2 t)) :=
  ((matrix_dual_map_continuous t).tendsto T).comp h

theorem inf_tendsto (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  (inf_continuous.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_mul_pair (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).sum_submodule (B x)) l (𝓝 (S.sum_submodule T)) :=
  by
    have hc := ((continuous_sub_mul (M := M) (ι := ι) (κ := κ)).tendsto (S, T)).comp
      (h.prodMk_nhds h')
    simp only [Function.comp_def] at hc
    exact hc
end Tendsto

theorem le_relation_closed : IsClosed {p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι | p.1 ≤ p.2} := by
  have h : ∀ p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι, p.1 ≤ p.2 ↔ M.rel p.1 p.2 = 0 :=
    fun p => ⟨M.rel_zero_of_le, M.strict⟩
  simp_rw [h]
  exact isClosed_eq rel_continuous_submodule_emetric_space continuous_const

private theorem cauchy_seq_subobject_tendsto {u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.existence_of_phi_good_function_structure u fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn => (rel_le_edist_submodule_emetric_space_3 _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.2 hE⟩

theorem summable_edist_subobject_tendsto (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) :=
  cauchy_seq_subobject_tendsto (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h)

scoped instance complete_space_of_sub : CompleteSpace (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu => cauchy_seq_subobject_tendsto hu
end submodule_emetric_space

end entropy_decomposition_determinant
