module
public import Proofs.transverse_submodule_tendsto

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem sum_in_sup_submodule {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [DecidableEq κ]
    (p : κ → Submodule R W) (g : κ → W) (h : ∀ i, g i ∈ p i) (s : Finset κ) : ∑ i ∈ s, g i ∈ s.sup p := by
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sup_insert]
  exact Submodule.add_mem_sup (h i) ih

def single_entry_matrix_field_valuation_galois (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) : Matrix κ Unit R :=
  Matrix.of fun k _ => if k = i then 1 else 0

theorem sub_le_sup_map_inclusion {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : M.Sub κ) :
    A ≤ Finset.univ.sup fun i : κ => (A.map (ite_choice R fun _ : Unit => i)).map (single_entry_matrix_field_valuation_galois R i) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.finset_sup_carrier]
  intro x hx
  have hx' : x = ∑ i, multiplicative_action_instance M.W (single_entry_matrix_field_valuation_galois R i) (multiplicative_action_instance M.W (ite_choice R fun _ : Unit => i) x) := by
    funext k
    simp [multiplicative_action_instance, single_entry_matrix_field_valuation_galois, reindex_map_apply_eq_comp, Finset.sum_apply, ite_smul, ite_choice]
  rw [hx']
  refine sum_in_sup_submodule _ _ (fun i => ?_) _
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe]
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)

namespace measure_preserving_embedding_structure
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} (p_ne_o : measure_preserving_embedding_structure T ω f)

theorem J_sup_distributes {κ : Type} [Fintype κ] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (A : ι → p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) : p_ne_o.J κ (s.sup A) = s.sup fun i => p_ne_o.J κ (A i) := by
  refine Finset.induction_on s (by simp [p_ne_o.jacobian_preserves_bottom]) ?_
  intro i s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, p_ne_o.embedding_preserves_sup, ih]

def unit_of_not_dvd_O (B : field_structure_field_valuation_galois T ω f) : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit := p_ne_o.J_inverse_jacobian_operator (B.u Unit)

theorem J_unit_submodule_eq_Bu (B : field_structure_field_valuation_galois T ω f) : p_ne_o.J Unit (p_ne_o.unit_of_not_dvd_O B) = B.u Unit :=
  p_ne_o.j_k_involutive_on_range (B.u_range_countable Unit)

theorem J_pow_eq_Bu (B : field_structure_field_valuation_galois T ω f) (κ : Type) [Fintype κ] :
    p_ne_o.J κ ((p_ne_o.unit_of_not_dvd_O B).pow κ) = B.u κ := by
  classical
  apply le_antisymm
  · calc p_ne_o.J κ ((p_ne_o.unit_of_not_dvd_O B).pow κ) ≤ p_ne_o.J κ (Finset.univ.sup fun i : κ =>
          (((p_ne_o.unit_of_not_dvd_O B).pow κ).map (ite_choice ℤ fun _ : Unit => i)).map (single_entry_matrix_field_valuation_galois ℤ i)) :=
          (p_ne_o.J κ).monotone (sub_le_sup_map_inclusion _)
      _ ≤ B.u κ := by
        rw [p_ne_o.J_sup_distributes]
        refine Finset.sup_le fun i _ => ?_
        rw [p_ne_o.map_j_ideal]
        have h1 : p_ne_o.J Unit (((p_ne_o.unit_of_not_dvd_O B).pow κ).map (ite_choice ℤ fun _ : Unit => i)) ≤ B.u Unit := by
          rw [← p_ne_o.J_unit_submodule_eq_Bu B]
          refine (p_ne_o.J Unit).monotone ?_
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap]
          exact Finset.inf_le (Finset.mem_univ i)
        exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h1 : subobject_map_matrix T ω _ _ ≤ subobject_map_matrix T ω _ _).trans (B.op _)
  · have hX := p_ne_o.j_k_involutive_on_range (B.u_range_countable κ)
    rw [← hX]
    refine (p_ne_o.J κ).monotone ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap]
    refine Finset.le_inf fun i _ => ?_
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, ← (p_ne_o.J Unit).le_iff_le, p_ne_o.map_j_ideal, hX, p_ne_o.J_unit_submodule_eq_Bu]
    exact B.op _

end measure_preserving_embedding_structure

end additive_combinatorics_sieve.Field
