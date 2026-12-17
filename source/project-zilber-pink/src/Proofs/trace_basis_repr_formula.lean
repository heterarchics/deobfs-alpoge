module
public import Proofs.trace_dual_basis_2
public import Proofs.galois_action_preservation
public import Proofs.witt_submodule_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace additive_combinatorics_sieve.Field.trace_dual_basis_galois_matrices
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace basis_repr_trace_formulas

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

theorem trace_dual_repr_formula (b : Module.Basis D ℚ L) (z : L) (i : D) :
    b.repr z i = Algebra.trace ℚ L (z * trace_dual_basis_2 b i) := by
  have h1 : (trace_dual_basis_2 b).traceDual = b := Module.Basis.traceDual_traceDual (b := b)
  have h2 := Module.Basis.traceDual_repr_apply (b := trace_dual_basis_2 b) z i
  rw [h1] at h2
  rw [h2, Algebra.traceForm_apply]

theorem multiplication_formula_basis_repr (b : Module.Basis D ℚ L) (x y : L) (i : D) :
    ∑ p, b.repr (x * b p) i * b.repr y p = b.repr (x * y) i := by
  have e := congrArg (fun z => b.repr (x * z) i) (b.sum_repr y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem coeff_existence_over_K (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (c q i : D) :
    b.repr (σ (trace_dual_basis_2 b c) * σ (b q)) i = b.repr (σ.symm (trace_dual_basis_2 b i) * b q) c := by
  rw [trace_dual_repr_formula, trace_dual_repr_formula]
  have : σ (trace_dual_basis_2 b c) * σ (b q) * trace_dual_basis_2 b i = σ (trace_dual_basis_2 b c * b q * σ.symm (trace_dual_basis_2 b i)) := by
    simp [map_mul]
  rw [this, Algebra.trace_eq_of_algEquiv]
  congr 1
  ring

end basis_repr_trace_formulas

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem basis_repr_trace_formulas.submodule_map_inequality (S : h.W.M.Sub Unit) (a : L) :
    (h.e Unit S).map (at_4 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
  rw [← h.e_map]
  apply OrderHomClass.mono (h.e Unit)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hx
  rw [matrix_vec_mul_smul, gl_rep_one]
  exact S.1.smul_mem a hy

theorem intersection_map_bound (S T : h.W.M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.p_adic_main_theorem σ Unit T)).map (trace_dual_matrix h.b) ≤
      (h.e Unit S).pair_map_from_product (h.e Unit T) := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, h.e Unit (S ⊓ h.p_adic_main_theorem σ Unit T) =
      h.e Unit S ⊓ (h.e Unit T).map ((1 : Matrix Unit Unit ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois h.b σ) := fun σ => by
    rw [map_inf, h.ext_automorphism_action]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup] at hy
  have h_dist : ∀ σ : L ≃ₐ[ℚ] L, (fun p => y (p, σ)) ∈ (h.e Unit S).1 := fun σ => by
    have := hy σ; rw [hσ, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier] at this; exact this.1
  have term_igrnyu : ∀ σ : L ≃ₐ[ℚ] L, ∃ w ∈ (h.e Unit T).1,
      multiplicative_action_instance _ ((1 : Matrix Unit Unit ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois h.b σ) w = fun p => y (p, σ) := fun σ => by
    have := hy σ; rw [hσ, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier] at this; exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 this.2
  choose w h_w_eq_ty hw using term_igrnyu
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_product_membership_entropy_decomposition_determinant]
  constructor
  · intro k
    have hk : (fun i => multiplicative_action_instance _ (trace_dual_matrix h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, multiplicative_action_instance _ (at_4 h.b (σ (trace_dual_basis_2 h.b k.2) • (1 : Matrix Unit Unit L))) (fun p => y (p, σ)) := by
      funext i
      simp only [mulVec_apply_x, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨⟨⟩, i⟩ := i
      obtain ⟨⟨⟩, p⟩ := p
      simp [trace_dual_matrix, at_4]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ =>
      basis_repr_trace_formulas.submodule_map_inequality h S _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, h_dist σ, rfl⟩)
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k => multiplicative_action_instance _ (trace_dual_matrix h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, multiplicative_action_instance _ (at_4 h.b (σ.symm (trace_dual_basis_2 h.b i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      obtain ⟨⟨⟩, c⟩ := k
      simp only [mulVec_apply_x, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hyw : ∀ p, y (p, σ) = ∑ q, ((1 : Matrix Unit Unit ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois h.b σ) p q • w σ q := fun p => by
        rw [← congrFun (hw σ) p, mulVec_apply_x]
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      obtain ⟨⟨⟩, q⟩ := q
      rw [Fintype.sum_prod_type]
      simp only [Fintype.univ_unit, Finset.sum_singleton, trace_dual_matrix, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, galois_action_matrix_field_valuation_galois, at_4, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [basis_repr_trace_formulas.multiplication_formula_basis_repr, basis_repr_trace_formulas.coeff_existence_over_K]
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ =>
      basis_repr_trace_formulas.submodule_map_inequality h T _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, h_w_eq_ty σ, rfl⟩)

end additive_combinatorics_sieve.Field.trace_dual_basis_galois_matrices
