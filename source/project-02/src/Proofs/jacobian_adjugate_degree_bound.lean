module
public import Proofs.mv_polynomial_l1_norm_2
public import Proofs.pderiv_aeval_chain_rule

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private def jacobian_matrix_complement_schmidt_bunnell_jacobian {ι : Type} (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ) :
    Matrix {i : ι // i ∉ T} {i : ι // i ∉ T} (MvPolynomial ι ℤ) :=
  fun i j => pderiv (j : ι) (poly_ring i)

private def jacobian_cofactor_entry {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (t : T) (j : ι) : MvPolynomial ι ℤ :=
  if hj : j ∈ T then (if j = (t : ι) then (jacobian_matrix_complement_schmidt_bunnell_jacobian T poly_ring).det else 0)
  else ∑ i, (jacobian_matrix_complement_schmidt_bunnell_jacobian T poly_ring).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (poly_ring i)

private theorem adjugate_degree_bound {σ n : Type} [Fintype n] [DecidableEq n] {g : ℕ}
    (M : Matrix n n (MvPolynomial σ ℤ)) (h : ∀ i j, bounded_height_number_field_structure g (M i j)) (i j : n) :
    bounded_height_number_field_structure (Fintype.card n * (g + Fintype.card n)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  apply bounded_height_number_field_structure.det
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using height_constant_number_field_approximation_and_witt_vectors (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
    · exact zero_polynomial_satisfies_property g
  · exact h a b

theorem jacobi_analytic_dependence_degree_bound {ι F : Type} [Fintype ι] [Field F]
    (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (m : ℕ)
    (hm : ∀ i ∉ T, bounded_height_number_field_structure m (poly_ring i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → MvPowerSeries T F)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) :
    ∃ (schmidt_subspace_conditions : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ), bounded_height_number_field_structure (4 * (m + 1) ^ 2) schmidt_subspace_conditions ∧
      (∀ t j, bounded_height_number_field_structure (4 * (m + 1) ^ 2) (N t j)) ∧ aeval x schmidt_subspace_conditions ≠ 0 ∧
      ∀ t j, aeval w schmidt_subspace_conditions * MvPowerSeries.pderiv t (w j) = aeval w (N t j) := by
  classical
  set k := Fintype.card {i : ι // i ∉ T}
  have hk : k ≤ m := (Fintype.card_subtype_le _).trans hcard
  have hnum : k * (2 * m + k) + 2 * m + k ≤ 4 * (m + 1) ^ 2 := by
    have := Nat.mul_le_mul hk (Nat.add_le_add_left hk (2 * m))
    nlinarith
  have left_kernel_of_one_minus_eps : ∀ i j, bounded_height_number_field_structure (2 * m) (jacobian_matrix_complement_schmidt_bunnell_jacobian T poly_ring i j) :=
    fun i j => bounded_height_number_field_structure.bounded_pderiv _ (hm i i.2)
  have det_bound_divisibility : bounded_height_number_field_structure (k * (2 * m + k)) (jacobian_matrix_complement_schmidt_bunnell_jacobian T poly_ring).det := bounded_height_number_field_structure.det _ left_kernel_of_one_minus_eps
  refine ⟨(jacobian_matrix_complement_schmidt_bunnell_jacobian T poly_ring).det, jacobian_cofactor_entry T poly_ring, bounded_height_number_field_structure.mono (by omega) det_bound_divisibility, ?_, ?_, ?_⟩
  · intro t j
    unfold jacobian_cofactor_entry
    split_ifs with hj j_plus_one_le_t
    · exact bounded_height_number_field_structure.mono (by omega) det_bound_divisibility
    · exact zero_polynomial_satisfies_property _
    · have := bounded_height_number_field_structure.growth_bound_finset_sum (Finset.univ : Finset {i : ι // i ∉ T})
        (fun i => (jacobian_matrix_complement_schmidt_bunnell_jacobian T poly_ring).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (poly_ring i))
        (fun i _ => bounded_height_number_field_structure.mul (adjugate_degree_bound _ left_kernel_of_one_minus_eps _ _)
          (bounded_height_number_field_structure.neg_mem_2 (bounded_height_number_field_structure.bounded_pderiv _ (hm i i.2))))
      rw [Finset.card_univ] at this
      exact bounded_height_number_field_structure.mono (by omega) this
  · intro h0
    rw [AlgHom.map_det] at h0
    obtain ⟨v, cons_le_sum_pairs, frame_derivative_formula⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply cons_le_sum_pairs
    let u : ι → F := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
    have hu : u = 0 := by
      refine hx.2 u (fun l hl => by simp [u, hl]) (fun i hi => ?_)
      have tendsto_v := congrFun frame_derivative_formula ⟨i, hi⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply,
        jacobian_matrix_complement_schmidt_bunnell_jacobian, Pi.zero_apply] at tendsto_v
      simp only [u, Finset.coe_mem, dite_true, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← tendsto_v]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [j.2, mul_comm]
    funext j
    simpa [u, j.2] using congrFun hu j
  · intro t j
    set J' := (aeval w).mapMatrix (jacobian_matrix_complement_schmidt_bunnell_jacobian T poly_ring) with hJ'
    have h_moller : ∀ l : T, MvPowerSeries.pderiv t (w l) = if l = t then 1 else 0 := by
      intro l
      rw [h_w_mem_t l, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X,
        Pi.single_apply]
    unfold jacobian_cofactor_entry
    split_ifs with hj j_plus_one_le_t
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, h_moller]
      simp [j_plus_one_le_t]
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, h_moller]
      simp [Subtype.ext_iff, j_plus_one_le_t]
    have h_aeval_eq_zero : Matrix.mulVec J' (fun j : {i : ι // i ∉ T} => MvPowerSeries.pderiv t (w j)) =
        fun i : {i : ι // i ∉ T} => -aeval w (pderiv (t : ι) (poly_ring i)) := by
      funext i
      have hc := pderiv_aeval_chain_rule_schmidt_bunnell_jacobian (poly_ring i) w t
      rw [hw i i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at hc
      simp only [h_moller, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hc
      rw [eq_neg_iff_add_eq_zero, add_comm, hc]
      rfl
    have h_basis_ext := congrFun (congrArg (fun v => Matrix.mulVec J'.adjugate v) h_aeval_eq_zero) ⟨j, hj⟩
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at h_basis_ext
    rw [AlgHom.map_det, ← hJ', h_basis_ext, map_sum, hJ', ← AlgHom.map_adjugate]
    simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, map_mul,
      map_neg]

end valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
