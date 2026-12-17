import Mathlib
import Proofs.nonarchimedean_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open Polynomial

section section_start_23
variable {K : Type} [Field K] (v : Val K)

theorem valuation_nat_le_one_weight_decomposition_proximity (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.le_add_dup _ _).trans (max_le ih (by simp))

theorem valuation_int_le_one_weight_decomposition_proximity (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using valuation_nat_le_one_weight_decomposition_proximity v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast valuation_nat_le_one_weight_decomposition_proximity v (k + 1)

theorem valuation_factorial_le_valuation_int {N : ℕ} {m : ℤ} (h0 : m ≠ 0) (h1 : m.natAbs ≤ N) : v.ν (N.factorial : K) ≤ v.ν (m : K) := by
  have d : m ∣ (N.factorial : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 h0) h1))
  obtain ⟨k, hk⟩ := d
  have : (N.factorial : K) = (m : K) * (k : K) := by exact_mod_cast congrArg (Int.cast : ℤ → K) hk
  rw [this, map_mul]
  exact (mul_le_mul_of_nonneg_left (valuation_int_le_one_weight_decomposition_proximity v k) (v.ν.nonneg _)).trans (mul_one _).le

variable {n : ℕ} (L : structure_alt_jac n)

theorem det_valuation_le_one_weight_decomposition_proximity_3 : v.ν (transpose_relation L K).det ≤ 1 := by
  have e : (transpose_relation L K).det = (((transpose_relation L ℤ).det : ℤ) : K) := (Int.cast_det (transpose_relation L ℤ)).symm
  rw [e]; exact valuation_int_le_one_weight_decomposition_proximity v _

theorem implies_bound_weight_decomposition_proximity {c : ℕ} {b : ℝ} (ok : base_change_data L v c b) : 1 ≤ b ∧ ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 * c → 1 ≤ b * v.ν (m : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := det_valuation_le_one_weight_decomposition_proximity_3 v L
  have f := valuation_nat_le_one_weight_decomposition_proximity v (2 * c).factorial
  have a0 := v.ν.nonneg (transpose_relation L K).det
  have f_i_nonzero := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg f_i_nonzero a0]
  refine ⟨?_, fun m h0 hm => ?_⟩
  · nlinarith [mul_le_one₀ f a0 a]
  · have := valuation_factorial_le_valuation_int v h0 hm
    nlinarith [mul_le_mul_of_nonneg_right this a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (m : K))]

theorem ad_preserves {r : ℝ} {x : vec_2 n K} (height_zero_real : 0 ≤ r) (hx : OpSubgroupStructure v r x) : lifting_condition_integrality_embedding_bounded v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact sum_bounded_by _ height_zero_real fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (valuation_int_le_one_weight_decomposition_proximity v _) (v.ν.nonneg _) height_zero_real).trans (mul_one r).le


theorem sub_closed_weight_decomposition_proximity {r : ℝ} {A B : sq_matrix n K} (a : lifting_condition_integrality_embedding_bounded v r A) (b : lifting_condition_integrality_embedding_bounded v r B) : lifting_condition_integrality_embedding_bounded v r (A - B) := fun p q => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (v.le_add_dup _ _).trans (max_le (a p q) (by rw [AbsoluteValue.map_neg]; exact b p q))

variable [CharZero K]

theorem lagrange_factor {b : ℝ} (bound_iterated : 1 ≤ b) {A : sq_matrix n K} (hA : lifting_condition_integrality_embedding_bounded v b A) {i j : ℤ}
    (hinv : 1 ≤ b * v.ν (((i - j : ℤ)) : K)) :
    lifting_condition_integrality_embedding_bounded v (b * b) (aeval A (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))) := by
  have index_three : (0 : ℝ) ≤ b := by linarith
  have hp : 0 < v.ν (((i - j : ℤ)) : K) := by
    by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg (((i - j : ℤ)) : K)]
  rw [map_mul, map_sub, aeval_C, aeval_C, aeval_X]
  refine lifting_condition_integrality_embedding_bounded.mul ?_ (sub_closed_weight_decomposition_proximity v hA ?_) index_three index_three
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_inv₀, map_intCast, map_inv₀]
      calc (v.ν (((i - j : ℤ)) : K))⁻¹ = (v.ν (((i - j : ℤ)) : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν (((i - j : ℤ)) : K))⁻¹ * (b * v.ν (((i - j : ℤ)) : K)) :=
          mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    · simp; exact index_three
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_intCast]; exact (valuation_int_le_one_weight_decomposition_proximity v j).trans bound_iterated
    · simp; exact index_three

theorem product_bound_weight_decomposition_proximity {r : ℝ} (height_zero_real : 0 ≤ r) (A : sq_matrix n K) (s : Finset ℤ) (f : ℤ → ℚ[X])
    (h : ∀ j ∈ s, lifting_condition_integrality_embedding_bounded v r (aeval A (f j))) : lifting_condition_integrality_embedding_bounded v (r ^ s.card) (aeval A (∏ j ∈ s, f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (identity_matrix_degree_zero : lifting_condition_integrality_embedding_bounded v 1 (1 : sq_matrix n K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) height_zero_real (pow_nonneg height_zero_real _)

theorem eigenvector_aeval_weight_decomposition_proximity {A : sq_matrix n K} {μ : K} {y : vec_2 n K} (hy : A *ᵥ y = μ • y) (p : ℚ[X]) :
    aeval A p *ᵥ y = aeval μ p • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval A) (C a * X ^ k) X, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih,
      map_mul (aeval μ) (C a * X ^ k) X, aeval_X, smul_smul, mul_comm]

def lagrange_basis_polynomial_weight_decomposition_proximity (I T : Finset ℤ) : ℚ[X] := ∑ i ∈ T, ∏ j ∈ I.erase i, (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))

theorem lagrange_basis_eval_kronecker (I T : Finset ℤ) (hT : T ⊆ I) {i : ℤ} (hi : i ∈ I) :
    aeval ((i : ℤ) : K) (lagrange_basis_polynomial_weight_decomposition_proximity I T) = if i ∈ T then 1 else 0 := by
  classical
  simp only [lagrange_basis_polynomial_weight_decomposition_proximity, map_sum, map_prod, map_mul, map_sub, aeval_C, aeval_X, map_inv₀, map_intCast]
  split_ifs with h_mem_subring
  · rw [Finset.sum_eq_single i]
    · refine Finset.prod_eq_one fun j hj => ?_
      have hj' : j ≠ i := (Finset.mem_erase.1 hj).1
      have : ((i - j : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hj'))
      rw [← Int.cast_sub]; exact inv_mul_cancel₀ this
    · intro b _ hb
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb, hi⟩) (by simp)
    · intro h; exact absurd h_mem_subring h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb' : b ≠ i := fun e => h_mem_subring (e ▸ hb)
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb', hi⟩) (by simp)

theorem wt_vanishes_outside_range {c : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) {i : ℤ} (hi : i ∉ Set.Icc (-(c : ℤ)) c) {y : vec_2 n K}
    (hy : y ∈ wt L h i) : y = 0 := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L K h).mulVecLin
  have d := ind.disjoint_biSup (x := (i : K)) (y := (Int.cast : ℤ → K) '' Set.Icc (-(c : ℤ)) c) (by
    rintro ⟨j, hj, e⟩; exact hi (Int.cast_injective e ▸ hj))
  rw [iSup_image] at d
  have e : (⨆ j ∈ Set.Icc (-(c : ℤ)) c, Module.End.eigenspace (ad L K h).mulVecLin (j : K)) = ⊤ := hz
  rw [e, disjoint_top] at d
  have : y ∈ (⊥ : Submodule K (vec_2 n K)) := d ▸ hy
  simpa using this

end section_start_23

theorem spectral_projection_statement_weight_decomposition_proximity_3 : axiom_set_for_main_theorem := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨bound_iterated, hinv⟩ := implies_bound_weight_decomposition_proximity v L ok
  have index_three : (0 : ℝ) ≤ b := by linarith
  have hA : lifting_condition_integrality_embedding_bounded v b (ad L K h) := ad_preserves v L index_three hb
  refine ⟨aeval (ad L K h) (lagrange_basis_polynomial_weight_decomposition_proximity (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [lagrange_basis_polynomial_weight_decomposition_proximity, map_sum]
    refine Finset.sum_induction _ (lifting_condition_integrality_embedding_bounded v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg index_three])
      fun i hi => ?_
    have h_upper_bound_12 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem h_upper_bound_12, Int.card_Icc]; omega
    have := product_bound_weight_decomposition_proximity v (mul_nonneg index_three index_three) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have radical_mem := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have mem_icc := Finset.mem_Icc.1 h_upper_bound_12
      exact lagrange_factor v bound_iterated hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [eigenvector_aeval_weight_decomposition_proximity hy', lagrange_basis_eval_kronecker _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := wt_vanishes_outside_range L hz (by simpa using hI) hy
      subst this; simp

end almost_complex_lattice_automorphic.weight_decomposition_proximity
