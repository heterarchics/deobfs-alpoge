import Proofs.spectral_decomposition_triangular
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core.auto_prop
open Matrix Finset almost_complex_lattice_automorphic.L Module

theorem one_point_from_gamma (Λ : Finset ℝ) : ∃ φ : ℝ → ℤ, φ 0 = 0 ∧ StrictMonoOn φ Λ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a + b ∈ Λ → φ (a + b) = φ a + φ b := by
  obtain ⟨N, triangular_action_conditions, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ p : Λ × Λ, (p.2.1 - p.1.1)⁻¹ ≤ N := by
    obtain ⟨N, h⟩ := Finite.bddAbove_range fun p : Λ × Λ => (p.2.1 - p.1.1)⁻¹
    exact ⟨|N|, abs_nonneg N, fun p => (h ⟨p, rfl⟩).trans (le_abs_self N)⟩
  obtain ⟨i, j, nat_log_eval, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ a : Λ, ((⌊4 * (i * N * a.1)⌋ : ℤ) : ZMod 4) = (⌊4 * (j * N * a.1)⌋ : ℤ) := by
    obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite fun (i : ℕ) (a : Λ) => ((⌊4 * (i * N * a.1)⌋ : ℤ) : ZMod 4)
    exact h.lt_or_gt.elim (fun o => ⟨i, j, o, congrFun e⟩) fun o => ⟨j, i, o, congrFun e.symm⟩
  obtain ⟨φ, phi_is_nonzero, K⟩ : ∃ φ : ℝ → ℤ, φ 0 = 0 ∧ ∀ a ∈ Λ, 4 * ((j - i) * N * a) - 1 < 4 * φ a ∧ 4 * φ a < 4 * ((j - i) * N * a) + 1 := by
    refine ⟨fun a => (⌊4 * (j * N * a)⌋ - ⌊4 * (i * N * a)⌋) / 4, by simp, fun a m => ?_⟩
    have := congrArg (Int.cast : ℤ → ℝ) (Int.mul_ediv_cancel' ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).1 (e ⟨a, m⟩)))
    simp only [Int.cast_mul, Int.cast_sub, Nat.cast_ofNat, Int.cast_ofNat] at this
    rw [this]
    constructor <;> linarith [Int.floor_le (4 * (j * N * a)), Int.lt_floor_add_one (4 * (j * N * a)), Int.floor_le (4 * (i * N * a)),
      Int.lt_floor_add_one (4 * (i * N * a))]
  refine ⟨φ, phi_is_nonzero, fun a m b m' l => ?_, fun a m b m' k => ?_⟩
  · have p : 1 ≤ N * (b - a) := (inv_le_iff_one_le_mul₀ (sub_pos.2 l)).1 (hN (⟨a, m⟩, ⟨b, m'⟩))
    have q : (i : ℝ) + 1 ≤ j := by exact_mod_cast nat_log_eval
    have : (φ a : ℝ) < φ b := by nlinarith [(K a m).2, (K b m').1, mul_le_mul_of_nonneg_right q (zero_le_one.trans p)]
    exact_mod_cast this
  · have p : (4 * φ (a + b) : ℝ) < 4 * (φ a + φ b) + 3 := by linarith [(K _ k).2, (K a m).1, (K b m').1]
    have q : (4 * (φ a + φ b) : ℝ) < 4 * φ (a + b) + 3 := by linarith [(K _ k).1, (K a m).2, (K b m').2]
    norm_cast at p q
    omega

theorem prime_exponent_existence : power_series_order_bound := fun n L p d top => by
  classical
  obtain ⟨ι, _, b, l, hl⟩ : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℂ (vec_2 n ℂ)) (l : ι → ℝ), ∀ i, p *ᵥ b i = (l i : ℂ) • b i := by
    obtain ⟨s, s1, s2, cancellation_mod_three⟩ := exists_linearIndependent ℂ {v : vec_2 n ℂ | ∃ t : ℝ, p *ᵥ v = (t : ℂ) • v}
    have := cancellation_mod_three.finite_of_isNoetherian
    choose l hl using fun v : s => s1 v.2
    refine ⟨s, Fintype.ofFinite s, Basis.mk cancellation_mod_three ?_, l, fun i => by rw [Basis.mk_apply]; exact hl i⟩
    rw [Subtype.range_coe, s2, ← top]
    exact iSup_le fun t v m => Submodule.subset_span ⟨t, End.mem_eigenspace_iff.1 m⟩
  have ext : ∀ {A B : sq_matrix n ℂ}, (∀ i, A *ᵥ b i = B *ᵥ b i) → A = B := fun h => toLin'.injective (b.ext h)
  obtain ⟨φ, phi_is_nonzero, φm, lift_ring_hom_3⟩ := one_point_from_gamma (insert 0 (univ.image l))
  have lm : ∀ i, l i ∈ insert 0 (univ.image l) := fun i => mem_insert_of_mem (mem_image_of_mem l (mem_univ i))
  obtain ⟨P, hP⟩ : ∃ P : ℤ → sq_matrix n ℂ, ∀ k i, P k *ᵥ b i = if φ (l i) = k then b i else 0 :=
    ⟨fun k => LinearMap.toMatrix' (b.constr ℂ fun i => if φ (l i) = k then b i else 0), fun k i =>
      (toLin'_apply _ _).symm.trans (by rw [toLin'_toMatrix', b.constr_basis])⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ → ℝ, ∀ a ∈ insert 0 (univ.image l), t (φ a) = a := ⟨_, φm.injOn.leftInvOn_invFunOn⟩
  have off : ∀ k ∉ univ.image fun i => φ (l i), P k = 0 := fun k m => ext fun i => by
    rw [hP, if_neg fun e => m (mem_image.2 ⟨i, mem_univ i, e⟩), zero_mulVec]
  have sj : ∀ k ∈ (insert 0 ↑(univ.image fun i => φ (l i)) : Set ℤ), ∃ a ∈ insert 0 (univ.image l), φ a = k := by
    rintro k (rfl | m)
    · exact ⟨0, mem_insert_self _ _, phi_is_nonzero⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 m
      exact ⟨_, lm i, rfl⟩
  refine ⟨univ.image fun i => φ (l i), P, t, ⟨ext fun i => ?_, off, fun k k' o => ext fun i => ?_, fun k k' m x o => ?_⟩,
    fun k m k' m' o => ?_, (congrArg t phi_is_nonzero).symm.trans (ht 0 (mem_insert_self _ _)), fun k => ext fun i => ?_⟩
  · simp [sum_mulVec, hP]
  · rw [← mulVec_mulVec, hP, zero_mulVec]
    split_ifs with e
    · rw [hP, if_neg (e.trans_ne o.symm)]
    · exact mulVec_zero _
  · by_cases z' : m ∈ univ.image fun i => φ (l i)
    swap
    · rw [off m z', zero_mul, zero_mul]
    obtain ⟨z, -, rfl⟩ := mem_image.1 z'
    rw [← b.sum_repr x, mulVec_sum, ad_finset_sum, mul_sum, sum_mul]
    refine sum_eq_zero fun i _ => ext fun j => ?_
    rw [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, hP, hP, zero_mulVec]
    refine smul_eq_zero_of_right _ ?_
    split_ifs with e e'
    · have eigenvector_equation : P (φ (l z)) * p = (l z : ℂ) • P (φ (l z)) := ext fun i => by
        rw [← mulVec_mulVec, hl, mulVec_smul, smul_mulVec, hP]
        split_ifs with e
        · rw [φm.injOn (lm i) (lm z) e]
        · rw [smul_zero, smul_zero]
      have := congrArg (fun A => P (φ (l z)) *ᵥ A *ᵥ b j) (d (b i))
      simp only [sub_mulVec, mulVec_sub, ← mulVec_mulVec, hl, ad_smul_linear_bilinear_symplectic_bounds, mulVec_smul, smul_mulVec] at this
      rw [mulVec_mulVec _ _ p, eigenvector_equation, smul_mulVec, ← sub_smul, ← sub_eq_zero, ← sub_smul] at this
      refine (smul_eq_zero.1 this).resolve_left fun q => o ?_
      have q' : l z = l i + l j := by
        norm_cast at q
        linarith
      rw [q', lift_ring_hom_3 _ (lm i) _ (lm j) (q' ▸ lm z), e, e']
    all_goals simp [ad_zero_simultaneous_diagonalization_lie]
  · obtain ⟨a, u, rfl⟩ := sj k m
    obtain ⟨a', u', rfl⟩ := sj k' m'
    rw [ht a u, ht a' u']
    exact (φm.lt_iff_lt u u').1 o
  · rw [← mulVec_mulVec, smul_mulVec, hP]
    split_ifs with e
    · rw [hl, ← e, ht _ (lm i)]
    · rw [mulVec_zero, smul_zero]

end almost_complex_lattice_automorphic.spectral_decomposition_core.auto_prop
