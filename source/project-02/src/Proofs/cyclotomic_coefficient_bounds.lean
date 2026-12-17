module
public import Proofs.derivation_height_nonvanishing
public import Proofs.iterate_subgroup_membership

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Polynomial bounded_height_framework.V.algebraic_independence_bounding

namespace cyclotomic_coefficient_bounds

theorem mod_X_pow_j_minus_one_expansion {j : ℕ} (hj : j ≠ 0) (p : ℤ[X]) (k : ℕ) :
    (p * X ^ k) %ₘ (X ^ j - 1) = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j) := by
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  rw [modByMonic_eq_of_dvd_sub hg (p₂ := ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j)),
    (modByMonic_eq_self_iff hg).2]
  · rw [show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], degree_X_pow_sub_C (Nat.pos_of_ne_zero hj),
      degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    have := Nat.mod_lt (l + k) (Nat.pos_of_ne_zero hj)
    omega
  · rw [show p * X ^ k = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ l * X ^ k by
      rw [← Finset.sum_mul, ← p.as_sum_range_C_mul_X_pow], ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [mul_assoc, ← pow_add, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show (X : ℤ[X]) ^ (l + k) = X ^ ((l + k) % j) * (X ^ j) ^ ((l + k) / j) by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div], ← mul_sub_one]
    refine dvd_mul_of_dvd_right ?_ _
    simpa using sub_dvd_pow_sub_pow (X ^ j : ℤ[X]) 1 ((l + k) / j)

theorem coeff_bound_mod_X_pow_j_minus_one {j c : ℕ} (hj : j ≠ 0) {p : ℤ[X]} (hp : gauss_norm_structure c p) (k i : ℕ) :
    |((p * X ^ k) %ₘ (X ^ j - 1)).coeff i| ≤ (((c + 1) * c : ℕ) : ℤ) := by
  rw [mod_X_pow_j_minus_one_expansion hj, finsetSum_coeff]
  have log_height_bound : ∀ l ∈ Finset.range (p.natDegree + 1), |(C (p.coeff l) * X ^ ((l + k) % j)).coeff i| ≤ (c : ℤ) := by
    intro l _
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hp.2 l
    · simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum log_height_bound).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right c (Nat.succ_le_succ hp.1)

theorem bezout_X_pow_j_minus_one {Φ : ℤ[X]} (hΦ : unit_sum_condition Φ) {c j : ℕ} (hc : gauss_norm_structure c Φ) (hj : j ≠ 0) :
    ∃ (a b : ℤ[X]) (R : ℤ), R ≠ 0 ∧ R.natAbs ≤ j.factorial * ((c + 1) * c) ^ j ∧
      a * Φ + b * (X ^ j - 1) = C R := by
  classical
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  let pb := AdjoinRoot.powerBasis' hg
  have hdim : pb.dim = j := by
    rw [AdjoinRoot.powerBasis'_dim, show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], natDegree_X_pow_sub_C]
  let L := Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ)
  have hch : aeval (AdjoinRoot.mk (X ^ j - 1) Φ) L.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective pb.basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly L
  have main_conjunction_third_group_holds : ∀ r : ℤ[X], aeval (AdjoinRoot.mk (X ^ j - 1) Φ) r = AdjoinRoot.mk (X ^ j - 1) (aeval Φ r) := by
    intro r
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
  obtain ⟨b, hb⟩ : (X ^ j - 1 : ℤ[X]) ∣ Φ * aeval Φ L.charpoly.divX + C (L.charpoly.coeff 0) := by
    have h := hch
    rw [← X_mul_divX_add L.charpoly, map_add, map_mul, aeval_X, aeval_C, main_conjunction_third_group_holds, AdjoinRoot.algebraMap_eq] at h
    rw [← AdjoinRoot.mk_eq_zero, map_add, map_mul, AdjoinRoot.mk_C]
    exact h
  have det_bound_divisibility : L.det ≠ 0 := by
    obtain ⟨a₀, b₀, R₀, hR₀, h₀⟩ := hΦ j hj
    have e := congrArg (AdjoinRoot.mk (X ^ j - 1)) h₀
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq] at e
    have en := congrArg (Algebra.norm ℤ) e
    have hn : Algebra.norm ℤ (AdjoinRoot.mk (X ^ j - 1) Φ) = L.det := Algebra.norm_eq_matrix_det pb.basis _
    rw [map_mul, Algebra.norm_algebraMap_of_basis pb.basis, hn] at en
    intro h0
    rw [h0, mul_zero] at en
    exact pow_ne_zero _ hR₀ en.symm
  have bounded_dep_constant := Matrix.det_eq_sign_charpoly_coeff L
  refine ⟨-aeval Φ L.charpoly.divX, b, L.charpoly.coeff 0, fun h0 => det_bound_divisibility (by rw [bounded_dep_constant, h0, mul_zero]), ?_,
    by linear_combination -hb⟩
  have h_p_divides : ∀ i k, AbsoluteValue.abs (L i k) ≤ (((c + 1) * c : ℕ) : ℤ) := by
    intro i k
    change |Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ) i k| ≤ _
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    dsimp only
    rw [← map_pow, ← map_mul]
    change |((AdjoinRoot.powerBasisAux' hg).repr _ i)| ≤ _
    have hr := AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg (AdjoinRoot.mk (X ^ j - 1) (Φ * X ^ (k : ℕ))) i
    rw [AdjoinRoot.modByMonicHom_mk] at hr
    erw [hr]
    exact coeff_bound_mod_X_pow_j_minus_one hj hc _ _
  have hle := Matrix.det_le h_p_divides
  have hcard : Fintype.card (Fin pb.dim) = j := by rw [Fintype.card_fin, hdim]
  rw [bounded_dep_constant, hcard, AbsoluteValue.abs_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul] at hle
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  push_cast at hle ⊢
  rwa [nsmul_eq_mul] at hle

section Conjugate
variable {W : Type} [AddCommGroup W] {e e' f : Module.End ℤ W}

theorem conjugate_power_identity_cyclotomic_coefficient_bounds (h₁ : e' * e = 1) (h₂ : e * e' = 1) (n : ℕ) : (e' * f * e) ^ n = e' * f ^ n * e := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, h₁]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc e e', h₂, one_mul]

theorem conjugate_aeval_identity (h₁ : e' * e = 1) (h₂ : e * e' = 1) (p : ℤ[X]) :
    aeval (e' * f * e) p = e' * aeval f p * e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, conjugate_power_identity_cyclotomic_coefficient_bounds h₁ h₂]
    simp only [← mul_assoc]
    rw [Algebra.commutes a e']

end Conjugate

theorem coeff_bound_mul_X_minus_one {c : ℕ} {Φ : ℤ[X]} (hΦ : gauss_norm_structure c Φ) : gauss_norm_structure (2 * c + 1) (Φ * (X - C 1)) := by
  refine ⟨natDegree_mul_le.trans (by have := natDegree_X_sub_C_le (1 : ℤ); have := hΦ.1; omega), fun i => ?_⟩
  rw [mul_sub, mul_comm Φ, coeff_sub, mul_comm, C_1, mul_one]
  rcases i with _ | i
  · rw [coeff_mul_X_zero, zero_sub, Int.natAbs_neg]; have := hΦ.2 0; omega
  · rw [coeff_mul_X]
    have := Int.natAbs_sub_le (Φ.coeff i) (Φ.coeff (i + 1))
    have := hΦ.2 i; have := hΦ.2 (i + 1); omega

end cyclotomic_coefficient_bounds

open cyclotomic_coefficient_bounds in
theorem single_step_preserves_galois_periodicity : cyclotomic_coefficient_bounds := by
  intro G G' left_kernel_of_one_minus_eps cone_element_from_finset h_bound_14 S g θ hab Ω _ _ _ _ _ _ P o ξ T Ψ F h_exists_f_3 hFg
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  obtain ⟨V, σ, Φ, hV, h_v_bound_2, sigma_2, sigma_sq_le_v, hΦ, hΦs, hrel⟩ := cone_element_from_finset S g θ hab Ω P o ξ T Ψ F h_exists_f_3 hFg
  have h_pos_zero_two : ∀ {i x : ℕ}, i ≤ 99 → x ≤ G^[i] g → x ≤ G' g := fun hi hx =>
    hx.trans ((hG.lift_iterate_monotone hi le_rfl).trans ((hG.iterate_le_bounded_iterate (n := 99)
      (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 99 g; omega)).trans (by simpa using left_kernel_of_one_minus_eps.2 g)))
  set c := G g
  have hc1 : c ≤ G^[1] g := le_rfl
  have norm_inv_two_complex_le_one : c ≤ G^[2] g := hG.up hc1 (by norm_num)
  have hg1 : g ≤ 2 * c + 1 := by have := hG.lower_tail_sup g; omega
  have hc3 : 2 * c + 1 ≤ G^[3] g := by
    have h3 : 3 * c ≤ G^[3] g := hG.entropy_subadditive (x := 3) (le_trans (by norm_num) (hG.thousand_le_double_iterate g)) norm_inv_two_complex_le_one
    have := hG.lower_tail_sup g
    omega
  set j := (G (2 * c + 1)).factorial
  have h_iterate_bound_19 : j ≤ G^[5] g := hG.factorial_leq_growth (hG.iterate_bound_apply_g hc3)
  have h1 : 1 ≤ G^[1] g := by have := hG.lower_tail_sup g; change 1 ≤ G g; omega
  have hB : (c + 1) * c ≤ G^[5] g := hG.up (hG.entropy_subadditive (hG.c_plus_8_le_C hc1 h1) norm_inv_two_complex_le_one) (by norm_num)
  · have hR := hG.entropy_subadditive (hG.factorial_leq_growth h_iterate_bound_19) (hG.up (hG.two_pow_q_le_C hB h_iterate_bound_19) (by norm_num))
    have phi_zero : Φ ≠ 0 := by
      rintro rfl
      obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
      have h1 := congrArg (Polynomial.eval 1) h
      have h2 : (0 : ℤ) = R := by simpa using h1
      exact hR h2.symm
    obtain ⟨a, b, R, r_nonneg, h_eventually_bound_2, hab'⟩ := bezout_X_pow_j_minus_one hΦ hΦs (Nat.factorial_ne_zero (G (2 * c + 1)))
    refine ⟨V, R.natAbs, hV.mono (h_pos_zero_two (i := 1) (by norm_num) hc1), h_v_bound_2, Int.natAbs_ne_zero.2 r_nonneg,
      h_pos_zero_two (i := 7) (by norm_num) (h_eventually_bound_2.trans hR), ?_⟩
    intro x w n hx hgen hn hfix τ tau_fixes_f h_bound_90
    have hstab : ∀ ρ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, ρ t = t) → ∀ h ∈ Ψ.H, S.base_tag_true ρ h ∈ Ψ.H :=
      fun ρ hρ h hh => ((Ψ.basis_decomposition_implies_property ρ fun t ht => hρ t (h_v_bound_2 ht)) h).2.1 hh
    have h_alg_extension_eq : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        Polynomial.aeval (S.base_tag_true σ) Φ (S.base_tag_true ρ x - x) ∈ Ψ.H := fun ρ h_rho_map h_rho_in_omega =>
      hrel x w n hx (hgen.mono (h_pos_zero_two (i := 1) (by norm_num) hc1)) hn hfix ρ h_rho_map h_rho_in_omega
    have hper : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        (S.base_tag_true σ ^ j) (S.base_tag_true ρ x) - S.base_tag_true ρ x ∈ Ψ.H := by
      intro ρ h_rho_map h_rho_in_omega
      have rho_inv_id : ∀ t ∈ V, ρ⁻¹ t = t := fun t ht => by
        rw [AlgEquiv.aut_inv]; exact ρ.symm_apply_eq.2 (h_rho_in_omega t ht).symm
      have e₁ : S.base_tag_true ρ⁻¹ * S.base_tag_true ρ = 1 := by rw [← S.mulVec_mul_assoc, inv_mul_cancel, S.mulVec_one_x]
      have e₂ : S.base_tag_true ρ * S.base_tag_true ρ⁻¹ = 1 := by rw [← S.mulVec_mul_assoc, mul_inv_cancel, S.mulVec_one_x]
      have hE : ∀ z, S.base_tag_true ρ (S.base_tag_true ρ⁻¹ z) = z := fun z => by
        rw [← Module.End.mul_apply, e₂, Module.End.one_apply]
      have hconj : S.base_tag_true (ρ⁻¹ * σ * ρ) = S.base_tag_true ρ⁻¹ * S.base_tag_true σ * S.base_tag_true ρ := by rw [S.mulVec_mul_assoc, S.mulVec_mul_assoc]
      have hx₁ : Polynomial.aeval (S.base_tag_true (ρ⁻¹ * σ * ρ)) (Φ * (X - C 1)) x ∈ Ψ.H := by
        rw [hconj, conjugate_aeval_identity e₁ e₂, Module.End.mul_apply, Module.End.mul_apply, map_mul, Module.End.mul_apply]
        refine hstab _ rho_inv_id _ ?_
        have hd : Polynomial.aeval (S.base_tag_true σ) (X - C 1 : ℤ[X]) (S.base_tag_true ρ x) = (S.base_tag_true (σ * ρ) x - x) - (S.base_tag_true ρ x - x) := by
          rw [S.mulVec_mul_assoc]; simp
        rw [hd, map_sub]
        exact Ψ.H.sub_mem (h_alg_extension_eq _ (F.fixingSubgroup.mul_mem sigma_2 h_rho_map) fun t ht => by
          rw [AlgEquiv.mul_apply, h_rho_in_omega t ht, sigma_sq_le_v t ht]) (h_alg_extension_eq ρ h_rho_map h_rho_in_omega)
      have hd := h_bound_14 S (2 * c + 1) θ (hab.1.mono hg1) Ω P o ξ T (Ψ.mono hg1) (ρ⁻¹ * σ * ρ) (Φ * (X - C 1)) x w
        (fun t ht => by
          have ht' := h_v_bound_2 ht
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h_rho_in_omega t ht', sigma_sq_le_v t ht', rho_inv_id t ht'])
        (mul_ne_zero phi_zero (X_sub_C_ne_zero 1)) (coeff_bound_mul_X_minus_one hΦs) hx
        (hgen.mono (h_pos_zero_two (i := 4) (by norm_num) (hG.iterate_bound_apply_g hc3))) hx₁
      change (S.base_tag_true (ρ⁻¹ * σ * ρ) ^ j) x - x ∈ Ψ.H at hd
      rw [hconj, conjugate_power_identity_cyclotomic_coefficient_bounds e₁ e₂] at hd
      have := hstab ρ h_rho_in_omega _ hd
      rwa [map_sub, Module.End.mul_apply, Module.End.mul_apply, hE] at this
    have h₁ := hper τ tau_fixes_f h_bound_90
    have h₀ := hper 1 (one_mem _) fun t _ => rfl
    rw [S.mulVec_one_x, Module.End.one_apply] at h₀
    have h₂ : (S.base_tag_true σ ^ j) (S.base_tag_true τ x - x) - (S.base_tag_true τ x - x) ∈ Ψ.H := by
      rw [map_sub]
      convert Ψ.H.sub_mem h₁ h₀ using 1
      abel
    have r_eq_aeval_ratio := galois_iterate_subgroup.bezout_scalar_in_subgroup Ψ.H (hstab σ sigma_sq_le_v) hab' (h_alg_extension_eq τ tau_fixes_f h_bound_90) h₂
    have logHeight_nat_bound : ((R.natAbs : ℤ)) • (S.base_tag_true τ x - x) ∈ Ψ.H := by
      rcases Int.natAbs_eq R with h | h
      · rwa [← h]
      · rw [show (R.natAbs : ℤ) = -R by omega, neg_zsmul]
        exact Ψ.H.neg_mem r_eq_aeval_ratio
    rwa [natCast_zsmul] at logHeight_nat_bound

end valuation_height_bounds_3.derivation_height_main
