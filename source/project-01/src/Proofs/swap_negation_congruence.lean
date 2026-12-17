module
public import Proofs.schur_complement_gaussian
public import Proofs.gauss_sum_norm_inequality
public import Proofs.gaussian_theta_transforms_2
public import Proofs.theta_function_lattice_sum
public import Proofs.automorphism_uniform_density

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def swap_negation_perm (M : ℕ) [NeZero M] : Equiv.Perm (derivation_rank_kernel_structure (g + 1) M) where
  toFun c := (Function.update c.1 0 (-c.2 0), Function.update c.2 0 (c.1 0))
  invFun c := (Function.update c.1 0 (c.2 0), Function.update c.2 0 (-c.1 0))
  left_inv c := by simp
  right_inv c := by simp

private lemma neg_fin_mod_congruence {M : ℕ} [NeZero M] (x : Fin M) :
    (((-x : Fin M) : ℕ) : ℤ) ≡ -((x : ℕ) : ℤ) [ZMOD M] := by
  rw [Fin.val_neg', Int.natCast_mod]
  have hx : (x : ℕ) ≤ M := x.isLt.le
  refine (Int.mod_modEq _ _).trans ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩)
  push_cast [hx]
  ring

private lemma fin_eq_of_mod_congruence {M : ℕ} {x y : Fin M} (h : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD M]) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma neg_fin_two_eq_self (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma mod_half_congruence_transfer {M x y s : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hs : s < 2)
    (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) (hy : y % (M / 2) = s * (M / 4)) : x % (M / 2) = s * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have h2 : 4 * m / 2 = 2 * m := by omega
  have h_a4_ne_zero : 4 * m / 4 = m := by omega
  rw [h2, h_a4_ne_zero] at hy ⊢
  have hm : 0 < m := by omega
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD (2 * m : ℕ)] :=
    Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ hxy
  have hy2 : (y : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := by
    rw [← hy]
    exact (Int.mod_modEq _ _).symm.trans (by rw [Int.natCast_mod])
  have hneg : -((s * m : ℕ) : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] :=
    (Int.modEq_iff_dvd).2 ⟨s, by push_cast; ring⟩
  have hx : (x : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := hx2.trans (hy2.neg.trans hneg)
  have hlt : s * m < 2 * m := by nlinarith
  have := hx
  unfold Int.ModEq at this
  rw [Int.emod_eq_of_lt (a := ((s * m : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hlt),
    ← Int.natCast_mod] at this
  exact_mod_cast this

private lemma neg_congruence_preserves_parity {M x y : ℕ} (h2 : 2 ∣ M) (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) :
    x % 2 = y % 2 := by
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD 2] := Int.ModEq.of_dvd (by exact_mod_cast h2) hxy
  have hneg : -(y : ℤ) ≡ (y : ℤ) [ZMOD 2] := (Int.modEq_iff_dvd).2 ⟨y, by ring⟩
  have := hx2.trans hneg
  unfold Int.ModEq at this
  omega

theorem swap_negation_preserves_projection {M : ℕ} [NeZero M] (h4 : 4 ∣ M) {c : derivation_rank_kernel_structure (g + 1) M}
    {s : derivation_rank_kernel_structure (g + 1) 2} (h : quadrant_condition c s) : quadrant_condition (swap_negation_perm M c) (swap_negation_perm 2 s) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [swap_negation_perm, Equiv.coe_fn_mk, Function.update_self, neg_fin_two_eq_self]
      exact mod_half_congruence_transfer (NeZero.pos M) h4 (s.2 0).isLt (neg_fin_mod_congruence _) (h 0).2
    · simpa [swap_negation_perm] using (h 0).1
  · simpa [swap_negation_perm, Function.update_of_ne hj] using h j

theorem swap_negation_preserves_equivalence {M : ℕ} [NeZero M] (h2 : 2 ∣ M) {c c' : derivation_rank_kernel_structure (g + 1) M}
    (h : same_parity_mod_two c c') : same_parity_mod_two (swap_negation_perm M c) (swap_negation_perm M c') := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [swap_negation_perm, Equiv.coe_fn_mk, Function.update_self]
      rw [neg_congruence_preserves_parity h2 (neg_fin_mod_congruence _), neg_congruence_preserves_parity h2 (neg_fin_mod_congruence _)]
      exact (h 0).2
    · simpa [swap_negation_perm] using (h 0).1
  · simpa [swap_negation_perm, Function.update_of_ne hj] using h j

private lemma root_of_unity_power_decomposition (M a b k : ℕ) [NeZero M] :
    root_of_unity_exponential M ^ (8 * a * b + 8 * M * k) =
      cexp (2 * Real.pi * I * (((a : ℝ) / M : ℝ) : ℂ) * (((b : ℝ) / M : ℝ) : ℂ)) * cexp (2 * Real.pi * I / M) ^ k := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma map_homogeneous_gaussian_theta_transformations (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (t : ℂ) (v : Fin (g + 1) → ℂ) :
    schur_complement_vector τ (t • v) = t • schur_complement_vector τ v := by
  funext i
  simp only [schur_complement_vector, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def first_component_transformed {M : ℕ} (c : derivation_rank_kernel_structure (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.1 j : ℕ) : ℤ)) 0 (-((c.2 0 : ℕ) : ℤ))

private def second_component_transformed {M : ℕ} (c : derivation_rank_kernel_structure (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.2 j : ℕ) : ℤ)) 0 ((c.1 0 : ℕ) : ℤ)

private lemma theta_transformation_law_gaussian_theta_transformations_7 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (c : derivation_rank_kernel_structure (g + 1) M)
    (ζ : Fin (g + 1) → ℂ) :
    shifted_lattice_sum 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) =
      schur_prefactor τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) *
        cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
        shifted_lattice_sum 0 (matrix_invert_step τ) (fun j => (first_component_transformed c j : ℝ) / M)
          (fun j => schur_complement_vector τ ζ j + (second_component_transformed c j : ℂ) / M) := by
  have h := gaussian_sum_transformation hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => ((c.2 j : ℕ) : ℝ) / M) ζ
  have e1 : (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) = fun j => ζ j + ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  have e2 : Function.update (fun j => ((c.1 j : ℕ) : ℝ) / M) 0 (-(((c.2 0 : ℕ) : ℝ) / M)) =
      fun j => (first_component_transformed c j : ℝ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [first_component_transformed, neg_div]
    · simp [first_component_transformed, Function.update_of_ne hj]
  have phi_preserves_sum_condition : (fun j => schur_complement_vector τ ζ j +
      ((Function.update (fun j => ((c.2 j : ℕ) : ℝ) / M) 0 (((c.1 0 : ℕ) : ℝ) / M) j : ℝ) : ℂ)) =
      fun j => schur_complement_vector τ ζ j + (second_component_transformed c j : ℂ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [second_component_transformed]
    · simp [second_component_transformed, Function.update_of_ne hj]
  rw [e1, h, e2, phi_preserves_sum_condition]

private lemma reduction_mod_M_unique {M : ℕ} [NeZero M] (c : derivation_rank_kernel_structure (g + 1) M)
    (c' : derivation_rank_kernel_structure (g + 1) M)
    (h : ∀ j, ((c'.1 j : ℕ) : ℤ) ≡ first_component_transformed c j [ZMOD M] ∧ ((c'.2 j : ℕ) : ℤ) ≡ second_component_transformed c j [ZMOD M]) :
    c' = swap_negation_perm M c := by
  refine Prod.ext (funext fun j => fin_eq_of_mod_congruence ?_) (funext fun j => fin_eq_of_mod_congruence ?_)
  · refine (h j).1.trans ?_
    by_cases hj : j = 0
    · subst hj
      simpa [first_component_transformed, swap_negation_perm] using (neg_fin_mod_congruence (c.2 0)).symm
    · simp [first_component_transformed, swap_negation_perm, Function.update_of_ne hj]
  · refine (h j).2.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp [second_component_transformed, swap_negation_perm]
    · simp [second_component_transformed, swap_negation_perm, Function.update_of_ne hj]

private lemma schur_complement_preserves_property {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    symmetric_positive_definite_complex_matrix (matrix_invert_step τ) := by
  have g_nonzero_tau : τ 0 0 ≠ 0 := by
    intro h0
    have := hτ.2.diag_pos (i := 0)
    simp [h0] at this
  rw [← symplectic_lower_block_inverse_action g_nonzero_tau]
  exact symplectic_action_preserves_siegel_upper_half_space symplectic_lower_block_membership hτ

private lemma cexp_quadratic_has_deriv_at_zero (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (v : Fin (g + 1) → ℂ) :
    HasDerivAt (fun t : ℂ => cexp (-Real.pi * I * (t • v) 0 ^ 2 / τ 0 0)) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).pow 2).const_mul (-Real.pi * I)).div_const (τ 0 0) |>.cexp
  convert h using 1
  · funext t
    simp [mul_assoc]
  · simp

theorem theta_transformation_law_gaussian_theta_transformations_8 {M : ℕ} [NeZero M] :
    ∃ e : derivation_rank_kernel_structure (g + 1) M → ℕ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ c,
      rational_point_lattice_term 0 M τ 0 c =
        root_of_unity_exponential M ^ e c * schur_prefactor τ * rational_point_lattice_term 0 M (matrix_invert_step τ) 0 (swap_negation_perm M c) ∧
      ∀ j, rational_point_lattice_term {j} M τ 0 c = root_of_unity_exponential M ^ e c * schur_prefactor τ *
        ∑ k, schur_complement_vector τ (Pi.single j 1) k * rational_point_lattice_term {k} M (matrix_invert_step τ) 0 (swap_negation_perm M c) := by
  have hx := fun c : derivation_rank_kernel_structure (g + 1) M =>
    modular_decomposition_gaussian_theta_transformations (NeZero.pos M) (first_component_transformed c) (second_component_transformed c)
  choose c' k hcong heq using hx
  have hc' : ∀ c, c' c = swap_negation_perm M c := fun c => reduction_mod_M_unique c (c' c) (hcong c)
  refine ⟨fun c => 8 * (c.1 0 : ℕ) * (c.2 0 : ℕ) + 8 * M * k c, fun τ hτ c => ⟨?_, fun j => ?_⟩⟩
  · have h := theta_transformation_law_gaussian_theta_transformations_7 hτ c 0
    have ratio_le_sum_cross : schur_complement_vector τ 0 = 0 := by
      funext i
      simp [schur_complement_vector]
    rw [ratio_le_sum_cross, heq c 0 (matrix_invert_step τ) 0, hc'] at h
    rw [rational_point_lattice_term, h, root_of_unity_power_decomposition, rational_point_lattice_term]
    simp
    ring
  · have hτ' := schur_complement_preserves_property hτ
    have hf := has_deriv_at_multiset_shift 0 hτ (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    have hH := has_deriv_at_multiset_shift 0 hτ' (fun i => (first_component_transformed c i : ℝ) / M)
      (fun i => (second_component_transformed c i : ℂ) / M) (schur_complement_vector τ (Pi.single j 1)) 0
    have hh := ((cexp_quadratic_has_deriv_at_zero τ (Pi.single j 1)).mul hH).const_mul (schur_prefactor τ *
      cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))
    have h_sum_elim_eq : (fun t : ℂ => shifted_lattice_sum 0 τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        ((fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1)) = fun t => schur_prefactor τ *
          cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
          (cexp (-Real.pi * I * (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) 0 ^ 2 / τ 0 0) *
            shifted_lattice_sum 0 (matrix_invert_step τ) (fun i => (first_component_transformed c i : ℝ) / M)
              ((fun i => (second_component_transformed c i : ℂ) / M) + t • schur_complement_vector τ (Pi.single j 1))) := by
      funext t
      have h := theta_transformation_law_gaussian_theta_transformations_7 hτ c (t • Pi.single j 1)
      have e1 : (fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1 =
          fun i => (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) i + ((c.2 i : ℕ) : ℂ) / M := by
        funext i
        simp only [Pi.add_apply]
        ring
      have e2 : (fun i => (second_component_transformed c i : ℂ) / M) + t • schur_complement_vector τ (Pi.single j 1) =
          fun i => schur_complement_vector τ (t • Pi.single j 1) i + (second_component_transformed c i : ℂ) / M := by
        funext i
        rw [map_homogeneous_gaussian_theta_transformations]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2, h]
      ring
    rw [h_sum_elim_eq] at hf
    have hd := hf.unique hh
    simp only [smul_eq_mul, zero_mul, Pi.smul_apply, zero_smul, add_zero, Multiset.cons_zero, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_pow two_ne_zero, neg_mul, zero_div,
      mul_zero, Complex.exp_zero] at hd
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hs : ∀ (a : ℂ) (u v : Fin (g + 1) → ℂ), ∑ x, u x * (a * v x) = a * ∑ x, u x * v x := fun a u v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hk : ∀ x, shifted_lattice_sum {x} (matrix_invert_step τ) (fun i => (first_component_transformed c i : ℝ) / M)
        (fun i => (second_component_transformed c i : ℂ) / M) =
          cexp (2 * Real.pi * I / M) ^ k c * rational_point_lattice_term {x} M (matrix_invert_step τ) 0 (swap_negation_perm M c) :=
      fun x => by
        rw [← hc', ← heq]
        simp
    have hl : rational_point_lattice_term {j} M τ 0 c = shifted_lattice_sum {j} τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        (fun i => ((c.2 i : ℕ) : ℂ) / M) := by
      simp [rational_point_lattice_term]
    rw [zero_add, mul_left_comm] at hd
    rw [hl, mul_left_cancel₀ h2 hd]
    simp only [hk, hs]
    rw [root_of_unity_power_decomposition]
    push_cast
    ring

end bounded_height_framework_2.gaussian_theta_transformations
