import Proofs.adelic_cover_integral_basis

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.adic_convergence_intertwining
open Matrix
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct ex omega_is_good)

theorem modular_triple_existence (a1 : matrix_quadratic_form_bounds.self_referential_minimal_divisor) (g : ℕ) : ∃ ζ : ℂ, IsIntegral ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g,
    ∃ τ' v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := a1 g
  have hM : 0 < 3 * M₀ := by omega
  replace H := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨ex (1 / (2 * M ^ 2)), IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have g_inverse_lipschitz : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have eventually_property_c_at_top : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast g_inverse_lipschitz
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.galois_equivariant_pair_implies_approx_sequence 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at eventually_property_c_at_top; linear_combination -eventually_property_c_at_top⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : matrix_over g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this

theorem den {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ a : κ → ℤ, ∀ i, (a i : ℚ) = e * x i := by
  choose c h using fun i => exists_eq_mul_right_of_dvd (Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i))
  exact ⟨_, Finset.prod_pos fun i _ => (x i).den_pos, fun i => (x i).num * c i, fun i => by
    rw [h i]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {U U' : nat_le_mul_class D.n} {K : Type} [Field K] [CharZero K]
theorem map_smul_int (t : ℕ) (a : vec_2 D.n ℤ) : cast_vec_int_to_rat (t • a) = (t : ℚ) • cast_vec_int_to_rat a := by ext; simp [cast_vec_int_to_rat]
theorem linear_map_integer_denominator (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ) : ∃ e : ℕ, 0 < e ∧ ∀ (t d : ℕ) a, e ∣ t → ∃ A, omega_is_good A = (d : ℚ) • ρ (cast_vec_int_to_rat (t • a)) := by
  obtain ⟨e, p, A, h⟩ := den fun q : Fin D.n × fin_g_coproduct g × fin_g_coproduct g => ρ (Pi.single q.1 1) q.2.1 q.2.2
  refine ⟨e, p, ?_⟩
  rintro _ d a ⟨t, rfl⟩
  refine ⟨Matrix.of fun r s => ∑ i, d * t * a i * A (i, r, s), ?_⟩
  rw [pi_eq_sum_univ' (cast_vec_int_to_rat _), map_sum]
  ext r s
  simp only [omega_is_good, map_apply, of_apply, Matrix.smul_apply, Matrix.sum_apply, map_smul, smul_eq_mul, Finset.mul_sum, map_smul_int, Pi.smul_apply]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [h, cast_vec_int_to_rat]; ring
theorem intertwining_equiv_over_extension {P : Submodule K (vec_2 D.n K)} {t : ℕ} (p : 0 < t) (h : ∀ a, cast_vec_int_to_rat a ∈ U → (fun i => ((t • a) i : K)) ∈ P) :
    Submodule.span K ((fun (x : vec_2 D.n ℚ) j => (x j : K)) '' U) ≤ P := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨e, q, a, k⟩ := den x
  have := P.smul_mem ((t * e : K))⁻¹ (h a (by rw [show cast_vec_int_to_rat a = (e : ℚ) • x from funext k]; exact U.smul_mem _ m))
  have p' : (t : K) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have q' : (e : K) ≠ 0 := Nat.cast_ne_zero.2 q.ne'
  refine (congrArg (· ∈ P) (funext fun i => ?_)).mp this
  have : (a i : K) = e * x i := by exact_mod_cast k i
  simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast; rw [this]; field_simp
theorem element_in_set_if_embedding_in_span {x : vec_2 D.n ℚ} (h : (fun j => (x j : K)) ∈ Submodule.span K ((fun (x : vec_2 D.n ℚ) j => (x j : K)) '' U)) : x ∈ U := by
  have : ∀ z ∈ Submodule.span K ((fun (x : vec_2 D.n ℚ) j => (x j : K)) '' U), ∀ φ : K →ₗ[ℚ] ℚ, (fun j => φ (z j)) ∈ U := fun z m => by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨x, m, rfl⟩ := m
      refine fun φ => (congrArg (· ∈ U) (funext fun j => ?_)).mp (U.smul_mem (φ 1) m)
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro φ; simp only [Pi.zero_apply, map_zero]; exact zero_mem U
    | add _ _ _ _ a b => intro φ; simp only [Pi.add_apply, map_add]; exact add_mem (a φ) (b φ)
    | smul c _ _ a => exact fun φ => a (φ ∘ₗ LinearMap.mulLeft ℚ c)
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact (congrArg (· ∈ U) (funext fun j => LinearMap.congr_fun e (x j))).mp (this _ h φ)
end

end almost_complex_lattice_automorphic.integer_matrix_properties.adic_convergence_intertwining
