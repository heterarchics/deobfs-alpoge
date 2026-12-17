import Proofs.symplectic_form_bilinear

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds.number_theoretic_transfer
variable {g : ℕ}

lemma divisibility_of_component_valuation_gauss_sum_transcendence {l : ℤ} {d : lie_algebra_basis_structure g} (H : ∀ n, l ∣ closure_transfer_across_spans n d) (i : fin_g_coproduct g) : l ∣ d i := by
  rcases i with j | j
  · have := H (Pi.single (.inr j) 1)
    simpa [closure_transfer_across_spans, J, fromBlocks_mulVec] using this
  · have := H (Pi.single (.inl j) 1)
    simpa [closure_transfer_across_spans, J, fromBlocks_mulVec, neg_mulVec] using this
lemma equiv_mod_iff_map_eq {N : ℕ} {A B : matrix_over g ℤ} : approx_mod_integer N A B ↔ ∃ C : matrix_over g ℤ, A = B + (N : ℤ) • C := by
  constructor
  · intro H
    choose C hC using H
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    have := hC i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    omega
  · rintro ⟨C, rfl⟩ i j
    exact ⟨C i j, by rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : lie_algebra_basis_structure g → F}

def W (ζ : ℤ → F) (u : lie_algebra_basis_structure g → F) (x c : lie_algebra_basis_structure g) : F := ζ (closure_transfer_across_spans x c) * u (c + x)
def e7_structure (l : ℤ) (ζ : ℤ → F) (u : lie_algebra_basis_structure g → F) (x x' : lie_algebra_basis_structure g) (κ : F) : Prop :=
  ∀ c, W ζ u x (l • c) = κ * W ζ u x' (l • c)

lemma W_nonvanishing (S : zeta_measure_structure (2 * l) ζ u) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * l) u) (x : lie_algebra_basis_structure g) : ∃ c, W ζ u x (l • c) ≠ 0 := by
  obtain ⟨m, hm⟩ := H x
  refine ⟨(2 : ℤ) • m, mul_ne_zero (zeta_is_unit_valuation_gauss_sum_transcendence S _).ne_zero ?_⟩
  have : l • (2 : ℤ) • m + x = x + (2 * l) • m := by module
  rwa [this]
lemma e7_structure.identity_2 (x : lie_algebra_basis_structure g) : e7_structure l ζ u x x 1 := fun _ => (one_mul _).symm
lemma e7_structure.trans {x y z : lie_algebra_basis_structure g} {α β : F} (h1 : e7_structure l ζ u x y α) (h2 : e7_structure l ζ u y z β) :
    e7_structure l ζ u x z (α * β) := fun c => by rw [h1, h2, mul_assoc]
lemma e7_structure.is_lift_unique (S : zeta_measure_structure (2 * l) ζ u) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * l) u) {x y : lie_algebra_basis_structure g} {α β : F} (h1 : e7_structure l ζ u x y α)
    (h2 : e7_structure l ζ u x y β) : α = β := by
  obtain ⟨c, hc⟩ := W_nonvanishing S H y
  exact mul_right_cancel₀ hc ((h1 c).symm.trans (h2 c))
lemma e7_structure.spectrum_ncard (S : zeta_measure_structure (2 * l) ζ u) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * l) u) {x y : lie_algebra_basis_structure g} {α : F} (h1 : e7_structure l ζ u x y α) : α ≠ 0 := by
  obtain ⟨c, hc⟩ := W_nonvanishing S H x
  rintro rfl
  exact hc (by rw [h1, zero_mul])

lemma weil_pairing_expansion (S : zeta_measure_structure (2 * l) ζ u) (x y a b c s : lie_algebra_basis_structure g) :
    2 ^ g * (W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) * u (l • c) * u (l • ((2 : ℤ) • s - a - b - c))) =
      ∑ m : fin_g_coproduct g → Fin 2, ζ (16 * l ^ 2 * S.base_case_trivial_2.choose m - 4 * l ^ 2 * closure_transfer_across_spans s (unit_factor_of_two m)) *
        (W ζ u y (l • (a - s + (2 : ℤ) • unit_factor_of_two m)) * W ζ u y (l • (s - b - (2 : ℤ) • unit_factor_of_two m)) *
          W ζ u x (l • (s - c - (2 : ℤ) • unit_factor_of_two m)) * W ζ u x (l • (a + b + c - s - (2 : ℤ) • unit_factor_of_two m))) := by
  have R := S.base_case_trivial_2.choose_spec (l • a + (x + y)) (l • b + (x - y)) (l • c) (l • ((2 : ℤ) • s - a - b - c))
    (-(l • s) - x) (by module)
  have R' := congrArg (fun t => ζ (closure_transfer_across_spans (x + y) (l • a)) * ζ (closure_transfer_across_spans (x - y) (l • b)) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [W]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : l • a + (x + y) + (-(l • s) - x) + (2 * l) • unit_factor_of_two m = l • (a - s + (2 : ℤ) • unit_factor_of_two m) + y := by module
  have e2 : l • b + (x - y) + (-(l • s) - x) + (2 * l) • unit_factor_of_two m = -(l • (s - b - (2 : ℤ) • unit_factor_of_two m) + y) := by module
  have g_inverse_lipschitz : l • c + (-(l • s) - x) + (2 * l) • unit_factor_of_two m = -(l • (s - c - (2 : ℤ) • unit_factor_of_two m) + x) := by module
  have eventually_property_c_at_top : l • ((2 : ℤ) • s - a - b - c) + (-(l • s) - x) + (2 * l) • unit_factor_of_two m =
    -(l • (a + b + c - s - (2 : ℤ) • unit_factor_of_two m) + x) := by module
  rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, S.even, S.even, S.even]
  have z : ζ (closure_transfer_across_spans (x + y) (l • a)) * ζ (closure_transfer_across_spans (x - y) (l • b)) * 
      ζ (4 * (2 * l) ^ 2 * S.base_case_trivial_2.choose m + 2 * (2 * l) * closure_transfer_across_spans (-(l • s) - x) (unit_factor_of_two m)) =
      ζ (16 * l ^ 2 * S.base_case_trivial_2.choose m - 4 * l ^ 2 * closure_transfer_across_spans s (unit_factor_of_two m)) * ζ (closure_transfer_across_spans y (l • (a - s + (2 : ℤ) • unit_factor_of_two m))) *
        ζ (closure_transfer_across_spans y (l • (s - b - (2 : ℤ) • unit_factor_of_two m))) * ζ (closure_transfer_across_spans x (l • (s - c - (2 : ℤ) • unit_factor_of_two m))) *
          ζ (closure_transfer_across_spans x (l • (a + b + c - s - (2 : ℤ) • unit_factor_of_two m))) := by
    simp only [← S.add_bound_bounded_arithmetic_instances_2]; congr 1
    simp only [symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_sub_left, symplectic_form_sub_right, symplectic_form_neg_left, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence]; ring
  simp only [W]
  linear_combination (u (l • (a - s + (2 : ℤ) • unit_factor_of_two m) + y) * u (l • (s - b - (2 : ℤ) • unit_factor_of_two m) + y) *
    u (l • (s - c - (2 : ℤ) • unit_factor_of_two m) + x) * u (l • (a + b + c - s - (2 : ℤ) • unit_factor_of_two m) + x)) * z

lemma e7_structure.add (S : zeta_measure_structure (2 * l) ζ u) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * l) u) (h2 : (2 : F) ≠ 0) {x x' y y' : lie_algebra_basis_structure g} {α β : F}
    (hx : e7_structure l ζ u x x' α) (hy : e7_structure l ζ u y y' β) (a b : lie_algebra_basis_structure g) :
    W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) =
      α ^ 2 * β ^ 2 * (W ζ u (x' + y') (l • a) * W ζ u (x' - y') (l • b)) := by
  obtain ⟨m, hm⟩ := H (l • (a + b))
  obtain ⟨m', hm'⟩ := H 0
  have e1 : l • (a + b) + (2 * l) • m = l • (a + b + (2 : ℤ) • m) := by module
  have e2 : (0 : lie_algebra_basis_structure g) + (2 * l) • m' = l • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) := by
    module
  rw [e1] at hm; rw [e2] at hm'
  have R := weil_pairing_expansion S x y a b (a + b + (2 : ℤ) • m) (a + b + m + m')
  have R' := congrArg (fun t => α ^ 2 * β ^ 2 * t)
    (weil_pairing_expansion S x' y' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
  simp only [Finset.mul_sum] at R'
  have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx, hy, hy]; ring).trans R'.symm)
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
  linear_combination E

lemma reduction_by_lattice_shift (S : zeta_measure_structure (2 * l) ζ u) (x n : lie_algebra_basis_structure g) : e7_structure l ζ u (x + (16 * l) • n) x (ζ (16 * l * closure_transfer_across_spans n x)) := fun c => by
  have : l • c + (x + (16 * l) • n) = l • c + x + (4 * (2 * l)) • ((2 : ℤ) • n) := by module
  rw [W, W, this, u_shift_by_smul S, ← mul_assoc (ζ _) (ζ _) (u _), ← mul_assoc (ζ _) (ζ _) (u _), ← S.add_bound_bounded_arithmetic_instances_2, ← S.add_bound_bounded_arithmetic_instances_2]
  congr 1
  refine zeta_periodic_mod S (closure_transfer_across_spans n c) ?_
  simp only [symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence]; ring

lemma inj (L : ℕ) (hL : Odd L) (S : zeta_measure_structure (2 * L) ζ u) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : unit_coefficient_in_valuation_ring L ζ)
    {x x' : lie_algebra_basis_structure g} {κ : F} (hx : e7_structure L ζ u x x' κ) (i : fin_g_coproduct g) : (L : ℤ) ∣ (x - x') i := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - x' := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨h_kappa_witness, h1⟩ : ∃ h_kappa_witness, e7_structure L ζ u d 0 h_kappa_witness := by
    obtain ⟨a, ha⟩ := W_nonvanishing S H (x + x')
    refine ⟨κ ^ 2 * W ζ u (x' + x') ((L : ℤ) • a) / W ζ u (x + x') ((L : ℤ) • a), fun b => ?_⟩
    have := hx.add S H h2 (e7_structure.identity_2 x') a b
    rw [← hd, sub_self] at this
    field_simp
    linear_combination this
  have : ∀ y, ∃ μ, e7_structure L ζ u (y + d) y μ := fun y => by
    obtain ⟨b, hb⟩ := W_nonvanishing S H (y - d)
    refine ⟨h_kappa_witness ^ 2 * W ζ u y ((L : ℤ) • b) / W ζ u (y - d) ((L : ℤ) • b), fun a => ?_⟩
    have := (e7_structure.identity_2 y).add S H h2 h1 a b
    rw [add_zero, sub_zero] at this
    field_simp
    linear_combination this
  choose μ hμ using this
  have mu_is_nonzero : μ 0 ≠ 0 := (hμ 0).spectrum_ncard S H
  have q : ∀ y z, μ (y + z) * μ (y - z) = μ y ^ 2 := fun y z => by
    obtain ⟨a, ha⟩ := W_nonvanishing S H (y + z)
    obtain ⟨b, hb⟩ := W_nonvanishing S H (y - z)
    have := (hμ y).add S H h2 (e7_structure.identity_2 z) a b
    have e1 : y + d + z = y + z + d := by module
    have e2 : y + d - z = y - z + d := by module
    rw [e1, e2, hμ, hμ] at this
    refine mul_right_cancel₀ (mul_ne_zero ha hb) ?_
    linear_combination this
  obtain ⟨χ, hχ⟩ : ∃ χ : lie_algebra_basis_structure g → F, ∀ a, μ a ^ 2 = μ 0 ^ 2 * χ a :=
    ⟨fun a => μ a ^ 2 / μ 0 ^ 2, fun a => by field_simp⟩
  have double_poly_map := pow_ne_zero 2 mu_is_nonzero
  have h_chi_mul : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    have q_bracket_bound := q a a
    have pm_identity := q b b
    have ev_negation_identity := q (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by module
    have e2 : a + b - (a - b) = b + b := by module
    rw [sub_self, hχ] at q_bracket_bound pm_identity
    rw [e1, e2, hχ] at ev_negation_identity
    refine mul_left_cancel₀ (mul_ne_zero double_poly_map double_poly_map) ?_
    linear_combination (-(μ 0 ^ 2)) * ev_negation_identity + (μ (b + b) * μ 0) * q_bracket_bound + (μ 0 ^ 2 * χ a) * pm_identity
  have chi_zero_eq_y : χ 0 = 1 := mul_left_cancel₀ double_poly_map (by rw [mul_one]; exact (hχ 0).symm)
  have h_chi_pow : ∀ (j : ℕ) a, χ ((j : ℤ) • a) = χ a ^ j := fun j a => by
    induction j with
    | zero => simp [chi_zero_eq_y]
    | succ j ih => rw [pow_succ, ← ih, ← h_chi_mul]; congr 1; push_cast; module
  have st : ∀ j : ℕ, ∃ ν : lie_algebra_basis_structure g → F, ∀ y, e7_structure L ζ u (y + (j : ℤ) • d) y (ν y) ∧ ν y ^ 2 = ν 0 ^ 2 * χ y ^ j := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 1, fun y => ⟨by simpa using e7_structure.identity_2 y, by simp⟩⟩
    | succ j ih =>
      obtain ⟨ν, hν⟩ := ih
      refine ⟨fun y => μ (y + (j : ℤ) • d) * ν y, fun y => ⟨?_, ?_⟩⟩
      · have e : y + ((j + 1 : ℕ) : ℤ) • d = y + (j : ℤ) • d + d := by push_cast; module
        rw [e]; exact (hμ _).trans (hν y).1
      · rw [mul_pow, mul_pow, hχ, hχ (0 + _), (hν y).2, h_chi_mul, h_chi_mul, chi_zero_eq_y]; ring
  obtain ⟨ν, hν⟩ := st (16 * L)
  have cast : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have h_nu_eq_zeta : ∀ y, ν y = ζ (16 * L * closure_transfer_across_spans d y) := fun y => by
    have := (hν y).1
    rw [cast] at this
    exact this.is_lift_unique S H (reduction_by_lattice_shift S y d)
  refine divisibility_of_component_valuation_gauss_sum_transcendence (fun n => ?_) i
  have a1 := (hν n).2
  rw [h_nu_eq_zeta, h_nu_eq_zeta, ← h_chi_pow, cast, symplectic_form_zero_right_arg, mul_zero, S.z0, one_pow, one_mul] at a1
  have a2 : μ ((16 * L : ℤ) • n) * 1 = ζ (16 * L * closure_transfer_across_spans n d) * μ 0 := by
    have p1 := reduction_by_lattice_shift S 0 n
    rw [zero_add, symplectic_form_zero_right_arg, mul_zero, S.z0] at p1
    have p2 := reduction_by_lattice_shift S d n
    have two_pow_le_ack_three := hμ 0
    rw [zero_add] at two_pow_le_ack_three
    rw [add_comm] at p2
    exact ((hμ _).trans p1).is_lift_unique S H (p2.trans two_pow_le_ack_three)
  have a3 : ζ (16 * L * closure_transfer_across_spans n d) ^ 2 = ζ (16 * L * closure_transfer_across_spans d n) ^ 2 := by
    refine mul_left_cancel₀ double_poly_map ?_
    rw [a1, ← hχ, ← mul_one (μ (_ • n)), a2]; ring
  have a_le_t_minus_invR_times_J_with_Q : ζ (32 * L * (2 * closure_transfer_across_spans n d)) = 1 := by
    have e : (32 * L * (2 * closure_transfer_across_spans n d) : ℤ) = (4 : ℕ) * (16 * L * closure_transfer_across_spans n d) := by push_cast; ring
    have z := neg_z_bound S (16 * L * closure_transfer_across_spans n d)
    rw [← mul_neg, ← symplectic_form_antisymmetry] at z
    rw [e, zeta_mul_pow S]
    calc _ = ζ (16 * L * closure_transfer_across_spans n d) ^ 2 * ζ (16 * L * closure_transfer_across_spans n d) ^ 2 := by ring
      _ = (ζ (16 * L * closure_transfer_across_spans n d) * ζ (16 * L * closure_transfer_across_spans d n)) ^ 2 := by rw [mul_pow, ← a3]
      _ = 1 := by rw [z, one_pow]
  obtain ⟨k, hk⟩ := hL
  exact IsCoprime.dvd_of_dvd_mul_left (x := (L : ℤ)) (y := 2) ⟨1, -k, by rw [hk]; push_cast; ring⟩ (hP _ a_le_t_minus_invR_times_J_with_Q)

lemma elementary_theta_trivial (L : ℕ) (hL : Odd L) (S : zeta_measure_structure (2 * L) ζ u) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : unit_coefficient_in_valuation_ring L ζ)
    {A B : matrix_over g ℤ} (hA : approx_mod_integer 32 A 1) (hB : approx_mod_integer 32 B 1) {κ : F} (e : ∀ a, u (A *ᵥ a) = κ * u (B *ᵥ a)) :
    approx_mod_integer L A B := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (L : ℤ) ^ 2 = 1 + 8 * t := by
    obtain ⟨k, hk⟩ := hL
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
    exact ⟨r, by rw [hk]; push_cast; linear_combination 4 * hr⟩
  have key : ∀ {A : matrix_over g ℤ}, approx_mod_integer 32 A 1 → ∀ b c, W ζ u ((32 : ℤ) • A *ᵥ b) ((L : ℤ) • c) =
      u (A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b)) := by
    intro A hA b c
    obtain ⟨C, hC⟩ := equiv_mod_iff_map_eq.1 hA
    obtain ⟨x, hx⟩ : ∃ x, x = A *ᵥ b := ⟨_, rfl⟩
    have e1 : A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b) =
        (L : ℤ) • c + (32 : ℤ) • x + (4 * (2 * L) : ℤ) • (t • c + (4 * L ^ 2 : ℤ) • C *ᵥ c) := by
      have : (L : ℤ) ^ 3 = L + 8 * L * t := by linear_combination L * ht
      rw [mulVec_add, mulVec_smul, mulVec_smul, ← hx, hC, add_mulVec, one_mulVec, smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (c i) * this
    rw [e1, ← hx, u_shift_by_smul S, W]
    congr 1
    refine zeta_periodic_mod S (L * closure_transfer_across_spans x c - L * closure_transfer_across_spans (C *ᵥ c) ((L : ℤ) • c + (32 : ℤ) • x)) ?_
    simp only [symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence, symplectic_form_self_zero, symplectic_form_antisymmetry x c]
    linear_combination (-(32 * L * closure_transfer_across_spans x c)) * ht
  intro i j
  have := inj L hL S H h2 hP (x := (32 : ℤ) • A *ᵥ Pi.single j 1) (x' := (32 : ℤ) • B *ᵥ Pi.single j 1) (κ := κ)
    (fun c => by rw [key hA, key hB, e]) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, ← mul_sub] at this
  obtain ⟨k, hk⟩ := hL
  have c2 : IsCoprime (L : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have h_is_coprime : IsCoprime (L : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  exact h_is_coprime.dvd_of_dvd_mul_left this
end inj

end matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
