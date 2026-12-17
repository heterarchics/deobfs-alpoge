import Proofs.theta_transformation

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : phase_space_pair n → ℂ} {m : ℕ}

section

theorem integer_power_neg_one (k : ℤ) : complex_exponential_factor k = (-1) ^ k := by
  rw [complex_exponential_factor, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem periodic_mod_two {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : complex_exponential_factor s = complex_exponential_factor t := by
  rw [h, is_additive_to_multiplicative, show (2 * k : ℂ) = (2 * k : ℤ) by
    push_cast; rfl, integer_power_neg_one, _root_.zpow_mul]
  simp

theorem algebraic_over_rationals (r : ℚ) : IsAlgebraic ℚ (complex_exponential_factor r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [complex_exponential_factor, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num *
    (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ),
      ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : phase_space_pair n) (l l' : (n → ℤ) × (n → ℤ))

theorem bilinear_add_left_gaussian_sum_identities :
    symplectic_form_gaussian_sum_identities (a + b) c = symplectic_form_gaussian_sum_identities a c + symplectic_form_gaussian_sum_identities b c := by
      simp [symplectic_form_gaussian_sum_identities]; ring

theorem bilinear_add_right_gaussian_sum_identities :
    symplectic_form_gaussian_sum_identities a (b + c) = symplectic_form_gaussian_sum_identities a b + symplectic_form_gaussian_sum_identities a c := by
      simp [symplectic_form_gaussian_sum_identities]; ring

theorem bilinear_smul_left (t : ℝ) : symplectic_form_gaussian_sum_identities (t • a) b = t * symplectic_form_gaussian_sum_identities a b := by
  simp [symplectic_form_gaussian_sum_identities]; ring

theorem bilinear_smul_right (t : ℝ) : symplectic_form_gaussian_sum_identities a (t • b) = t * symplectic_form_gaussian_sum_identities a b := by
  simp [symplectic_form_gaussian_sum_identities]; ring

theorem bilinear_neg_left : symplectic_form_gaussian_sum_identities (-a) b = -symplectic_form_gaussian_sum_identities a b := by
  simp [symplectic_form_gaussian_sum_identities]; ring

theorem bilinear_antisymmetric : symplectic_form_gaussian_sum_identities a b = -symplectic_form_gaussian_sum_identities b a := by
  simp [symplectic_form_gaussian_sum_identities, dotProduct_comm]

theorem bilinear_self_zero_gaussian_sum_identities : symplectic_form_gaussian_sum_identities a a = 0 := by
  simp [symplectic_form_gaussian_sum_identities, dotProduct_comm]

theorem bilinear_on_lattice_components :
    symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) (cast_integer_to_real_pair l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [symplectic_form_gaussian_sum_identities, cast_integer_to_real_pair, dotProduct]

omit [Fintype n] in
theorem lattice_map_additive_gaussian_sum_identities : cast_integer_to_real_pair (l + l') = cast_integer_to_real_pair l + cast_integer_to_real_pair l' := by
  ext <;> simp [cast_integer_to_real_pair]

omit [Fintype n] in
theorem lattice_map_smul_gaussian_sum_identities (k : ℤ) : cast_integer_to_real_pair (k • l) = (k : ℝ) • cast_integer_to_real_pair l := by
  ext <;> simp [cast_integer_to_real_pair]

omit [Fintype n] in
theorem embedding_of_zero_is_zero : cast_integer_to_real_pair (0 : (n → ℤ) × (n → ℤ)) = 0 := by
  ext <;> simp [cast_integer_to_real_pair]

theorem translation_by_zero_is_identity (F : phase_space_pair n → ℂ) : gauss_kernel_twist 1 0 F = F := by
  funext a; simp [gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exponential_factor]

theorem translation_smul_compat (z : ℂ) (F : phase_space_pair n → ℂ) :
    gauss_kernel_twist 1 a (z • F) = z • gauss_kernel_twist 1 a F := by
  funext a; simp [gauss_kernel_twist]; ring

theorem translation_sum_compat {ι : Type} (s : Finset ι) (F : ι → phase_space_pair n → ℂ) :
    gauss_kernel_twist 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, gauss_kernel_twist 1 a (F i) := by
  funext a; simp [gauss_kernel_twist, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : phase_space_pair n}

theorem embedding_satisfies_condition (l : (n → ℤ) × (n → ℤ)) :
    rational_phase_space_point (cast_integer_to_real_pair l) := ⟨1, l, one_ne_zero, by simp⟩

theorem condition_additive (ha : rational_phase_space_point a) (hb : rational_phase_space_point b) :
    rational_phase_space_point (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, ← h₂, ← h₄]
  push_cast
  module

theorem condition_smul_closed (ha : rational_phase_space_point a) (k : ℤ) :
    rational_phase_space_point ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [lattice_map_smul_gaussian_sum_identities, ← h₂, smul_comm]⟩

theorem canonical_rep_formula (b : pair_of_fin_functions n m) :
    scale_lattice_point b = (m : ℝ)⁻¹ • cast_integer_to_real_pair (pair_nat_to_int_cast b) := by
  ext <;> simp [scale_lattice_point, cast_integer_to_real_pair, pair_nat_to_int_cast, div_eq_inv_mul]

theorem canonical_rep_times_m_is_embedding (b : pair_of_fin_functions n m) :
    ∃ l, (m : ℝ) • scale_lattice_point b = cast_integer_to_real_pair l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, embedding_of_zero_is_zero]⟩
  · exact ⟨pair_nat_to_int_cast b, by
      rw [canonical_rep_formula, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem canonical_rep_satisfies_condition (b : pair_of_fin_functions n m) :
    rational_phase_space_point (scale_lattice_point b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by
      rw [canonical_rep_formula]; simp [h, embedding_of_zero_is_zero]⟩
  · exact (canonical_rep_times_m_is_embedding b).elim fun l hl => ⟨m, l, h, hl⟩

theorem shift_decomposition_mod_m [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : pair_of_fin_functions n m, ∀ c, ∃ l', pair_nat_to_int_cast c + l = pair_nat_to_int_cast (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem periodic_sum_independent_of_shift [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : pair_of_fin_functions n m, φ (pair_nat_to_int_cast c + l) = ∑ c : pair_of_fin_functions n m, φ (pair_nat_to_int_cast c) := by
  obtain ⟨r, hr⟩ := shift_decomposition_mod_m (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : pair_of_fin_functions n m => φ (pair_nat_to_int_cast c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem algebraicity_of_product {a b : phase_space_pair n} (ha : rational_phase_space_point a)
    (hb : rational_phase_space_point b) (k : ℤ) :
    IsAlgebraic ℚ (complex_exponential_factor (k * symplectic_form_gaussian_sum_identities a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := bilinear_on_lattice_components l l'
  rw [← h₂, ← h₄, bilinear_smul_left, bilinear_smul_right] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * symplectic_form_gaussian_sum_identities a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have ring_int_embedding : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert algebraic_over_rationals (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem orthogonality_sum_vanishes [NeZero m] {c : pair_of_fin_functions n m} (hc : c ≠ 0) :
    ∑ b : pair_of_fin_functions n m,
      complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities (scale_lattice_point b) (cast_integer_to_real_pair (pair_nat_to_int_cast c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) (cast_integer_to_real_pair (pair_nat_to_int_cast c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by
        rw [bilinear_on_lattice_components]; simp [pair_nat_to_int_cast]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by
        rw [bilinear_on_lattice_components]; simp [pair_nat_to_int_cast]⟩
  have k := periodic_sum_independent_of_shift (m := m) (fun l =>
    complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities ((m : ℝ)⁻¹ • cast_integer_to_real_pair l) (cast_integer_to_real_pair (pair_nat_to_int_cast c))))
    (fun l l' => periodic_mod_two (-(l'.1 ⬝ᵥ (pair_nat_to_int_cast c).2 - l'.2 ⬝ᵥ (pair_nat_to_int_cast c).1)) (by
      rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, smul_add, Int.cast_natCast, inv_smul_smul₀ m0,
        bilinear_add_left_gaussian_sum_identities, bilinear_on_lattice_components]
      push_cast
      ring)) l
  simp only [lattice_map_additive_gaussian_sum_identities, smul_add, bilinear_add_left_gaussian_sum_identities, ofReal_add, mul_add, is_additive_to_multiplicative,
    ← Finset.sum_mul,
    ← canonical_rep_formula] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [bilinear_smul_left, x₁, complex_exponential_factor, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def twisted_translation_def (l : (n → ℤ) × (n → ℤ)) (F : phase_space_pair n → ℂ) : phase_space_pair n → ℂ :=
  complex_exponential_factor (l.1 ⬝ᵥ l.2 : ℤ) • gauss_kernel_twist 1 (cast_integer_to_real_pair l) F

theorem twisted_translation_cocycle (l l' : (n → ℤ) × (n → ℤ)) (F : phase_space_pair n → ℂ) :
    gauss_kernel_twist 1 (cast_integer_to_real_pair l) (twisted_translation_def l' F) = complex_exponential_factor
      (l.1 ⬝ᵥ l.2 : ℤ) • twisted_translation_def (l' + l) F := by
  rw [twisted_translation_def, twisted_translation_def, translation_smul_compat, gaussian_integral_composition,
    smul_smul, smul_smul, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, lattice_map_additive_gaussian_sum_identities, add_comm (cast_integer_to_real_pair l),
    bilinear_on_lattice_components]
  congr 1
  refine periodic_mod_two (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem theta_mod_shift_invariance (hm : Even m) (hl : ∀ l,
    gauss_kernel_twist 1 ((m : ℝ) • cast_integer_to_real_pair l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : twisted_translation_def (l + (m : ℤ) • l') F = twisted_translation_def l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [twisted_translation_def, ← hl l', gaussian_integral_composition, smul_smul, ← is_additive_to_multiplicative]
  rw [twisted_translation_def, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, Int.cast_natCast,
    bilinear_smul_left, bilinear_on_lattice_components]
  congr 1
  refine periodic_mod_two (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def twisted_sum_over_cosets (b : pair_of_fin_functions n m) (F : phase_space_pair n → ℂ) : phase_space_pair n → ℂ :=
  ∑ c : pair_of_fin_functions n m,
    complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities (scale_lattice_point b)
    (cast_integer_to_real_pair (pair_nat_to_int_cast c))) • twisted_translation_def (pair_nat_to_int_cast c) F

theorem sum_twisted_cosets_equals_cardinality [NeZero m] :
    ∑ b : pair_of_fin_functions n m, twisted_sum_over_cosets b F = (Fintype.card (pair_of_fin_functions n m) : ℂ) • F := by
  simp only [twisted_sum_over_cosets]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, orthogonality_sum_vanishes hc, zero_smul]) (by simp)]
  have : pair_nat_to_int_cast (0 : pair_of_fin_functions n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, twisted_translation_def, embedding_of_zero_is_zero, translation_by_zero_is_identity, symplectic_form_gaussian_sum_identities,
    complex_exp_zero]

theorem twisted_sum_is_scalar_times_transformed [NeZero m] (h : valid_kahler_potential Ω) (hm : Even m)
    (hF : oscillatory_integrand_class Ω 1 F)
    (hl : ∀ l, gauss_kernel_twist 1 ((m : ℝ) • cast_integer_to_real_pair l) F = F) (b : pair_of_fin_functions n m) :
    ∃ c : ℂ, twisted_sum_over_cosets b F = c • gauss_kernel_twist 1 (scale_lattice_point b) (gauss_sum_shifted Ω) := by
  have h₁ : oscillatory_integrand_class Ω 1 (twisted_sum_over_cosets b F) :=
    Finset.sum_induction _ _ (fun _ _ => oscillatory_integrand_class.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.gauss_kernel_twist h _).smul _).smul _
  obtain ⟨u, hu⟩ := canonical_rep_times_m_is_embedding b
  have h₂ : ∀ l, gauss_kernel_twist 1 (cast_integer_to_real_pair l) (twisted_sum_over_cosets b F) = complex_exponential_factor
    (l.1 ⬝ᵥ l.2 : ℤ) • complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities (scale_lattice_point b)
    (cast_integer_to_real_pair l)) • twisted_sum_over_cosets b F := by
    intro l
    rw [twisted_sum_over_cosets, translation_sum_compat, ← periodic_sum_independent_of_shift (fun c =>
      complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities (scale_lattice_point b) (cast_integer_to_real_pair c)) • twisted_translation_def c F)
        (fun c c' => by
      rw [theta_mod_shift_invariance hm hl]
      congr 1
      refine periodic_mod_two (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities, bilinear_smul_right,
        ← bilinear_smul_left, Int.cast_natCast, hu,
        bilinear_on_lattice_components]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [translation_smul_compat, twisted_translation_cocycle, smul_comm,
      smul_smul (complex_exponential_factor (2 * _)), ← is_additive_to_multiplicative, lattice_map_additive_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.theta_one_span_characterization (h₁.gauss_kernel_twist h (-scale_lattice_point b)) fun l => by
    have e := congrArg (gauss_kernel_twist 1 (-scale_lattice_point b)) (h₂ l)
    rw [gaussian_integral_composition, translation_smul_compat, translation_smul_compat,
      integer_power_neg_one, smul_comm, ← inv_smul_eq_iff₀ (complex_exp_never_zero _)] at e
    rw [← e, gaussian_integral_composition, add_comm, smul_smul,
      bilinear_antisymmetric (cast_integer_to_real_pair l), bilinear_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (complex_exp_never_zero _), ← is_additive_to_multiplicative]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← translation_smul_compat, ← hc, gaussian_integral_composition, bilinear_neg_left,
    bilinear_self_zero_gaussian_sum_identities, add_neg_cancel, translation_by_zero_is_identity]
  simp [complex_exp_zero]

end

theorem valid_kahler_potential.decompose_f_as_coset_sum (h : valid_kahler_potential Ω) (hm : Even m)
    (h0 : m ≠ 0) (hF : oscillatory_integrand_class Ω 1 F)
    (hl : ∀ l, gauss_kernel_twist 1 ((m : ℝ) • cast_integer_to_real_pair l) F = F) :
    ∃ c : pair_of_fin_functions n m → ℂ, F = ∑ b, c b • gauss_kernel_twist 1 (scale_lattice_point b)
      (gauss_sum_shifted Ω) := by
  have := NeZero.mk h0
  choose c hc using twisted_sum_is_scalar_times_transformed h hm hF hl
  have k : (Fintype.card (pair_of_fin_functions n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (pair_of_fin_functions n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, sum_twisted_cosets_equals_cardinality, inv_smul_smul₀ k]

theorem valid_kahler_potential.zero_mode_proportionality_iff (h : valid_kahler_potential Ω)
    (h' : valid_kahler_potential Ω') (h0 : m ≠ 0) (c : ℂ) :
    gauss_sum_eval_scaled m Ω 0 = c • gauss_sum_eval_scaled m Ω' 0 ↔
    ∀ l, gauss_sum_shifted Ω ((m : ℝ)⁻¹ • cast_integer_to_real_pair l) = c * gauss_sum_shifted Ω'
      ((m : ℝ)⁻¹ • cast_integer_to_real_pair l) := by
  have := NeZero.mk h0
  have e : ∀ W b, gauss_sum_eval_scaled m W 0 b = gauss_sum_shifted W (scale_lattice_point (n := n) b) :=
    fun W b => by simp [gauss_sum_eval_scaled, gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exp_zero]
  refine ⟨fun k l => ?_, fun k => funext fun b => by
    rw [Pi.smul_apply, e, e, canonical_rep_formula, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := shift_decomposition_mod_m (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.theta_shift_sign l') (scale_lattice_point r)
  have k₃ := congrFun (h'.theta_shift_sign l') (scale_lattice_point r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, smul_add, Int.cast_natCast,
    inv_smul_smul₀ (NeZero.ne _), ← canonical_rep_formula]
  simp only [gauss_kernel_twist, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (complex_exp_never_zero _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end multivariate_polynomial_homogeneous.gaussian_sum_identities

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex
section
open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : phase_space_pair n → ℂ} {m : ℕ}

noncomputable def generalized_twisted_sum (m : ℕ) (β : phase_space_pair n) (F : phase_space_pair n → ℂ) :
    phase_space_pair n → ℂ :=
  ∑ c : pair_of_fin_functions n m,
    complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities β (cast_integer_to_real_pair (pair_nat_to_int_cast c))) • twisted_translation_def
    (pair_nat_to_int_cast c) F

theorem twisted_term_mod_shift_invariance (hm : Even m) (hl : ∀ l,
    gauss_kernel_twist 1 ((m : ℝ) • cast_integer_to_real_pair l) F = F) {β : phase_space_pair n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = cast_integer_to_real_pair u) (c c' : (n → ℤ) × (n → ℤ)) :
    complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities β (cast_integer_to_real_pair (c + (m : ℤ) • c'))) • twisted_translation_def
      (c + (m : ℤ) • c') F =
      complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities β (cast_integer_to_real_pair c)) • twisted_translation_def c F := by
  rw [theta_mod_shift_invariance hm hl]
  congr 1
  refine periodic_mod_two (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities, bilinear_smul_right,
    ← bilinear_smul_left, Int.cast_natCast, hu,
    bilinear_on_lattice_components]
  push_cast
  ring

theorem generalized_twisted_sum_is_scalar [NeZero m] (h : valid_kahler_potential Ω) (hm : Even m)
    (hF : oscillatory_integrand_class Ω 1 F)
    (hl : ∀ l, gauss_kernel_twist 1 ((m : ℝ) • cast_integer_to_real_pair l) F = F) {β : phase_space_pair n} {u : (n →
      ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = cast_integer_to_real_pair u) :
      ∃ c : ℂ, generalized_twisted_sum m β F = c • gauss_kernel_twist 1 β (gauss_sum_shifted Ω) := by
  have h₁ : oscillatory_integrand_class Ω 1 (generalized_twisted_sum m β F) :=
    Finset.sum_induction _ _ (fun _ _ => oscillatory_integrand_class.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.gauss_kernel_twist h _).smul _).smul _
  have h₂ : ∀ l, gauss_kernel_twist 1 (cast_integer_to_real_pair l) (generalized_twisted_sum m β F) =
      complex_exponential_factor (l.1 ⬝ᵥ l.2 : ℤ) • complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities β (cast_integer_to_real_pair l)) • generalized_twisted_sum m β
        F := by
    intro l
    rw [generalized_twisted_sum, translation_sum_compat, ← periodic_sum_independent_of_shift (fun c =>
      complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities β (cast_integer_to_real_pair c)) • twisted_translation_def c F)
        (twisted_term_mod_shift_invariance hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [translation_smul_compat, twisted_translation_cocycle, smul_comm,
      smul_smul (complex_exponential_factor (2 * _)), ← is_additive_to_multiplicative, lattice_map_additive_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.theta_one_span_characterization (h₁.gauss_kernel_twist h (-β)) fun l => by
    have e := congrArg (gauss_kernel_twist 1 (-β)) (h₂ l)
    rw [gaussian_integral_composition, translation_smul_compat, translation_smul_compat,
      integer_power_neg_one, smul_comm, ← inv_smul_eq_iff₀ (complex_exp_never_zero _)] at e
    rw [← e, gaussian_integral_composition, add_comm, smul_smul,
      bilinear_antisymmetric (cast_integer_to_real_pair l), bilinear_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (complex_exp_never_zero _), ← is_additive_to_multiplicative]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← translation_smul_compat, ← hc, gaussian_integral_composition, bilinear_neg_left,
    bilinear_self_zero_gaussian_sum_identities, add_neg_cancel, translation_by_zero_is_identity]
  simp [complex_exp_zero]

omit [Fintype n] [DecidableEq n] in
theorem embedding_injective_gaussian_sum_identities_3 : Function.Injective (cast_integer_to_real_pair (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem coset_representative_unique_mod_shift {c c' : pair_of_fin_functions n m} {l : (n → ℤ) × (n →
    ℤ)} (e : pair_nat_to_int_cast c = pair_nat_to_int_cast c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end

end multivariate_polynomial_homogeneous.gaussian_sum_identities
