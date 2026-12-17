import Proofs.theta_transform_coefficients

namespace ring_automorphism_lifting.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

namespace approximation_hypotheses_valuation_definitions

theorem ex_add_periodic_function_fourier (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, exp_add]

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_never_zero_periodic_function_fourier (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem ex_two_mul_int_eq_one (k : ℤ) : ex k = (-1) ^ k := by rw [ex, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem ex_periodic_mod_two {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : ex s = ex t := by
  rw [h, ex_add_periodic_function_fourier, show (2 * k : ℂ) = (2 * k : ℤ) by push_cast; rfl, ex_two_mul_int_eq_one, _root_.zpow_mul]
  simp

theorem ex_rational_is_algebraic (r : ℚ) : IsAlgebraic ℚ (ex r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [ex, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num * (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ), ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : V n) (l l' : (n → ℤ) × (n → ℤ))

theorem sym_add_left_theta_exponential_symmetry : sym (a + b) c = sym a c + sym b c := by simp [sym]; ring
theorem sym_add_right_theta_exponential_symmetry : sym a (b + c) = sym a b + sym a c := by simp [sym]; ring
theorem sym_smul_left_theta_exponential_symmetry (t : ℝ) : sym (t • a) b = t * sym a b := by simp [sym]; ring
theorem sym_smul_right_theta_exponential_symmetry (t : ℝ) : sym a (t • b) = t * sym a b := by simp [sym]; ring
theorem sym_neg_left : sym (-a) b = -sym a b := by simp [sym]; ring
theorem sym_antisymmetric_theta_exponential_symmetry : sym a b = -sym b a := by simp [sym, dotProduct_comm]
theorem sym_self_zero_theta_exponential_symmetry : sym a a = 0 := by simp [sym, dotProduct_comm]

theorem sym_of_embed_pair_formula : sym (energy_vector l) (energy_vector l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [sym, energy_vector, dotProduct]

omit [Fintype n] in
theorem embed_additive_theta_exponential_symmetry : energy_vector (l + l') = energy_vector l + energy_vector l' := by ext <;> simp [energy_vector]

omit [Fintype n] in
theorem embed_int_smul (k : ℤ) : energy_vector (k • l) = (k : ℝ) • energy_vector l := by ext <;> simp [energy_vector]

omit [Fintype n] in
theorem zero_eq_zero_theta_exponential_symmetry : energy_vector (0 : (n → ℤ) × (n → ℤ)) = 0 := by ext <;> simp [energy_vector]

theorem one_zero_id (F : V n → ℂ) : alg_ev_map 1 0 F = F := by funext a; simp [alg_ev_map, sym, ex]

theorem smul_compat_theta_exponential_symmetry (z : ℂ) (F : V n → ℂ) : alg_ev_map 1 a (z • F) = z • alg_ev_map 1 a F := by
  funext a; simp [alg_ev_map]; ring

theorem sum_compat {ι : Type} (s : Finset ι) (F : ι → V n → ℂ) :
    alg_ev_map 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, alg_ev_map 1 a (F i) := by
  funext a; simp [alg_ev_map, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : V n}

theorem is_rat_theta_exponential_symmetry_2 (l : (n → ℤ) × (n → ℤ)) : IsRat (energy_vector l) := ⟨1, l, one_ne_zero, by simp⟩

theorem is_rat_add (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [embed_additive_theta_exponential_symmetry, embed_int_smul, embed_int_smul, ← h₂, ← h₄]
  push_cast
  module

theorem is_rat_int_smul (ha : IsRat a) (k : ℤ) : IsRat ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [embed_int_smul, ← h₂, smul_comm]⟩

def up (b : connected_decomposition_group_action n m) : (n → ℤ) × (n → ℤ) := (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

theorem eq_scaled_up (b : connected_decomposition_group_action n m) : scaled_base_point b = (m : ℝ)⁻¹ • energy_vector (up b) := by
  ext <;> simp [scaled_base_point, energy_vector, up, div_eq_inv_mul]

theorem m_smul_in_image (b : connected_decomposition_group_action n m) : ∃ l, (m : ℝ) • scaled_base_point b = energy_vector l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, zero_eq_zero_theta_exponential_symmetry]⟩
  · exact ⟨up b, by rw [eq_scaled_up, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem is_rat_theta_exponential_symmetry_3 (b : connected_decomposition_group_action n m) : IsRat (scaled_base_point b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by rw [eq_scaled_up]; simp [h, zero_eq_zero_theta_exponential_symmetry]⟩
  · exact (m_smul_in_image b).elim fun l hl => ⟨m, l, h, hl⟩

theorem lift_to_residue_field [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : connected_decomposition_group_action n m, ∀ c, ∃ l', up c + l = up (c + r) + (m : ℤ) • l' := by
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

theorem sum_range_if_reindex [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : connected_decomposition_group_action n m, φ (up c + l) = ∑ c : connected_decomposition_group_action n m, φ (up c) := by
  obtain ⟨r, hr⟩ := lift_to_residue_field (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : connected_decomposition_group_action n m => φ (up c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem ex_sym_is_algebraic {a b : V n} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsAlgebraic ℚ (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := sym_of_embed_pair_formula l l'
  rw [← h₂, ← h₄, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have ring_int_embedding : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert ex_rational_is_algebraic (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem greedy_orthogonal_outside [NeZero m] {c : connected_decomposition_group_action n m} (hc : c ≠ 0) :
    ∑ b : connected_decomposition_group_action n m, ex (-2 * sym (scaled_base_point b) (energy_vector (up c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      sym (energy_vector l) (energy_vector (up c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by rw [sym_of_embed_pair_formula]; simp [up]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by rw [sym_of_embed_pair_formula]; simp [up]⟩
  have k := sum_range_if_reindex (m := m) (fun l => ex (-2 * sym ((m : ℝ)⁻¹ • energy_vector l) (energy_vector (up c))))
    (fun l l' => ex_periodic_mod_two (-(l'.1 ⬝ᵥ (up c).2 - l'.2 ⬝ᵥ (up c).1)) (by
      rw [embed_additive_theta_exponential_symmetry, embed_int_smul, smul_add, Int.cast_natCast, inv_smul_smul₀ m0, sym_add_left_theta_exponential_symmetry, sym_of_embed_pair_formula]
      push_cast
      ring)) l
  simp only [embed_additive_theta_exponential_symmetry, smul_add, sym_add_left_theta_exponential_symmetry, ofReal_add, mul_add, ex_add_periodic_function_fourier, ← Finset.sum_mul,
    ← eq_scaled_up] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [sym_smul_left_theta_exponential_symmetry, x₁, ex, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def S (l : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) : V n → ℂ :=
  ex (l.1 ⬝ᵥ l.2 : ℤ) • alg_ev_map 1 (energy_vector l) F

theorem theta_shift_lattice_action (l l' : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) :
    alg_ev_map 1 (energy_vector l) (S l' F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • S (l' + l) F := by
  rw [S, S, smul_compat_theta_exponential_symmetry, gaussian_shift_composition, smul_smul, smul_smul, ← ex_add_periodic_function_fourier, ← ex_add_periodic_function_fourier, embed_additive_theta_exponential_symmetry, add_comm (energy_vector l),
    sym_of_embed_pair_formula]
  congr 1
  refine ex_periodic_mod_two (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem theta_periodic_mod_even_m (hm : Even m) (hl : ∀ l, alg_ev_map 1 ((m : ℝ) • energy_vector l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : S (l + (m : ℤ) • l') F = S l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [S, ← hl l', gaussian_shift_composition, smul_smul, ← ex_add_periodic_function_fourier]
  rw [S, embed_additive_theta_exponential_symmetry, embed_int_smul, Int.cast_natCast, sym_smul_left_theta_exponential_symmetry, sym_of_embed_pair_formula]
  congr 1
  refine ex_periodic_mod_two (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def P (b : connected_decomposition_group_action n m) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : connected_decomposition_group_action n m, ex (-2 * sym (scaled_base_point b) (energy_vector (up c))) • S (up c) F

theorem theta_projection_sum_identity [NeZero m] : ∑ b : connected_decomposition_group_action n m, P b F = (Fintype.card (connected_decomposition_group_action n m) : ℂ) • F := by
  simp only [P]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, greedy_orthogonal_outside hc, zero_smul]) (by simp)]
  have : up (0 : connected_decomposition_group_action n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, S, zero_eq_zero_theta_exponential_symmetry, one_zero_id, sym, ex_zero]

theorem theta_projection_eigenvalue [NeZero m] (h : symmetric_positive_definite_imaginary Ω) (hm : Even m) (hF : structure_differentiable_at_zero Ω 1 F)
    (hl : ∀ l, alg_ev_map 1 ((m : ℝ) • energy_vector l) F = F) (b : connected_decomposition_group_action n m) :
    ∃ c : ℂ, P b F = c • alg_ev_map 1 (scaled_base_point b) (gaussian_lattice_product Ω) := by
  have h₁ : structure_differentiable_at_zero Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => structure_differentiable_at_zero.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.alg_ev_map h _).smul _).smul _
  obtain ⟨u, hu⟩ := m_smul_in_image b
  have h₂ : ∀ l, alg_ev_map 1 (energy_vector l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (scaled_base_point b) (energy_vector l)) • P b F := by
    intro l
    rw [P, sum_compat, ← sum_range_if_reindex (fun c => ex (-2 * sym (scaled_base_point b) (energy_vector c)) • S c F) (fun c c' => by
      rw [theta_periodic_mod_even_m hm hl]
      congr 1
      refine ex_periodic_mod_two (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [embed_additive_theta_exponential_symmetry, embed_int_smul, sym_add_right_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, ← sym_smul_left_theta_exponential_symmetry, Int.cast_natCast, hu,
        sym_of_embed_pair_formula]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_compat_theta_exponential_symmetry, theta_shift_lattice_action, smul_comm, smul_smul (ex (2 * _)), ← ex_add_periodic_function_fourier, embed_additive_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.unique_2 (h₁.alg_ev_map h (-scaled_base_point b)) fun l => by
    have e := congrArg (alg_ev_map 1 (-scaled_base_point b)) (h₂ l)
    rw [gaussian_shift_composition, smul_compat_theta_exponential_symmetry, smul_compat_theta_exponential_symmetry, ex_two_mul_int_eq_one, smul_comm, ← inv_smul_eq_iff₀ (ex_never_zero_periodic_function_fourier _)] at e
    rw [← e, gaussian_shift_composition, add_comm, smul_smul, sym_antisymmetric_theta_exponential_symmetry (energy_vector l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_never_zero_periodic_function_fourier _), ← ex_add_periodic_function_fourier]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← smul_compat_theta_exponential_symmetry, ← hc, gaussian_shift_composition, sym_neg_left, sym_self_zero_theta_exponential_symmetry, add_neg_cancel, one_zero_id]
  simp [ex_zero]

section
variable (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
  (hM : ∀ a, affine_transform Ω' (T a) = M *ᵥ affine_transform Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)

include h h' hM hs in
theorem transformed_theta_is_modular : structure_differentiable_at_zero Ω 1 fun a => gaussian_lattice_product Ω' (T a) := by
  simpa using structure_differentiable_at_zero.finset_prod_x h (α := Unit) (k := 1) (l := fun _ => 1) (fun _ => h') (fun _ => h'.gaussians_is_gaussian)
    (fun _ => T) (fun _ => M) (fun _ => hM) (by simpa using hs)

include h' hs in
theorem transformed_theta_nonzero : (fun a => gaussian_lattice_product Ω' (T a)) ≠ 0 := fun e => h'.nonzero_complex_exponential_fundamentals (funext fun y => by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.1 this y
  exact congrFun e a)

include h' hs in
theorem theta_transform_phase_under_lattice_shift {u : V n} {l l' : (n → ℤ) × (n → ℤ)} (e : T u = energy_vector l + (2 : ℝ) • energy_vector l') :
    (alg_ev_map 1 u fun a => gaussian_lattice_product Ω' (T a)) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • fun a => gaussian_lattice_product Ω' (T a) := by
  funext a
  have k := congrFun (h'.gaussian_shift_on_base (l + (2 : ℤ) • l')) (T a)
  rw [embed_additive_theta_exponential_symmetry, embed_int_smul, Int.cast_ofNat, ← e, alg_ev_map, hs, ← map_add, ← ex_two_mul_int_eq_one,
    ex_periodic_mod_two (s := ((l + (2 : ℤ) • l').1 ⬝ᵥ _ : ℤ)) (t := (l.1 ⬝ᵥ l.2 : ℤ))
      (l.1 ⬝ᵥ l'.2 + l'.1 ⬝ᵥ l.2 + 2 * (l'.1 ⬝ᵥ l'.2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
        Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring), ex_two_mul_int_eq_one] at k
  exact k

end

end approximation_hypotheses_valuation_definitions

open approximation_hypotheses_valuation_definitions

theorem symmetric_positive_definite_imaginary.matrix_image (h : symmetric_positive_definite_imaginary Ω) (hm : Even m) (h0 : m ≠ 0) (hF : structure_differentiable_at_zero Ω 1 F)
    (hl : ∀ l, alg_ev_map 1 ((m : ℝ) • energy_vector l) F = F) :
    ∃ c : connected_decomposition_group_action n m → ℂ, F = ∑ b, c b • alg_ev_map 1 (scaled_base_point b) (gaussian_lattice_product Ω) := by
  have := NeZero.mk h0
  choose c hc using theta_projection_eigenvalue h hm hF hl
  have k : (Fintype.card (connected_decomposition_group_action n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (connected_decomposition_group_action n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, theta_projection_sum_identity, inv_smul_smul₀ k]

theorem symmetric_positive_definite_imaginary.theta_algebraicity_transfer (h : symmetric_positive_definite_imaginary Ω) (h0 : m ≠ 0) (hF : structure_differentiable_at_zero Ω 1 F) (hn : F ≠ 0)
    (hl : ∀ l, alg_ev_map 1 ((m : ℝ) • energy_vector l) F = F) (ha : algebraic_valued_on_rationals F) : algebraic_valued_on_rationals (gaussian_lattice_product Ω) := by
  have := NeZero.mk (mul_ne_zero two_ne_zero h0)
  have k : (Fintype.card (connected_decomposition_group_action n (2 * m)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((theta_projection_sum_identity (m := 2 * m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c, hc⟩ := theta_projection_eigenvalue h (even_two_mul m) hF (fun l => by
    convert hl ((2 : ℤ) • l) using 2
    rw [embed_int_smul, smul_smul, mul_comm]
    simp) b
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  obtain ⟨d, hd⟩ := ha
  refine ⟨d / c, fun a r => ?_⟩
  have r₁ : IsRat (a - scaled_base_point b) := by
    simpa [sub_eq_add_neg] using is_rat_add r (is_rat_int_smul (is_rat_theta_exponential_symmetry_3 b) (-1))
  choose x x₁ x₂ using fun l : connected_decomposition_group_action n (2 * m) => hd _ (is_rat_add r₁ (is_rat_theta_exponential_symmetry_2 (up l)))
  have e := congrFun hc (a - scaled_base_point b)
  simp only [P, S, alg_ev_map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x₂, sub_add_cancel] at e
  refine ⟨(∑ l : connected_decomposition_group_action n (2 * m), ex (-2 * sym (scaled_base_point b) (energy_vector (up l))) * (ex ((up l).1 ⬝ᵥ (up l).2 : ℤ) *
    (ex ((1 : ℝ) * sym (energy_vector (up l)) (a - scaled_base_point b)) * x l))) / ex ((1 : ℝ) * sym (scaled_base_point b) (a - scaled_base_point b)), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine IsAlgebraic.mul (Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      fun l _ => IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (x₁ l)))) (IsAlgebraic.inv ?_)
    · simpa using ex_sym_is_algebraic (is_rat_theta_exponential_symmetry_3 b) (is_rat_theta_exponential_symmetry_2 _) (-2)
    · simpa only [Rat.cast_intCast] using ex_rational_is_algebraic ((up l).1 ⬝ᵥ (up l).2 : ℤ)
    · simpa using ex_sym_is_algebraic (is_rat_theta_exponential_symmetry_2 _) r₁ 1
    · simpa using ex_sym_is_algebraic (is_rat_theta_exponential_symmetry_3 b) r₁ 1
  · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c0 (ex_never_zero_periodic_function_fourier _)), mul_comm, mul_assoc, ← e,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem symmetric_positive_definite_imaginary.theta_algebraicity_invariance_under_transform (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, affine_transform Ω' (T a) = M *ᵥ affine_transform Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ a, IsRat a → IsRat (T a)) (ha : algebraic_valued_on_rationals (gaussian_lattice_product Ω')) : algebraic_valued_on_rationals (gaussian_lattice_product Ω) := by
  obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := ℤ) (M := (n → ℤ) × (n → ℤ))
  choose D u D₀ hD using fun l => hT _ (is_rat_theta_exponential_symmetry_2 l)
  have key : ∀ l, ∃ l', ((∏ i ∈ s, D i : ℕ) : ℝ) • T (energy_vector l) = energy_vector l' := fun l => by
    have : l ∈ Submodule.span ℤ (s : Set _) := hs' ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D hx
      exact ⟨(k : ℤ) • u x, by rw [hk, embed_int_smul, ← hD, smul_smul, mul_comm]; simp⟩
    | zero => exact ⟨0, by simp [zero_eq_zero_theta_exponential_symmetry]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [embed_additive_theta_exponential_symmetry, embed_additive_theta_exponential_symmetry, map_add, smul_add, hx, hy]⟩
    | smul k x _ hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨k • x', by rw [embed_int_smul, embed_int_smul, map_smul, smul_comm, hx]⟩
  refine h.theta_algebraicity_transfer (m := 2 * ∏ i ∈ s, D i)
    (mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D₀ i)) (transformed_theta_is_modular h h' T M hM hs)
    (transformed_theta_nonzero h' T hs) (fun l => ?_) (ha.imp fun c hc a r => hc _ (hT a r))
  obtain ⟨l', e⟩ := key l
  rw [theta_transform_phase_under_lattice_shift h' T hs (l := 0) (l' := l') (by
    rw [zero_eq_zero_theta_exponential_symmetry, zero_add, ← e, map_smul, smul_smul, Nat.cast_mul, Nat.cast_ofNat])]
  simp

theorem symmetric_positive_definite_imaginary.val_add_lattice (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, affine_transform Ω' (T a) = M *ᵥ affine_transform Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ l, ∃ l', T (energy_vector l) = energy_vector l + (2 : ℝ) • energy_vector l') :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ a, gaussian_lattice_product Ω' (T a) = c * gaussian_lattice_product Ω a) ∧ ∀ m : ℕ,
      (∀ l, ∃ l', T (energy_vector l) = energy_vector l + (2 * m ^ 2 : ℝ) • energy_vector l') →
        ∀ a, one_point_coords m Ω' (T a) = c • one_point_coords m Ω a := by
  obtain ⟨c, hc⟩ := h.unique_2 (transformed_theta_is_modular h h' T M hM hs) fun l => (hT l).elim fun _ => theta_transform_phase_under_lattice_shift h' T hs
  have k : ∀ a, gaussian_lattice_product Ω' (T a) = c * gaussian_lattice_product Ω a := congrFun hc
  refine ⟨c, fun e => transformed_theta_nonzero h' T hs (by rw [hc, e, zero_smul]), k, fun m hm a => funext fun b => ?_⟩
  obtain ⟨l, hl⟩ := hm (up b)
  obtain ⟨u, hu⟩ := m_smul_in_image b
  have e₁ : T (scaled_base_point b) = scaled_base_point b + (2 * m : ℝ) • energy_vector l := by
    rw [eq_scaled_up, map_smul, hl, smul_add, smul_smul]
    congr 2
    by_cases h : (m : ℝ) = 0
    · simp [h]
    · field_simp
  have e₂ := congrFun (h'.gaussian_shift_on_base ((2 * m : ℤ) • l)) (T ((m : ℝ) • a) + scaled_base_point b)
  rw [← ex_two_mul_int_eq_one, ex_periodic_mod_two (t := 0) (2 * m ^ 2 * (l.1 ⬝ᵥ l.2)) (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring), ex_zero, one_smul, embed_int_smul, alg_ev_map] at e₂
  push_cast at e₂
  have e₃ := k ((m : ℝ) • a + scaled_base_point b)
  have e₄ := hs (scaled_base_point b) ((m : ℝ) • a)
  rw [map_add, e₁, ← add_assoc] at e₃
  rw [e₁, sym_add_left_theta_exponential_symmetry] at e₄
  rw [Pi.smul_apply, one_point_coords, one_point_coords, alg_ev_map, alg_ev_map, smul_eq_mul, ← map_smul, ← e₂, e₃, ← mul_assoc, ← ex_add_periodic_function_fourier,
    mul_left_comm]
  congr 2
  refine ex_periodic_mod_two (l.1 ⬝ᵥ u.2 - l.2 ⬝ᵥ u.1) ?_
  rw [← e₄, sym_add_right_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry _ (scaled_base_point b), mul_assoc 2, ← sym_smul_right_theta_exponential_symmetry, hu, sym_of_embed_pair_formula]
  push_cast
  ring

omit [DecidableEq n] in
theorem algebraic_valued_on_rationals.one_point_coords (ha : algebraic_valued_on_rationals (gaussian_lattice_product Ω)) : ∃ c : ℂ, ∀ (m : ℕ) a, IsRat a → ∀ b,
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ one_point_coords m Ω a b = c * x := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun m a r b => ?_⟩
  have r₁ : IsRat ((m : ℝ) • a) := by simpa using is_rat_int_smul r m
  obtain ⟨x, x₁, x₂⟩ := hc _ (is_rat_add r₁ (is_rat_theta_exponential_symmetry_3 b))
  refine ⟨_, (ex_sym_is_algebraic (is_rat_theta_exponential_symmetry_3 b) r₁ 1).mul x₁, ?_⟩
  rw [K.one_point_coords, alg_ev_map, x₂, mul_left_comm]
  simp

theorem symmetric_positive_definite_imaginary.theta_higher_form_proportionality_equivalence (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') (h0 : m ≠ 0) (c : ℂ) : one_point_coords m Ω 0 = c • one_point_coords m Ω' 0 ↔
    ∀ l, gaussian_lattice_product Ω ((m : ℝ)⁻¹ • energy_vector l) = c * gaussian_lattice_product Ω' ((m : ℝ)⁻¹ • energy_vector l) := by
  have := NeZero.mk h0
  have e : ∀ W b, one_point_coords m W 0 b = gaussian_lattice_product W (scaled_base_point (n := n) b) := fun W b => by simp [one_point_coords, alg_ev_map, sym, ex_zero]
  refine ⟨fun k l => ?_, fun k => funext fun b => by rw [Pi.smul_apply, e, e, eq_scaled_up, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := lift_to_residue_field (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show up (0 : connected_decomposition_group_action n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.gaussian_shift_on_base l') (scaled_base_point r)
  have k₃ := congrFun (h'.gaussian_shift_on_base l') (scaled_base_point r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, embed_additive_theta_exponential_symmetry, embed_int_smul, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← eq_scaled_up]
  simp only [alg_ev_map, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (ex_never_zero_periodic_function_fourier _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end ring_automorphism_lifting.K
