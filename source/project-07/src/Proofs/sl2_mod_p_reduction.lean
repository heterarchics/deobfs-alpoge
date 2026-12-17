module
public import Proofs.elliptic_invariants_lattice
public import Proofs.kernel_cardinality_bound
public import Proofs.discriminant_nonzero

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Reduction

variable {p : ℕ} [Fact p.Prime]

private lemma sl2z_reduction_preserves_multiplication (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  exact Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))

private lemma sl2z_reduction_preserves_identity : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by simp

private lemma sl2z_reduction_preserves_inverse (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← sl2z_reduction_preserves_multiplication, inv_mul_cancel, sl2z_reduction_preserves_identity]

private lemma sl2_int_matrix_det_one_mod_p (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← sl2z_reduction_preserves_multiplication, mul_inv_cancel, sl2z_reduction_preserves_identity]

private lemma sl2_int_matrix_injective_mod_p (g : SL(2, ℤ)) {x y : Fin 2 → ZMod p}
    (h : g.1.map ((↑) : ℤ → ZMod p) *ᵥ x = g.1.map ((↑) : ℤ → ZMod p) *ᵥ y) : x = y := by
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, sl2z_reduction_preserves_inverse, one_mulVec] using this

private lemma sl2_int_matrix_preserves_nonzero_mod_p (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 :=
  fun h0 => boolean_component_weight (sl2_int_matrix_injective_mod_p g (h0.trans (mulVec_zero _).symm))

private lemma conjugation_matrix_action_mod_p (h₀ T : SL(2, ℤ)) (w : Fin 2 → ZMod p) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w =
      h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ
        (T.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w)) := by
  simp only [sl2z_reduction_preserves_multiplication, mulVec_mulVec, Matrix.mul_assoc]

private lemma conjugation_preserves_no_eigenvalue_pm_one (h₀ T : SL(2, ℤ))
    (hT : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u)
    {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ w ∧
      (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ -w := by
  have hu := sl2_int_matrix_preserves_nonzero_mod_p h₀⁻¹ hw
  have hw' : w = h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w) := by
    rw [mulVec_mulVec, sl2_int_matrix_det_one_mod_p, one_mulVec]
  rw [conjugation_matrix_action_mod_p]
  refine ⟨fun h => (hT _ hu).1 (sl2_int_matrix_injective_mod_p h₀ (h.trans hw')), fun h => (hT _ hu).2 ?_⟩
  exact sl2_int_matrix_injective_mod_p h₀ (h.trans (by rw [mulVec_neg, ← hw']))

private lemma nat_cast_ne_zero_mod_p_valuation_height_bounds_5 {n : ℕ} (quadratic_form_real_part_nonnegativity : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd quadratic_form_real_part_nonnegativity h) (by omega)

end Reduction

section Algebra

private lemma cube_root_factor_identity {a b : ℂ} (hab : a ≠ b) (h : b ^ 3 = a ^ 3) :
    a ^ 2 + a * b + b ^ 2 = 0 := by
  have : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)

private lemma cube_roots_exactly_three {a b c y : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : b ^ 3 = a ^ 3) (hc : c ^ 3 = a ^ 3) (hy : y ^ 3 = a ^ 3) : y = a ∨ y = b ∨ y = c := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have h1 := cube_root_factor_identity hab hb
  have h2 := cube_root_factor_identity hac hc
  have h3 := cube_root_factor_identity (Ne.symm kernel_nonzero.1) hy
  have e1 : (b - c) * (a + b + c) = 0 := by linear_combination h1 - h2
  have e2 : (b - y) * (a + b + y) = 0 := by linear_combination h1 - h3
  have s1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hbc)
  have s2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm kernel_nonzero.2.1))
  exact kernel_nonzero.2.2 (by linear_combination s2 - s1)

private lemma square_roots_exactly_two {a b y : ℂ} (hab : a ≠ b) (hb : b ^ 2 = a ^ 2) (hy : y ^ 2 = a ^ 2) :
    y = a ∨ y = b := by
  have s1 := (mul_eq_zero.1 (show (a - b) * (a + b) = 0 by linear_combination -hb)).resolve_left
    (sub_ne_zero.2 hab)
  rcases mul_eq_zero.1 (show (y - a) * (y + a) = 0 by linear_combination hy) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h - s1)

private lemma cancel_fraction_eq {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (h : c * x / d = c * y / d) :
    x = y :=
  mul_left_cancel₀ hc ((div_left_inj' hd).1 h)

end Algebra

section Elliptic

private noncomputable def density_x : ℍ :=
  mk ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) (by
    have : ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2).im = √3 / 2 := by simp
    rw [this]; positivity)

private lemma omega_satisfies_quadratic : (density_x : ℂ) ^ 2 = -1 - density_x := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 = -1 - (-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs

private lemma omega_not_real {z : ℂ} (hz : z.im = 0) : (density_x : ℂ) ≠ z := by
  intro h
  have := density_x.im_pos
  rw [← UpperHalfPlane.coe_im, h, hz] at this
  exact lt_irrefl _ this

private def sl2_order_three_element : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

private lemma order_three_element_fixes_omega : sl2_order_three_element • density_x = density_x := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have kernel_nonzero : (density_x : ℂ) + 1 ≠ 0 := by
    intro h
    exact omega_not_real (z := -1) (by simp) (by linear_combination h)
  simp [sl2_order_three_element]
  field_simp
  linear_combination -omega_satisfies_quadratic

private lemma lattice_closed_under_alpha {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {l : ℂ} (hl : l ∈ L.lattice) : α * l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

private lemma lattice_mult_eq_zero {L : PeriodPair} {α β : ℂ} (n : ℕ) (hαβ : α * β = 1)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) (hβ : ∀ l ∈ L.lattice, β * l ∈ L.lattice)
    (hn : α ^ n ≠ 1) : L.G n = 0 := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l; rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l; rw [← mul_assoc, hαβ, one_mul]) }
  have hG : L.G n = (α ^ n)⁻¹ * L.G n := by
    unfold PeriodPair.G
    rw [← tsum_mul_left]
    conv_lhs => rw [← e.tsum_eq]
    refine tsum_congr fun l => ?_
    change ((α * l) ^ n)⁻¹ = _
    rw [mul_pow, mul_inv]
  have h1 : 1 - (α ^ n)⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hn (inv_eq_one.1 h.symm)
  exact (mul_eq_zero.1 (show (1 - (α ^ n)⁻¹) * L.G n = 0 by linear_combination hG)).resolve_left h1

private lemma j_invariant_zero_at_special_point : eisenstein_g2_scaled density_x = 0 := by
  have m1 : (1 : ℂ) ∈ (period_pair_from_tau density_x).lattice := (period_pair_from_tau density_x).ω₁_mem_lattice
  have double_poly_map : (density_x : ℂ) ∈ (period_pair_from_tau density_x).lattice := (period_pair_from_tau density_x).ω₂_mem_lattice
  have h_cubic_identity : (density_x : ℂ) ^ 3 = 1 := by linear_combination ((density_x : ℂ) - 1) * omega_satisfies_quadratic
  have a1 : (density_x : ℂ) * (period_pair_from_tau density_x).ω₁ ∈ (period_pair_from_tau density_x).lattice := by
    change (density_x : ℂ) * 1 ∈ _; rw [mul_one]; exact double_poly_map
  have a2 : (density_x : ℂ) * (period_pair_from_tau density_x).ω₂ ∈ (period_pair_from_tau density_x).lattice := by
    change (density_x : ℂ) * density_x ∈ _; rw [← sq, omega_satisfies_quadratic]; exact sub_mem (neg_mem m1) double_poly_map
  have exponential_size_bound : (-1 - density_x : ℂ) * (period_pair_from_tau density_x).ω₁ ∈ (period_pair_from_tau density_x).lattice := by
    change (-1 - density_x : ℂ) * 1 ∈ _; rw [mul_one]; exact sub_mem (neg_mem m1) double_poly_map
  have product_le_exponential : (-1 - density_x : ℂ) * (period_pair_from_tau density_x).ω₂ ∈ (period_pair_from_tau density_x).lattice := by
    change (-1 - density_x : ℂ) * density_x ∈ _
    rw [show (-1 - density_x : ℂ) * density_x = 1 by linear_combination -omega_satisfies_quadratic]; exact m1
  have h4 : (density_x : ℂ) ^ 4 ≠ 1 := by
    rw [show (density_x : ℂ) ^ 4 = density_x by linear_combination (density_x : ℂ) * h_cubic_identity]
    exact omega_not_real (by simp)
  have hG := lattice_mult_eq_zero 4 (by linear_combination -omega_satisfies_quadratic)
    (fun l hl => lattice_closed_under_alpha a1 a2 hl) (fun l hl => lattice_closed_under_alpha exponential_size_bound product_le_exponential hl) h4
  simp [eisenstein_g2_scaled, PeriodPair.g₂, hG]

private lemma opaque_fn_zero_at_imaginary_unit : eisenstein_g3_scaled I = 0 := by
  have m1 : (1 : ℂ) ∈ (period_pair_from_tau I).lattice := (period_pair_from_tau I).ω₁_mem_lattice
  have double_poly_map : Complex.I ∈ (period_pair_from_tau I).lattice := (period_pair_from_tau I).ω₂_mem_lattice
  have a1 : Complex.I * (period_pair_from_tau I).ω₁ ∈ (period_pair_from_tau I).lattice := by
    change Complex.I * 1 ∈ _; rw [mul_one]; exact double_poly_map
  have a2 : Complex.I * (period_pair_from_tau I).ω₂ ∈ (period_pair_from_tau I).lattice := by
    change Complex.I * Complex.I ∈ _; rw [Complex.I_mul_I]; exact neg_mem m1
  have exponential_size_bound : -Complex.I * (period_pair_from_tau I).ω₁ ∈ (period_pair_from_tau I).lattice := by
    change -Complex.I * 1 ∈ _; rw [mul_one]; exact neg_mem double_poly_map
  have product_le_exponential : -Complex.I * (period_pair_from_tau I).ω₂ ∈ (period_pair_from_tau I).lattice := by
    change -Complex.I * Complex.I ∈ _; rw [neg_mul, Complex.I_mul_I, neg_neg]; exact m1
  have reduction_coordinate_height_dichotomy : Complex.I ^ 6 ≠ 1 := by
    rw [show Complex.I ^ 6 = -1 by rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num]
    norm_num
  have hG := lattice_mult_eq_zero 6 (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    (fun l hl => lattice_closed_under_alpha a1 a2 hl) (fun l hl => lattice_closed_under_alpha exponential_size_bound product_le_exponential hl) reduction_coordinate_height_dichotomy
  simp [eisenstein_g3_scaled, PeriodPair.g₃, hG]

private lemma j_zero_implies_opaque_zero {τ : ℍ} (h4 : eisenstein_g2_scaled τ = 0) : j_invariant_ratio τ = 0 := by
  simp [j_invariant_ratio, h4]

private lemma j_equals_1728_when_opaque_zero_and_disc_nonzero {τ : ℍ} (hΔ : discriminant_j_invariant τ ≠ 0) (reduction_coordinate_height_dichotomy : eisenstein_g3_scaled τ = 0) :
    j_invariant_ratio τ = 1728 := by
  have hD : discriminant_j_invariant τ = eisenstein_g2_scaled τ ^ 3 / 1728 := by simp [discriminant_j_invariant, reduction_coordinate_height_dichotomy]
  have h4 : eisenstein_g2_scaled τ ^ 3 ≠ 0 := fun h => hΔ (by rw [hD, h, zero_div])
  have h_a4_ne_zero : eisenstein_g2_scaled τ ≠ 0 := fun h => h4 (by rw [h]; ring)
  rw [j_invariant_ratio, hD]
  field_simp

private lemma S_fixes_I : ModularGroup.S • I = I := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  simp [Complex.inv_I]

end Elliptic

section Fixed

variable {p : ℕ} [Fact p.Prime]

private lemma T_matrix_mod_p_action_on_vector (u : Fin 2 → ZMod p) :
    sl2_order_three_element.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0 + u 1] := by
  ext i; fin_cases i <;> simp [sl2_order_three_element, mulVec, dotProduct, Fin.sum_univ_two]

private lemma S_mod_p_action_on_vector (u : Fin 2 → ZMod p) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0] := by
  ext i; fin_cases i <;> simp [ModularGroup.S, mulVec, dotProduct, Fin.sum_univ_two]

private lemma zmod_pair_zero {u : Fin 2 → ZMod p} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma T_mod_p_no_eigenvector_for_p_ge_5 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    sl2_order_three_element.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ sl2_order_three_element.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast nat_cast_ne_zero_mod_p_valuation_height_bounds_5 (n := 3) (by norm_num) (by omega)
  rw [T_matrix_mod_p_action_on_vector]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 + u 1 = u 1 := congrFun h 1
    have hu0 : u 0 = 0 := by linear_combination h1
    exact zmod_pair_zero hu0 (by linear_combination -h0 - hu0)
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 + u 1 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination 2 * h0 + h1)).resolve_left h3
    exact zmod_pair_zero hu0 (by linear_combination -h0 + hu0)

private lemma T_squared_mod_p_no_eigenvector (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (sl2_order_three_element * sl2_order_three_element).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      (sl2_order_three_element * sl2_order_three_element).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast nat_cast_ne_zero_mod_p_valuation_height_bounds_5 (n := 3) (by norm_num) (by omega)
  rw [sl2z_reduction_preserves_multiplication, ← mulVec_mulVec, T_matrix_mod_p_action_on_vector, T_matrix_mod_p_action_on_vector]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -(u 0 + u 1) = u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination -h0 + h1)).resolve_left h3
    exact zmod_pair_zero hu0 (by linear_combination -h1 + hu0)
  · have h0 : -(u 0 + u 1) = -u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = -u 1 := congrFun h 1
    have hu1 : u 1 = 0 := by linear_combination -h0
    exact zmod_pair_zero (by linear_combination h1 - hu1) hu1

private lemma S_mod_p_no_eigenvector_for_p_ge_5 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast nat_cast_ne_zero_mod_p_valuation_height_bounds_5 (n := 2) (by norm_num) (by omega)
  rw [S_mod_p_action_on_vector]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 = u 1 := congrFun h 1
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.1 (show 2 * u 1 = 0 by linear_combination -h0 - h1)).resolve_left h2
    exact zmod_pair_zero (by linear_combination h1 + hu1) hu1
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 2 * u 0 = 0 by linear_combination h0 + h1)).resolve_left h2
    exact zmod_pair_zero hu0 (by linear_combination h1 - hu0)

private lemma conjugated_stabilizer {h₀ T : SL(2, ℤ)} {σ τ : ℍ} (hh : h₀ • σ = τ) (hT : T • σ = σ) :
    (h₀ * T * h₀⁻¹) • τ = τ := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm, hT, hh]

private lemma lift_mod_p_to_stabilizer (hp : 1000 ≤ p) (τ : ℍ) (g : SL(2, ℤ))
    (upper_endpoint_nnreal : Finset SL(2, ℤ)) (hcard : upper_endpoint_nnreal.card ≤ 3) (hfix : ∀ R ∈ upper_endpoint_nnreal, R • τ = τ)
    (boolean_component_weight : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∃ R ∈ upper_endpoint_nnreal,
      g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ∨
        g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = -(R.1.map ((↑) : ℤ → ZMod p) *ᵥ v)) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  set S := upper_endpoint_nnreal.image fun R : SL(2, ℤ) => R.1.map ((↑) : ℤ → ZMod p) with hS
  have hSc : S.card ≤ 3 := Finset.card_image_le.trans hcard
  have hc : 2 * S.card * p + ({0} : Finset (Fin 2 → ZMod p)).card < p ^ 2 := by
    rw [Finset.card_singleton]
    have := Nat.mul_le_mul_right p hSc
    nlinarith
  obtain ⟨M, hM, h_vec_mul_zero_2⟩ := matrix_agreement_on_large_set _ S _ hc fun v cons_le_sum_pairs => by
    obtain ⟨R, hR, h⟩ := boolean_component_weight v (by simpa using cons_le_sum_pairs)
    exact ⟨_, Finset.mem_image_of_mem _ hR, h⟩
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hM
  have aeval_homogeneous_scaling_span_integrality_transcendence : (g⁻¹ * R) • τ = g⁻¹ • τ := by rw [mul_smul, hfix R hR]
  have hinv := sl2z_reduction_preserves_inverse (p := p) g
  rcases h_vec_mul_zero_2 with hg | hg
  · exact ⟨g⁻¹ * R, by rw [sl2z_reduction_preserves_multiplication, ← hg, hinv], aeval_homogeneous_scaling_span_integrality_transcendence⟩
  · refine ⟨-(g⁻¹ * R), ?_, by rw [ModularGroup.SL_neg_smul, aeval_homogeneous_scaling_span_integrality_transcendence]⟩
    have : (-(g⁻¹ * R)).1.map ((↑) : ℤ → ZMod p) = -((g⁻¹ * R).1.map ((↑) : ℤ → ZMod p)) := by
      ext i j; simp
    rw [this, sl2z_reduction_preserves_multiplication, show R.1.map _ = -(g.1.map _) by rw [hg, neg_neg], mul_neg, neg_neg, hinv]

end Fixed

private lemma theta_equal_implies_up_to_sign {p : ℕ} [Fact p.Prime] (h_last_2 : distinct_vectors_ratio_approximation)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {τ : ℍ} (h : weierstrass_p_at_lattice_point p a τ = weierstrass_p_at_lattice_point p b τ) :
    a = b ∨ a = -b := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  exact (h_last_2 p a b ha hb kernel_nonzero.1 kernel_nonzero.2).1 τ h

private lemma invariant_separates_vectors {p : ℕ} [Fact p.Prime] (h_last_2 : distinct_vectors_ratio_approximation) {a b : Fin 2 → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≠ a ∧ b ≠ -a) (τ : ℍ) : weierstrass_p_at_lattice_point p a τ ≠ weierstrass_p_at_lattice_point p b τ :=
  (h_last_2 p a b ha hb (Ne.symm h.1) fun e => h.2 (by rw [e, neg_neg])).1 τ

private lemma sl2_invariance_of_theta_mod_p {p : ℕ} [Fact p.Prime] (h_intro_58 : theta_modular_covariance) (k : Fin 3)
    {R : SL(2, ℤ)} {τ : ℍ} (hR : R • τ = τ) (v : Fin 2 → ZMod p) :
    scaled_weierstrass_triple k p (R.1.map ((↑) : ℤ → ZMod p) *ᵥ v) τ = scaled_weierstrass_triple k p v τ := by
  have := h_intro_58 k p R v τ
  rwa [hR] at this

theorem theta_invariance_implies_congruence (h_intro_58 : theta_modular_covariance) (h_last_2 : distinct_vectors_ratio_approximation) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv)
    (length_le_diam : j_equals_analytic_j_valuation_height_bounds_5) (hF : weierstrass_p_surjectivity_and_fiber_structure) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ)
    (g : SL(2, ℤ))
    (h : ∀ k v, v ≠ 0 →
      scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = scaled_weierstrass_triple k p v τ) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  have hΔ := discriminant_nonzero_valuation_height_bounds_5_2 hF τ
  have p_ge_five : 5 ≤ p := by omega
  by_cases h4 : eisenstein_g2_scaled τ = 0
  ·
    have reduction_coordinate_height_dichotomy : eisenstein_g3_scaled τ ≠ 0 := fun reduction_coordinate_height_dichotomy => hΔ (by simp [discriminant_j_invariant, h4, reduction_coordinate_height_dichotomy])
    obtain ⟨h₀, hh₀⟩ := (left_kernel_of_one_minus_eps.2 density_x τ).1 (by
      rw [← length_le_diam, ← length_le_diam, j_zero_implies_opaque_zero h4, j_zero_implies_opaque_zero j_invariant_zero_at_special_point])
    obtain ⟨R, r_def⟩ : ∃ R, R = h₀ * sl2_order_three_element * h₀⁻¹ := ⟨_, rfl⟩
    obtain ⟨R', r'_def⟩ : ∃ R', R' = h₀ * (sl2_order_three_element * sl2_order_three_element) * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := r_def ▸ conjugated_stabilizer hh₀ order_three_element_fixes_omega
    have hR' : R' • τ = τ :=
      r'_def ▸ conjugated_stabilizer hh₀ (by rw [mul_smul, order_three_element_fixes_omega, order_three_element_fixes_omega])
    have h_matrix_eq : R'.1.map ((↑) : ℤ → ZMod p) =
        R.1.map ((↑) : ℤ → ZMod p) * R.1.map ((↑) : ℤ → ZMod p) := by
      rw [← sl2z_reduction_preserves_multiplication, r_def, r'_def]; congr 1; group
    refine lift_mod_p_to_stabilizer hp τ g {1, R, R'} Finset.card_le_three ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl | rfl)
      exacts [one_smul _ _, hR, hR']
    intro v boolean_component_weight
    have hA := conjugation_preserves_no_eigenvalue_pm_one h₀ sl2_order_three_element (T_mod_p_no_eigenvector_for_p_ge_5 p_ge_five) boolean_component_weight
    have hB := conjugation_preserves_no_eigenvalue_pm_one h₀ (sl2_order_three_element * sl2_order_three_element) (T_squared_mod_p_no_eigenvector p_ge_five) boolean_component_weight
    rw [← r_def] at hA
    rw [← r'_def] at hB
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := sl2_int_matrix_preserves_nonzero_mod_p R boolean_component_weight
    have h_special_eigvec : R'.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := sl2_int_matrix_preserves_nonzero_mod_p R' boolean_component_weight
    have hAB := conjugation_preserves_no_eigenvalue_pm_one h₀ sl2_order_three_element (T_mod_p_no_eigenvector_for_p_ge_5 p_ge_five) hAv
    rw [← r_def, mulVec_mulVec, ← h_matrix_eq] at hAB
    have box_set : ∀ w : Fin 2 → ZMod p, ∀ T : SL(2, ℤ), T • τ = τ →
        weierstrass_p_at_lattice_point p (T.1.map ((↑) : ℤ → ZMod p) *ᵥ w) τ ^ 3 = weierstrass_p_at_lattice_point p w τ ^ 3 := fun w T hT =>
      cancel_fraction_eq reduction_coordinate_height_dichotomy hΔ (sl2_invariance_of_theta_mod_p h_intro_58 2 hT w)
    have hx := cube_roots_exactly_three (invariant_separates_vectors h_last_2 boolean_component_weight hAv hA τ) (invariant_separates_vectors h_last_2 boolean_component_weight h_special_eigvec hB τ)
      (invariant_separates_vectors h_last_2 hAv h_special_eigvec hAB τ) (box_set v R hR) (box_set v R' hR')
      (cancel_fraction_eq reduction_coordinate_height_dichotomy hΔ (h 2 v boolean_component_weight))
    have coeff_eval_eq := sl2_int_matrix_preserves_nonzero_mod_p g boolean_component_weight
    rcases hx with hx | hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [sl2z_reduction_preserves_identity, one_mulVec]
      exact theta_equal_implies_up_to_sign h_last_2 coeff_eval_eq boolean_component_weight hx
    · exact ⟨R, by simp, theta_equal_implies_up_to_sign h_last_2 coeff_eval_eq hAv hx⟩
    · exact ⟨R', by simp, theta_equal_implies_up_to_sign h_last_2 coeff_eval_eq h_special_eigvec hx⟩
  by_cases reduction_coordinate_height_dichotomy : eisenstein_g3_scaled τ = 0
  ·
    obtain ⟨h₀, hh₀⟩ := (left_kernel_of_one_minus_eps.2 I τ).1 (by
      rw [← length_le_diam, ← length_le_diam, j_equals_1728_when_opaque_zero_and_disc_nonzero hΔ reduction_coordinate_height_dichotomy,
        j_equals_1728_when_opaque_zero_and_disc_nonzero (discriminant_nonzero_valuation_height_bounds_5_2 hF I) opaque_fn_zero_at_imaginary_unit])
    obtain ⟨R, r_def⟩ : ∃ R, R = h₀ * ModularGroup.S * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := r_def ▸ conjugated_stabilizer hh₀ S_fixes_I
    refine lift_mod_p_to_stabilizer hp τ g {1, R} (Finset.card_le_two.trans (by norm_num)) ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl)
      exacts [one_smul _ _, hR]
    intro v boolean_component_weight
    have hA := conjugation_preserves_no_eigenvalue_pm_one h₀ ModularGroup.S (S_mod_p_no_eigenvector_for_p_ge_5 p_ge_five) boolean_component_weight
    rw [← r_def] at hA
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := sl2_int_matrix_preserves_nonzero_mod_p R boolean_component_weight
    have h_a4_ne_zero : eisenstein_g2_scaled τ ^ 2 ≠ 0 := pow_ne_zero 2 h4
    have hx := square_roots_exactly_two (invariant_separates_vectors h_last_2 boolean_component_weight hAv hA τ)
      (cancel_fraction_eq h_a4_ne_zero hΔ (sl2_invariance_of_theta_mod_p h_intro_58 1 hR v)) (cancel_fraction_eq h_a4_ne_zero hΔ (h 1 v boolean_component_weight))
    have coeff_eval_eq := sl2_int_matrix_preserves_nonzero_mod_p g boolean_component_weight
    rcases hx with hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [sl2z_reduction_preserves_identity, one_mulVec]
      exact theta_equal_implies_up_to_sign h_last_2 coeff_eval_eq boolean_component_weight hx
    · exact ⟨R, by simp, theta_equal_implies_up_to_sign h_last_2 coeff_eval_eq hAv hx⟩
  ·
    refine lift_mod_p_to_stabilizer hp τ g {1} (by simp) (by simp) fun v boolean_component_weight => ⟨1, by simp, ?_⟩
    rw [sl2z_reduction_preserves_identity, one_mulVec]
    exact theta_equal_implies_up_to_sign h_last_2 (sl2_int_matrix_preserves_nonzero_mod_p g boolean_component_weight) boolean_component_weight
      (cancel_fraction_eq (mul_ne_zero h4 reduction_coordinate_height_dichotomy) hΔ (h 0 v boolean_component_weight))

end valuation_height_bounds_4
