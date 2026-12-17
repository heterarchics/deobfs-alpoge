import Proofs.gauss_sum_nonvanishing

namespace matrix_quadratic_forms

open Matrix

theorem injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq β]
    {A : Matrix α β K} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ I : β → α, (A.submatrix I id).det ≠ 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (hn I)

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def lattice_pairing_integer_def (Λ : AddSubgroup (phase_space_pair ν)) (b : phase_space_pair ν) : Prop :=
  ∀ l ∈ Λ, ∃ n : ℤ, symplectic_form_gaussian_sum_identities b l = n

theorem integral_pairing_implies_lattice_membership_matrix_quadratic_forms_3 {x : phase_space_pair ν} (h : ∀ l, ∃ n : ℤ,
    symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) x = n) : ∃ l, x = cast_integer_to_real_pair l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [symplectic_form_gaussian_sum_identities, cast_integer_to_real_pair, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn
      (0, Pi.single i 1)
  · simpa [symplectic_form_gaussian_sum_identities, cast_integer_to_real_pair, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem integral_pairing_implies_lattice_membership_gen {Λ : AddSubgroup (phase_space_pair ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = cast_integer_to_real_pair l) {x : phase_space_pair ν}
    (h : ∀ b, lattice_pairing_integer_def Λ b → ∃ n : ℤ, symplectic_form_gaussian_sum_identities b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ :=
    integral_pairing_implies_lattice_membership_matrix_quadratic_forms_3 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e =>
    ⟨_, e ▸ bilinear_on_lattice_components l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' cast_integer_to_real_pair lattice_map_additive_gaussian_sum_identities)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) :
    (∃ n : ℤ, symplectic_form_gaussian_sum_identities (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (cast_integer_to_real_pair l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i,
      l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1,
      0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [symplectic_form_gaussian_sum_identities, cast_integer_to_real_pair, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem scaled_element_in_lattice_matrix_quadratic_forms {Λ : AddSubgroup (phase_space_pair ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = cast_integer_to_real_pair l) (b : pair_of_fin_functions ν 2) :
    lattice_pairing_integer_def Λ ((16 : ℝ) • scale_lattice_point b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [canonical_rep_formula, smul_smul, bilinear_smul_left,
    bilinear_on_lattice_components]
  generalize (pair_nat_to_int_cast b).1 ⬝ᵥ l.2 - (pair_nat_to_int_cast b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem lattice_pairing_integer_def.add {Λ : AddSubgroup (phase_space_pair ν)} {b b' : phase_space_pair ν} (h : lattice_pairing_integer_def Λ b)
    (h' : lattice_pairing_integer_def Λ b') : lattice_pairing_integer_def Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [bilinear_add_left_gaussian_sum_identities, e, e', Int.cast_add]⟩

theorem difference_in_lattice_from_kernel {Ω : Matrix ν ν ℂ} (h : valid_kahler_potential Ω) {Λ : AddSubgroup (phase_space_pair ν)}
    (hΛ : ∀ y ∈ Λ, ∃ l, y = cast_integer_to_real_pair l)
    {a a' : phase_space_pair ν} {c : ℂ} (k : ∀ t, lattice_pairing_integer_def Λ ((16 : ℝ) • t) →
      gauss_kernel_twist 1 t (gauss_sum_shifted Ω) ((16 : ℝ) • a) = c * gauss_kernel_twist 1 t (gauss_sum_shifted Ω)
        ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : phase_space_pair ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.scalar_eq_implies_lattice_shift (a := (8 : ℝ) • a) (a' :=
    (8 : ℝ) • a') (c := c)
    (funext fun b => by
      simpa only [gauss_sum_eval_scaled, e, Pi.smul_apply,
        smul_eq_mul] using k _ (scaled_element_in_lattice_matrix_quadratic_forms hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + cast_integer_to_real_pair ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, lattice_map_smul_gaussian_sum_identities]
    norm_num
  have key (t) (ht : lattice_pairing_integer_def Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      complex_exponential_factor (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * complex_exponential_factor
        ((2 * symplectic_form_gaussian_sum_identities t (cast_integer_to_real_pair ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.even_degree_nonvanishing even_two two_ne_zero
      ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + scale_lattice_point b) (smul_add (16 : ℝ) t _ ▸ ht.add
      (scaled_element_in_lattice_matrix_quadratic_forms hΛ b))
    have h₂ : gauss_kernel_twist 1 (t + scale_lattice_point b) (gauss_sum_shifted Ω) ((16 : ℝ) • a') ≠ 0 :=
      mul_ne_zero (complex_exp_never_zero _) fun z => hb (by
      simp [gauss_sum_eval_scaled, gauss_kernel_twist, smul_smul, add_assoc, z])
    rw [e', theta_shift_lattice_formula h, mul_left_inj' h₂] at h₁
    rw [← h₁, bilinear_add_left_gaussian_sum_identities, canonical_rep_formula,
      bilinear_smul_left _ _ (_⁻¹), lattice_map_smul_gaussian_sum_identities,
      bilinear_smul_right (cast_integer_to_real_pair _), bilinear_on_lattice_components]
    generalize (pair_nat_to_int_cast b).1 ⬝ᵥ l.2 - (pair_nat_to_int_cast b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (periodic_mod_two n ?_).symm
    push_cast
    ring
  refine integral_pairing_implies_lattice_membership_gen hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [symplectic_form_gaussian_sum_identities]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (complex_exp_never_zero _))] at h₁
  obtain ⟨n, hn⟩ := unit_character_implies_integer (h₁.trans (by simp [symplectic_form_gaussian_sum_identities, complex_exponential_factor]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, bilinear_smul_left, bilinear_smul_right,
    inv_mul_cancel_left₀ (by norm_num)]

end matrix_quadratic_forms

end
