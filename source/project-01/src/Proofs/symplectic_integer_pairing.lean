import Proofs.theta_matrix_quadratic_forms
import Proofs.theta_nonzero_density

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def integer_symplectic_pairing (Λ : AddSubgroup (V ν)) (b : V ν) : Prop := ∀ l ∈ Λ, ∃ n : ℤ, sym b l = n

theorem symplectic_integral_implies_lattice_element {x : V ν} (h : ∀ l, ∃ n : ℤ, sym (lattice_span l) x = n) : ∃ l, x = lattice_span l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [sym, lattice_span, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn (0, Pi.single i 1)
  · simpa [sym, lattice_span, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem integral_pairing_implies_lattice_membership_matrix_quadratic_forms_2 {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = lattice_span l) {x : V ν}
    (h : ∀ b, integer_symplectic_pairing Λ b → ∃ n : ℤ, sym b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ := symplectic_integral_implies_lattice_element fun l => h _ fun y hy => (hΛ y hy).elim fun l' e => ⟨_, e ▸ approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' lattice_span approximation_hypotheses_valuation_definitions.isogeny_addition_formula)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) : (∃ n : ℤ, sym (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (lattice_span l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i, l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1, 0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [sym, lattice_span, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem scaled_vector_integer_pairing {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = lattice_span l) (b : extended_index_type_sieve_bilinear_intersection_axioms ν 2) :
    integer_symplectic_pairing Λ ((16 : ℝ) • scaled_y0 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [approximation_hypotheses_valuation_definitions.eq_scaled_up, smul_smul, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula]
  generalize (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ l.2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem integer_symplectic_pairing.add {Λ : AddSubgroup (V ν)} {b b' : V ν} (h : integer_symplectic_pairing Λ b) (h' : integer_symplectic_pairing Λ b') : integer_symplectic_pairing Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, e, e', Int.cast_add]⟩

theorem proportional_theta_difference_in_lattice {Ω : Matrix ν ν ℂ} (h : symmetric_positive_definite_imaginary Ω) {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = lattice_span l)
    {a a' : V ν} {c : ℂ} (k : ∀ t, integer_symplectic_pairing Λ ((16 : ℝ) • t) →
      sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic Ω) ((16 : ℝ) • a) = c * sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic Ω) ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : V ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.theta_level2_proportional_lattice (a := (8 : ℝ) • a) (a' := (8 : ℝ) • a') (c := c)
    (funext fun b => by simpa only [ring_automorphism_lifting.K.to_int_finsupp, e, Pi.smul_apply, smul_eq_mul] using k _ (scaled_vector_integer_pairing hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + lattice_span ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, approximation_hypotheses_valuation_definitions.embed_int_smul]
    norm_num
  have key (t) (ht : integer_symplectic_pairing Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      ex (-(sym (lattice_span ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * ex ((2 * sym t (lattice_span ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.vector_x_one_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + scaled_y0 b) (smul_add (16 : ℝ) t _ ▸ ht.add (scaled_vector_integer_pairing hΛ b))
    have h₂ : sqrt_eight_lambda_eta 1 (t + scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) ((16 : ℝ) • a') ≠ 0 := mul_ne_zero (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _) fun z => hb (by
      simp [ring_automorphism_lifting.K.to_int_finsupp, sqrt_eight_lambda_eta, smul_smul, add_assoc, z])
    rw [e', theta_quasi_periodicity_complex_exponential_fundamentals h, mul_left_inj' h₂] at h₁
    rw [← h₁, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.eq_scaled_up, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry _ _ (_⁻¹), approximation_hypotheses_valuation_definitions.embed_int_smul, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry (lattice_span _), approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula]
    generalize (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ l.2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (approximation_hypotheses_valuation_definitions.ex_periodic_mod_two n ?_).symm
    push_cast
    ring
  refine integral_pairing_implies_lattice_membership_matrix_quadratic_forms_2 hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [sym]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _))] at h₁
  obtain ⟨n, hn⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (h₁.trans (by simp [sym, ex]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, inv_mul_cancel_left₀ (by norm_num)]

end matrix_quadratic_forms_2
