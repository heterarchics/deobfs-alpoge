import Proofs.lattice_gaussian_sum_bounds
import Proofs.gaussian_sum_identities

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix in
theorem product_identity_even_r {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}
    (h : valid_kahler_potential Ω) {r : ℕ}
    (hr : r ≠ 0) (a : Fin (2 * r) → rational_pair_type n) :
    r ^ Fintype.card n * ∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - (r : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : pair_of_fin_functions n r, complex_exponential_factor ((0 : pair_of_fin_functions n r → ℚ) b + rational_symplectic_form (scale_lattice_point_rat b)
        (∑ j, a j) : ℚ) *
        ∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i + scale_lattice_point_rat b)) := by
  have := NeZero.mk hr
  have poly_f : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let x : Fin (2 * r) → n → ℂ := fun i j => (a i).1 j
  let y : Fin (2 * r) → n → ℂ := fun i j => (a i).2 j
  let G : (Fin (2 * r) → n → ℂ) → ℂ := fun d => complex_exponential_factor (∑ i, quadratic_form_expression_gaussian_sum_identities Ω (d i + x i) (y i) (x i))
  let c : (n → ℤ) → n → ℂ := fun l j => l j
  have cs : ∀ L : Fin (2 * r) → n → ℤ, c (∑ i, L i) = ∑ i, c (L i) := fun L => by
    funext j
    simp [c]
  have lhs : HasSum (fun L : Fin (2 * r) → n → ℤ => G fun i => c (L i) - (r : ℂ)⁻¹ • ∑ j, c (L j))
      (∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    convert gaussian_sum_product_identity h fun i => a i - (r : ℚ)⁻¹ • ∑ j, a j using 2 with L
    refine congrArg complex_exponential_factor ((centered_quadratic_form_identity hr _ _ _).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    congr 1 <;> funext j <;> simp [x, y, c, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    field_simp
    ring
  have rhs : ∀ b : pair_of_fin_functions n r, HasSum (fun K : Fin (2 * r) → n → ℤ =>
      complex_exponential_factor (∑ j, 2 * ((∑ i, K i j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i j => K i j + (b.1 j : ℕ) / r)
      (complex_exponential_factor ((0 : pair_of_fin_functions n r → ℚ) b + rational_symplectic_form (scale_lattice_point_rat b) (∑ j,
        a j) : ℚ) * ∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i + scale_lattice_point_rat b))) := fun b => by
    refine ((gaussian_sum_product_identity h fun i => a i + scale_lattice_point_rat b).mul_left _).congr_fun fun K =>
      ?_
    rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
    congr 1
    simp only [quadratic_form_expression_gaussian_sum_identities, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have : ∀ i, ((fun j => (K i j : ℂ) + (b.1 j : ℕ) / r) + x i) =
        (fun j => (K i j : ℂ)) + fun j => (((a i + scale_lattice_point_rat b).1 j : ℚ) : ℂ) := fun i => by
      funext j
      simp [x, scale_lattice_point_rat]
      ring
    simp only [this]
    rw [← sub_eq_zero]
    generalize (∑ i : Fin (2 * r), (_ : n → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [dotProduct, Finset.mul_sum,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * r))))]
    simp only [rational_symplectic_form, scale_lattice_point_rat, x, y, dotProduct, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Pi.add_apply,
      Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add]
    push_cast
    suffices e : ∀ A B C D E S T : n → ℂ, (∀ j, A j + B j - C j = S j - T j + D j - E j) →
      ∑ j, A j + (q + ∑ j, B j - ∑ j, C j) - (∑ j, S j - ∑ j, T j + (q + ∑ j, D j - ∑ j,
        E j)) = 0 from
      e _ _ _ _ _ _ _ fun j => by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
    intro A B C D E S T e
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    linear_combination this
  let w : (Fin (2 * r) → n → ℤ) → n → Fin r := fun L j =>
    ⟨((-∑ i, L i j) % r).toNat, by
      have := Int.emod_lt_of_pos (-∑ i, L i j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-∑ i, L i j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  let J : (Fin (2 * r) → n → ℤ) → (n → Fin r) × (Fin (2 * r) → n → ℤ) := fun L =>
    (w L, fun i j => L i j + (-∑ i, L i j) / r)
  have h_sum_identity : ∀ L j, ∑ i, (J L).2 i j + (J L).1 j = r * ((-∑ i, L i j) / r) := fun L j => by
    simp only [J, hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination Int.emod_add_mul_ediv (-∑ i, L i j) r
  have inj : Function.Injective J := fun L L' e => funext₂ fun i j => by
    have a := h_sum_identity L j
    rw [e, h_sum_identity, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
    have := congrFun₂ (congrArg Prod.snd e) i j
    simp only [J] at this
    omega
  let F : (n → Fin r) × (Fin (2 * r) → n → ℤ) → ℂ := fun t => ∑ b : n → Fin r,
    complex_exponential_factor (∑ j, 2 * ((∑ i, t.2 i j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i j => t.2 i j + (t.1 j : ℕ) / r
  have tot : HasSum F (r ^ Fintype.card n * ∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - (r : ℚ)⁻¹ • ∑ j,
    a j))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, root_of_unity_sum_divisibility hr]
      rw [ite_eq_right fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -∑ i, (t.2 i j - u j) = t.1 j + r * u j := fun j => by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i j => t.2 i j - u j, Prod.ext (funext fun j =>
        Fin.ext (Nat.cast_injective (R := ℤ) ?_))
        (funext₂ fun i j => ?_)⟩
      · refine (hw (fun i j => t.2 i j - u j) j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · simp only [J]
        rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add, sub_add_cancel]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, root_of_unity_sum_divisibility hr]
      rw [ite_eq_left fun j => ⟨_, h_sum_identity L j⟩]
      congr 2
      funext i j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-∑ i, L i j) r)
      rw [← hw] at this
      simp only [J, c, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

end multivariate_polynomial_homogeneous.gaussian_sum_identities

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {E : ℚ → alg_closure_Q} {θ : rational_pair_type n →
    alg_closure_Q} {Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)}
  {e₀ : alg_closure_Q →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem c_nonzero (m : embedding_compatibility_gaussian_sum_identities e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := nonvanishing_theta_shift m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.coefficient_true_branch] at hb
  exact left_ne_zero_of_mul hb

theorem product_identity_r2 (m : embedding_compatibility_gaussian_sum_identities e₀ Ω c E θ) (a : Fin 4 → rational_pair_type n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : pair_of_fin_functions n 2, E (rational_symplectic_form (scale_lattice_point_rat b) (∑ j, a j)) * ∏ i,
        θ (a i + scale_lattice_point_rat b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := product_identity_even_r m.sg two_ne_zero a
  simp only [m.coefficient_true_branch, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (c_nonzero m)) this

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end
