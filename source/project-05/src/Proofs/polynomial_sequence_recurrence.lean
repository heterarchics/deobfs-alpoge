module
public import Proofs.elliptic_curve_height_2

public section

namespace valuation_height_bounds_4

open MvPolynomial

private noncomputable def seq_u (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (iterated_duplication_polynomials A B i 0)

private noncomputable def seq_v (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (iterated_duplication_polynomials A B i 1)

private noncomputable def seq_product (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    MvPolynomial (Fin 2) ℚ :=
  ∏ i : Fin j, seq_u A B i ^ (a i : ℕ) * seq_v A B i ^ (3 - (a i : ℕ))

private lemma seq_u_base (A B : ℤ) : seq_u A B 0 = X 0 := by
  simp [seq_u, iterated_duplication_polynomials]

private lemma seq_v_base (A B : ℤ) : seq_v A B 0 = X 1 := by
  simp [seq_v, iterated_duplication_polynomials]

private lemma seq_u_succ (A B : ℤ) (i : ℕ) :
    seq_u A B (i + 1) =
      ((1 : ℤ) : MvPolynomial (Fin 2) ℚ) * (seq_u A B i ^ 4 * seq_v A B i ^ 0) +
      ((-2 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (seq_u A B i ^ 2 * seq_v A B i ^ 2) +
      ((-8 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (seq_u A B i ^ 1 * seq_v A B i ^ 3) +
      ((A ^ 2 : ℤ) : MvPolynomial (Fin 2) ℚ) * (seq_u A B i ^ 0 * seq_v A B i ^ 4) := by
  simp only [seq_u, seq_v, iterated_duplication_polynomials, duplication_map]
  simp
  ring

private lemma seq_v_succ (A B : ℤ) (i : ℕ) :
    seq_v A B (i + 1) =
      ((4 : ℤ) : MvPolynomial (Fin 2) ℚ) * (seq_u A B i ^ 3 * seq_v A B i ^ 1) +
      ((4 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (seq_u A B i ^ 1 * seq_v A B i ^ 3) +
      ((4 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (seq_u A B i ^ 0 * seq_v A B i ^ 4) := by
  simp only [seq_u, seq_v, iterated_duplication_polynomials, duplication_map]
  simp
  ring

private lemma int_cast_is_homogeneous_zero (n : ℤ) :
    (n : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := by
  simpa using isHomogeneous_C (Fin 2) (n : ℚ)

private lemma homogeneous_product_degree_4d {u v : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hu : u.IsHomogeneous d)
    (boolean_component_weight : v.IsHomogeneous d) (c : ℤ) {k l : ℕ} (exists_compatible_beta : k + l = 4) :
    ((c : MvPolynomial (Fin 2) ℚ) * (u ^ k * v ^ l)).IsHomogeneous (4 * d) := by
  have h := (int_cast_is_homogeneous_zero c).mul ((hu.pow k).mul (boolean_component_weight.pow l))
  convert h using 1
  rw [← exists_compatible_beta]
  ring

private lemma seq_homogeneous_degree (A B : ℤ) (i : ℕ) :
    (seq_u A B i).IsHomogeneous (4 ^ i) ∧ (seq_v A B i).IsHomogeneous (4 ^ i) := by
  induction i with
  | zero =>
    rw [seq_u_base, seq_v_base, pow_zero]
    exact ⟨isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1⟩
  | succ i ih =>
    obtain ⟨hu, boolean_component_weight⟩ := ih
    rw [seq_u_succ, seq_v_succ, pow_succ' (4 : ℕ) i]
    refine ⟨?_, ?_⟩
    · exact (((homogeneous_product_degree_4d hu boolean_component_weight _ (k := 4) (l := 0) rfl).add
        (homogeneous_product_degree_4d hu boolean_component_weight _ (k := 2) (l := 2) rfl)).add
        (homogeneous_product_degree_4d hu boolean_component_weight _ (k := 1) (l := 3) rfl)).add
        (homogeneous_product_degree_4d hu boolean_component_weight _ (k := 0) (l := 4) rfl)
    · exact ((homogeneous_product_degree_4d hu boolean_component_weight _ (k := 3) (l := 1) rfl).add
        (homogeneous_product_degree_4d hu boolean_component_weight _ (k := 1) (l := 3) rfl)).add
        (homogeneous_product_degree_4d hu boolean_component_weight _ (k := 0) (l := 4) rfl)

private lemma rel_prime_pow_left {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m : ℕ) :
    IsRelPrime (x ^ m) y := by
  induction m with
  | zero => simpa using isRelPrime_one_left
  | succ m ih => rw [pow_succ]; exact ih.mul_left h

private lemma rel_prime_pow_both {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m n : ℕ) :
    IsRelPrime (x ^ m) (y ^ n) :=
  rel_prime_pow_left (rel_prime_pow_left h.symm n).symm m

private lemma discriminant_times_four_is_unit {A B : ℤ} (hΔ : elliptic_curve_discriminant A B ≠ 0) :
    IsUnit ((4 * elliptic_curve_discriminant A B : ℤ) : MvPolynomial (Fin 2) ℚ) := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ)]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  exact_mod_cast mul_ne_zero four_ne_zero hΔ

private lemma seq_u_v_rel_prime {A B : ℤ} (hΔ : elliptic_curve_discriminant A B ≠ 0) (i : ℕ) :
    IsRelPrime (seq_u A B i) (seq_v A B i) := by
  induction i with
  | zero =>
    rw [seq_u_base, seq_v_base]
    exact (X_prime (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [X_dvd_X]; decide)
  | succ i ih =>
    intro d hU hV
    set u := seq_u A B i
    set v := seq_v A B i
    have h_discriminant_eq : ((4 * elliptic_curve_discriminant A B : ℤ) : MvPolynomial (Fin 2) ℚ) * v ^ 7 =
        (12 * u ^ 2 * v + 16 * (A : MvPolynomial (Fin 2) ℚ) * v ^ 3) * seq_u A B (i + 1) -
        (3 * u ^ 3 - 5 * (A : MvPolynomial (Fin 2) ℚ) * u * v ^ 2 -
          27 * (B : MvPolynomial (Fin 2) ℚ) * v ^ 3) * seq_v A B (i + 1) := by
      rw [seq_u_succ, seq_v_succ, elliptic_curve_discriminant]
      push_cast
      ring
    have h_discriminant_eq_3 : ((4 * elliptic_curve_discriminant A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 7 =
        (4 * ((elliptic_curve_discriminant A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 3 -
          4 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 2 * v +
          4 * (A : MvPolynomial (Fin 2) ℚ) * (3 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            22 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 +
          12 * (B : MvPolynomial (Fin 2) ℚ) * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * seq_u A B (i + 1) +
        ((A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 3 +
          (A : MvPolynomial (Fin 2) ℚ) * (5 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            32 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u ^ 2 * v +
          2 * (B : MvPolynomial (Fin 2) ℚ) * (13 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            96 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 -
          3 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * seq_v A B (i + 1) := by
      rw [seq_u_succ, seq_v_succ, elliptic_curve_discriminant]
      push_cast
      ring
    have h_forall_k_j : d ∣ v ^ 7 := (discriminant_times_four_is_unit hΔ).dvd_mul_left.mp
      (h_discriminant_eq ▸ dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    have hdu : d ∣ u ^ 7 := (discriminant_times_four_is_unit hΔ).dvd_mul_left.mp
      (h_discriminant_eq_3 ▸ dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    exact rel_prime_pow_both ih 7 7 hdu h_forall_k_j

private lemma seq_v_nonzero {A B : ℤ} (hΔ : elliptic_curve_discriminant A B ≠ 0) (i : ℕ) :
    seq_v A B i ≠ 0 := by
  intro h0
  have hunit : IsUnit (seq_u A B i) :=
    seq_u_v_rel_prime hΔ i dvd_rfl (h0 ▸ dvd_zero _)
  have hle := totalDegree_le_of_dvd_of_isDomain hunit.dvd one_ne_zero
  rw [totalDegree_one, (seq_homogeneous_degree A B i).1.totalDegree hunit.ne_zero] at hle
  have hpos : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma rel_prime_divisibility_trivial {u v a : MvPolynomial (Fin 2) ℚ} {d m k : ℕ} (huv : IsRelPrime u v)
    (boolean_component_weight : v.IsHomogeneous d) (cons_le_sum_pairs : v ≠ 0) (ha : a.IsHomogeneous m) (hm : m < d)
    (hdvd : v ∣ a * u ^ k) : a = 0 := by
  have hrel : IsRelPrime v (u ^ k) := by simpa using rel_prime_pow_both huv.symm 1 k
  have h1 : v ∣ a := hrel.dvd_of_dvd_mul_right hdvd
  by_contra ha0
  have hle := totalDegree_le_of_dvd_of_isDomain h1 ha0
  rw [boolean_component_weight.totalDegree cons_le_sum_pairs, ha.totalDegree ha0] at hle
  omega

private lemma homogeneous_relprime_coefficient_vanishing {u v : MvPolynomial (Fin 2) ℚ} {d m : ℕ}
    (huv : IsRelPrime u v) (boolean_component_weight : v.IsHomogeneous d) (cons_le_sum_pairs : v ≠ 0) (hm : m < d)
    {a : Fin 4 → MvPolynomial (Fin 2) ℚ} (ha : ∀ e, (a e).IsHomogeneous m)
    (h : ∑ e : Fin 4, a e * (u ^ (e : ℕ) * v ^ (3 - (e : ℕ))) = 0) : ∀ e, a e = 0 := by
  have h' : a 0 * v ^ 3 + a 1 * (u * v ^ 2) + a 2 * (u ^ 2 * v) + a 3 * u ^ 3 = 0 := by
    simp [Fin.sum_univ_four] at h
    linear_combination h
  have h3 : a 3 = 0 := rel_prime_divisibility_trivial (k := 3) huv boolean_component_weight cons_le_sum_pairs (ha 3) hm
    ⟨-(a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2), by linear_combination h'⟩
  have g2 : a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2 = 0 := by
    have : v * (a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2) = 0 := by
      linear_combination h' - u ^ 3 * h3
    exact (mul_eq_zero.mp this).resolve_left cons_le_sum_pairs
  have h2 : a 2 = 0 := rel_prime_divisibility_trivial (k := 2) huv boolean_component_weight cons_le_sum_pairs (ha 2) hm
    ⟨-(a 0 * v + a 1 * u), by linear_combination g2⟩
  have g1 : a 0 * v + a 1 * u = 0 := by
    have : v * (a 0 * v + a 1 * u) = 0 := by linear_combination g2 - u ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_left cons_le_sum_pairs
  have h1 : a 1 = 0 := rel_prime_divisibility_trivial (k := 1) huv boolean_component_weight cons_le_sum_pairs (ha 1) hm
    ⟨-a 0, by linear_combination g1⟩
  have h0 : a 0 = 0 := by
    have : v * a 0 = 0 := by linear_combination g1 - u * h1
    exact (mul_eq_zero.mp this).resolve_left cons_le_sum_pairs
  intro e
  fin_cases e
  exacts [h0, h1, h2, h3]

private lemma recursive_expansion_step_valuation_height_bounds_5_2 (A B : ℤ) (j : ℕ) (a : Fin (j + 1) → Fin 4) :
    seq_product A B (j + 1) a = seq_product A B j (Fin.init a) *
      (seq_u A B j ^ (a (Fin.last j) : ℕ) * seq_v A B j ^ (3 - (a (Fin.last j) : ℕ))) := by
  rw [seq_product, Fin.prod_univ_castSucc]
  simp [seq_product, Fin.init]

private lemma expansion_homogeneous_degree (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (seq_product A B j a).IsHomogeneous (4 ^ j - 1) := by
  induction j with
  | zero => simpa [seq_product] using isHomogeneous_one (σ := Fin 2) (R := ℚ)
  | succ j ih =>
    rw [recursive_expansion_step_valuation_height_bounds_5_2]
    obtain ⟨hu, boolean_component_weight⟩ := seq_homogeneous_degree A B j
    have h := (ih (Fin.init a)).mul ((hu.pow (a (Fin.last j) : ℕ)).mul
      (boolean_component_weight.pow (3 - (a (Fin.last j) : ℕ))))
    convert h using 1
    have he : (a (Fin.last j) : ℕ) < 4 := (a (Fin.last j)).isLt
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [← mul_add, Nat.add_sub_cancel' (by omega), pow_succ]
    omega

private lemma expansion_linear_independence {A B : ℤ} (hΔ : elliptic_curve_discriminant A B ≠ 0) (j : ℕ) :
    LinearIndependent ℚ (seq_product A B j) := by
  induction j with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fintype.sum_unique, seq_product, Fin.prod_univ_zero, smul_eq_zero] at hg
    convert hg.resolve_right one_ne_zero using 2
  | succ j ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    have hsum : ∑ e : Fin 4, (∑ b : Fin j → Fin 4, g (Fin.snoc b e) • seq_product A B j b) *
        (seq_u A B j ^ (e : ℕ) * seq_v A B j ^ (3 - (e : ℕ))) = 0 := by
      rw [← hg, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, recursive_expansion_step_valuation_height_bounds_5_2, Fin.init_snoc, Fin.snoc_last]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have house_zero_eq_zero_house_function_and_theta_polynomials := homogeneous_relprime_coefficient_vanishing (seq_u_v_rel_prime hΔ j) (seq_homogeneous_degree A B j).2
      (seq_v_nonzero hΔ j) (m := 4 ^ j - 1) (by omega)
      (fun e => IsHomogeneous.sum _ _ _ fun b _ => by
        rw [smul_eq_C_mul]
        exact (expansion_homogeneous_degree A B j b).C_mul _) hsum
    intro a
    rw [← Fin.snoc_init_self a]
    exact ih (fun b => g (Fin.snoc b (a (Fin.last j)))) (house_zero_eq_zero_house_function_and_theta_polynomials _) (Fin.init a)

private lemma int_to_rat_map_expansion (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    map (Int.castRingHom ℚ) (height_basis_product A B j a) = seq_product A B j a := by
  simp [height_basis_product, seq_product, seq_u, seq_v, map_prod]

theorem main_theorem_38 : height_polynomials_linearly_independent := by
  intro A B hΔ j
  have h : (fun a : Fin j → Fin 4 => map (Int.castRingHom ℚ) (height_basis_product A B j a)) =
      seq_product A B j := funext (int_to_rat_map_expansion A B j)
  rw [h]
  exact expansion_linear_independence hΔ j

end valuation_height_bounds_4
