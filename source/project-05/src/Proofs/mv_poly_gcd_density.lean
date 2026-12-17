module
public import Proofs.squarefree_bezout_resultant

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open MvPolynomial

private theorem clear_denominators_mv_polynomial_local_density_root_counting_3 {σ : Type*} (q : MvPolynomial σ ℚ) :
    ∃ (q₁ : MvPolynomial σ ℤ) (m : ℤ), m ≠ 0 ∧
      q₁.map (Int.castRingHom ℚ) = C (m : ℚ) * q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a.num, a.den, by exact_mod_cast a.den_ne_zero, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨p₁, m, hm, hp₁⟩ := hp
    obtain ⟨q₁, k, hk, hq₁⟩ := hq
    refine ⟨C k * p₁ + C m * q₁, m * k, mul_ne_zero hm hk, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp₁, hq₁, Int.cast_mul, C_mul]
    simp only [eq_intCast]
    ring
  | mul_X p i hp =>
    obtain ⟨p₁, m, hm, hp₁⟩ := hp
    exact ⟨p₁ * X i, m, hm, by rw [map_mul, map_X, hp₁, mul_assoc]⟩

private theorem total_degree_preserved_under_int_embedding {σ : Type*} (p : MvPolynomial σ ℤ) :
    (p.map (Int.castRingHom ℚ)).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (RingHom.injective_int (Int.castRingHom ℚ))]

private theorem nonconstant_mv_poly_has_prime_factor {N : ℕ} {p : MvPolynomial (Fin N) ℤ}
    (hp : 0 < p.totalDegree) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ p := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨f, hprime, h_final_property⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp0
  by_contra hno
  push Not at hno
  have total_coeff_degree : ∀ π ∈ f, π.totalDegree = 0 := fun π hπ => by
    by_contra h
    exact hno π (hprime π hπ) (Nat.pos_of_ne_zero h) ((Multiset.dvd_prod hπ).trans h_final_property.dvd)
  have H_product_rule : f.prod.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_multiset_prod f).trans (le_of_eq ?_))
    refine Multiset.sum_eq_zero fun d hd => ?_
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hd
    exact total_coeff_degree π hπ
  obtain ⟨u, hu⟩ := h_final_property
  have hu0 : (u : MvPolynomial (Fin N) ℤ).totalDegree = 0 :=
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
  have := totalDegree_mul f.prod (u : MvPolynomial (Fin N) ℤ)
  rw [hu] at this
  omega

private theorem coprime_pair_has_common_prime_factor {N : ℕ} {A B : MvPolynomial (Fin N) ℤ} (hA : A ≠ 0)
    (h : ¬ content_one_polynomials ![A, B]) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ A ∧ π ∣ B := by
  unfold content_one_polynomials at h
  push Not at h
  obtain ⟨q, hq, q_le_u⟩ := h
  have hinj : Function.Injective (map (σ := Fin N) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  have h_coeff_bounded : q ∣ A.map (Int.castRingHom ℚ) := by simpa using hq 0
  have h_choose_property : q ∣ B.map (Int.castRingHom ℚ) := by simpa using hq 1
  have h_key_result : A.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => hA (hinj (by rw [h0, map_zero]))
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    exact h_key_result (zero_dvd_iff.mp h_coeff_bounded)
  have hq_bound : 0 < q.totalDegree := by
    by_contra h0
    apply q_le_u
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
    rw [isUnit_iff_totalDegree_of_isReduced]
    refine ⟨isUnit_iff_ne_zero.mpr fun hc => zero_character_bounded_denominator ?_, Nat.eq_zero_of_not_pos h0⟩
    rw [hC, hc, C_0]
  obtain ⟨q₁, m, hm, hq₁⟩ := clear_denominators_mv_polynomial_local_density_root_counting_3 q
  have h_q_one : q₁.totalDegree = q.totalDegree := by
    rw [← total_degree_preserved_under_int_embedding, hq₁, totalDegree_mul_of_isDomain (by simpa using hm) zero_character_bounded_denominator,
      totalDegree_C, zero_add]
  obtain ⟨π, hπ, h_prime_factor, h_pi⟩ := nonconstant_mv_poly_has_prime_factor (h_q_one ▸ hq_bound)
  have key : ∀ P : MvPolynomial (Fin N) ℤ, q ∣ P.map (Int.castRingHom ℚ) → π ∣ P := by
    rintro P ⟨r, hr⟩
    obtain ⟨r₁, k, hk, hr₁⟩ := clear_denominators_mv_polynomial_local_density_root_counting_3 r
    have H_product_rule : q₁ * r₁ = C (m * k) * P := by
      apply hinj
      simp only [map_mul, map_C, hq₁, hr₁, hr]
      simp only [eq_intCast]
      ring
    have hπ' : π ∣ C (m * k) * P := H_product_rule ▸ dvd_mul_of_dvd_left h_pi r₁
    rcases hπ.dvd_or_dvd hπ' with hc | hc
    · have := totalDegree_le_of_dvd_of_isDomain hc (by simpa using mul_ne_zero hm hk)
      rw [totalDegree_C] at this
      omega
    · exact hc
  exact ⟨π, hπ, h_prime_factor, key A h_coeff_bounded, key B h_choose_property⟩

private theorem bounded_degree_gcd_decomposition {N : ℕ} (d : ℕ) :
    ∀ A B : MvPolynomial (Fin N) ℤ, A ≠ 0 → A.totalDegree ≤ d →
      ∃ g a b : MvPolynomial (Fin N) ℤ, A = g * a ∧ B = g * b ∧ content_one_polynomials ![a, b] := by
  induction d with
  | zero =>
    intro A B hA hd
    refine ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, ?_⟩
    by_contra h
    obtain ⟨π, -, h_prime_factor, h_img_in_a, -⟩ := coprime_pair_has_common_prime_factor hA h
    have := totalDegree_le_of_dvd_of_isDomain h_img_in_a hA
    omega
  | succ d ih =>
    intro A B hA hd
    by_cases h : content_one_polynomials ![A, B]
    · exact ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, h⟩
    obtain ⟨π, hπ, h_prime_factor, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := coprime_pair_has_common_prime_factor hA h
    have hA' : A' ≠ 0 := right_ne_zero_of_mul hA
    have total_coeff_degree := totalDegree_mul_of_isDomain hπ.ne_zero hA'
    obtain ⟨g, a, b, rfl, rfl, hab⟩ := ih A' B' hA' (by omega)
    exact ⟨π * g, a, b, by ring, by ring, hab⟩

private theorem monotone_local_density_root_counting {σ : Type*} {e e' H H' : ℕ} {P : MvPolynomial σ ℤ}
    (h : bounded_multivariate_polynomial_local_density_root_counting e H P) (he : e ≤ e') (hH : H ≤ H') : bounded_multivariate_polynomial_local_density_root_counting e' H' P :=
  ⟨h.1.trans he, fun s => (h.2 s).trans (by exact_mod_cast hH)⟩

private theorem lower_bound_local_density_root_counting (n e H : ℕ) : H ≤ tower_exponential_bound_local_density_root_counting n e H := by
  unfold tower_exponential_bound_local_density_root_counting
  have h1 : 1 ≤ 2 ^ ((e + 1) ^ n) := Nat.one_le_two_pow
  have h2 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  calc H = 1 * (1 * H) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 le_rfl)

private theorem recurrence_local_density_root_counting (s n e H : ℕ) :
    recursive_bound_base (s + 1) n e H = (quadratic_degree_bound e + 1) ^ n *
      iterated_polynomial_bound n e (tower_exponential_bound_local_density_root_counting (n + 1) e H) *
        recursive_bound_base s n e (tower_exponential_bound_local_density_root_counting (n + 1) e H) + H := rfl

private theorem monotone_in_s_local_density_root_counting (n e s : ℕ) :
    ∀ H, recursive_bound_base s n e H ≤ recursive_bound_base (s + 1) n e H := by
  induction s with
  | zero =>
    intro H
    rw [recurrence_local_density_root_counting]
    exact Nat.le_add_left _ _
  | succ s ih =>
    intro H
    rw [recurrence_local_density_root_counting s, recurrence_local_density_root_counting (s + 1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih _)) _

private theorem main_hilbert_irreducibility_step (H_product_rule : degree_bound_product_local_density_root_counting) (h_factor_bound : degree_bound_factor_local_density_root_counting_3)
    (h_lift_preserves_pair : two_poly_bezout_resultant) (n e : ℕ) :
    ∀ (s : ℕ) (G : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (H : ℕ), content_one_polynomials G →
      (∀ i, bounded_multivariate_polynomial_local_density_root_counting e H (G i)) →
        ∃ (u : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
          ∑ i, u i * G i = rename Fin.succ R ∧
          bounded_multivariate_polynomial_local_density_root_counting (scaled_quadratic_bound_local_density_root_counting (s + 1) e) (recursive_bound_base (s + 1) n e H) R := by
  intro s
  induction s with
  | zero =>
    intro G H hG hsize
    have hu : IsUnit ((G 0).map (Int.castRingHom ℚ)) :=
      hG _ (Fin.forall_fin_succ.mpr ⟨dvd_rfl, fun i => i.elim0⟩)
    have total_coeff_degree : (G 0).totalDegree = 0 := by
      rw [← total_degree_preserved_under_int_embedding]
      exact (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have h_min_spec : G 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hu
      exact not_isUnit_zero hu
    have hC := totalDegree_eq_zero_iff_eq_C.mp total_coeff_degree
    have hR : C ((G 0).coeff 0) ≠ (0 : MvPolynomial (Fin n) ℤ) := fun h =>
      h_min_spec (hC.trans (by rw [C_eq_zero] at h ⊢; exact h))
    refine ⟨fun _ => 1, C ((G 0).coeff 0), hR, ?_, ?_⟩
    · rw [Fin.sum_univ_one, one_mul, rename_C]
      exact hC
    · refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun m => ?_⟩
      have hH : H ≤ recursive_bound_base (0 + 1) n e H := by
        rw [recurrence_local_density_root_counting]
        exact Nat.le_add_left _ _
      rw [coeff_C]
      split_ifs
      · exact ((hsize 0).2 0).trans (by exact_mod_cast hH)
      · simp
  | succ s ih =>
    intro G H hG hsize
    by_cases h_min_spec : G 0 = 0
    · have htail : content_one_polynomials fun i : Fin (s + 1) => G i.succ := by
        intro q hq
        refine hG q (Fin.forall_fin_succ.mpr ⟨?_, hq⟩)
        rw [h_min_spec, map_zero]
        exact dvd_zero q
      obtain ⟨u, R, hR, hsum, h_sum_bound_14⟩ := ih (fun i => G i.succ) H htail fun i => hsize _
      refine ⟨Fin.cons 0 u, R, hR, ?_, monotone_local_density_root_counting h_sum_bound_14 ?_ (monotone_in_s_local_density_root_counting n e _ H)⟩
      · rw [Fin.sum_univ_succ]
        simpa [h_min_spec] using hsum
      · unfold scaled_quadratic_bound_local_density_root_counting
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨g, a₀, a₁, h0, h1, hcop⟩ := bounded_degree_gcd_decomposition _ (G 0) (G 1) h_min_spec le_rfl
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (h0 ▸ h_min_spec)
    have h_bounded_dep_5 : bounded_multivariate_polynomial_local_density_root_counting e (tower_exponential_bound_local_density_root_counting (n + 1) e H) g :=
      h_factor_bound (n + 1) (G 0) g a₀ e H h0 h_min_spec (hsize 0)
    have model_bounded_root : bounded_multivariate_polynomial_local_density_root_counting e (tower_exponential_bound_local_density_root_counting (n + 1) e H) a₀ :=
      h_factor_bound (n + 1) (G 0) a₀ g e H (by rw [h0, mul_comm]) h_min_spec (hsize 0)
    have model_bounded : bounded_multivariate_polynomial_local_density_root_counting e (tower_exponential_bound_local_density_root_counting (n + 1) e H) a₁ := by
      by_cases wronskian_valuation_bounds_2 : G 1 = 0
      · have ha : a₁ = 0 := (mul_eq_zero.mp (h1.symm.trans wronskian_valuation_bounds_2)).resolve_left hg0
        subst ha
        exact ⟨by simp, fun m => by simp⟩
      · exact h_factor_bound (n + 1) (G 1) a₁ g e H (by rw [h1, mul_comm]) wronskian_valuation_bounds_2 (hsize 1)
    obtain ⟨α, β, r, hr, hαβ, h_bounded_dependence_32⟩ :=
      h_lift_preserves_pair n a₀ a₁ e (tower_exponential_bound_local_density_root_counting (n + 1) e H) hcop model_bounded_root model_bounded
    let F : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons g fun i => G i.succ.succ
    have h_content_one : content_one_polynomials F := by
      intro q hq
      apply hG q
      have denominator_exists : q ∣ g.map (Int.castRingHom ℚ) := by simpa [F] using hq 0
      refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩⟩
      · rw [h0, map_mul]
        exact denominator_exists.mul_right _
      · rw [Fin.succ_zero_eq_one, h1, map_mul]
        exact denominator_exists.mul_right _
      · simpa [F] using hq i.succ
    have h_model_bounded : ∀ i, bounded_multivariate_polynomial_local_density_root_counting e (tower_exponential_bound_local_density_root_counting (n + 1) e H) (F i) := by
      refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
      · simpa [F] using h_bounded_dep_5
      · simpa [F] using monotone_local_density_root_counting (hsize _) le_rfl (lower_bound_local_density_root_counting _ _ _)
    obtain ⟨w, R', hR', h_bound_30, h_remainder_12⟩ := ih F (tower_exponential_bound_local_density_root_counting (n + 1) e H) h_content_one h_model_bounded
    refine ⟨Fin.cons (w 0 * α) (Fin.cons (w 0 * β) fun i => rename Fin.succ r * w i.succ),
      r * R', mul_ne_zero hr hR', ?_, ?_⟩
    · rw [map_mul, ← h_bound_30]
      simp only [Fin.sum_univ_succ, F, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, h0,
        h1]
      rw [mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      rw [← hαβ]
      ring
    · refine monotone_local_density_root_counting (H_product_rule n r R' _ _ _ _ h_bounded_dependence_32 h_remainder_12) (le_of_eq ?_) ?_
      · unfold scaled_quadratic_bound_local_density_root_counting
        ring
      · rw [recurrence_local_density_root_counting (s + 1)]
        exact Nat.le_add_right _ _

theorem main_result_local_density_root_counting : multi_poly_bezout_chain := by
  intro H_product_rule h_factor_bound h_lift_preserves_pair n s G e H hG hsize
  cases s with
  | zero =>
    exfalso
    have hu : IsUnit (X 0 : MvPolynomial (Fin (n + 1)) ℚ) := hG _ fun i => i.elim0
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [totalDegree_X] at this
    exact one_ne_zero this
  | succ s => exact main_hilbert_irreducibility_step H_product_rule h_factor_bound h_lift_preserves_pair n e s G H hG hsize

end valuation_height_bounds_4.residue_field_derivations
