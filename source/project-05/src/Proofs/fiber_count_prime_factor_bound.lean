module
public import Proofs.squarefree_bezout_resultant

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real

private lemma fiberwise_counting_bound {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (Q : ℤ → (Fin n → ℤ) → Prop) [∀ t y, Decidable (Q t y)] :
    #{x ∈ Icc a b | Q (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | Q t y} := by
  classical
  calc #{x ∈ Icc a b | Q (x 0) (Fin.tail x)}
      = ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #{x ∈ {x ∈ Icc a b | Q (x 0) (Fin.tail x)} | Fin.tail x = y} := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩
    _ ≤ _ := by
        refine sum_le_sum fun y _ => card_le_card_of_injOn (fun x => x 0) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨⟨⟨h1, h2⟩, hQ⟩, rfl⟩ := hx
          exact ⟨⟨h1 0, h2 0⟩, hQ⟩
        · intro x hx x' hx' h
          simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun (hx.2.trans hx'.2.symm) i

private lemma integer_box_cardinality_product {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  push_cast
  rfl

private lemma zmod_fiber_count_bound_valuation_height_bounds_5 {p : ℕ} (hp : 0 < p) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀)
    (r : ZMod p) :
    (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : #{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} ≤
      #(Icc (0 : ℤ) ((b₀ - a₀) / p)) := by
    apply card_le_card_of_injOn (fun t => (t - a₀) / p)
    · intro t ht
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg (by omega) hp'.le, Int.ediv_le_ediv hp' (by omega)⟩
    · intro t ht t' ht' h
      simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
      have hm : (t - a₀) % p = (t' - a₀) % p :=
        Int.ModEq.sub_right a₀ ((ZMod.intCast_eq_intCast_iff _ _ _).1 (ht.2.trans ht'.2.symm))
      have e1 := Int.mul_ediv_add_emod (t - a₀) p
      have e2 := Int.mul_ediv_add_emod (t' - a₀) p
      simp only at h
      rw [h, hm] at e1
      linarith
  have hq : 0 ≤ (b₀ - a₀) / p := Int.ediv_nonneg (by omega) hp'.le
  have hmul : (b₀ - a₀) / p * p ≤ b₀ - a₀ := Int.ediv_mul_le _ hp'.ne'
  rw [Int.card_Icc, sub_zero] at key
  have graded_eigenvector_fixed : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℤ) ≤
      (b₀ - a₀) / p + 1 := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ (b₀ - a₀) / p + 1 by omega)]
    exact_mod_cast key
  have F_a_relation : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      (((b₀ - a₀) / p : ℤ) : ℝ) + 1 := by
    exact_mod_cast graded_eigenvector_fixed
  have hmul' : (((b₀ - a₀) / p : ℤ) : ℝ) * p ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
    exact_mod_cast hmul
  have h_has_fderiv_2 : (0 : ℝ) < p := by exact_mod_cast hp
  have : (((b₀ - a₀) / p : ℤ) : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p := by
    rw [le_div_iff₀ h_has_fderiv_2]; exact hmul'
  linarith

private lemma polynomial_divisibility_count_bound_valuation_height_bounds_5 {p : ℕ} (hp : p.Prime) {g : ℤ[X]}
    (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀) :
    (#{t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t} : ℝ) ≤
      g.natDegree * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by
  classical
  have := Fact.mk hp
  set s := {t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t}
  set f : ℤ → ZMod p := fun t => (t : ZMod p)
  have hroots : s.image f ⊆ (g.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    simp only [f, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_filter.1 ht).2
  have himage : (#(s.image f) : ℝ) ≤ g.natDegree := by
    have h1 := card_le_card hroots
    have h2 := Multiset.toFinset_card_le (g.map (Int.castRingHom (ZMod p))).roots
    have h3 := card_roots' (g.map (Int.castRingHom (ZMod p)))
    have h4 := natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := g)
    exact_mod_cast h1.trans (h2.trans (h3.trans h4))
  have last_component_2 : ∀ r ∈ s.image f,
      (#{t ∈ s | f t = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    intro r _
    refine le_trans ?_ (zmod_fiber_count_bound_valuation_height_bounds_5 hp.pos hab r)
    exact_mod_cast card_le_card fun t ht => by
      simp only [s, f, mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  have hB : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    have : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ b₀ - a₀)
    positivity
  calc (#s : ℝ) = ∑ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image f s
    _ ≤ ∑ r ∈ s.image f, (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := sum_le_sum last_component_2
    _ = #(s.image f) * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right himage hB

private lemma nonzero_coeff_implies_nonzero_map {p : ℕ} {g : ℤ[X]} {j : ℕ} (hj : ¬ (p : ℤ) ∣ g.coeff j) :
    g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hj
  have := congrArg (fun q => q.coeff j) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

private lemma univariate_poly_eval_bound {n : ℕ} (R : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ}
    (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤
      (∑ m ∈ R.support, |(R.coeff m : ℝ)|) * X ^ R.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ (∑ i, m i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ X ^ R.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma prime_factor_power_bound {N : ℤ} (hN : N ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)) ≤ |(N : ℝ)| := by
  set S := N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)
  calc T ^ #S = ∏ _p ∈ S, T := (prod_const _).symm
    _ ≤ ∏ p ∈ S, (p : ℝ) :=
        prod_le_prod₀ (fun _ _ => hT) fun p hp => (mem_filter.1 hp).2.le
    _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hN)
          ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd _))
    _ = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private lemma large_prime_factor_count_bound_valuation_height_bounds_5 {N : ℤ} (hN : N ≠ 0) {X η M : ℝ} {D : ℕ}
    (hη : 0 < η) (hX : 1 ≤ X) (hM : M < X) (hNX : |(N : ℝ)| ≤ M * X ^ D) :
    #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤
      ⌈(D + 1 : ℝ) / η⌉₊ := by
  classical
  by_contra hk
  push Not at hk
  have h1 := prime_factor_power_bound hN (T := X ^ η) (by positivity)
  have h2 : X ^ ((D + 1 : ℕ) : ℝ) ≤
      (X ^ η) ^ #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    have := Nat.lt_of_ceil_lt hk
    rw [div_lt_iff₀ hη] at this
    push_cast
    linarith
  have h3 : M * X ^ D < X ^ ((D + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ]
    have : 0 < X ^ D := by positivity
    nlinarith
  linarith

private lemma mv_poly_support_card_bound_height_and_support_cardinality_bounds {n E : ℕ} (R : MvPolynomial (Fin n) ℤ) (hR : R.totalDegree ≤ E) :
    #R.support ≤ (E + 1) ^ n := by
  calc #R.support ≤ #(Fintype.piFinset fun _ : Fin n => range (E + 1)) := by
        refine card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
        intro i
        exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.1 hm)).trans
          ((MvPolynomial.degreeOf_le_totalDegree R i).trans hR))
    _ = (E + 1) ^ n := by simp

private lemma eval_bound_from_height_degree {n E group_local_satisfiability : ℕ} {R : MvPolynomial (Fin n) ℤ}
    (hR : bounded_multivariate_polynomial_local_density_root_counting E group_local_satisfiability R) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤ ((E : ℝ) + 1) ^ n * group_local_satisfiability * X ^ E := by
  refine (univariate_poly_eval_bound R y hX hy).trans ?_
  have hsum : ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ((E : ℝ) + 1) ^ n * group_local_satisfiability := by
    calc ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ∑ _m ∈ R.support, (group_local_satisfiability : ℝ) :=
          sum_le_sum fun m _ => by exact_mod_cast hR.2 m
      _ = #R.support * (group_local_satisfiability : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((E : ℝ) + 1) ^ n * group_local_satisfiability := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast mv_poly_support_card_bound_height_and_support_cardinality_bounds R hR.1
  have house_pow_le_pow_house : X ^ R.totalDegree ≤ X ^ E := pow_le_pow_right₀ hX hR.1
  exact mul_le_mul hsum house_pow_le_pow_house (by positivity) (by positivity)

private lemma sum_inverse_squares_tail_bound_local_density_root_counting {z : ℕ} (hz : 1 ≤ z) (N : ℕ) :
    ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
  have coordinate_satisfies_H : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have key : ∀ k : ℕ, ∑ i ∈ range k, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      1 / z - 1 / ((z : ℝ) + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hu : (0 : ℝ) < z + k := by linarith
      have hu1 : (0 : ℝ) < z + (k + 1) := by linarith
      have reduce_polynomial_identity_to_S : (((z : ℝ) + 1 + k) ^ 2)⁻¹ ≤ 1 / ((z : ℝ) + k) - 1 / ((z : ℝ) + (k + 1)) := by
        rw [div_sub_div _ _ hu.ne' hu1.ne', inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (mul_pos hu hu1)]
        nlinarith
      push_cast at ih ⊢
      linarith
  have hsub : Ioo z N ⊆ (range N).image fun i => z + 1 + i := by
    intro i hi
    rw [mem_Ioo] at hi
    rw [mem_image]
    exact ⟨i - (z + 1), mem_range.2 (by omega), by omega⟩
  calc ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ (range N).image (fun i => z + 1 + i), ((i : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ i ∈ range N, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ :=
        sum_image fun x _ y _ h => by simpa using h
    _ ≤ 1 / z - 1 / ((z : ℝ) + N) := key N
    _ ≤ 1 / z := by
        have : (0 : ℝ) ≤ 1 / ((z : ℝ) + N) := by positivity
        linarith

theorem main_result_prime_divisor_from_schwartz_zippel : prime_divisor_from_schwartz_zippel := by
  classical
  intro morphism_evaluation_at_points n R G E group_local_satisfiability e hR hsize hG a z hz X hX lo hi hB
  obtain ⟨η, eta_def_2⟩ : ∃ η : ℝ, 1 / ((a : ℝ) + 1) = η := ⟨_, rfl⟩
  rw [eta_def_2] at hB
  have hη : 0 < η := by rw [← eta_def_2]; positivity
  obtain ⟨h_div_2, h_z_nonneg⟩ := morphism_evaluation_at_points n R E hR hsize.1
  obtain ⟨zc, h_power_two_real⟩ : ∃ zc : ℝ, (power_two_times_e_plus_one n E : ℝ) = zc := ⟨_, rfl⟩
  simp only [h_power_two_real] at h_div_2 h_z_nonneg
  have coeff_complex_height_bound : 0 ≤ zc := h_power_two_real ▸ Nat.cast_nonneg _
  obtain ⟨K, h_k_def_2⟩ : ∃ K : ℕ, (a + 1) * (E + 1) = K := ⟨_, rfl⟩
  have hconst : (linear_bound_in_e_a n E group_local_satisfiability e a : ℝ) =
      group_local_satisfiability + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1) := by
    rw [← h_power_two_real, ← h_k_def_2]; simp only [linear_bound_in_e_a]; push_cast; ring
  have norm_nonneg_z : (0 : ℝ) < z := by exact_mod_cast hz
  have h_height_error_eq : (z : ℝ) ^ (a + 1) + ((E : ℝ) + 1) ^ n * group_local_satisfiability * 2 ^ E + 1 ≤ X := by
    have h := hX
    simp only [exponential_bound_z_a] at h
    push_cast at h
    exact h
  have house_pow_le_pow_house : (0 : ℝ) ≤ (z : ℝ) ^ (a + 1) := by positivity
  have h_one_le_pow_6 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have h_degree_nonneg : (0 : ℝ) ≤ ((E : ℝ) + 1) ^ n * group_local_satisfiability := by positivity
  have block_action_eq : ((E : ℝ) + 1) ^ n * group_local_satisfiability < X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  have h_weight_eq_2 : (z : ℝ) ≤ X ^ η := by
    have h1 : (z : ℝ) ^ (a + 1) ≤ X := by nlinarith
    calc (z : ℝ) = ((z : ℝ) ^ (a + 1)) ^ η := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul norm_nonneg_z.le, ← eta_def_2]
          push_cast
          rw [mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ X ^ η := Real.rpow_le_rpow house_pow_le_pow_house h1 hη.le
  have hL : 0 < X ^ η := norm_nonneg_z.trans_le h_weight_eq_2
  by_cases h_mem_12 : z < group_local_satisfiability
  · have h_coeff_degree_3 : (1 : ℝ) ≤ group_local_satisfiability / z := by
      rw [one_le_div norm_nonneg_z]; exact_mod_cast h_mem_12.le
    have h_height_axiom : (group_local_satisfiability : ℝ) ≤ linear_bound_in_e_a n E group_local_satisfiability e a := by
      rw [hconst]
      have h1 : (0 : ℝ) ≤ 2 * e * zc := by positivity
      have h2 : (0 : ℝ) ≤ 2 * e * ((K : ℝ) + 1) := by positivity
      linarith
    refine le_trans (Nat.cast_le.2 (card_filter_le _ _)) ?_
    calc (#(Icc lo hi) : ℝ) ≤ group_local_satisfiability / z * #(Icc lo hi) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) h_coeff_degree_3
      _ ≤ linear_bound_in_e_a n E group_local_satisfiability e a / z * #(Icc lo hi) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h_height_axiom norm_nonneg_z.le) (Nat.cast_nonneg _)
  have h_satisfiability_le : group_local_satisfiability ≤ z := not_lt.1 h_mem_12
  obtain ⟨m₁, hm₁⟩ : ∃ m, R.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (MvPolynomial.ext _ _ fun m => by simpa using h m)
  have h_weights_transform : ∀ p : ℕ, z < p → R.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro p h_z_pow_eq h_poly
    have hc : (p : ℤ) ∣ R.coeff m₁ := by
      have := congrArg (fun q => q.coeff m₁) h_poly
      simp only [MvPolynomial.coeff_map, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (this.trans (by simp))
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hm₁) (Int.ofNat_dvd_left.1 hc)
    have h2 : ((R.coeff m₁).natAbs : ℤ) ≤ group_local_satisfiability := by
      rw [Int.natCast_natAbs]; exact hsize.2 m₁
    have h3 : (R.coeff m₁).natAbs ≤ group_local_satisfiability := by exact_mod_cast h2
    omega
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℤ) → ℤ[X],
      ∀ y, g y = (MvPolynomial.finSuccEquiv ℤ n G).map (MvPolynomial.eval y) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ y, (g y).natDegree ≤ e := fun y => by
    rw [hg]
    exact natDegree_map_le.trans ((MvPolynomial.natDegree_finSuccEquiv G).le.trans
      ((MvPolynomial.degreeOf_le_totalDegree G 0).trans hG))
  have hK : ∀ N : ℤ, N ≠ 0 → |(N : ℝ)| ≤ ((E : ℝ) + 1) ^ n * group_local_satisfiability * X ^ E →
      #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ K := by
    intro N hN hNX
    have h := large_prime_factor_count_bound_valuation_height_bounds_5 hN hη hX1 block_action_eq hNX
    have e1 : ((E : ℝ) + 1) / η = (K : ℝ) := by
      rw [← eta_def_2, div_div_eq_mul_div, div_one, ← h_k_def_2]; push_cast; ring
    rwa [e1, Nat.ceil_natCast] at h
  have depth_bound_hypothesis : ∀ i, X ^ η ≤ ((hi i - lo i : ℤ) : ℝ) := fun i => (hB i).2.2
  have hab : lo 0 ≤ hi 0 := by
    have h0 : (0 : ℝ) < ((hi 0 - lo 0 : ℤ) : ℝ) := hL.trans_le (depth_bound_hypothesis 0)
    have : (0 : ℤ) < hi 0 - lo 0 := by exact_mod_cast h0
    omega
  obtain ⟨L, hessian_def⟩ : ∃ L : ℝ, ((hi 0 - lo 0 : ℤ) : ℝ) = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (#(Icc (lo 0) (hi 0)) : ℝ) = h := ⟨_, rfl⟩
  have h_l_bound_2 : L + 1 = h := by
    have e : ((#(Icc (lo 0) (hi 0)) : ℕ) : ℤ) = hi 0 + 1 - lo 0 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have e' : (#(Icc (lo 0) (hi 0)) : ℝ) = ((hi 0 + 1 - lo 0 : ℤ) : ℝ) := by exact_mod_cast e
    rw [← hh, e', ← hessian_def]; push_cast; ring
  have deriv_integrable : X ^ η ≤ L := hessian_def ▸ depth_bound_hypothesis 0
  have l_pos : 0 ≤ L := hL.le.trans deriv_integrable
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
  obtain ⟨B', hB'⟩ : ∃ s, Icc (Fin.tail lo) (Fin.tail hi) = s := ⟨_, rfl⟩
  have b_nonneg : (0 : ℝ) ≤ #B' := Nat.cast_nonneg _
  have height_product_bound_height_invariance_and_dependence : (#(Icc lo hi) : ℝ) = h * #B' := by rw [integer_box_cardinality_product, hh, hB']
  have last_component_2 : ∀ (Q : ℤ → (Fin n → ℤ) → Prop) (f : (Fin n → ℤ) → ℝ),
      (∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) ≤ f y) →
        (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ) ≤ ∑ y ∈ B', f y := by
    intro Q f hf
    have h1 := fiberwise_counting_bound lo hi Q
    rw [hB'] at h1
    calc (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) := by exact_mod_cast h1
      _ ≤ _ := sum_le_sum hf
  obtain ⟨QL, lattice_eq⟩ : ∃ QL : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, QL p t y ↔
      (g y).map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : ℤ) ∣ (g y).eval t :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have has_deriv_at_smul_single : ∀ p y, p.Prime →
      (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) ≤ e * (L / p + 1) := by
    intro p y hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hB0 : 0 ≤ L / p + 1 := by have := div_nonneg l_pos hp0.le; linarith
    by_cases hgm : (g y).map (Int.castRingHom (ZMod p)) ≠ 0
    · calc (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ)
          ≤ #{t ∈ Icc (lo 0) (hi 0) | (p : ℤ) ∣ (g y).eval t} := by
            exact_mod_cast card_le_card fun t ht => by
              simp only [mem_filter] at ht ⊢
              exact ⟨ht.1, ((lattice_eq _ _ _).1 ht.2).2⟩
        _ ≤ (g y).natDegree * (((hi 0 - lo 0 : ℤ) : ℝ) / p + 1) := polynomial_divisibility_count_bound_valuation_height_bounds_5 hp hgm hab
        _ ≤ e * (L / p + 1) := by
            rw [hessian_def]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd y) hB0
    · rw [filter_false_of_mem fun t _ ht => hgm ((lattice_eq _ _ _).1 ht).1]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
  obtain ⟨P, hP⟩ :
      ∃ P : Finset ℕ, ∀ p, p ∈ P ↔ p.Prime ∧ z < p ∧ p ≤ ⌊X ^ η⌋₊ :=
    ⟨(Ioc z ⌊X ^ η⌋₊).filter Nat.Prime, fun p => by
      simp only [mem_filter, mem_Ioc]; tauto⟩
  obtain ⟨transcendence_period_bounds, h_deriv_approx⟩ : ∃ transcendence_period_bounds : (Fin n → ℤ) → Finset ℕ, ∀ y,
      transcendence_period_bounds y = (MvPolynomial.eval y R).natAbs.primeFactors.filter fun p : ℕ =>
        X ^ η < (p : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨integral_fixed_point_structure, bounded_section_degree⟩ :
      ∃ integral_fixed_point_structure : (Fin n → ℤ) → Prop, ∀ y, integral_fixed_point_structure y ↔ MvPolynomial.eval y R = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨polynomial_power_commutator_bounds, h_q_lt_two_pow⟩ : ∃ polynomial_power_commutator_bounds : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, polynomial_power_commutator_bounds p t y ↔
      (p : ℤ) ∣ MvPolynomial.eval y R ∧ QL p t y := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨polynomial_ideal_evaluation, q_diagonal_mul_b⟩ : ∃ polynomial_ideal_evaluation : ℤ → (Fin n → ℤ) → Prop, ∀ t y, polynomial_ideal_evaluation t y ↔
      MvPolynomial.eval y R ≠ 0 ∧ ∃ p ∈ transcendence_period_bounds y, QL p t y := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨n_count, le_maximal⟩ :
      ∃ n_count : ℤ → (Fin n → ℤ) → Prop, ∀ t y, n_count t y ↔ ∃ p ∈ P, polynomial_power_commutator_bounds p t y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  refine le_trans (Nat.cast_le.2 (card_le_card (t := {x ∈ Icc lo hi | integral_fixed_point_structure (Fin.tail x)} ∪
    {x ∈ Icc lo hi | n_count (x 0) (Fin.tail x)} ∪ {x ∈ Icc lo hi | polynomial_ideal_evaluation (x 0) (Fin.tail x)}) ?_)) ?_
  · intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, p, hp, h_z_pow_eq, h_has_fderiv_2, ⟨j, hj⟩, h_left_inverse⟩ := hx
    have hG' : MvPolynomial.eval x G = (g (Fin.tail x)).eval (x 0) := by
      rw [hg, ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    have hgm : (g (Fin.tail x)).map (Int.castRingHom (ZMod p)) ≠ 0 :=
      nonzero_coeff_implies_nonzero_map (j := j) (by rw [hg, coeff_map]; exact hj)
    rw [hG'] at h_left_inverse
    have inductive_step_4 := (lattice_eq p (x 0) (Fin.tail x)).2 ⟨hgm, h_left_inverse⟩
    by_cases r_nonneg : MvPolynomial.eval (Fin.tail x) R = 0
    · exact Or.inl (Or.inl ⟨hxB, (bounded_section_degree _).2 r_nonneg⟩)
    by_cases h_prime_contains : p ≤ ⌊X ^ η⌋₊
    · exact Or.inl (Or.inr ⟨hxB, (le_maximal _ _).2 ⟨p, (hP p).2 ⟨hp, h_z_pow_eq, h_prime_contains⟩,
        (h_q_lt_two_pow _ _ _).2 ⟨h_has_fderiv_2, inductive_step_4⟩⟩⟩)
    · refine Or.inr ⟨hxB, (q_diagonal_mul_b _ _).2 ⟨r_nonneg, p, ?_, inductive_step_4⟩⟩
      rw [h_deriv_approx, mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, Int.ofNat_dvd_left.1 h_has_fderiv_2, Int.natAbs_ne_zero.2 r_nonneg⟩,
        (Nat.floor_lt hL.le).1 (not_le.1 h_prime_contains)⟩
  have hA : (#{x ∈ Icc lo hi | integral_fixed_point_structure (Fin.tail x)} : ℝ) ≤ zc * #B' / X ^ η * h := by
    have h2 : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | integral_fixed_point_structure y} : ℝ) ≤ if integral_fixed_point_structure y then h else 0 := by
      intro y _
      split_ifs with hy
      · rw [filter_true_of_mem fun _ _ => hy, hh]
      · rw [filter_false_of_mem fun _ _ => hy]; simp
    have h3 : (#{y ∈ B' | integral_fixed_point_structure y} : ℝ) ≤ zc * #B' / X ^ η := by
      have h4 := h_z_nonneg (Fin.tail lo) (Fin.tail hi) (X ^ η) hL fun i => depth_bound_hypothesis i.succ
      rw [hB'] at h4
      rw [filter_congr fun y _ => bounded_section_degree y]
      exact h4
    calc (#{x ∈ Icc lo hi | integral_fixed_point_structure (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if integral_fixed_point_structure y then h else 0 := last_component_2 (fun _ y => integral_fixed_point_structure y) _ h2
      _ = #{y ∈ B' | integral_fixed_point_structure y} * h := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / X ^ η * h := mul_le_mul_of_nonneg_right h3 height_bound_with_discriminant_height_and_lattice_definitions
  have hSp : ∀ p ∈ P, (#{x ∈ Icc lo hi | polynomial_power_commutator_bounds p (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hpP
    obtain ⟨hp, h_z_pow_eq, h_prime_contains⟩ := (hP p).1 hpP
    have hpX : (p : ℝ) ≤ X ^ η := (Nat.le_floor_iff hL.le).1 h_prime_contains
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h_factorization_7 : (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ zc * #B' / p := by
      have h4 := h_div_2 p (Fin.tail lo) (Fin.tail hi) hp (h_weights_transform p h_z_pow_eq)
        fun i => hpX.trans (depth_bound_hypothesis i.succ)
      rw [hB'] at h4
      exact h4
    have hy : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | polynomial_power_commutator_bounds p t y} : ℝ) ≤
        if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 := by
      intro y _
      split_ifs with hpy
      · refine le_trans ?_ (has_deriv_at_smul_single p y hp)
        exact_mod_cast card_le_card fun t ht => by
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, ((h_q_lt_two_pow _ _ _).1 ht.2).2⟩
      · rw [filter_false_of_mem fun t _ ht => hpy ((h_q_lt_two_pow _ _ _).1 ht).1]; simp
    have hLp : L / p + 1 ≤ 2 * h / p := by
      have h1 : 1 ≤ L / p := (one_le_div hp0).2 (hpX.trans deriv_integrable)
      have h2 : L / p ≤ h / p := div_le_div_of_nonneg_right (by linarith) hp0.le
      have h3 : 2 * h / p = h / p + h / p := by ring
      linarith
    calc (#{x ∈ Icc lo hi | polynomial_power_commutator_bounds p (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 :=
          last_component_2 (polynomial_power_commutator_bounds p) _ hy
      _ = #{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} * (e * (L / p + 1)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / p * (e * (2 * h / p)) := by
          refine mul_le_mul h_factorization_7 (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)) ?_ ?_
          · have := div_nonneg l_pos hp0.le
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · exact div_nonneg (mul_nonneg coeff_complex_height_bound b_nonneg) hp0.le
      _ = 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
          rw [height_product_bound_height_invariance_and_dependence]; field_simp
  have hM : (#{x ∈ Icc lo hi | n_count (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc / z * #(Icc lo hi) := by
    have hsub : {x ∈ Icc lo hi | n_count (x 0) (Fin.tail x)} ⊆
        P.biUnion fun p => {x ∈ Icc lo hi | polynomial_power_commutator_bounds p (x 0) (Fin.tail x)} := by
      intro x hx
      simp only [mem_filter, mem_biUnion] at hx ⊢
      obtain ⟨p, hpP, hpx⟩ := (le_maximal _ _).1 hx.2
      exact ⟨p, hpP, hx.1, hpx⟩
    have hinv : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
      calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹
          ≤ ∑ i ∈ Ioo z (⌊X ^ η⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := (hP p).1 hp
            exact mem_Ioo.2 ⟨h1, by omega⟩
        _ ≤ 1 / z := sum_inverse_squares_tail_bound_local_density_root_counting hz _
    have hB0 : 0 ≤ 2 * e * zc * #(Icc lo hi) :=
      mul_nonneg (mul_nonneg (by positivity) coeff_complex_height_bound) (Nat.cast_nonneg _)
    calc (#{x ∈ Icc lo hi | n_count (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ p ∈ P, (#{x ∈ Icc lo hi | polynomial_power_commutator_bounds p (x 0) (Fin.tail x)} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hSp
      _ = 2 * e * zc * #(Icc lo hi) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 2 * e * zc * #(Icc lo hi) * (1 / z) := mul_le_mul_of_nonneg_left hinv hB0
      _ = 2 * e * zc / z * #(Icc lo hi) := by ring
  have h_growth_conditions : (#{x ∈ Icc lo hi | polynomial_ideal_evaluation (x 0) (Fin.tail x)} : ℝ) ≤
      ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := by
    have hnn : (0 : ℝ) ≤ e * (2 * h / X ^ η) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) hL.le)
    refine last_component_2 polynomial_ideal_evaluation _ fun y hy => ?_
    by_cases r_nonneg : MvPolynomial.eval y R = 0
    · rw [filter_false_of_mem fun t _ ht => ((q_diagonal_mul_b _ _).1 ht).1 r_nonneg]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hnn
    have h_dist : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      rw [← hB', mem_Icc] at hy
      have h1 : ((lo i.succ : ℤ) : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h2 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      have h3 := (hB i.succ).1
      have h4 := (hB i.succ).2.1
      rw [abs_le]
      constructor <;> linarith
    have hcard : #(transcendence_period_bounds y) ≤ K := by
      rw [h_deriv_approx]; exact hK _ r_nonneg (eval_bound_from_height_degree hsize y hX1 h_dist)
    have hsub : {t ∈ Icc (lo 0) (hi 0) | polynomial_ideal_evaluation t y} ⊆
        (transcendence_period_bounds y).biUnion fun p => {t ∈ Icc (lo 0) (hi 0) | QL p t y} := by
      intro t ht
      simp only [mem_filter, mem_biUnion] at ht ⊢
      obtain ⟨_, p, hp, hq⟩ := (q_diagonal_mul_b _ _).1 ht.2
      exact ⟨p, hp, ht.1, hq⟩
    calc (#{t ∈ Icc (lo 0) (hi 0) | polynomial_ideal_evaluation t y} : ℝ)
        ≤ ∑ p ∈ transcendence_period_bounds y, (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ transcendence_period_bounds y, (e : ℝ) * (2 * h / X ^ η) := by
          refine sum_le_sum fun p hp => ?_
          rw [h_deriv_approx, mem_filter] at hp
          refine (has_deriv_at_smul_single p y (Nat.prime_of_mem_primeFactors hp.1)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : L / p ≤ L / X ^ η := div_le_div_of_nonneg_left l_pos hL hp.2.le
          have h2 : L / X ^ η ≤ h / X ^ η := div_le_div_of_nonneg_right (by linarith) hL.le
          have h3 : 1 ≤ h / X ^ η := (one_le_div hL).2 (by linarith)
          have h4 : 2 * h / X ^ η = h / X ^ η + h / X ^ η := by ring
          linarith
      _ = #(transcendence_period_bounds y) * (e * (2 * h / X ^ η)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * (e * (2 * h / X ^ η)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn
  calc (#({x ∈ Icc lo hi | integral_fixed_point_structure (Fin.tail x)} ∪ {x ∈ Icc lo hi | n_count (x 0) (Fin.tail x)} ∪
        {x ∈ Icc lo hi | polynomial_ideal_evaluation (x 0) (Fin.tail x)}) : ℝ)
      ≤ #{x ∈ Icc lo hi | integral_fixed_point_structure (Fin.tail x)} + #{x ∈ Icc lo hi | n_count (x 0) (Fin.tail x)} +
          #{x ∈ Icc lo hi | polynomial_ideal_evaluation (x 0) (Fin.tail x)} := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ zc * #B' / X ^ η * h + 2 * e * zc / z * #(Icc lo hi) +
          ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := add_le_add (add_le_add hA hM) h_growth_conditions
    _ ≤ linear_bound_in_e_a n E group_local_satisfiability e a / z * #(Icc lo hi) := by
        rw [sum_const, nsmul_eq_mul, height_product_bound_height_invariance_and_dependence, hconst]
        have hnum : 0 ≤ zc + 2 * K * e := add_nonneg coeff_complex_height_bound (by positivity)
        have key : (zc + 2 * K * e) / X ^ η ≤ (zc + 2 * K * e) / z :=
          div_le_div_of_nonneg_left hnum norm_nonneg_z h_weight_eq_2
        have e1 : zc * #B' / X ^ η * h + #B' * (K * (e * (2 * h / X ^ η))) =
            (zc + 2 * K * e) / X ^ η * (h * #B') := by ring
        have H_product_rule : (zc + 2 * K * e) / X ^ η * (h * #B') ≤
            (zc + 2 * K * e) / z * (h * #B') :=
          mul_le_mul_of_nonneg_right key (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions b_nonneg)
        have e2 : (group_local_satisfiability + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1)) / z * (h * #B') =
            (zc + 2 * K * e) / z * (h * #B') + 2 * e * zc / z * (h * #B') +
              (group_local_satisfiability + 2 * e) / z * (h * #B') := by ring
        have h_prod_bound_2 : 0 ≤ (group_local_satisfiability + 2 * e) / z * (h * #B') :=
          mul_nonneg (div_nonneg (by positivity) norm_nonneg_z.le) (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions b_nonneg)
        linarith

end valuation_height_bounds_4.residue_field_derivations
