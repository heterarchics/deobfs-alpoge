import Proofs.padic_root_of_unity
import Proofs.sigma_type_block_decomposition
import Proofs.lattice_gaussian_sum_bounds

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
section

def nsmul_add_subgroup (n : Type) (m : ℕ) : AddSubgroup (rational_pair_type n) :=
  (integer_lattice_subgroup n).comap (nsmulAddMonoidHom m)

omit [Fintype n] [DecidableEq n] in
theorem nsmul_subgroup_monotone {m m' : ℕ} (h : m ∣ m') :
    nsmul_add_subgroup n m ≤ nsmul_add_subgroup n m' := fun a ha => by
  obtain ⟨c, rfl⟩ := h
  change (m * c) • a ∈ integer_lattice_subgroup n
  rw [mul_comm, mul_smul]
  exact (integer_lattice_subgroup n).nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem rational_scaling_membership {m r : ℕ} (hr : r ≠ 0) {a : rational_pair_type n}
    (h : a ∈ nsmul_add_subgroup n m) : (r : ℚ)⁻¹ • a ∈ nsmul_add_subgroup n (m * r) := by
  change (m * r) • _ ∈ integer_lattice_subgroup n
  rwa [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ (Nat.cast_ne_zero.2 hr)]

omit [DecidableEq n] in
theorem finite_coset_cover_gaussian_sum_identities {m : ℕ} (hm : m ≠ 0) :
    ∃ F : Set (rational_pair_type n), F.Finite ∧ ∀ a ∈ nsmul_add_subgroup n m, ∃ t ∈ F,
      a - t ∈ integer_lattice_subgroup n := by
  let A : Set ℚ := (fun k : ℤ => (k : ℚ) / m) '' Set.Ico 0 m
  have hA : A.Finite := (Set.finite_Ico _ _).image _
  have m0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have k : ∀ x : ℚ, m • x ∈ AddSubgroup.zmultiples (1 : ℚ) →
      ∃ t ∈ A, x - t ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x ⟨z, hz⟩
    refine ⟨_, ⟨z % m, ⟨Int.emod_nonneg _ m0, Int.emod_lt_of_pos _ (by omega)⟩, rfl⟩, z / m, ?_⟩
    have := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv z m)
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz ⊢
    have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    field_simp
    linear_combination this + hz
  refine ⟨_, (Set.Finite.pi' fun _ : n => hA).prod (Set.Finite.pi' fun _ : n => hA), fun a ha => ?_⟩
  choose t t1 t2 using fun i => k _ (ha.1 i trivial)
  choose s s1 s2 using fun i => k _ (ha.2 i trivial)
  exact ⟨(t, s), ⟨t1, s1⟩, fun i _ => t2 i, fun i _ => s2 i⟩

omit [DecidableEq n] in
theorem lattice_periodic_max_exists {m : ℕ} (hm : m ≠ 0) {g : rational_pair_type n →
    ℝ} (hg : ∀ a, ∀ l ∈ integer_lattice_subgroup n, g (a + l) = g a) :
    ∃ a ∈ nsmul_add_subgroup n m, ∀ a' ∈ nsmul_add_subgroup n m, g a' ≤ g a := by
  obtain ⟨F, f1, f2⟩ := finite_coset_cover_gaussian_sum_identities (n := n) hm
  have : (g '' nsmul_add_subgroup n m).Finite := (f1.image g).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, t1, t2⟩ := f2 a ha
    exact ⟨t, t1, by rw [← hg t _ t2, add_sub_cancel]⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this ⟨_, 0, zero_mem _, rfl⟩
  exact ⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩

theorem bounded_discrete_extremum {A : Type} {ρ m M : ℝ} (hρ : 1 < ρ) (hm : 0 < m)
    {S : Set A} (hS : S.Nonempty)
    {g : A → ℝ} (h : ∀ a ∈ S, m ≤ g a ∧ g a ≤ M ∧ (g a = 0 ∨ ∃ z : ℤ, g a = ρ ^ z)) :
    (∃ a ∈ S, ∀ a' ∈ S, g a' ≤ g a) ∧ ∃ a ∈ S, ∀ a' ∈ S, g a ≤ g a' := by
  obtain ⟨z₁, h₁, -⟩ := exists_mem_Ico_zpow hm hρ
  obtain ⟨z₂, -, h₂⟩ := exists_mem_Ico_zpow (hm.trans_le (le_max_left m M)) hρ
  have : (g '' S).Finite := ((Set.finite_Icc z₁ (z₂ + 1)).image (ρ ^ ·)).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma | ⟨z, unit_shift_lemma⟩⟩ := h a ha
    · linarith
    · rw [unit_shift_lemma] at ceiling_quotient_formula degree_formula_local_embedding_approximation
      exact ⟨z, ⟨(zpow_le_zpow_iff_right₀ hρ).1 (h₁.trans ceiling_quotient_formula), (zpow_le_zpow_iff_right₀ hρ).1
        (degree_formula_local_embedding_approximation.trans ((le_max_right m M).trans h₂.le))⟩, unit_shift_lemma.symm⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this (hS.image g)
  obtain ⟨_, ⟨b, hb, rfl⟩, k'⟩ := Set.exists_min_image _ id this (hS.image g)
  exact ⟨⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩, b, hb, fun a' h => k' _ ⟨a', h, rfl⟩⟩

omit [DecidableEq n] in
theorem bounded_function_max_on_subgroup {q : ℕ} {f : rational_pair_type n → ℝ} (pair_zero_eq_encode_decode_state : ∀ a,
    0 ≤ f a) (f1 : ∀ a, f (-a) = f a)
    (f2 : ∀ a, ∀ l ∈ integer_lattice_subgroup n, f (a + l) = f a)
    (local_term_lattice_bound : ∀ z c s, s = ((q + 2 : ℕ) : ℚ)⁻¹ • (z + (2 * q + 3) • c) →
      ∃ β ∈ nsmul_add_subgroup n (q + 2),
      f z * f c ^ (2 * q + 3) ≤ f (z - s + β) * f (c - s + β) ^ (2 * q + 3))
    (galois_root_adjoin : ∀ a b c s, s = b + ((q + 2 : ℕ) : ℚ)⁻¹ • q • c → ∃ β ∈ nsmul_add_subgroup n (q + 2),
      f a * (f a * (f b ^ (q + 2) * f c ^ q)) ≤
        f (a - s + β) * (f (-a - s + β) * (f (b - s + β) ^ (q + 2) * f (c - s + β) ^ q)))
    {j : ℕ} {C : ℝ} (hl : ∀ a, ∀ b ∈ nsmul_add_subgroup n ((q + 2) ^ (j + 1)),
      ∃ b' ∈ nsmul_add_subgroup n ((q + 2) ^ j), 0 < f (a + b') ∧ f (a + b) ≤ C * f (a + b'))
    {N : ℕ} (hN : N ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    (frame_derivative_formula : ∀ i, ∀ a ∈ nsmul_add_subgroup n (N * (q + 2) ^ i), f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z) :
    ∃ M, 0 < M ∧ ∀ a ∈ nsmul_add_subgroup n N, (∀ b ∈ nsmul_add_subgroup n (q + 2), f (a + b) ≤ M) ∧
      ∃ b ∈ nsmul_add_subgroup n (q + 2), f (a + b) = M := by
  set r := q + 2 with hr
  have poly_f : r ≠ 0 := by omega
  have linear_map_precompose_q : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 poly_f
  have p0 : ∀ i, r ^ i ≠ 0 := fun i => pow_ne_zero i poly_f
  let W : ℕ → AddSubgroup (rational_pair_type n) := fun i => nsmul_add_subgroup n (N * r ^ i)
  have valuation_height_diophantine_approximation : Monotone W :=
    fun i i' h => nsmul_subgroup_monotone (mul_dvd_mul_left N (pow_dvd_pow r h))
  have filtration_structure_module_map_teichmuller_2 : ∀ {i i'}, i ≤ i' → nsmul_add_subgroup n (r ^ i) ≤ W i' := fun h =>
    nsmul_subgroup_monotone ((pow_dvd_pow r h).mul_left N)
  have L1 : ∀ i, nsmul_add_subgroup n r ≤ nsmul_add_subgroup n (r ^ (i + 1)) :=
    fun i => nsmul_subgroup_monotone (dvd_pow_self r i.succ_ne_zero)
  have approximation_exponent_transfer : ∀ {i a}, a ∈ nsmul_add_subgroup n (r ^ i) →
    (r : ℚ)⁻¹ • a ∈ nsmul_add_subgroup n (r ^ (i + 1)) := fun h => rational_scaling_membership poly_f h
  let V := ⨆ i, W i
  have adjoin_element_lifting : ∀ {a}, a ∈ V ↔ ∃ i, a ∈ W i := AddSubgroup.mem_iSup_of_directed valuation_height_diophantine_approximation.directed_le
  have theta_abelian_variety_heights : ∀ {i}, nsmul_add_subgroup n (r ^ i) ≤ V := fun {i} => (filtration_structure_module_map_teichmuller_2 le_rfl).trans (le_iSup W i)
  have h_height_le_variety : nsmul_add_subgroup n r ≤ V := (L1 0).trans theta_abelian_variety_heights
  have mf_truncation : ∀ {a}, a ∈ V → (r : ℚ)⁻¹ • a ∈ V := fun h => by
    obtain ⟨i, hi⟩ := adjoin_element_lifting.1 h
    exact adjoin_element_lifting.2 ⟨i + 1, by
      simpa only [W, pow_succ, mul_assoc] using rational_scaling_membership poly_f hi⟩
  have h_special_element : ∀ a ∈ V, f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z := fun a h => (adjoin_element_lifting.1 h).elim fun i => frame_derivative_formula i a
  choose B sl2_triple_module_conversion etale_lifting using fun i a => lattice_periodic_max_exists (p0 i) (g := fun b =>
    f (a + b))
    fun b l hl => by rw [← add_assoc, f2 _ l hl]
  let φ : ℕ → rational_pair_type n → ℝ := fun i a => f (a + B i a)
  have swap_fin_two_bounded_poly_construction : ∀ a b, ∀ l ∈ integer_lattice_subgroup n, f (a + l + b) = f (a + b) := fun a b l hl => by
    rw [add_right_comm, f2 _ l hl]
  have alg_hom_def : ∀ i a, ∀ l ∈ integer_lattice_subgroup n, φ i (a + l) = φ i a := fun i a l hl => le_antisymm
    ((swap_fin_two_bounded_poly_construction a _ l hl).trans_le (etale_lifting i a _ (sl2_triple_module_conversion i _)))
    ((swap_fin_two_bounded_poly_construction a _ l hl).symm.trans_le (etale_lifting i (a + l) _ (sl2_triple_module_conversion i a)))
  obtain ⟨c₀, c1, c2, -⟩ := hl 0 0 (zero_mem _)
  rw [zero_add] at c2
  have up : ∃ K, ∀ a ∈ V, f a ≤ K := by
    refine ⟨max 1 (φ (j + 1) 0 ^ (q + 3) / f c₀ ^ q), fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := adjoin_element_lifting.1 h
    obtain ⟨a, a1, a2⟩ :=
      lattice_periodic_max_exists (mul_ne_zero hN (p0 (i + j + 1))) f2
    refine (a2 a' (valuation_height_diophantine_approximation (by omega) hi)).trans (le_max_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_))
    replace h1 := (not_le.1 h1).le
    obtain ⟨β, exponential_size_bound, product_le_exponential⟩ := galois_root_adjoin a a c₀ _ rfl
    have t1 := approximation_exponent_transfer (nsmul_mem c1 q)
    generalize (r : ℚ)⁻¹ • q • c₀ = t at t1 product_le_exponential
    have t2 : t ∈ W (i + j + 1) := filtration_structure_module_map_teichmuller_2 (by omega) t1
    have card_le_two_pow_threshold : β ∈ W (i + j + 1) := filtration_structure_module_map_teichmuller_2 (by omega) (L1 j exponential_size_bound)
    have e1 : f (a - (a + t) + β) ≤ φ (j + 1) 0 := by
      convert etale_lifting (j + 1) 0 _ (sub_mem (L1 j exponential_size_bound) t1) using 2
      abel
    have e2 := a2 _ (add_mem (sub_mem (neg_mem a1) (add_mem a1 t2)) card_le_two_pow_threshold)
    have eval_one_neg_three_sum_twelve := a2 _ (add_mem (sub_mem (filtration_structure_module_map_teichmuller_2 (by omega) c1) (add_mem a1 t2)) card_le_two_pow_threshold)
    have eval_one_plus_three_sum_twelve : f a ^ (q + 1) * (f a ^ 3 * f c₀ ^ q) ≤ f a ^ (q + 1) * φ (j + 1) 0 ^ (q + 3) := by
      calc _ = f a * (f a * (f a ^ r * f c₀ ^ q)) := by rw [hr]; ring
        _ ≤ φ (j + 1) 0 * (f a * (φ (j + 1) 0 ^ r * f a ^ q)) := product_le_exponential.trans (mul_le_mul e1
          (mul_le_mul e2 (mul_le_mul (pow_le_pow_left₀ (pair_zero_eq_encode_decode_state _) e1 _) (pow_le_pow_left₀ (pair_zero_eq_encode_decode_state _) eval_one_neg_three_sum_twelve _)
            (pow_nonneg (pair_zero_eq_encode_decode_state _) _) (pow_nonneg (pair_zero_eq_encode_decode_state _) _)) (mul_nonneg (pow_nonneg (pair_zero_eq_encode_decode_state _) _)
              (pow_nonneg (pair_zero_eq_encode_decode_state _) _)) (pair_zero_eq_encode_decode_state _)) (mul_nonneg (pair_zero_eq_encode_decode_state _) (mul_nonneg (pow_nonneg (pair_zero_eq_encode_decode_state _) _)
                (pow_nonneg (pair_zero_eq_encode_decode_state _) _))) (pair_zero_eq_encode_decode_state _))
        _ = _ := by rw [hr]; ring
    rw [le_div_iff₀ (pow_pos c2 q)]
    refine le_trans ?_ (le_of_mul_le_mul_left eval_one_plus_three_sum_twelve (pow_pos (by linarith) _))
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 three_ne_zero) (pow_pos c2 q).le
  obtain ⟨K, hK⟩ := up
  obtain ⟨⟨c, ⟨base_exp_two_b_pow_b, matrix_divisibility_implies_subspace_preservation⟩, four_element_fin_vector⟩, -⟩ :=
    bounded_discrete_extremum hρ c2 (S := {a | a ∈ V ∧ f c₀ ≤ f a})
    ⟨c₀, theta_abelian_variety_heights c1, le_rfl⟩ fun a h => ⟨h.2, hK a h.1, h_special_element a h.1⟩
  have M0 : 0 < f c := c2.trans_le matrix_divisibility_implies_subspace_preservation
  have hM : ∀ a ∈ V, f a ≤ f c := fun a h =>
    (le_total (f c₀) (f a)).elim (fun k => four_element_fin_vector a ⟨h, k⟩) fun k => k.trans matrix_divisibility_implies_subspace_preservation
  have I : ∀ i, ∀ a ∈ V, ∀ y ∈ V, φ i (r • (y - a) - (2 * q + 3) • y) * f y ^ (2 * q + 3) ≤
      f c * φ (i + 1) a ^ (2 * q + 3) := fun i a ha y hy => by
    have h_z_in_v_2 : r • (y - a) - (2 * q + 3) • y ∈ V :=
      sub_mem (nsmul_mem (sub_mem hy ha) _) (nsmul_mem hy _)
    have x1 := sl2_triple_module_conversion i (r • (y - a) - (2 * q + 3) • y)
    obtain ⟨β, exponential_size_bound, product_le_exponential⟩ := local_term_lattice_bound (r • (y - a) - (2 * q + 3) • y + B i (r • (y - a) - (2 * q + 3) • y)) y
      (y - a + (r : ℚ)⁻¹ • B i (r • (y - a) - (2 * q + 3) • y)) (by
        rw [add_right_comm, sub_add_cancel, smul_add, ← Nat.cast_smul_eq_nsmul ℚ r,
          inv_smul_smul₀ linear_map_precompose_q])
    refine product_le_exponential.trans (mul_le_mul (hM _ (add_mem (sub_mem (add_mem h_z_in_v_2 (theta_abelian_variety_heights x1))
      (add_mem (sub_mem hy ha) (theta_abelian_variety_heights (approximation_exponent_transfer x1)))) (h_height_le_variety exponential_size_bound))) (pow_le_pow_left₀ (pair_zero_eq_encode_decode_state _) ?_ _)
      (pow_nonneg (pair_zero_eq_encode_decode_state _) _) M0.le)
    exact (congrArg f (by abel)).trans_le (etale_lifting (i + 1) a _ (sub_mem (L1 i exponential_size_bound) (approximation_exponent_transfer x1)))
  have phi_is_nonzero : ∀ a, 0 < φ j a := fun a => by
    obtain ⟨b, ceiling_quotient_formula, degree_formula_local_embedding_approximation, -⟩ := hl a 0 (zero_mem _)
    exact degree_formula_local_embedding_approximation.trans_le (etale_lifting j a b ceiling_quotient_formula)
  have phi_succ_le_max : ∀ a, φ (j + 1) a ≤ max C 1 * φ j a := fun a => by
    obtain ⟨b, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := hl a _ (sl2_triple_module_conversion (j + 1) a)
    exact unit_shift_lemma.trans (mul_le_mul (le_max_left _ _) (etale_lifting j a b ceiling_quotient_formula) degree_formula_local_embedding_approximation.le (by positivity))
  have lo : ∃ m, 0 < m ∧ ∀ a ∈ V, m ≤ φ j a := by
    refine ⟨min 1 (f c₀ ^ (2 * q + 3) / (f c * max C 1 ^ (2 * q + 3))), by positivity,
      fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := adjoin_element_lifting.1 h
    obtain ⟨a, a1, a2⟩ :=
      lattice_periodic_max_exists (mul_ne_zero hN (p0 (i + j))) (g := fun a =>
      -φ j a)
      fun a l hl => by rw [alg_hom_def j a l hl]
    simp only [neg_le_neg_iff] at a2
    refine le_trans (min_le_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_)) (a2 a' (valuation_height_diophantine_approximation (by omega) hi))
    replace h1 := (not_le.1 h1).le
    have shifted_cl_index : c₀ ∈ W (i + j) := filtration_structure_module_map_teichmuller_2 (by omega) c1
    have e1 := a2 _ (sub_mem (nsmul_mem (sub_mem shifted_cl_index a1) r) (nsmul_mem shifted_cl_index (2 * q + 3)))
    have e2 := I j a (le_iSup W _ a1) c₀ (theta_abelian_variety_heights c1)
    have eval_one_neg_three_sum_twelve := phi_is_nonzero a
    have eval_one_plus_three_sum_twelve : φ j a * f c₀ ^ (2 * q + 3) ≤
        φ j a * (φ j a ^ (2 * q + 2) * (f c * max C 1 ^ (2 * q + 3))) :=
      calc _ ≤ _ := mul_le_mul_of_nonneg_right e1 (pow_pos c2 _).le
        _ ≤ _ := e2
        _ ≤ f c * (max C 1 * φ j a) ^ (2 * q + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pair_zero_eq_encode_decode_state _) (phi_succ_le_max a) _) M0.le
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    exact (le_of_mul_le_mul_left eval_one_plus_three_sum_twelve eval_one_neg_three_sum_twelve).trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one eval_one_neg_three_sum_twelve.le h1 (by omega)) (by positivity))
  obtain ⟨m, m0, hm⟩ := lo
  have val : ∀ i, ∀ a ∈ V, m ≤ φ (j + i) a ∧ φ (j + i) a ≤ f c ∧
      (φ (j + i) a = 0 ∨ ∃ z : ℤ, φ (j + i) a = ρ ^ z) := fun i a h =>
    ⟨(hm a h).trans (etale_lifting _ a _ (nsmul_subgroup_monotone (pow_dvd_pow r (by omega)) (sl2_triple_module_conversion j a))),
      hM _ (add_mem h (theta_abelian_variety_heights (sl2_triple_module_conversion _ _))), h_special_element _ (add_mem h (theta_abelian_variety_heights (sl2_triple_module_conversion _ _)))⟩
  choose u u1 primrec_snd_unpair using fun i =>
    (bounded_discrete_extremum hρ m0 (S := (V : Set (rational_pair_type n))) ⟨0,
      V.zero_mem⟩ (val i)).2
  obtain ⟨⟨i, -, hi⟩, -⟩ := bounded_discrete_extremum hρ m0 (S := Set.univ) ⟨0, trivial⟩
    (g := fun i => φ (j + i) (u i)) fun i _ => val i _ (u1 i)
  have top : ∀ a ∈ V, ∃ x ∈ nsmul_add_subgroup n (r ^ (j + (i + 1))), f (a + x) = f c := fun a h => by
    refine ⟨_, sl2_triple_module_conversion _ a, le_antisymm (val (i + 1) a h).2.1 (le_trans ?_ (primrec_snd_unpair (i + 1) a h))⟩
    have e1 := I (j + i) _ (u1 (i + 1)) c base_exp_two_b_pow_b
    have e2 := (hi (i + 1) trivial).trans (primrec_snd_unpair i _ (sub_mem (nsmul_mem (sub_mem base_exp_two_b_pow_b (u1 (i + 1))) r)
      (nsmul_mem base_exp_two_b_pow_b (2 * q + 3))))
    have eval_one_neg_three_sum_twelve := m0.trans_le (val (i + 1) _ (u1 (i + 1))).1
    have eval_one_plus_three_sum_twelve := (mul_le_mul_of_nonneg_right e2 (pow_pos M0 (2 * q + 3)).le).trans e1
    change _ ≤ f c * φ (j + (i + 1)) _ ^ _ at eval_one_plus_three_sum_twelve
    generalize φ (j + (i + 1)) (u (i + 1)) = μ at eval_one_neg_three_sum_twelve eval_one_plus_three_sum_twelve
    refine le_of_pow_le_pow_left₀ (n := 2 * q + 2) (by omega) eval_one_neg_three_sum_twelve.le
      (le_of_mul_le_mul_left ?_ (mul_pos eval_one_neg_three_sum_twelve M0))
    exact (by ring : _ = _).trans_le (eval_one_plus_three_sum_twelve.trans_eq (by ring))
  have tV := mf_truncation (nsmul_mem base_exp_two_b_pow_b q)
  have step : ∀ a ∈ V, ∀ b ∈ V, f a = f c → f b = f c →
      ∃ β ∈ nsmul_add_subgroup n r, f (a - (b + (r : ℚ)⁻¹ • q • c) + β) = f c :=
        fun a ha b hb e e' => by
    obtain ⟨β, exponential_size_bound, product_le_exponential⟩ := galois_root_adjoin a b c _ rfl
    have k : ∀ x ∈ V, f (x - (b + (r : ℚ)⁻¹ • q • c) + β) ≤ f c := fun x hx =>
      hM _ (add_mem (sub_mem hx (add_mem hb tV)) (h_height_le_variety exponential_size_bound))
    refine ⟨β, exponential_size_bound, le_antisymm (k a ha) (le_of_mul_le_mul_right (a := f c * (f c ^ r * f c ^ q))
      ?_ (by positivity))⟩
    rw [e, e'] at product_le_exponential
    refine product_le_exponential.trans (mul_le_mul_of_nonneg_left (mul_le_mul (k _ (neg_mem ha)) (mul_le_mul
      (pow_le_pow_left₀ (pair_zero_eq_encode_decode_state _) (k b hb) _) (pow_le_pow_left₀ (pair_zero_eq_encode_decode_state _) (k c base_exp_two_b_pow_b) _)
      (pow_nonneg (pair_zero_eq_encode_decode_state _) _) (by positivity)) (mul_nonneg (pow_nonneg (pair_zero_eq_encode_decode_state _) _)
        (pow_nonneg (pair_zero_eq_encode_decode_state _) _)) M0.le) (pair_zero_eq_encode_decode_state _))
  generalize (r : ℚ)⁻¹ • q • c = t at tV step
  let H : rational_pair_type n → Prop := fun a => a ∈ V ∧ ∃ β ∈ nsmul_add_subgroup n r, f (a + t + β) = f c
  have Ha : ∀ a b, H a → H b → H (a + b) := by
    rintro a b ⟨a1, α, a2, a3⟩ ⟨exponential_size_bound, β, product_le_exponential, card_le_two_pow_threshold⟩
    obtain ⟨γ, g1, g2⟩ := step _ (add_mem (add_mem a1 tV) (h_height_le_variety a2)) _
      (neg_mem (add_mem (add_mem exponential_size_bound tV) (h_height_le_variety product_le_exponential))) a3 ((f1 _).trans card_le_two_pow_threshold)
    refine ⟨add_mem a1 exponential_size_bound, α + β + γ, add_mem (add_mem a2 product_le_exponential) g1, ?_⟩
    convert g2 using 2
    abel
  have Hn : ∀ a k, H a → H ((k + 1) • a) := fun a k h => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [succ_nsmul]; exact Ha _ _ ih h
  have all : ∀ a ∈ V, H a := fun a h => by
    have : ∀ k, ∃ a' ∈ V, r ^ k • a' = a := fun k => by
      induction k with
      | zero => exact ⟨a, h, by simp⟩
      | succ k ih =>
        obtain ⟨a', ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := ih
        exact ⟨_, mf_truncation ceiling_quotient_formula, by
          rw [pow_succ, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ linear_map_precompose_q, degree_formula_local_embedding_approximation]⟩
    obtain ⟨a', ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := this (j + (i + 1))
    obtain ⟨x, x1, C0prime_lower_bound⟩ := top _ (add_mem ceiling_quotient_formula tV)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (p0 (j + (i + 1)))
    obtain ⟨-, β, exponential_size_bound, product_le_exponential⟩ := Hn (a' + x) k ⟨add_mem ceiling_quotient_formula (theta_abelian_variety_heights x1), 0, zero_mem _, by
      rw [add_zero, add_right_comm, C0prime_lower_bound]⟩
    rw [← Nat.succ_eq_add_one, ← hk, smul_add, degree_formula_local_embedding_approximation, add_right_comm a, add_right_comm _ _ β,
      f2 _ (_ • x) x1] at product_le_exponential
    exact ⟨h, β, exponential_size_bound, product_le_exponential⟩
  refine ⟨f c, M0, fun a ha => ?_⟩
  have binomial_transform_element : a ∈ V := adjoin_element_lifting.2 ⟨0, by simpa [W] using ha⟩
  obtain ⟨-, β, exponential_size_bound, product_le_exponential⟩ := all _ (sub_mem binomial_transform_element tV)
  exact ⟨fun b hb => hM _ (add_mem binomial_transform_element (h_height_le_variety hb)), β, exponential_size_bound, by rwa [sub_add_cancel] at product_le_exponential⟩

variable {k : Type} [NormedField k] {r : ℕ} {e : ℚ → k} {θ : rational_pair_type n → k}

theorem unit_norm_of_character (h : weil_representation_structure r e θ) (s : ℚ) : ‖e s‖ = 1 := by
  have e1 : ‖e 1‖ = 1 := by simp [h.one]
  have e0 : ‖e 0‖ = 1 := by
    have := congrArg norm (h.add 1 0)
    rwa [add_zero, norm_mul, e1, one_mul, eq_comm] at this
  have p : ∀ (m : ℕ) t, ‖e (m * t)‖ = ‖e t‖ ^ m := fun m t => by
    induction m with
    | zero => simpa using e0
    | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, norm_mul, ih, pow_succ]
  have z : ∀ m : ℕ, ‖e m‖ = 1 := fun m => by simpa [e1] using p m 1
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) s.den_ne_zero, ← p, mul_comm, Rat.mul_den_eq_num]
  obtain ⟨m, k | k⟩ := s.num.eq_nat_or_neg <;> rw [k]
  · exact z m
  · have := congrArg norm (h.add (-m) m)
    rw [neg_add_cancel, norm_mul, z, e0, mul_one] at this
    simpa using this.symm

theorem product_norm_shift_bound [IsUltrametricDist k] (h : weil_representation_structure r e θ)
    (hr : r ≠ 0) (h₁ : ‖(r : k)‖ = 1) {ι : Type}
    [Fintype ι] (hι : Fintype.card ι = 2 * r) (v : ι → rational_pair_type n) :
    ∃ β ∈ nsmul_add_subgroup n r, ∏ i, ‖θ (v i)‖ ≤ ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + β)‖ := by
  have linear_map_precompose_q : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have : NeZero r := ⟨hr⟩
  let σ := (Fintype.equivFinOfCardEq hι).symm
  obtain ⟨c, hc⟩ := h.exists_beta_product_norm_inequality
  have e1 := congrArg norm (hc fun i => v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j)
  have e2 : ∑ i, (v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j) = -∑ j, v j := by
    rw [Finset.sum_sub_distrib, σ.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ linear_map_precompose_q, two_smul]
    abel
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : pair_of_fin_functions n r =>
    ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + scale_lattice_point_rat b)‖
  refine ⟨scale_lattice_point_rat b, ⟨fun i _ => ⟨(b.1 i : ℕ), ?_⟩, fun i _ => ⟨(b.2 i : ℕ), ?_⟩⟩, ?_⟩
  · simp [scale_lattice_point_rat, mul_div_cancel₀ _ linear_map_precompose_q]
  · simp [scale_lattice_point_rat, mul_div_cancel₀ _ linear_map_precompose_q]
  simp only [e2, smul_neg, sub_neg_eq_add, sub_add_cancel, norm_mul, norm_pow, h₁, one_pow, one_mul,
    norm_prod] at e1
  rw [← σ.prod_comp, e1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b' _ => ?_
  rw [norm_mul, unit_norm_of_character h, one_mul, norm_prod]
  exact (σ.prod_comp fun i => ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + scale_lattice_point_rat b')‖).trans_le
    (hb b')

end

theorem weil_representation_structure.max_norm_attainment {k : Type} [NormedField k]
    [IsUltrametricDist k] {r : ℕ} {e : ℚ → k}
    {θ : rational_pair_type n → k} (h : weil_representation_structure r e θ) (hr : 2 ≤ r) (h₁ : ‖(r : k)‖ = 1)
      (h₂ : bounded_ratio_condition_gaussian_sum_identities r θ)
    (h₃ : ∀ N : ℕ, N ≠ 0 → ∃ ρ : ℝ, 1 < ρ ∧ ∀ a j, (N * r ^ j) • a ∈ integer_lattice_subgroup n →
      θ a = 0 ∨ ∃ z : ℤ, ‖θ a‖ = ρ ^ z) :
    ∃ a₀, θ a₀ ≠ 0 ∧ ∀ a, ‖θ a‖ ≤ ‖θ a₀‖ ∧ ∃ b, r • b ∈ integer_lattice_subgroup n ∧
      ‖θ (a + b)‖ = ‖θ a₀‖ := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨j, C, hl⟩ := h₂
  have linear_map_precompose_q : ((q + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have f2 : ∀ a, ∀ l ∈ integer_lattice_subgroup n, ‖θ (a + l)‖ = ‖θ a‖ := fun a l hl => by
    rw [h.galois_action_period a l hl, norm_mul, unit_norm_of_character h, one_mul]
  have key : ∀ N : ℕ, N ≠ 0 → ∃ M, 0 < M ∧ ∀ a ∈ nsmul_add_subgroup n N,
    (∀ b ∈ nsmul_add_subgroup n (q + 2), ‖θ (a + b)‖ ≤ M) ∧
      ∃ b ∈ nsmul_add_subgroup n (q + 2), ‖θ (a + b)‖ = M := fun N hN => by
    obtain ⟨ρ, hρ, frame_derivative_formula⟩ := h₃ N hN
    refine bounded_function_max_on_subgroup (f := fun a => ‖θ a‖) (fun _ =>
      norm_nonneg _) (fun a => by rw [h.even]) f2 ?_ ?_
      (j := j) (C := C) (fun a b hb => (hl a b hb).imp fun _ k =>
        ⟨k.1, norm_pos_iff.2 k.2.1, k.2.2⟩) hN hρ
      fun i a ha => (frame_derivative_formula a i ha).imp_left norm_eq_zero.2
    · rintro z c _ rfl
      simpa only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        product_norm_shift_bound h (by omega) h₁ (ι := Option (Fin (2 * q + 3))) (by
          simp; ring) fun o => o.elim z fun _ => c
    · rintro a b c _ rfl
      have := product_norm_shift_bound h (by
        omega) h₁ (ι := Option (Option (Fin (q + 2) ⊕ Fin q))) (by simp; ring)
        fun o => o.elim a fun o => o.elim (-a) (Sum.elim (fun _ => b) fun _ => c)
      simp only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum_type,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h.even, add_neg_cancel_left] at this
      rwa [smul_add, ← Nat.cast_smul_eq_nsmul ℚ (q + 2), inv_smul_smul₀ linear_map_precompose_q] at this
  obtain ⟨M, M0, hM⟩ := key 1 one_ne_zero
  obtain ⟨ceiling_quotient_formula, a₀, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := hM 0 (zero_mem _)
  simp only [zero_add] at ceiling_quotient_formula unit_shift_lemma
  refine ⟨a₀, norm_pos_iff.1 (unit_shift_lemma ▸ M0), fun a => ?_⟩
  obtain ⟨N, hN, ha⟩ : ∃ N : ℕ, N ≠ 0 ∧ a ∈ nsmul_add_subgroup n N := by
    have : ∀ (x : ℚ) (N : ℕ), x.den ∣ N → N • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
      rintro x _ ⟨c, rfl⟩
      exact ⟨c * x.num, by simp [← Rat.mul_den_eq_num]; ring⟩
    exact ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _), fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)⟩
  obtain ⟨M', -, hM'⟩ := key N hN
  obtain ⟨pair_four_eq_neg_2, b, pair_five_eq_inv, bounded_isotropic_set_cardinality⟩ := hM' 0 (zero_mem _)
  simp only [zero_add] at pair_four_eq_neg_2 bounded_isotropic_set_cardinality
  obtain rfl : M' = ‖θ a₀‖ := le_antisymm (bounded_isotropic_set_cardinality ▸ unit_shift_lemma ▸ ceiling_quotient_formula b pair_five_eq_inv) (pair_four_eq_neg_2 _ degree_formula_local_embedding_approximation)
  exact ⟨by simpa using (hM' a ha).1 0 (zero_mem _), (hM' a ha).2⟩

end multivariate_polynomial_homogeneous.gaussian_sum_identities

section

open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {E : ℚ →
    alg_closure_Q} {θ : rational_pair_type n → alg_closure_Q}
  {Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)} {e : alg_closure_Q →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (rational_pair_type n)} {R : Finset (rational_pair_type n)} {F : phase_space_pair n → ℂ}

def fixed_by_scalar_annihilator_gaussian_sum_identities (Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n))
    (g : field_fixing_subgroup M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem existence_of_unipotent_decomposition (h : full_adelic_structure E θ Φ) (g : field_fixing_subgroup M) {N : ℕ}
    (hN : N ≠ 0) : ∃ U, weil_galois_action E θ g.1 N U ∧
    (∀ a : rational_pair_type n, N • a ∈ integer_lattice_subgroup n → Φ g a = U a) ∧
      ∀ A, A ∣ N → fixed_by_scalar_annihilator_gaussian_sum_identities Φ g A → ∀ a, A • a ∈ integer_lattice_subgroup n →
        U a - a ∈ integer_lattice_subgroup n := by
  obtain ⟨U, u1, primrec_snd_unpair⟩ := h.law g N hN
  refine ⟨U, u1, primrec_snd_unpair, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← primrec_snd_unpair a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem divisor_preserves_torsion_gaussian_sum_identities {A B : ℕ} (h : A ∣ B) {a : rational_pair_type n}
    (ha : A • a ∈ integer_lattice_subgroup n) : B • a ∈ integer_lattice_subgroup n :=
  nsmul_subgroup_monotone h ha

theorem g_fixes_theta_on_torsion (h : full_adelic_structure E θ Φ) {g : field_fixing_subgroup M} {m : ℕ}
    (hm : m ≠ 0) (f : fixed_by_scalar_annihilator_gaussian_sum_identities Φ g (2 * m ^ 2))
    {a : rational_pair_type n} (ha : m • a ∈ integer_lattice_subgroup n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, witt_vector_generator_root_height_bounds_3_2⟩ := existence_of_unipotent_decomposition h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := linear_map_shift_with_norm_condition (h.left_mult_conjugation 2 le_rfl) hm (witt_vector_generator_root_height_bounds_3_2 _ dvd_rfl f) ha
  rw [(u1.2 a (divisor_preserves_torsion_gaussian_sum_identities ⟨2 * m, by ring⟩ ha)).1, y2,
    (h.left_mult_conjugation 2 le_rfl).galois_action_period _ _ parameter_y_at_least_one, h_zero_set_cover, one_mul]

theorem fixed_by_product_with_power_of_two {g : field_fixing_subgroup M} {A : ℕ} (hA : A ≠ 0) (h₁ : fixed_by_scalar_annihilator_gaussian_sum_identities Φ g A)
    (h₂ : ∀ j, fixed_by_scalar_annihilator_gaussian_sum_identities Φ g (2 ^ j)) (j : ℕ) : fixed_by_scalar_annihilator_gaussian_sum_identities Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := factor_coprime_power (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem existence_of_number_field_extension_gaussian_sum_identities (h : full_adelic_structure E θ Φ) {A : ℕ} (hA : A ≠ 0) :
    ∃ (K : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField K) (le : M ≤ K),
    ∀ g : field_fixing_subgroup K, fixed_by_scalar_annihilator_gaussian_sum_identities Φ (restrict_embedding_to_smaller_subalgebra le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set alg_closure_Q)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set alg_closure_Q), ⟨⟩, le_sup_left, fun g =>
    hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem existence_of_maximal_theta_element (h : full_adelic_structure E θ Φ)
    (k : embedding_compatibility_gaussian_sum_identities e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : alg_closure_Q →+* PadicAlgCl l) (u : ∀ g : field_fixing_subgroup M, near_identity_mod_p ι 1 g.1 → ∀ j,
      fixed_by_scalar_annihilator_gaussian_sum_identities Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ integer_lattice_subgroup n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ integer_lattice_subgroup n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, interleave_sequences_transcendental_element_existence⟩ :=
    (character_field_extension (h.left_mult_conjugation 2 le_rfl) ι).max_norm_attainment le_rfl
    (padic_norm_of_coprime_nat h2)
    (transcendence_criterion_gaussian_sum_identities k.sg le_rfl e k.coefficient_true_branch ι) fun N valuation_bound_submodule => by
      obtain ⟨K, _, le, hK⟩ := existence_of_number_field_extension_gaussian_sum_identities h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, product_triple_le, hρ⟩ := p_adic_embedding_valuation_discrete ι K
      refine ⟨ρ, product_triple_le, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := valuation_subring_data_reduced_basis_valuation.main_result_instance_padic_norm_valuation_ideals K l ι (θ a) fun g hg =>
        g_fixes_theta_on_torsion h (g := restrict_embedding_to_smaller_subalgebra le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact fixed_by_product_with_power_of_two (by positivity) (hK g) (u _ hg) _) ha
      by_cases kronecker_delta_index : w = 0
      · left
        simpa [kronecker_delta_index] using hw
      · exact Or.inr (hw ▸ hρ w kronecker_delta_index)
  obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := (interleave_sequences_transcendental_element_existence 0).2
  rw [zero_add] at product_le_exponential
  refine ⟨b, exponential_size_bound, fun d => z0 (norm_eq_zero.1 (by rw [← product_le_exponential, d, map_zero, norm_zero])), ?_⟩
  rwa [product_le_exponential]

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end
