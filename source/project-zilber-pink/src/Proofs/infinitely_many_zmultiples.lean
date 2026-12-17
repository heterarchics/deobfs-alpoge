import Proofs.rational_matrix_cast

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.ideal_saturation_main_theorems
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework.S AddSubgroup Kronecker
open matrix_quadratic_form_bounds (chain_threshold_structure)
variable {a b c d : Type} {q q' : ℚ}

theorem and_of_null_sets {P Q : ℕ → Prop} (h : chain_threshold_structure P) (h' : chain_threshold_structure Q) : chain_threshold_structure fun M => P M ∧ Q M :=
  let ⟨m, p, h⟩ := h; let ⟨m', p', h'⟩ := h'
  ⟨m * m', Nat.mul_pos p p', fun M o e => ⟨h M o (dvd_of_mul_right_dvd e), h' M o (dvd_of_mul_left_dvd e)⟩⟩
theorem subset_of_null_is_null {P Q : ℕ → Prop} (h : chain_threshold_structure P) (i : ∀ M, 0 < M → P M → Q M) : chain_threshold_structure Q :=
  let ⟨m, p, h⟩ := h; ⟨m, p, fun M o e => i M o (h M o e)⟩
theorem infinitely_many_finite_pi [Fintype a] {P : a → ℕ → Prop} (h : ∀ i, chain_threshold_structure (P i)) : chain_threshold_structure fun M => ∀ i, P i M := by
  choose m p h using h
  exact ⟨∏ i, m i, Finset.prod_pos fun i _ => p i, fun M o e i => h i M o ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans e)⟩
theorem infinitely_many_nonempty {P : ℕ → Prop} (h : chain_threshold_structure P) : ∃ M, 0 < M ∧ P M := let ⟨m, p, h⟩ := h; ⟨m, p, h m p dvd_rfl⟩

def monotone_predicate_le (q : ℚ) (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ zmultiples q
theorem rank_mul {x y : ℚ} (h : x ∈ zmultiples q) (h' : y ∈ zmultiples q') : x * y ∈ zmultiples (q * q') := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k * l, by simp only [zsmul_eq_mul]; push_cast; ring⟩
theorem zmultiples_of_dvd {x : ℚ} (k : ℤ) (e : q = k * q') (h : x ∈ zmultiples q) : x ∈ zmultiples q' := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l * k, by simp only [zsmul_eq_mul, e]; push_cast; ring⟩
section
variable {A A' : Matrix a b ℚ} {B : Matrix b c ℚ}
theorem monotone_predicate_le.mul [Fintype b] (h : monotone_predicate_le q A) (h' : monotone_predicate_le q' B) : monotone_predicate_le (q * q') (A * B) := fun i j => sum_mem fun k _ => rank_mul (h i k) (h' k j)
theorem monotone_predicate_le.over_morphism_component_properties [Fintype b] (h : monotone_predicate_le q A) (h' : monotone_predicate_le 1 B) : monotone_predicate_le q (A * B) := by simpa using h.mul h'
theorem monotone_predicate_le.weight_div_mul_left [Fintype b] (h : monotone_predicate_le 1 A) (h' : monotone_predicate_le q B) : monotone_predicate_le q (A * B) := by simpa using h.mul h'
theorem monotone_predicate_le.add (h : monotone_predicate_le q A) (h' : monotone_predicate_le q A') : monotone_predicate_le q (A + A') := fun i j => add_mem (h i j) (h' i j)
theorem monotone_predicate_le.sub_2 (h : monotone_predicate_le q A) (h' : monotone_predicate_le q A') : monotone_predicate_le q (A - A') := fun i j => sub_mem (h i j) (h' i j)
theorem monotone_predicate_le.neg_2 (h : monotone_predicate_le q A) : monotone_predicate_le q (-A) := fun i j => neg_mem (h i j)
theorem monotone_predicate_le.transpose_2 (h : monotone_predicate_le q A) : monotone_predicate_le q Aᵀ := fun i j => h j i
theorem monotone_predicate_le.mono (h : monotone_predicate_le q A) (k : ℤ) (e : q = k * q') : monotone_predicate_le q' A := fun i j => zmultiples_of_dvd k e (h i j)
theorem monotone_predicate_le.one_2 {N : ℕ} (h : monotone_predicate_le N A) : monotone_predicate_le 1 A := h.mono N (by simp)
theorem monotone_predicate_le.submatrix_2 (h : monotone_predicate_le q A) (t : ℚ) : monotone_predicate_le (t * q) (t • A) := fun i j => rank_mul (mem_zmultiples t) (h i j)
theorem is_rational_zero_matrix : monotone_predicate_le q (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem is_rational_int_matrix_cast (A : Matrix a b ℤ) : monotone_predicate_le 1 (A.map (Int.cast : ℤ → ℚ)) := fun i j => ⟨A i j, by simp⟩
theorem is_rational_identity [DecidableEq a] : monotone_predicate_le 1 (1 : Matrix a a ℚ) := by simpa using is_rational_int_matrix_cast (1 : Matrix a a ℤ)
theorem monotone_predicate_le.lift (h : monotone_predicate_le 1 A) : ∃ Z : Matrix a b ℤ, Z.map (Int.cast : ℤ → ℚ) = A := by
  choose k e using h
  exact ⟨of k, Matrix.ext fun i j => by simpa using e i j⟩
theorem is_rational_divisible_int_matrix {N : ℕ} {Z : Matrix a b ℤ} (h : ∀ i j, (N : ℤ) ∣ Z i j) : monotone_predicate_le N (Z.map (Int.cast : ℤ → ℚ)) := fun i j =>
  let ⟨k, e⟩ := h i j; ⟨k, by simp [e, mul_comm]⟩
theorem is_rational_divisible_int_matrix_minus_one [DecidableEq a] {N : ℕ} {Z : Matrix a a ℤ} (h : ∀ i j, (N : ℤ) ∣ (Z - 1) i j) :
    monotone_predicate_le N (Z.map (Int.cast : ℤ → ℚ) - 1) := by
  simpa [Matrix.map_sub] using is_rational_divisible_int_matrix h
theorem monotone_predicate_le.fromBlocks_2 {B : Matrix a d ℚ} {C : Matrix c b ℚ} {E : Matrix c d ℚ} (h : monotone_predicate_le q A) (h' : monotone_predicate_le q B) (k : monotone_predicate_le q C) (k' : monotone_predicate_le q E) :
    monotone_predicate_le q (fromBlocks A B C E) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem monotone_predicate_le.proj_second_component {E : Matrix c d ℚ} (h : monotone_predicate_le q A) (h' : monotone_predicate_le q' E) : monotone_predicate_le (q * q') (A ⊗ₖ E) := fun i j => rank_mul (h i.1 j.1) (h' i.2 j.2)
end
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem linear_map_preserves_rationality {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) : chain_threshold_structure fun M => ∀ X, monotone_predicate_le M X → monotone_predicate_le N (f X) := by
  classical
  refine subset_of_null_is_null (infinitely_many_finite_pi (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p => ?_)
    fun M _ h X x i j => ?_
  · generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t
    refine ⟨t.den * N, Nat.mul_pos t.den_pos hN, ?_⟩
    rintro _ - ⟨k, rfl⟩
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
theorem ad_surjective {R : Type} [Field R] (G : Matrix a b R) : ∃ C : Matrix b a R, G * C * G = G := by
  classical
  obtain ⟨s, hs⟩ := (toLin' G).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := (LinearMap.range (toLin' G)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ p), toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hs (p (toLin' G v)))
  rw [show p (toLin' G v) = _ from LinearMap.congr_fun hp ⟨_, v, rfl⟩] at this
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact (congrArg (fun u => toLin' G (s u)) (LinearMap.congr_fun hp ⟨_, v, rfl⟩)).trans this
variable [DecidableEq a] [DecidableEq b]
theorem pseudo_inverse_transpose {R : Type} [Field R] (A : Matrix a b ℚ) : map_int_poly_to_rat R Aᵀ = (map_int_poly_to_rat R A)ᵀ := rfl
theorem pseudo_inverse_injective {R : Type} [Field R] [CharZero R] {A B : Matrix c d ℚ} (h : map_int_poly_to_rat R A = map_int_poly_to_rat R B) : A = B :=
  Matrix.ext fun i j => Rat.cast_injective (α := R) (congrFun (congrFun h i) j)
theorem pos_def_symmetric {Q : Matrix a a ℝ} (p : Q.PosDef) : Qᵀ = Q := p.isHermitian
theorem inverse_det_in_subring {K : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (map_int_poly_to_rat ℝ K * θ).PosDef) : K⁻¹ * K = 1 := nonsing_inv_mul _ (Ne.isUnit fun e => by
  have := p.det_pos
  rw [det_mul, show (map_int_poly_to_rat ℝ K).det = _ from ((Rat.castHom ℝ).map_det K).symm, e, map_zero, zero_mul] at this
  exact this.false)
theorem p_adic_norm_formula {K x : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (map_int_poly_to_rat ℝ K * θ).PosDef) (c : map_int_poly_to_rat ℝ x * θ = θ * map_int_poly_to_rat ℝ x) :
    x = 0 ∨ 0 < (K⁻¹ * xᵀ * K * x).trace := or_iff_not_imp_left.2 fun z => by
  have k : map_int_poly_to_rat ℝ K⁻¹ * map_int_poly_to_rat ℝ K = 1 := by rw [← matrix_map_rat_cast_mul, inverse_det_in_subring p, matrix_map_rat_cast_one]
  have i := mul_nonsing_inv _ p.det_pos.ne'.isUnit
  have := (p.inv.kronecker p).dotProduct_mulVec_pos (x := (map_int_poly_to_rat ℝ x).vec) fun e =>
    z (Matrix.ext fun i j => by simpa [map_int_poly_to_rat] using congrFun e (j, i))
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, pos_def_symmetric p.inv, mul_assoc _ θ, ← c, mul_assoc, mul_assoc,
    show θ * (map_int_poly_to_rat ℝ K * θ)⁻¹ = map_int_poly_to_rat ℝ K⁻¹ by rw [← one_mul θ, ← k, mul_assoc, mul_assoc, k, one_mul, ← mul_assoc _ θ, i, mul_one],
    ← mul_assoc, ← mul_assoc, trace_mul_comm, ← pseudo_inverse_transpose, ← matrix_map_rat_cast_mul, ← matrix_map_rat_cast_mul, ← matrix_map_rat_cast_mul,
    show (map_int_poly_to_rat ℝ _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
  simpa [mul_assoc] using this
theorem commutant_commutation (K e : Matrix a a ℚ) : chain_threshold_structure fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → monotone_predicate_le M (g - 1) → monotone_predicate_le 1 g' →
    gᵀ * K * g = K → (map_int_poly_to_rat ℝ K * θ').PosDef → map_int_poly_to_rat ℝ e * θ = θ * map_int_poly_to_rat ℝ e → map_int_poly_to_rat ℝ e * θ' = θ' * map_int_poly_to_rat ℝ e → map_int_poly_to_rat ℝ g * θ = θ' * map_int_poly_to_rat ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (K⁻¹ * eᵀ * K * e).trace)
  obtain ⟨N, hN, l⟩ := infinitely_many_nonempty (linear_map_preserves_rationality (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos)
  refine subset_of_null_is_null (linear_map_preserves_rationality (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN)
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : monotone_predicate_le N (g * e * g' - e) := by
    convert (h _ m).over_morphism_component_properties m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : map_int_poly_to_rat ℝ g * map_int_poly_to_rat ℝ g' = 1 := by rw [← matrix_map_rat_cast_mul, i, matrix_map_rat_cast_one]
  have x : map_int_poly_to_rat ℝ (g * e * g') * θ' = θ' * map_int_poly_to_rat ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (map_int_poly_to_rat ℝ g'), ← mul_assoc (map_int_poly_to_rat ℝ g'), this, one_mul]
  have ceil_t_pow : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, inverse_det_in_subring p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← ceil_t_pow]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := p_adic_norm_formula (x := y + e) p (by rw [show map_int_poly_to_rat ℝ (y + e) = map_int_poly_to_rat ℝ y + map_int_poly_to_rat ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases p_adic_norm_formula (x := y - e) p (by rw [show map_int_poly_to_rat ℝ (y - e) = map_int_poly_to_rat ℝ y - map_int_poly_to_rat ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).over_morphism_component_properties d.one_2 i i
  have shift_two : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have degree_triple : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at shift_two ⊢
    linarith
  rw [← hj] at z degree_triple
  simp only [zsmul_eq_mul, Nat.cast_succ] at z degree_triple
  have kappa_injective : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right kappa_injective).1 z)
  nlinarith
theorem commutant_intertwiner_existence (K : Matrix a a ℚ) (hK : Kᵀ = K) (A : Matrix a b ℚ) : chain_threshold_structure fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → monotone_predicate_le M (g - 1) → monotone_predicate_le 1 g' → gᵀ * K * g = K → (map_int_poly_to_rat ℝ K * θ).PosDef → (map_int_poly_to_rat ℝ K * θ').PosDef → θ * map_int_poly_to_rat ℝ A = map_int_poly_to_rat ℝ A * t →
      θ' * map_int_poly_to_rat ℝ A = map_int_poly_to_rat ℝ A * t' → map_int_poly_to_rat ℝ g * θ = θ' * map_int_poly_to_rat ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, gaussian_sum, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h⟩ := ad_surjective (Aᵀ * K * A)
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (map_int_poly_to_rat ℝ K * θ).PosDef → θ * map_int_poly_to_rat ℝ A = map_int_poly_to_rat ℝ A * t → A * C * Aᵀ * K * A = A ∧
      map_int_poly_to_rat ℝ (A * C * Aᵀ * K) * θ = θ * map_int_poly_to_rat ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : map_int_poly_to_rat ℝ K⁻¹ * map_int_poly_to_rat ℝ K = 1 := by rw [← matrix_map_rat_cast_mul, inverse_det_in_subring p, matrix_map_rat_cast_one]
    have hC := congrArg (map_int_poly_to_rat ℝ) hC
    have hK := congrArg (map_int_poly_to_rat ℝ) hK
    have gaussian_sum := congrArg (map_int_poly_to_rat ℝ) gaussian_sum
    suffices map_int_poly_to_rat ℝ (A * C * Aᵀ * K * A) = map_int_poly_to_rat ℝ A ∧ _ from ⟨pseudo_inverse_injective this.1, this.2⟩
    simp only [matrix_map_rat_cast_mul, pseudo_inverse_transpose] at *
    generalize map_int_poly_to_rat ℝ K = K, map_int_poly_to_rat ℝ A = A, map_int_poly_to_rat ℝ C = C, map_int_poly_to_rat ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (eigenvector_separation fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, gaussian_sum, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have g_inverse_lipschitz := congrArg transpose (congrArg (K * ·) e2)
    have s := pos_def_symmetric p
    simp only [transpose_mul, hK, gaussian_sum, transpose_transpose, Matrix.mul_assoc] at g_inverse_lipschitz s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at g_inverse_lipschitz
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) g_inverse_lipschitz
  refine subset_of_null_is_null (commutant_commutation K (A * C * Aᵀ * K)) fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
theorem block_diagonal_posdef_integral_fixed_point_symplectic {P : Matrix a a ℝ} {Q : Matrix b b ℝ} (p : P.PosDef) (p' : Q.PosDef) : (fromBlocks P 0 0 Q).PosDef :=
  .of_dotProduct_mulVec_pos (p.isHermitian.fromBlocks (by simp) p'.isHermitian) fun x z => by
    rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, star_trivial, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases h : x ∘ .inl = 0
    · have := p'.dotProduct_mulVec_pos (x := x ∘ .inr) fun h' => z (by rw [← Sum.elim_comp_inl_inr x, h, h']; simp)
      simpa [h] using this
    · exact add_pos_of_pos_of_nonneg (p.dotProduct_mulVec_pos h) (p'.posSemidef.dotProduct_mulVec_nonneg _)
end automorphic_transfer_framework.ideal_saturation_main_theorems
