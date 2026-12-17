module

public import Proofs.germ_derivations_valuation
public import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial Matrix
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.l1_norm_and_coefficient_bounds
open Fintype (card)

private def hensel_derivative_val_one_factorization (a : ℕ) : ℕ := a + 4 + threshold_power (2 * a + 4) 1

private theorem simplified_power_bound (a : ℕ) : 3 * hensel_derivative_val_one_factorization a + 1 ≤ threshold_power a 2 := by
  unfold hensel_derivative_val_one_factorization threshold_power
  simp only [pow_one]
  nlinarith [Nat.zero_le a]

private theorem auxiliary_nat_lower_bound (a : ℕ) : 4 ≤ hensel_derivative_val_one_factorization a := by
  unfold hensel_derivative_val_one_factorization
  omega

private theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem bounded_weight_smul {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    mv_polynomial_coefficient_sum_abs (u • P) = mv_polynomial_coefficient_sum_abs P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, mv_polynomial_l1_norm_neg, totalDegree_neg]
    exact ⟨rfl, rfl⟩

private theorem variable_is_weight_one {ι : Type} (i : ι) : mv_polynomial_coefficient_sum_abs (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, mv_polynomial_l1_norm_monomial]
  rfl

private theorem det_content_degree_bound_height_bound_roth_theorem {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, mv_polynomial_coefficient_sum_abs (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    mv_polynomial_coefficient_sum_abs M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [det_apply]
  constructor
  · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, mv_polynomial_coefficient_sum_abs (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(bounded_weight_smul _ _).1]
          exact (max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(bounded_weight_smul _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

private theorem exists_linear_independent_spanning_subset_height_bound_roth_theorem {K V α : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, h_deformation, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, h_deformation]

private theorem independent_rows_have_nonsingular_submatrix {K μ ι : Type} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, h_deformation⟩ := exists_linear_independent_spanning_subset_height_bound_roth_theorem (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, h_ring_extension, h_b_prime⟩ := exists_linear_independent_spanning_subset_height_bound_roth_theorem (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card h_ring_extension
    rw [h_b_prime, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := h_ring_extension
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [h_deformation]
    exact Submodule.subset_span ⟨m, rfl⟩

private theorem nonsingular_submatrix_size_le_rank {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) {r : ℕ}
    (f : Fin r → μ) (e : Fin r → ν) (h : (N.submatrix f e).det ≠ 0) : r ≤ N.rank := by
  classical
  have hli : LinearIndependent K (N.submatrix f e).row :=
    linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have h_ring_extension : LinearIndependent K (N.row ∘ f) := LinearIndependent.of_comp (LinearMap.funLeft K K e) hli
  rw [rank_eq_finrank_span_row]
  calc r = Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) := by
        rw [finrank_span_eq_card h_ring_extension, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private theorem rank_submatrix_det_nonzero {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), (N.submatrix f e).det ≠ 0 ∧ N.rank ≤ r := by
  obtain ⟨r, f, e, det_bound_divisibility, h_deformation⟩ := independent_rows_have_nonsingular_submatrix N
  refine ⟨r, f, e, det_bound_divisibility, ?_⟩
  rw [rank_eq_finrank_span_row]
  calc _ ≤ Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact h_deformation m))
    _ ≤ r := by
      have h := finrank_range_le_card (R := K) (N.row ∘ f)
      rw [Set.finrank] at h
      simpa using h

private theorem kernel_free_coordinates_exist {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ dual_basis_structure_galois_valuation_descent : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ dual_basis_structure_galois_valuation_descent, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ dual_basis_structure_galois_valuation_descent, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun dual_basis_structure_galois_valuation_descent => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ dual_basis_structure_galois_valuation_descent, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨dual_basis_structure_galois_valuation_descent, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have h_intro_var_70 : P dual_basis_structure_galois_valuation_descent := (Finset.mem_filter.1 hF).2
  refine ⟨dual_basis_structure_galois_valuation_descent, h_intro_var_70, fun x hx h0 => ?_⟩
  by_contra kernel_nonzero
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 kernel_nonzero
  have not_in_separation : i ∉ dual_basis_structure_galois_valuation_descent := fun h => hi (h0 i h)
  have hPi : P (insert i dual_basis_structure_galois_valuation_descent) := by
    intro t
    obtain ⟨w, hw, h_aeval_eq_map⟩ := h_intro_var_70 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [h_aeval_eq_map f hf, h0 f hf]
  have := hmax (insert i dual_basis_structure_galois_valuation_descent) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem not_in_separation] at this
  omega

private theorem smul_sum_pointwise {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

private theorem val_agrees_with_phi_height_bound_roth_theorem_2 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

private theorem val_zero_eq_zero_cost_monotonicity_and_valuation_properties : 𝒢.z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 𝒢 (zero_mem _)]
  exact map_zero 𝒢.z.φ

private theorem lift {m n : Type} (M : Matrix m n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    ∃ M' : Matrix m n 𝒢.z.A, M = M'.map (↑) ∧ M.map 𝒢.z.val = M'.map 𝒢.z.φ :=
  ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl, by ext i j; exact val_agrees_with_phi_height_bound_roth_theorem_2 𝒢 (h i j)⟩

private theorem val_determinant {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    M.det ∈ 𝒢.z.A ∧ (M.map 𝒢.z.val).det = 𝒢.z.val M.det := by
  obtain ⟨M', hM, ratio_le_sum_cross⟩ := lift 𝒢 M h
  have det_bound_divisibility : M.det = (M'.det : 𝒢.K) := by
    rw [hM, show M'.map (↑) = 𝒢.z.A.subtype.mapMatrix M' from rfl, ← RingHom.map_det]
    rfl
  refine ⟨det_bound_divisibility ▸ M'.det.2, ?_⟩
  rw [ratio_le_sum_cross, val_agrees_with_phi_height_bound_roth_theorem_2 𝒢 (det_bound_divisibility ▸ M'.det.2), show M'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix M' from rfl, ← RingHom.map_det]
  congr 1
  exact Subtype.ext det_bound_divisibility.symm

variable {𝒢}

private theorem germ_bound_trivial_at_zero {a X L L' : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (hL : L ≤ L') (hL' : L' + 1 ≤ L + threshold_power a 2) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' 0 := by
  obtain ⟨hs, h_a_le_l, hX, hH⟩ := h
  have log_height_upper_bound_height_bounds_and_monotonicity := size_monotone_inductive_step_arithmetic (show L' + threshold_power a 0 ≤ L + threshold_power a 2 by simpa [threshold_power] using hL')
  exact ⟨hs, h_a_le_l.trans hL, hX, fun H h_alg_indep_apply eval_homogeneous_scaling_integral_nullstellensatz =>
    hH H h_alg_indep_apply ⟨eval_homogeneous_scaling_integral_nullstellensatz.1.trans log_height_upper_bound_height_bounds_and_monotonicity, eval_homogeneous_scaling_integral_nullstellensatz.2.trans (Nat.pow_le_pow_right (by omega) log_height_upper_bound_height_bounds_and_monotonicity)⟩⟩

variable [CharZero F]

private theorem germ_monotone_in_L (hR : germ_closure_properties_height_bound_roth_theorem_2) {X L L' : ℕ} {f : 𝒢.K} (hX : 2 ≤ X) (h : L ≤ L') (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' f :=
  (hR F 𝒢 0 X L).1 X L' f (by omega) le_rfl h hf

private theorem aeval_preserves_G_bound (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) {ι : Type}
    [Fintype ι] (hι : card ι ≤ (a + 2) * (a + 2)) (y : ι → 𝒢.K) (hy : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y l))
    (P : MvPolynomial ι ℤ) (total_coeff_degree : P.totalDegree ≤ a + 2) (l_ne_one : mv_polynomial_coefficient_sum_abs P ≤ (a + 2) ^ (a + 2)) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a) (aeval y P) := by
  have h2 : a + 2 ≤ 2 ^ (a + 2) := Nat.lt_two_pow_self.le
  have hsq : (a + 2) * (a + 2) ≤ 2 ^ (2 * a + 4) := by
    rw [show 2 * a + 4 = (a + 2) + (a + 2) by ring, pow_add]
    exact Nat.mul_le_mul h2 h2
  have hN : (a + 2) * (a + 2) ≤ size (L + a + 4) := by
    refine hsq.trans ((Nat.pow_le_pow_right two_pos (by omega : 2 * a + 4 ≤ L + a + 4)).trans ?_)
    exact Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have h_j_bound_4 : choice_admissibility X (size (L + a + 4)) P := by
    refine ⟨total_coeff_degree.trans ((Nat.le_mul_self _).trans hN), l_ne_one.trans ?_⟩
    calc (a + 2) ^ (a + 2) ≤ (2 ^ (a + 2)) ^ (a + 2) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((a + 2) * (a + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ size (L + a + 4) := Nat.pow_le_pow_right two_pos hN
      _ ≤ X ^ size (L + a + 4) := Nat.pow_le_pow_left hX _
  have h := (hR F 𝒢 (2 * a + 4) X (L + a + 4)).2.2.2.1 ι y P (by omega) (by omega) hX (hι.trans hsq)
    (fun l => germ_monotone_in_L hR hX (by omega) (hy l)) h_j_bound_4
  have he : L + hensel_derivative_val_one_factorization a = L + a + 4 + threshold_power (2 * a + 4) 1 := by unfold hensel_derivative_val_one_factorization; ring
  rwa [he]

private theorem germ_bound_zero (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a) 0 := by
  simpa using aeval_preserves_G_bound hR hs h_a_le_l hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 0 (by simp)
    (by simp [mv_polynomial_l1_norm_zero])

private theorem germ_bound_one (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a) 1 := by
  simpa using aeval_preserves_G_bound hR hs h_a_le_l hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 1 (by simp)
    (by rw [max_coeff_one_polynomial_l1_norm_height]; exact Nat.one_le_pow _ _ (by omega))

private theorem size_bound_mul (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) (hg : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L g) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a) (f * g) := by
  have h := aeval_preserves_G_bound hR hs h_a_le_l hX (ι := Fin 2) (by simp; nlinarith) ![f, g]
    (fun l => by fin_cases l <;> assumption) (MvPolynomial.X 0 * MvPolynomial.X 1) ?_ ?_
  · simpa using h
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    omega
  · refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
    rw [variable_is_weight_one, variable_is_weight_one]
    exact Nat.one_le_pow _ _ (by omega)

private theorem determinant_x (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ a) (M : Matrix n n 𝒢.K) (hM : ∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (M i j)) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a) M.det := by
  let P : Matrix n n (MvPolynomial (n × n) ℤ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have hb := det_content_degree_bound_height_bound_roth_theorem P fun i j => by
    simp only [P, Matrix.of_apply, variable_is_weight_one, totalDegree_X, le_refl, and_self]
  have h := aeval_preserves_G_bound hR hs h_a_le_l hX (ι := n × n) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul (by omega) (by omega))
    (fun p => M p.1 p.2) (fun p => hM _ _) P.det (hb.2.trans (by omega)) ?_
  · have he : aeval (fun p : n × n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rwa [he] at h
  · calc mv_polynomial_coefficient_sum_abs P.det ≤ (card n).factorial := hb.1
      _ ≤ card n ^ card n := Nat.factorial_le_pow _
      _ ≤ (a + 2) ^ card n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem size_bound_inv (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L L' : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (hL : L ≤ L')
    (hL' : L' + 1 ≤ L + threshold_power a 2) {f : 𝒢.K} (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' f) :
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L' + 1) f⁻¹ :=
  (hR F 𝒢 a X L').2.2.2.2.1 f (germ_bound_trivial_at_zero h hL hL') hf

private theorem rank_preserved_under_val (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) {μ ν : Type} [Fintype μ] [Fintype ν]
    (M : Matrix μ ν 𝒢.K) (hν : card ν ≤ a) (hM : ∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (M i j)) :
    (M.map 𝒢.z.val).rank = M.rank := by
  classical
  have ⟨hs, h_a_le_l, hX, _⟩ := hr
  have hb := simplified_power_bound a
  have v_le_bound_expr : ∀ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), r ≤ card ν →
      ((M.map 𝒢.z.val).submatrix f e).det = 𝒢.z.val (M.submatrix f e).det ∧
        ((M.submatrix f e).det ≠ 0 → 𝒢.z.val (M.submatrix f e).det ≠ 0) := by
    intro r f e h_hypothesis_9
    refine ⟨(val_determinant 𝒢 (M.submatrix f e) fun i j => (hM _ _).1).2, ?_⟩
    refine (size_bound_inv hR hr (Nat.le_add_right L (hensel_derivative_val_one_factorization a)) (by omega)
      (determinant_x hR hs h_a_le_l hX (by simp; omega) _ fun i j => hM _ _)).1
  obtain ⟨r, f, e, h1, h2⟩ := rank_submatrix_det_nonzero M
  obtain ⟨r', f', e', h_coeff_eq_13, h2'⟩ := rank_submatrix_det_nonzero (M.map 𝒢.z.val)
  have hr1 : r ≤ card ν := (nonsingular_submatrix_size_le_rank M f e h1).trans (rank_le_card_width M)
  have h_rprime_le_card : r' ≤ card ν := (nonsingular_submatrix_size_le_rank _ f' e' h_coeff_eq_13).trans (rank_le_card_width _)
  apply le_antisymm
  · refine h2'.trans (nonsingular_submatrix_size_le_rank M f' e' fun h0 => h_coeff_eq_13 ?_)
    rw [(v_le_bound_expr r' f' e' h_rprime_le_card).1, h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
  · exact h2.trans (nonsingular_submatrix_size_le_rank _ f e (by rw [(v_le_bound_expr r f e hr1).1]; exact (v_le_bound_expr r f e hr1).2 h1))

private theorem det_and_inverse_germ_bound (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) {μ : Type} [Fintype μ] [DecidableEq μ]
    (M : Matrix μ μ 𝒢.K) (hμ : card μ ≤ a) (hM : ∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (M i j)) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) M.det ∧ (∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (M⁻¹ i j)) ∧
      M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹ := by
  have ⟨hs, h_a_le_l, hX, _⟩ := hr
  have hb := simplified_power_bound a
  have h4 := auxiliary_nat_lower_bound a
  have det_bound_divisibility := determinant_x hR hs h_a_le_l hX hμ M hM
  have hA : ∀ i j, M i j ∈ 𝒢.z.A := fun i j => (hM i j).1
  have h_val_lt_one_9 := (val_determinant 𝒢 M hA).2
  have h_exists_13 : ∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 3 * hensel_derivative_val_one_factorization a) (M⁻¹ i j) := by
    intro i j
    by_cases hd : M.det = 0
    · rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero)]
      exact germ_monotone_in_L hR hX (by omega) (germ_bound_zero hR hs h_a_le_l hX)
    · rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      have hi := (size_bound_inv hR hr (Nat.le_add_right L (hensel_derivative_val_one_factorization a)) (by omega) det_bound_divisibility).2
      have hadj : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a + hensel_derivative_val_one_factorization a) (M.updateRow j (Pi.single i 1)).det := by
        refine determinant_x hR hs (by omega) hX hμ _ fun i' j' => ?_
        rw [updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          exacts [germ_bound_one hR hs h_a_le_l hX, germ_bound_zero hR hs h_a_le_l hX]
        · exact germ_monotone_in_L hR hX (by omega) (hM _ _)
      have := size_bound_mul hR hs (by omega) hX (germ_monotone_in_L hR hX (by omega) hi) hadj
      exact germ_monotone_in_L hR hX (by omega) this
  refine ⟨germ_monotone_in_L hR hX (by omega) det_bound_divisibility, fun i j => germ_monotone_in_L hR hX (by omega) (h_exists_13 i j), ?_⟩
  by_cases hd : M.det = 0
  · have det_zero_2 : (M.map 𝒢.z.val).det = 0 := by rw [h_val_lt_one_9, hd, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
    rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero),
      nonsing_inv_apply_not_isUnit _ (by rw [det_zero_2]; exact not_isUnit_zero)]
    ext i j
    simp [val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
    obtain ⟨M', hM', norm_bound_4⟩ := lift 𝒢 M hA
    obtain ⟨N', hN', h_weight_cond_3⟩ := lift 𝒢 M⁻¹ fun i j => (h_exists_13 i j).1
    have hinj : Function.Injective (𝒢.z.A.subtype.mapMatrix : Matrix μ μ 𝒢.z.A →+* Matrix μ μ 𝒢.K) :=
      fun x y h => by ext i j; exact congrFun (congrFun h i) j
    have h1 : M' * N' = 1 := hinj (by
      rw [map_mul, map_one, show 𝒢.z.A.subtype.mapMatrix M' = M from hM'.symm,
        show 𝒢.z.A.subtype.mapMatrix N' = M⁻¹ from hN'.symm]
      exact mul_nonsing_inv M hu)
    symm
    refine inv_eq_right_inv ?_
    rw [norm_bound_4, h_weight_cond_3, show M'.map 𝒢.z.φ * N'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix (M' * N') by rw [map_mul]; rfl, h1,
      map_one]

private theorem derivation_vanishes_if_trivial_on_generators_germ_valuation_derivations (hR : germ_closure_properties_height_bound_roth_theorem_2) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) : d = 0 := by
  rw [(hR F 𝒢 0 2 0).2.2.1 d]
  simp [h]

omit [CharZero F] in
private theorem dual_basis_evaluation_germ_valuation_derivations (w : Fin 𝒢.s → 𝒢.K) (i : Fin 𝒢.s) : (∑ j, w j • 𝒢.D j) (𝒢.T i) = w i := by
  rw [smul_sum_pointwise]
  simp [𝒢.dual]

private theorem linear_map_coeff_vanishes (hR : germ_closure_properties_height_bound_roth_theorem_2) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (ratio_le_sum_cross : LinearIndependent 𝒢.K v) (c : κ → 𝒢.K) (hc : ∀ i, ∑ b, c b * v b (𝒢.T i) = 0) : c = 0 := by
  have h0 : ∑ b, c b • v b = 0 := derivation_vanishes_if_trivial_on_generators_germ_valuation_derivations hR _ fun i => by rw [smul_sum_pointwise]; exact hc i
  funext b
  exact Fintype.linearIndependent_iff.1 ratio_le_sum_cross c h0 b

private theorem nat_exp_growth_bound (hR : germ_closure_properties_height_bound_roth_theorem_2) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (ratio_le_sum_cross : LinearIndependent 𝒢.K v) : card κ ≤ 𝒢.s := by
  let growth_bound_schwarz : Derivation ℚ 𝒢.K 𝒢.K →ₗ[𝒢.K] (Fin 𝒢.s → 𝒢.K) :=
    { toFun := fun d i => d (𝒢.T i), map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent 𝒢.K (growth_bound_schwarz ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := linear_map_coeff_vanishes hR v ratio_le_sum_cross c fun i => by
      have := congrFun hc i
      simpa [growth_bound_schwarz, Finset.sum_apply] using this
    exact fun b => congrFun h b
  simpa using hL.fintype_card_le_finrank

private theorem germ_linear_system_solution_extension (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L L₁ : ℕ} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (hL : L ≤ L₁)
    (hL₁ : L₁ + 2 * hensel_derivative_val_one_factorization a + 1 ≤ L + threshold_power a 2) {μ ι : Type} [Fintype ι] (hι : card ι ≤ a) (A : μ → ι → 𝒢.K)
    (b : μ → 𝒢.K) (hA : ∀ m j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ (A m j)) (hb : ∀ m, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ (b m))
    (h_solution_exists : ∃ c : ι → 𝒢.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → 𝒢.K, (∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L₁ + 2 * hensel_derivative_val_one_factorization a + 1) (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  have ⟨hs, h_a_le_l, hX, _⟩ := hr
  obtain ⟨c', hc'⟩ := h_solution_exists
  obtain ⟨r, f, e, det_bound_divisibility, h_deformation⟩ := independent_rows_have_nonsingular_submatrix A
  set M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' degree_le_x
    by_contra kernel_nonzero
    exact det_bound_divisibility (Matrix.det_zero_of_column_eq kernel_nonzero fun i => by simp [M, degree_le_x])
  let c0 : Fin r → 𝒢.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → 𝒢.K := Function.extend e c0 0
  have hsum : ∀ w : ι → 𝒢.K, ∑ j, w j * c j = ∑ k, w (e k) * c0 k := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have height_bound_bilinear : ∀ k, ∑ j, A (f k) j * c j = b (f k) := fun k => by
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ det_bound_divisibility]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  have hr' : card (Fin r) ≤ a := (Fintype.card_le_of_injective e he).trans hι
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have complex_sign_to_zmod2 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [complex_sign_to_zmod2]
      have hd := determinant_x hR hs (h_a_le_l.trans hL) hX hr' M fun k₁ k₂ => hA _ _
      have hi := (size_bound_inv hR hr (by omega) (by omega) hd).2
      have hn := determinant_x hR hs (h_a_le_l.trans hL) hX hr' (M.updateCol k (b ∘ f)) fun k₁ k₂ => by
        rw [Matrix.updateCol_apply]
        split_ifs
        exacts [hb _, hA _ _]
      have := size_bound_mul hR hs (by omega) hX hi (germ_monotone_in_L hR hX (by omega) hn)
      exact germ_monotone_in_L hR hX (by omega) this
    · rw [show c j = 0 by simp [c, Function.extend_apply' _ _ _ hj]]
      exact germ_monotone_in_L hR hX (by omega) (germ_bound_zero hR hs (h_a_le_l.trans hL) hX)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (h_deformation m)
    have h_linear_map : ∀ w : ι → 𝒢.K, ∑ j, A m j * w j = ∑ k, l k * ∑ j, A (f k) j * w j := fun w => by
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [h_linear_map, ← hc', h_linear_map]
    simp only [height_bound_bilinear, hc']

private theorem extend_matrix_with_gamma (hR : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) {κ : Type} [Fintype κ]
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (h_generic : 𝒢.independent_pair_structure X L v) (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K)
    (hA : ∀ m i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (A m i)) (h_exists_poly_2 : ∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.independent_pair_structure X (L + threshold_power a 2) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔
        ∀ m, ∑ i, A m i * d (𝒢.T i) = 0 := by
  classical
  have ⟨hs, h_a_le_l, hX, _⟩ := hr
  have hb := simplified_power_bound a
  obtain ⟨dual_basis_structure_galois_valuation_descent, hsurj, hinj⟩ := kernel_free_coordinates_exist A
  have hw : ∀ f : dual_basis_structure_galois_valuation_descent, ∃ w : Fin 𝒢.s → 𝒢.K, (∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a + 2 * hensel_derivative_val_one_factorization a + 1) (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : dual_basis_structure_galois_valuation_descent, w f' = if f' = f then 1 else 0 := by
    intro f
    have h0 : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a) 0 := germ_bound_zero hR hs h_a_le_l hX
    have h1 : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + hensel_derivative_val_one_factorization a) 1 := germ_bound_one hR hs h_a_le_l hX
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin 𝒢.s) then 1 else 0)
    obtain ⟨c, hc, nu_sum_eq_m⟩ := germ_linear_system_solution_extension hR hr (L₁ := L + hensel_derivative_val_one_factorization a) (by omega) (by omega) (μ := μ ⊕ dual_basis_structure_galois_valuation_descent)
      (ι := Fin 𝒢.s) (by simpa using hs)
      (Sum.elim A fun f' i => if i = (f' : Fin 𝒢.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by rintro (m | f') j; exacts [germ_monotone_in_L hR hX (by omega) (hA m j), by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      (by rintro (m | f'); exacts [h0, by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      ⟨x, by rintro (m | f'); exacts [by simpa using hx m, by simp [hxF _ f'.2]]⟩
    exact ⟨c, hc, fun m => by simpa using nu_sum_eq_m (.inl m), fun f' => by simpa using nu_sum_eq_m (.inr f')⟩
  choose w h_witness_87 hz_2 h_aeval_eq_map using hw
  let U : dual_basis_structure_galois_valuation_descent → Derivation ℚ 𝒢.K 𝒢.K := fun f => ∑ j, w f j • 𝒢.D j
  have hUT : ∀ f i, U f (𝒢.T i) = w f i := fun f => dual_basis_evaluation_germ_valuation_derivations (w f)
  let Q : Submodule 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
    { carrier := {d | ∀ m, ∑ i, A m i * d (𝒢.T i) = 0}
      add_mem' := fun {d e} hd he m => by
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hd m, he m, add_zero]
      zero_mem' := fun m => by simp
      smul_mem' := fun c d hd m => by
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hd m, mul_zero] }
  let t₀ : Set (Derivation ℚ 𝒢.K 𝒢.K) := Set.range v ∪ Set.range U
  have h_t0_subset_q : t₀ ⊆ Q := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩)
    · exact fun m => h_exists_poly_2 m b
    · exact fun m => by simp only [hUT]; exact hz_2 f m
  have h_valuation_cond_7 : ∀ d ∈ t₀, ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (d (𝒢.T i)) := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩) i
    · exact germ_monotone_in_L hR hX (by omega) (h_generic.2 b i)
    · rw [hUT]
      exact germ_monotone_in_L hR hX (by omega) (h_witness_87 f i)
  have v_injective : Function.Injective v := h_generic.1.injective
  obtain ⟨B, hBt, hsB, h_teichmuller_zero, hB⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff v_injective).2 h_generic.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (B \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hBt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ 𝒢.K 𝒢.K := fun k => (e k : Derivation ℚ 𝒢.K 𝒢.K)
  have hu : ∀ k, u k ∈ B \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have u_injective_x : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = B := by
    rw [Set.Sum.elim_range]
    have : Set.range u = B \ Set.range v := by
      ext d
      exact ⟨fun ⟨k, hk⟩ => hk ▸ hu k, fun hd => ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩⟩
    rw [this, Set.union_sdiff_cancel hsB]
  have coeff_zero_injective : Function.Injective (Sum.elim v u) :=
    v_injective.sumElim u_injective_x (fun b k h => (hu k).2 ⟨b, h⟩)
  have hli : LinearIndependent 𝒢.K (Sum.elim v u) :=
    (linearIndepOn_id_range_iff coeff_zero_injective).1 (by rw [hrange]; exact hB)
  have h_deformation : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = Submodule.span 𝒢.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hBt) (Submodule.span_le.2 h_teichmuller_zero)
  have hmem : ∀ b, Sum.elim v u b ∈ t₀ := fun b => hBt (hrange.subset (Set.mem_range_self b))
  refine ⟨_, u, ⟨hli, fun b i => h_valuation_cond_7 _ (hmem b) i⟩, fun d => ?_⟩
  rw [h_deformation]
  refine ⟨fun hd => Submodule.span_le.2 h_t0_subset_q hd, fun hd => ?_⟩
  · have exp_nilpotent_intertiner : d = ∑ f : dual_basis_structure_galois_valuation_descent, d (𝒢.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : dual_basis_structure_galois_valuation_descent, d (𝒢.T f) • U f) (𝒢.T i)) (fun m => ?_) (fun f hf => ?_)
      · exact derivation_vanishes_if_trivial_on_generators_germ_valuation_derivations hR _ fun i => congrFun hy i
      · simp only [Derivation.sub_apply, smul_sum_pointwise, hUT, mul_sub, Finset.sum_sub_distrib, hd m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hz_2 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : dual_basis_structure_galois_valuation_descent => h_aeval_eq_map f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [exp_nilpotent_intertiner]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

end Germ

theorem germ_closure_implies_matrix_rank_determinant : germ_closure_properties_imply_matrix_rank_determinant := by
  intro hR F _ _ 𝒢 a X L hr
  have ⟨hs, h_a_le_l, hX, _⟩ := hr
  have hb := simplified_power_bound a
  refine ⟨fun μ ν _ _ M hν hM => Germ.rank_preserved_under_val hR hr M hν hM,
    fun μ _ _ M hμ hM => Germ.det_and_inverse_germ_bound hR hr M hμ hM, fun κ _ v ratio_le_sum_cross => ?_⟩
  have hκ := Germ.nat_exp_growth_bound hR v ratio_le_sum_cross.1
  refine ⟨hκ, fun c hc b => ?_, fun μ A hA h_exists_poly_2 => Germ.extend_matrix_with_gamma hR hr v ratio_le_sum_cross μ A hA h_exists_poly_2⟩
  obtain ⟨c', hc', heq⟩ := Germ.germ_linear_system_solution_extension hR hr le_rfl (by omega) (μ := Fin 𝒢.s) (ι := κ) (hκ.trans hs)
    (fun i b => v b (𝒢.T i)) (fun i => (∑ b, c b • v b) (𝒢.T i)) (fun i b => ratio_le_sum_cross.2 b i) hc
    ⟨c, fun i => by rw [smul_sum_pointwise]; simp only [mul_comm]⟩
  have h : c - c' = 0 := Germ.linear_map_coeff_vanishes hR v ratio_le_sum_cross.1 _ fun i => by
    have h := heq i
    rw [smul_sum_pointwise] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm]
  rw [sub_eq_zero.1 h]
  exact Germ.germ_monotone_in_L hR hX (by omega) (hc' b)

end bounded_height_framework_2.V.height_bound_roth_theorem
