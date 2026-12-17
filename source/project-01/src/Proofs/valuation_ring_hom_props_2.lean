module
public import Proofs.roth_height_derivations
public import Proofs.recurrence_cost_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup bounded_height_framework_2.V.height_bound_roth_theorem.recurrence_cost_and_monotonicity
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

private theorem val_agrees_with_phi_height_bound_roth_theorem_2 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by simp [pointed_stalk_hom.val, hx]

private theorem val_zero_eq_zero_cost_monotonicity_and_valuation_properties : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem]; exact z.φ.map_zero

private theorem val_phi_one : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem]; exact z.φ.map_one

private theorem valuation_additive_height_bound_algebraic_independence {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.add_mem hx hy)]
  exact z.φ.map_add ⟨x, hx⟩ ⟨y, hy⟩

private theorem valuation_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem hx hy)]
  exact z.φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩

private theorem val_int (n : ℤ) : z.val (n : K) = n := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (intCast_mem z.A n), show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from
    Subtype.ext (by simp)]
  exact map_intCast z.φ n

private theorem val_phi_finset_sum {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_zero_eq_zero_cost_monotonicity_and_valuation_properties z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      valuation_additive_height_bound_algebraic_independence z (hx i) (z.A.sum_mem fun j _ => hx j), ih]

private theorem val_inverse {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
  have h := valuation_val_mul z hx hx'
  rw [mul_inv_cancel₀ h0, val_phi_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem val_determinant {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K)
    (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M' : Matrix κ κ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = z.A.subtype M'.det := by rw [RingHom.map_det]; rfl
  have h2 : z.φ.mapMatrix M' = M.map z.val := by
    ext i j; exact (val_agrees_with_phi_height_bound_roth_theorem_2 z (hM i j)).symm
  refine ⟨h1 ▸ (M'.det).2, ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (h1 ▸ (M'.det).2), ← h2, ← RingHom.map_det]
  congr 1; exact Subtype.ext h1

private theorem sum_derivations_distributes {ι : Type} [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ b ∈ s, D b) x = ∑ b ∈ s, D b x := by
  rw [show ⇑(∑ b ∈ s, D b) = ∑ b ∈ s, ⇑(D b) from map_sum Derivation.coeFnAddMonoidHom D s,
    Finset.sum_apply]
end Values

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

private theorem mv_polynomial_weight_sum {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    mv_polynomial_coefficient_sum_abs P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem mv_polynomial_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P + Q) ≤ mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs Q := by
  classical
  rw [mv_polynomial_weight_sum (MvPolynomial.support_add (p := P) (q := Q)),
    mv_polynomial_weight_sum (Finset.subset_union_left (s₂ := Q.support)),
    mv_polynomial_weight_sum (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

private theorem mv_polynomial_l1_norm_finset_sum_le {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (∑ i ∈ s, P i) ≤ ∑ i ∈ s, mv_polynomial_coefficient_sum_abs (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mv_polynomial_coefficient_sum_abs]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mv_polynomial_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem norm_le_monomial_coeff (m : σ →₀ ℕ) (c : ℤ) : mv_polynomial_coefficient_sum_abs (monomial m c) ≤ c.natAbs := by
  classical
  rw [mv_polynomial_weight_sum (MvPolynomial.support_monomial_subset (s := m) (a := c))]
  simp

private theorem bounded_poly_from_linear_combination {ι : Type} [Fintype ι] (p q : ι → σ) (c : ι → ℤ) {X N : ℕ}
    (hN : 2 ≤ N) (hc : ∑ i, (c i).natAbs ≤ X ^ N) :
    choice_admissibility X N (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (totalDegree_monomial_le _ _).trans ?_), ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simpa using hN
  · exact (mv_polynomial_l1_norm_finset_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_le_monomial_coeff _ _).trans hc)

private theorem aeval_quadratic_form {K ι : Type} [CommRing K] [Fintype ι] (p q : ι → σ) (c : ι → ℤ)
    (y : σ → K) :
    aeval y (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) =
      ∑ i, (c i : K) * (y (p i) * y (q i)) := by
  simp [aeval_monomial, Finsupp.prod_add_index', pow_add]

private theorem linear_exp_bound (n : ℕ) : n + n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega

private theorem double_n_leq_size_n (n : ℕ) : n + n ≤ size n := by
  exact (linear_exp_bound n).trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem square_le_pow_size {a L X : ℕ} (ha : a ≤ L) (hX : 2 ≤ X) : a * a ≤ X ^ size L := by
  calc a * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ size L :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.add_le_add ha ha).trans (double_n_leq_size_n L))
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _

private theorem tower_inequality_3_1_4 (a : ℕ) : threshold_power a 3 + 3 * threshold_power a 1 + 1 ≤ threshold_power a 4 := by
  simp only [threshold_power]
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h3 : 1000 * (a + 1) ≤ (1000 * (a + 1)) ^ 3 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h5 : (1000 * (a + 1)) ^ 3 * 1000 ≤ (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) :=
    Nat.mul_le_mul_left _ hc
  rw [pow_one, pow_succ _ 3]
  linarith
end approximation_condition_weighted_triple_approximation

section Laws
variable {𝒢 : Germ ℚ}

private theorem germ_monotone {a X L k L' k' : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (ha : a ≤ L')
    (hle : L' + threshold_power a k' ≤ L + threshold_power a k) : 𝒢.valuation_compatibility_state_machine_expansion a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  refine ⟨hs, ha, hX, fun H h_alg_indep_apply hS => hH H h_alg_indep_apply ⟨hS.1.trans (size_monotone_inductive_step_arithmetic hle), hS.2.trans ?_⟩⟩
  exact Nat.pow_le_pow_right (by omega) (size_monotone_inductive_step_arithmetic hle)

private theorem aeval_preserves_G_bound (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} {ι : Type} [Fintype ι] {y : ι → 𝒢.K}
    {P : MvPolynomial ι ℤ} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 0) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y l))
    (hP : choice_admissibility X (size L) P) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (aeval y P) :=
  (hr_applied ℚ 𝒢 a X L).2.2.2.1 ι y P hr.1 hr.2.1 hr.2.2.1 hι hy hP

private theorem size_bound_inv (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 0)
    (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) f⁻¹ :=
  germ_monotone_in_L (by have := hr.2.2.1; omega) le_rfl (by have := opaque_fn_positive a 1; omega)
    ((hr_applied ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).2

private theorem nonzero_val_eventually (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 0)
    (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) (h0 : f ≠ 0) : 𝒢.z.val f ≠ 0 :=
  ((hr_applied ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).1 h0
end Laws

private theorem logHeight_rational_combination_bound {κ : Type} [Fintype κ] (y : κ → ℚ) (R : ℕ) (l : κ) (e : κ → ℤ)
    (he : ∀ i, |e i| ≤ R) (kernel_nonzero : ∑ i, (e i : ℚ) * (y i / y l) ≠ 0) :
    logHeight₁ (∑ i, (e i : ℚ) * (y i / y l)) ≤ logHeight y + card κ * R := by
  classical
  have hR : 1 ≤ R := by
    by_contra h
    refine kernel_nonzero (Finset.sum_eq_zero fun i _ => ?_)
    have := he i
    have : e i = 0 := abs_nonpos_iff.mp (by omega)
    simp [this]
  have hsum : ∑ i, (e i : ℚ) * (y i / y l) = (∑ i, (e i : ℚ) * y i) / y l := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  let A : Fin 2 × κ → ℤ := fun p => if p.1 = 0 then e p.2 else if p.2 = l then 1 else 0
  have discrete_gaussian_lattice : ![∑ i, (e i : ℚ) * y i, y l] = fun j => ∑ i, ((Int.cast ∘ A) (j, i) : ℚ) * y i := by
    funext j; fin_cases j <;> simp [A]
  have hA1 : A (1, l) = 1 := by simp [A]
  have hgcd : Finset.univ.gcd A = 1 :=
    Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
      (hA1 ▸ Finset.gcd_dvd (Finset.mem_univ _))
  have : Nonempty κ := ⟨l⟩
  have hsup : (⨆ p, |A p|) ≤ R := ciSup_le fun p => by
    simp only [A]; split_ifs
    · exact he _
    · rw [abs_one]; exact_mod_cast hR
    · simp
  have h_sup_eq_one : 1 ≤ ⨆ p, |A p| := by
    have := le_ciSup (Set.finite_range fun p => |A p|).bddAbove (1, l)
    simpa [hA1] using this
  have hκ : 1 ≤ card κ := Fintype.card_pos
  have height_log_bound_2 : logHeight (Int.cast ∘ A : Fin 2 × κ → ℚ) ≤ Real.log R := by
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    exact Real.log_le_log (by exact_mod_cast (by omega : (0 : ℤ) < ⨆ p, |A p|))
      (by exact_mod_cast hsup)
  rw [hsum, logHeight₁_div_eq_logHeight, discrete_gaussian_lattice]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < card κ * R := by positivity
  have nonvanishing_log_representation := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (by positivity) (by positivity)] at nonvanishing_log_representation
  push_cast
  linarith

section Frame
variable {𝒢 : Germ ℚ} {a X L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → 𝒢.K}
  {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {g : κ → 𝒢.K}

private theorem nonsingular_det_implies_card_le {I : κ → ι}
    (hI : (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I).det ≠ 0) :
    card κ ≤ card ι := by
  refine Fintype.card_le_of_injective I fun i j hij => ?_
  by_contra kernel_nonzero
  exact hI (det_zero_of_column_eq kernel_nonzero fun k => by simp [scaled_submatrix, hij])

private theorem projective_module_dual_section (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hDF : germ_dual_derivations) (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 4)
    (hf : 𝒢.lifting_hypotheses a X L f) (ratio_le_sum_cross : 𝒢.independent_pair_structure X L v) (hg : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (g i)) (I : κ → ι)
    (hI : (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I).det ≠ 0) :
    ∃ γ : κ → 𝒢.K, (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3 + threshold_power a 1) (γ i)) ∧
      𝒢.z.val ∘ γ = (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
      ∀ i, log_deriv_pairing (f ∘ I) γ (v i) = g i := by
  have hX : 2 ≤ X := hr.2.2.1
  have hκ : card κ ≤ a := (nonsingular_det_implies_card_le hI).trans hf.1
  have hmem : ∀ l, f l ∈ 𝒢.z.A := fun l => (hf.2 l).1.1
  have tau_maps_into_o : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.isLocal _ (hmem l) (hf.2 l).2
  have kernel_nonzero : ∀ l, f l ≠ 0 := fun l h0 => (hf.2 l).2 (by rw [h0]; exact val_zero_eq_zero_cost_monotonicity_and_valuation_properties _)
  have norm_inv_two_real_le_one : 𝒢.valuation_compatibility_state_machine_expansion a X L 2 :=
    germ_monotone hr hr.2.1 (by have := function_monotone_in_k a (by norm_num : 2 ≤ 4); omega)
  have hvf : ∀ b l, v b (f l) ∈ 𝒢.z.A := fun b l =>
    ((hr_applied ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v b) norm_inv_two_real_le_one (hf.2 l).1 fun i => ratio_le_sum_cross.2 b i).1
  let M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (f (I k)) / f (I k)
  have h_lc_bound : ∀ b k, M b k ∈ 𝒢.z.A := fun b k => by
    simp only [M, Matrix.of_apply, div_eq_mul_inv]; exact 𝒢.z.A.mul_mem (hvf b _) (tau_maps_into_o _)
  have mapped_poly_eq : M.map 𝒢.z.val = scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I := by
    ext b k
    simp only [M, Matrix.map_apply, Matrix.of_apply, scaled_submatrix, Germ.row_at_label, Function.comp_apply,
      div_eq_mul_inv]
    rw [valuation_val_mul _ (hvf b _) (tau_maps_into_o _), val_inverse _ (hmem _) (tau_maps_into_o _)]
  have left_kernel_of_one_minus_eps : wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ I) ≠ 0 := by
    intro h0
    have h := (val_determinant 𝒢.z M h_lc_bound).2
    rw [show M.det = wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ I) from rfl, h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties, mapped_poly_eq] at h
    exact hI h.symm
  obtain ⟨P, hP⟩ := hDF ℚ 𝒢 a X L κ (f ∘ I) v
    (germ_monotone hr hr.2.1 (by have := function_monotone_in_k a (by norm_num : 3 ≤ 4); omega))
    ⟨hκ, fun i => hf.2 (I i)⟩ ratio_le_sum_cross left_kernel_of_one_minus_eps
  obtain ⟨h_exists_10, cardinality_bound_2, -, -, h_matrix_identity_2, -⟩ := hP
  have eq_inv_right : P * M = 1 := by
    ext i k
    have h := h_matrix_identity_2 i k
    simp only [Function.comp_apply, sum_derivations_distributes, Derivation.smul_apply, smul_eq_mul] at h
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [kernel_nonzero]
  have hm_applied : M * P = 1 := mul_eq_one_comm.mp eq_inv_right
  refine ⟨P *ᵥ g, fun i => ?_, ?_, fun j => ?_⟩
  · have hc : card (κ ⊕ κ) ≤ 2 ^ a := by
      rw [Fintype.card_sum]; exact (Nat.add_le_add hκ hκ).trans (linear_exp_bound a)
    have hL : L ≤ L + threshold_power a 3 := Nat.le_add_right _ _
    have h := aeval_preserves_G_bound hr_applied (ι := κ ⊕ κ) (y := Sum.elim (P i) g)
      (P := ∑ b, monomial (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr b) 1) (1 : ℤ))
      (germ_monotone hr (hr.2.1.trans hL) (by have := tower_inequality_3_1_4 a; rw [tower_base_zero]; omega)) hc
      (fun o => by
        cases o with
        | inl b => exact h_exists_10 i b
        | inr b => exact germ_monotone_in_L (by omega) le_rfl hL (hg b))
      (bounded_poly_from_linear_combination _ _ _ (floor_exp_lower_bound _) ?_)
    · rw [aeval_quadratic_form] at h
      simpa [Matrix.mulVec, dotProduct] using h
    · simpa using hκ.trans ((Nat.le_mul_self a).trans (square_le_pow_size (hr.2.1.trans hL) hX))
  · funext i
    have h_map_gal_z : P.map 𝒢.z.val = (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I)⁻¹ := cardinality_bound_2
    rw [← h_map_gal_z]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [val_phi_finset_sum _ _ _ fun b => 𝒢.z.A.mul_mem (h_exists_10 i b).1 (hg b).1]
    exact Finset.sum_congr rfl fun b _ => valuation_val_mul _ (h_exists_10 i b).1 (hg b).1
  · have h := congrFun (show M *ᵥ (P *ᵥ g) = g by rw [mulVec_mulVec, hm_applied, one_mulVec]) j
    simpa [log_deriv_pairing, M, Matrix.mulVec, dotProduct, mul_comm] using h

omit [DecidableEq κ] in
private theorem integral_linear_combination_nonzero (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) {R : ℕ} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 4) (hκ : card κ ≤ a)
    (hR : R ≤ a) {γ : κ → 𝒢.K} (hγ : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3 + threshold_power a 1) (γ i)) (l : κ)
    (e : κ → ℤ) (he : ∀ i, |e i| ≤ R)
    (kernel_nonzero : ∑ i, (e i : 𝒢.K) * (γ i / γ l) ≠ 0) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 4) (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ≠ 0 ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) =
        ∑ i, (e i : ℚ) * (𝒢.z.val (γ i) / 𝒢.z.val (γ l)) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hc := tower_inequality_3_1_4 a
  have h1 := opaque_fn_positive a 1
  set L₂ := L + threshold_power a 3 + threshold_power a 1
  have ha : a ≤ L₂ := hr.2.1.trans (by omega)
  have hinv := size_bound_inv hr_applied (germ_monotone hr ha (by rw [tower_base_zero]; omega)) (hγ l)
  have hy : ∀ o : Option κ, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L₂ + threshold_power a 1) (o.elim (γ l)⁻¹ γ) := fun o => by
    cases o with
    | none => exact hinv
    | some i => exact germ_monotone_in_L (by omega) le_rfl (Nat.le_add_right _ _) (hγ i)
  have hs : choice_admissibility X (size (L₂ + threshold_power a 1))
      (∑ i, monomial (Finsupp.single (some i) 1 + Finsupp.single none 1) (e i)) := by
    refine bounded_poly_from_linear_combination _ _ _ (floor_exp_lower_bound _) ?_
    refine le_trans ?_ (square_le_pow_size (ha.trans (Nat.le_add_right _ _)) hX)
    calc ∑ i, (e i).natAbs ≤ ∑ _i : κ, R := Finset.sum_le_sum fun i _ => by
            have := he i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      _ = card κ * R := by simp
      _ ≤ a * a := Nat.mul_le_mul hκ hR
  have hreg := aeval_preserves_G_bound hr_applied
    (germ_monotone hr (ha.trans (Nat.le_add_right _ _)) (by rw [tower_base_zero]; omega))
    (by rw [Fintype.card_option]; exact Nat.lt_two_pow_self.trans_le' (by omega)) hy hs
  rw [aeval_quadratic_form] at hreg
  simp only [Option.elim] at hreg
  have heq : ∑ i, (e i : 𝒢.K) * (γ i * (γ l)⁻¹) = ∑ i, (e i : 𝒢.K) * (γ i / γ l) := by
    simp [div_eq_mul_inv]
  rw [heq] at hreg
  refine ⟨germ_monotone_in_L (by omega) le_rfl (by omega) hreg,
    nonzero_val_eventually hr_applied (germ_monotone hr (ha.trans (by omega)) (by rw [tower_base_zero]; omega)) hreg kernel_nonzero, ?_⟩
  have hm : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1
  simp only [div_eq_mul_inv]
  rw [val_phi_finset_sum _ _ _ fun i => 𝒢.z.A.mul_mem (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [valuation_val_mul _ (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1), val_int,
    valuation_val_mul _ (hm i) hinv.1, val_inverse _ (hm l) hinv.1]
end Frame

theorem main_result_implication_chain_5 : implication_chain_5_height_bound_roth_theorem_3 := by
  intro hr_applied hDF 𝒢 a X L R h ι κ _ _ _ f v g x V hr hR hf ratio_le_sum_cross hg hH
  classical
  have key : ∀ I : κ → ι, (scaled_submatrix x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
      (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3 + threshold_power a 1) (γ i)) ∧
        𝒢.z.val ∘ γ = (scaled_submatrix x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
        ∀ i, log_deriv_pairing (f ∘ I) γ (v i) = g i :=
    fun I hI => projective_module_dual_section hr_applied hDF hr hf ratio_le_sum_cross hg I hI
  let Γ : (κ → ι) → κ → 𝒢.K := fun I =>
    if hI : (scaled_submatrix x V I).det ≠ 0 then (key I hI).choose else 0
  have hΓ : ∀ I (hI : (scaled_submatrix x V I).det ≠ 0), Γ I = (key I hI).choose := fun I hI => by
    simp [Γ, hI]
  let E := Finset.Icc (-(R : ℤ)) R
  let linear_combination_polynomials : (κ → ι) × κ × (κ → E) → 𝒢.K := fun t =>
    ∑ i, (((t.2.2 i : ℤ)) : 𝒢.K) * (Γ t.1 i / Γ t.1 t.2.1)
  let T := {t : (κ → ι) × κ × (κ → E) // (scaled_submatrix x V t.1).det ≠ 0 ∧ linear_combination_polynomials t ≠ 0}
  have hX : 2 ≤ X := hr.2.2.1
  have hE : ∀ (t : (κ → ι) × κ × (κ → E)) i, |((t.2.2 i : ℤ))| ≤ R := fun t i =>
    abs_le.mpr (Finset.mem_Icc.mp (t.2.2 i).2)
  have hnew : ∀ t : T, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 4) (linear_combination_polynomials t.1) ∧ 𝒢.z.val (linear_combination_polynomials t.1) ≠ 0 ∧
      logHeight₁ (𝒢.z.val (linear_combination_polynomials t.1)) ≤ h + card κ * R := by
    intro ⟨⟨I, l, e⟩, hI, kernel_nonzero⟩
    have hs := (key I hI).choose_spec
    have hκ : card κ ≤ a := (nonsingular_det_implies_card_le hI).trans hf.1
    simp only [linear_combination_polynomials, hΓ I hI] at kernel_nonzero ⊢
    obtain ⟨hreg, complex_sign_to_zmod2, group_convolution_form⟩ :=
      integral_linear_combination_nonzero hr_applied hr hκ hR hs.1 l (fun i => e i) (fun i => hE (I, l, e) i) kernel_nonzero
    refine ⟨hreg, complex_sign_to_zmod2, ?_⟩
    rw [group_convolution_form] at complex_sign_to_zmod2 ⊢
    have hy : 𝒢.z.val ∘ (key I hI).choose = _ := hs.2.1
    refine (logHeight_rational_combination_bound (𝒢.z.val ∘ (key I hI).choose) R l (fun i => e i)
      (fun i => hE (I, l, e) i) complex_sign_to_zmod2).trans ?_
    rw [hy]
    linarith [hH I hI]
  refine ⟨card T, fun k => linear_combination_polynomials ((Fintype.equivFin T).symm k).1, ⟨?_, fun k => ?_⟩, fun k => ?_,
    fun I hI => ?_⟩
  · rw [Fintype.card_fin]
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, E, Int.card_Icc]
    rw [show (R + 1 - -R : ℤ).toNat = 2 * R + 1 by omega, mul_pow]
    ring
  · exact ⟨(hnew _).1, (hnew _).2.1⟩
  · exact (hnew _).2.2
  · have hs := (key I hI).choose_spec
    refine ⟨(key I hI).choose, fun i => germ_monotone_in_L (by omega) le_rfl ?_ (hs.1 i), hs.2.1, hs.2.2, ?_⟩
    · have := tower_inequality_3_1_4 a; omega
    intro l e he
    by_cases hz : ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) = 0
    · exact Or.inl hz
    right
    let e' : κ → E := fun i => ⟨e i, Finset.mem_Icc.mpr (abs_le.mp (he i))⟩
    have hc : linear_combination_polynomials (I, l, e') = ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) := by
      simp [linear_combination_polynomials, e', hΓ I hI]
    refine ⟨Fintype.equivFin T ⟨(I, l, e'), hI, hc ▸ hz⟩, ?_⟩
    simp [hc]

end bounded_height_framework_2.V.height_bound_roth_theorem
