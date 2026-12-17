module
public import Proofs.etale_lift_valuation_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.etale_lift_valuation_closing.valuation_subring_integrality_4
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {S : Type} [Field S]

theorem int_cast_nonzero_in_field {k : Type} [Ring k] (p : ℕ) [CharP k p] {c : ℤ} (hc : c ≠ 0) (hlt : c.natAbs < p) :
    (c : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p]
  intro h
  exact hc (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hlt))

theorem coeff_natAbs_bounded {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent s P) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ 2 ^ s := by
  by_cases hm : m ∈ P.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) h.2
  · simp [MvPolynomial.notMem_support_iff.mp hm]

theorem coeff_nonzero_preserved_mod_p {σ k : Type} [Field k] (p : ℕ) [CharP k p] {s : ℕ} {P : MvPolynomial σ ℤ}
    (h : main_estimates_and_descent s P) (hp : 2 ^ s < p) {m : σ →₀ ℕ} (hm : P.coeff m ≠ 0) :
    (map (Int.castRingHom k) P).coeff m ≠ 0 := by
  rw [coeff_map]
  simpa using int_cast_nonzero_in_field (k := k) p hm (lt_of_le_of_lt (coeff_natAbs_bounded h m) hp)

theorem map_nonzero_mod_p {σ k : Type} [Field k] (p : ℕ) [CharP k p] {s : ℕ} {P : MvPolynomial σ ℤ}
    (h : main_estimates_and_descent s P) (hp : 2 ^ s < p) (hP : P ≠ 0) : map (Int.castRingHom k) P ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hP
  intro h0
  exact coeff_nonzero_preserved_mod_p p h hp hm (by rw [h0]; simp)

theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (g : MvPolynomial σ ℤ) : φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem nat_cast_inverse_in_valuation_subring (p : ℕ) [Fact p.Prime] [CharP S p] (O : ValuationSubring S) (n : ℕ) :
    (n : S)⁻¹ ∈ O := by
  have : (n : S)⁻¹ = (((n : ZMod p)⁻¹).val : S) := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) S) n, ← map_inv₀, ← map_natCast (ZMod.castHom (dvd_refl p) S),
      ZMod.natCast_zmod_val]
  rw [this]
  exact natCast_mem O _

theorem delta_n_in_valuation_subring {A : Type} [CommRing A] {p : ℕ} (O : ValuationSubring S) {π : A →+* S} {δ : A → S}
    (h : descent_data_frobenius_lifting.p_derivative_structure p π 1 δ) (n : ℕ) : δ n ∈ O := by
  induction n with
  | zero => rw [Nat.cast_zero, h.witt_map_zero]; exact zero_mem O
  | succ n ih =>
    rw [Nat.cast_succ, h.map_add, h.sub_map_one, map_natCast, map_one]
    refine sub_mem (add_mem ih (zero_mem _)) (mul_mem (one_mem _) ?_)
    unfold descent_data_frobenius_lifting.fermat_quotient_sum
    exact sum_mem fun i _ => mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (one_mem _) _)) (natCast_mem _ _)

theorem delta_e_in_valuation_subring {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP S p] (O : ValuationSubring S)
    {π : A →+* S} {δ : A → S} (h : descent_data_frobenius_lifting.p_derivative_structure p π 1 δ) (n : ℕ) (e : A) (hn : (n : S) ≠ 0)
    (he : π e ∈ O) (kernel_nonzero : δ (n * e) ∈ O) : δ e ∈ O := by
  have key : δ e = (δ (n * e) - π e ^ p * δ n) * ((n : S)⁻¹) ^ p := by
    rw [h.map_mul, map_natCast, add_sub_cancel_right, inv_pow, mul_comm ((n : S) ^ p),
      mul_inv_cancel_right₀ (pow_ne_zero p hn)]
  rw [key]
  exact mul_mem (sub_mem kernel_nonzero (mul_mem (pow_mem he _) (delta_n_in_valuation_subring O h n))) (pow_mem (nat_cast_inverse_in_valuation_subring p O n) _)

theorem root_of_monic_poly_in_valuation_subring (O : ValuationSubring S) {q : Polynomial S} (hq : q.Monic) (hc : ∀ i, q.coeff i ∈ O)
    {r : S} (hr : q.eval r = 0) : r ∈ O := by
  have hl : q ∈ Polynomial.lifts (algebraMap O S) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 fun i => ⟨⟨q.coeff i, hc i⟩, rfl⟩
  obtain ⟨q', h_map_symm_map, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hint : IsIntegral O r := ⟨q', hq', by rw [← Polynomial.eval_map, h_map_symm_map, hr]⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← ha]
  exact a.2

theorem nonvanishing_transfer_to_valuation {κ μ : Type} [Fintype κ] [DecidableEq κ] (O : ValuationSubring S) (r : ℕ)
    (rel : μ → MvPolynomial κ ℤ) (z : κ → O) (h : jacobian_det_condition r rel (fun k => IsLocalRing.residue O (z k)) (· ≠ 0)) :
    jacobian_det_condition r rel (fun k => (z k : S)) (O.valuation · = 1) := by
  obtain ⟨B, e, hcard, det_bound_divisibility⟩ := h
  refine ⟨B, e, hcard, ?_⟩
  set valuation_subring_matrix_properties : Matrix B B O := Matrix.of fun i j : B => aeval z (pderiv (j : κ) (rel (e i)))
  have hS : (Matrix.of fun i j : B => aeval (fun k => (z k : S)) (pderiv (j : κ) (rel (e i)))).det =
      algebraMap O S valuation_subring_matrix_properties.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, valuation_subring_matrix_properties]
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations]
    rfl
  have hR : IsLocalRing.residue O valuation_subring_matrix_properties.det ≠ 0 := by
    rw [RingHom.map_det]
    convert det_bound_divisibility using 2
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, valuation_subring_matrix_properties]
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations]
  rw [hS]
  refine le_antisymm (O.valuation_le_one _) (not_lt.mp fun hlt => hR ?_)
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 hlt)

theorem exists_unit_valuation_element_valuation_subring_integrality_3 {Q : Type} [Fintype Q] (O : ValuationSubring S) (e : Q → S) (l : Q → ℤ)
    (he : ∀ q, e q ∈ O) (h : ¬ O.valuation (∑ q, (l q : S) * e q) < 1) : ∃ q, O.valuation (e q) = 1 := by
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  apply h
  refine Valuation.map_sum_lt _ one_ne_zero fun q _ => ?_
  rw [map_mul]
  calc O.valuation (l q : S) * O.valuation (e q) ≤ 1 * O.valuation (e q) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (intCast_mem O _)) _
    _ = O.valuation (e q) := one_mul _
    _ < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (he q)) (kernel_nonzero q)

theorem frobenius_cancellation_in_valuation_subring (O : ValuationSubring S) (p : ℕ) {m xa weighted_assignment_eval w_val_2 h_fin_map μ : S} (hM : O.valuation (m * xa) = 1)
    (alpha_is_integral : m ^ p * w_val_2 + xa ^ p * μ ∈ O) (h_sum_elim_comp : m ^ p * h_fin_map + weighted_assignment_eval ^ p * μ ∈ O) (quadratic_form_bound_by_rank : m * weighted_assignment_eval ∈ O) :
    (xa ^ p * h_fin_map - weighted_assignment_eval ^ p * w_val_2) / xa ^ (2 * p) ∈ O := by
  have omega1_relation : m * xa ≠ 0 := by
    intro h
    rw [h, map_zero] at hM
    exact zero_ne_one hM
  have hm : m ≠ 0 := left_ne_zero_of_mul omega1_relation
  have hxa : xa ≠ 0 := right_ne_zero_of_mul omega1_relation
  have hinv : (m * xa)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, hM, inv_one]
  have h_main_eq : m * xa ∈ O := O.mem_of_valuation_le_one _ hM.le
  have key : (xa ^ p * h_fin_map - weighted_assignment_eval ^ p * w_val_2) / xa ^ (2 * p) =
      ((m * xa) ^ p * (m ^ p * h_fin_map + weighted_assignment_eval ^ p * μ) - (m * weighted_assignment_eval) ^ p * (m ^ p * w_val_2 + xa ^ p * μ)) *
        (m * xa)⁻¹ ^ (2 * p) := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hxa) (pow_ne_zero _ omega1_relation)]
    ring
  rw [key]
  exact mul_mem (sub_mem (mul_mem (pow_mem h_main_eq _) h_sum_elim_comp) (mul_mem (pow_mem quadratic_form_bound_by_rank _) alpha_is_integral)) (pow_mem hinv _)

theorem valuation_product_integrality (O : ValuationSubring S) (p ρ b : ℕ) {c' a2_2 eval_option_sum ta membership_implies_cauchy h_low_in_hyperfilter T : S}
    (aeval_homogeneous_scaling_span_integrality_transcendence : O.valuation (c' * a2_2 ^ p) ≤ O.valuation (h_low_in_hyperfilter ^ p * ta ^ (p * ρ + b)))
    (hθ : O.valuation eval_option_sum ≤ O.valuation ta) (h1 : 1 ≤ O.valuation ta)
    (hs1 : T * h_low_in_hyperfilter * ta ^ ρ * ta ∈ O) (pfaffian_as_determinant_of_submatrix : T * membership_implies_cauchy * ta ^ ρ * ta ∈ O) :
    c' * (a2_2 * eval_option_sum) ^ p * membership_implies_cauchy ^ b * T ^ (p + b) ∈ O := by
  rw [← O.valuation_le_one_iff]
  have e1 : c' * (a2_2 * eval_option_sum) ^ p * membership_implies_cauchy ^ b * T ^ (p + b) * ta ^ (ρ * b) =
      (c' * a2_2 ^ p) * (eval_option_sum ^ p * membership_implies_cauchy ^ b * T ^ (p + b) * ta ^ (ρ * b)) := by ring
  have e2 : (h_low_in_hyperfilter ^ p * ta ^ (p * ρ + b)) * (ta ^ p * membership_implies_cauchy ^ b * T ^ (p + b) * ta ^ (ρ * b)) =
      (T * h_low_in_hyperfilter * ta ^ ρ * ta) ^ p * (T * membership_implies_cauchy * ta ^ ρ * ta) ^ b := by ring
  have hle : O.valuation (c' * (a2_2 * eval_option_sum) ^ p * membership_implies_cauchy ^ b * T ^ (p + b) * ta ^ (ρ * b)) ≤ 1 := by
    rw [e1, map_mul]
    calc O.valuation (c' * a2_2 ^ p) * O.valuation (eval_option_sum ^ p * membership_implies_cauchy ^ b * T ^ (p + b) * ta ^ (ρ * b))
        ≤ O.valuation (h_low_in_hyperfilter ^ p * ta ^ (p * ρ + b)) *
            O.valuation (ta ^ p * membership_implies_cauchy ^ b * T ^ (p + b) * ta ^ (ρ * b)) := by
          refine mul_le_mul' aeval_homogeneous_scaling_span_integrality_transcendence ?_
          simp only [map_mul, map_pow]
          exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hθ p) _) _) _
      _ = O.valuation ((T * h_low_in_hyperfilter * ta ^ ρ * ta) ^ p * (T * membership_implies_cauchy * ta ^ ρ * ta) ^ b) := by rw [← map_mul, e2]
      _ ≤ 1 := by
          rw [map_mul, map_pow, map_pow]
          exact (mul_le_mul' (pow_le_one₀ zero_le' ((O.valuation_le_one_iff _).2 hs1))
            (pow_le_one₀ zero_le' ((O.valuation_le_one_iff _).2 pfaffian_as_determinant_of_submatrix))).trans_eq (one_mul 1)
  rw [map_mul] at hle
  calc O.valuation (c' * (a2_2 * eval_option_sum) ^ p * membership_implies_cauchy ^ b * T ^ (p + b))
      = O.valuation (c' * (a2_2 * eval_option_sum) ^ p * membership_implies_cauchy ^ b * T ^ (p + b)) * 1 := (mul_one _).symm
    _ ≤ O.valuation (c' * (a2_2 * eval_option_sum) ^ p * membership_implies_cauchy ^ b * T ^ (p + b)) * O.valuation (ta ^ (ρ * b)) := by
        refine mul_le_mul_right ?_ _
        rw [map_pow]
        exact one_le_pow₀ h1
    _ ≤ 1 := hle

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.etale_lift_valuation_closing.valuation_subring_integrality_4
