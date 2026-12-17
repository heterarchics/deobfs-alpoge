import Proofs.bounded_integral_coefficients
set_option autoImplicit false

noncomputable section
open MvPolynomial Finset
namespace derivation_frame_existence.polynomial_pairing
variable {n d : ℕ} {Q : MvPolynomial (Fin n) ℂ} {r B H : ℝ}

theorem linear_map_preserves_reduction {a : Fin n → ℂ} (ha : ∀ j, ‖a j‖ ≤ B) (h : ∀ α, ‖Q.coeff α‖ ≤ r) (α : Fin n →₀ ℕ) : ‖((∑ j, C (a j) * X j) * Q).coeff α‖ ≤ n * B * r := by
  rw [sum_mul, coeff_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => B * r) fun j _ => ?_).trans_eq (by simp [mul_assoc])
  rw [mul_assoc, coeff_C_mul, coeff_X_mul', norm_mul]
  refine mul_le_mul (ha j) ?_ (norm_nonneg _) ((norm_nonneg _).trans (ha j))
  split_ifs
  exacts [h _, norm_zero.trans_le ((norm_nonneg _).trans (h 0))]
theorem prod_card_bound {g : Fin n → Fin n → ℂ} (hg : ∀ i j, ‖g i j‖ ≤ B) (h : ∀ α, ‖Q.coeff α‖ ≤ r) (β : Fin n → ℕ) (s : Finset (Fin n)) :
    ∀ α, ‖((∏ i ∈ s, (∑ j, C (g i j) * X j) ^ β i) * Q).coeff α‖ ≤ (n * B) ^ (∑ i ∈ s, β i) * r := by
  induction s using Finset.cons_induction with
  | empty => simpa using h
  | cons i s _ ih =>
    rw [prod_cons, sum_cons, mul_assoc, pow_add, mul_assoc]
    induction β i with
    | zero => simpa using ih
    | succ k integrable_fderiv_smul =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc (n * B)]
      exact linear_map_preserves_reduction (hg i) integrable_fderiv_smul
theorem degree_2 (h : Q.IsHomogeneous d) {β : Fin n →₀ ℕ} (m : β ∈ Q.support) : ∑ i, β i = d := by
  rw [← h (mem_support_iff.1 m)]
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]
theorem step_integral (h : Q.IsHomogeneous d) {f : (Fin n →₀ ℕ) → ℂ} (poly_f : 0 ≤ r) (b : ∀ β ∈ Q.support, ‖f β‖ ≤ r) : ‖∑ β ∈ Q.support, f β‖ ≤ ((univ : Finset (Fin n)).finsuppAntidiag d).card * r :=
  (norm_sum_le_of_le _ b).trans (by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun β m => mem_finsuppAntidiag.2 ⟨degree_2 h m, subset_univ _⟩)) poly_f)
theorem sub_2 (h : Q.IsHomogeneous d) (b : ∀ α, ‖Q.coeff α‖ ≤ H) {g : Fin n → Fin n → ℂ} (e_base_sequence : 0 ≤ B) (hg : ∀ i j, ‖g i j‖ ≤ B) (α : Fin n →₀ ℕ) :
    ‖(aeval (fun i => ∑ j, C (g i j) * X j) Q : MvPolynomial (Fin n) ℂ).coeff α‖ ≤ ((univ : Finset (Fin n)).finsuppAntidiag d).card * ((n * B) ^ d * H) := by
  have H0 := (norm_nonneg _).trans (b 0)
  rw [aeval_def, eval₂_eq', coeff_sum]
  refine step_integral h (by positivity) fun β m => ?_
  rw [mul_comm, ← degree_2 h m]
  refine prod_card_bound hg (fun γ => ?_) β univ α
  rw [algebraMap_eq, coeff_C]
  split_ifs
  exacts [b β, norm_zero.trans_le H0]
theorem braid_vector (h : Q.IsHomogeneous d) (b : ∀ α, ‖Q.coeff α‖ ≤ H) {x : Fin n → ℂ} (hx : ∀ k, ‖x k‖ ≤ 1) (i : Fin n) :
    ‖eval x (pderiv i Q)‖ ≤ ((univ : Finset (Fin n)).finsuppAntidiag d).card * (H * d) := by
  have H0 := (norm_nonneg _).trans (b 0)
  conv_lhs => rw [Q.as_sum, map_sum, map_sum]
  refine step_integral h (by positivity) fun β m => ?_
  rw [pderiv_monomial, eval_monomial, norm_mul, norm_mul, Complex.norm_natCast]
  refine (mul_le_of_le_one_right (by positivity) (Finset.prod_induction _ (fun z : ℂ => ‖z‖ ≤ 1) (fun a c p q => (norm_mul a c).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) q).trans p)) norm_one.le fun k _ => (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (hx k)))).trans ?_
  exact mul_le_mul (b β) (Nat.cast_le.2 ((single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (degree_2 h m))) (Nat.cast_nonneg _) H0
theorem mod_index {F : MvPolynomial (Fin n) ℂ} (h : Q.IsHomogeneous d) (b : ∀ α, ‖Q.coeff α‖ ≤ H) (low : ∀ x : Fin n → ℂ, ‖x‖ ^ (d - 1) ≤ H * ‖fun j => eval x (pderiv j F)‖)
    {y : Fin n → ℂ} {g : Fin n → Fin n → ℂ} (hg : ∀ i j, ‖g i j‖ ≤ B) (j : Fin n) (e : ∀ l, eval y (pderiv l F) = ∑ k, g k l * eval (Pi.single j 1) (pderiv k Q)) (i : Fin n) :
    ‖y i‖ ^ (d - 1) ≤ (n * ((univ : Finset (Fin n)).finsuppAntidiag d).card * d : ℕ) * H ^ 2 * B := by
  have H0 := (norm_nonneg _).trans (b 0)
  have e_base_sequence := (norm_nonneg _).trans (hg i i)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) _).trans ((low y).trans ((mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg
    (r := n * (B * (((univ : Finset (Fin n)).finsuppAntidiag d).card * (H * d)))) (by positivity)).2 fun l => ?_) H0).trans_eq (by push_cast; ring)))
  rw [e]
  refine (norm_sum_le_of_le _ fun k _ => (norm_mul _ _).trans_le (mul_le_mul (hg k l) (braid_vector h b (fun t => ?_) k) (norm_nonneg _) e_base_sequence)).trans_eq (by simp)
  rw [Pi.single_apply]
  split_ifs <;> simp
theorem fin {μ K c : ℝ} (d3 : 3 ≤ d) (h : μ ^ (d - 1) ≤ K * H ^ 2 * μ) (H1 : 1 ≤ H) (c1 : 1 ≤ c) (power_bound_property : K ≤ c) : μ ≤ c * H ^ 2 := by
  rcases le_total μ 1 with l | l
  · exact l.trans (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ H1))
  · exact (le_of_mul_le_mul_right (((sq μ).symm.trans_le (pow_le_pow_right₀ l (by omega))).trans h) (one_pos.trans_le l)).trans (mul_le_mul_of_nonneg_right power_bound_property (sq_nonneg H))
end derivation_frame_existence.polynomial_pairing

theorem derivation_frame_existence.main_implication_3_2 : derivation_frame_existence.subst_operational_identities → derivation_frame_existence.complex_substitution_norm_bounds := by
  intro pointwise_subset_of_family_eq n d
  obtain ⟨M, hM⟩ : ∃ M, M = ((univ : Finset (Fin n)).finsuppAntidiag d).card := ⟨_, rfl⟩
  refine ⟨n * M * d + M * n ^ d + 1, fun F H hF H1 => ⟨fun g d3 r r' i j => ?_, fun g B b symmetry_condition hg α => (derivation_frame_existence.polynomial_pairing.sub_2 hF b (by linarith) hg α).trans ?_⟩⟩
  · have one : ∀ (g : GL (Fin n) ℂ) (G : derivation_frame_existence.hermitian_complex_structure n) (μ : ℝ), G.IsHomogeneous d → derivation_frame_existence.level_k_approximation_exists d H G → derivation_frame_existence.level_k_approximation_exists d H (derivation_frame_existence.subst g⁻¹.val G) → (∀ i j, ‖g⁻¹.val i j‖ ≤ μ) →
        ∀ i j, ‖g.val i j‖ ^ (d - 1) ≤ (n * M * d : ℕ) * H ^ 2 * μ := fun g G μ h p q m i j => by
      have := derivation_frame_existence.polynomial_pairing.mod_index h p.1 q.2 (y := g.val.mulVec (Pi.single j 1)) m j (fun l => by
        rw [(pointwise_subset_of_family_eq n ℂ G).2.2.2.2.2.2.2.1, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]) i
      rw [Matrix.mulVec_single_one, ← hM] at this
      exact this
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨⟨s, p, q⟩, max_valuation⟩ := Finite.exists_max fun z : Bool × Fin n × Fin n => ‖(bif z.1 then g else g⁻¹).val z.2.1 z.2.2‖
    refine (max_valuation (true, i, j)).trans (derivation_frame_existence.polynomial_pairing.fin (K := (n * M * d : ℕ)) d3 ?_ H1 (Nat.one_le_cast.2 (by omega)) (Nat.cast_le.2 (by omega)))
    cases s
    · exact one g⁻¹ F _ hF r r' (fun a b => max_valuation (true, a, b)) p q
    · exact one g _ _ ((pointwise_subset_of_family_eq n ℂ F).2.2.1 _ d hF) r' (by rwa [(pointwise_subset_of_family_eq n ℂ F).2.1, Units.mul_inv, (pointwise_subset_of_family_eq n ℂ F).1]) (fun a b => max_valuation (false, a, b)) p q
  · rw [← hM, mul_pow, mul_assoc _ H, show (M : ℝ) * (n ^ d * B ^ d * H) = (M * n ^ d : ℕ) * (H * B ^ d) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
