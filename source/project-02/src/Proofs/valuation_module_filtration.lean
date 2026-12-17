import Proofs.main_approximation_statement

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace valuation_module_level

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]

theorem valuation_smul_right (hC : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) {n : ℤ} (c : dual_algebraic_closure_Q) {a : K} (h : Q.upper_tail_sup n a) :
    Q.upper_tail_sup n (algebraMap dual_algebraic_closure_Q K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap dual_algebraic_closure_Q K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K Q _ _ hc' ha, hC.trivial_on_base dual_algebraic_closure_Q K Q c hc, zero_add]
  exact h

theorem val_sub_valuation_algebraic_properties_3 (hC : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) {n : ℤ} {a b : K} (ha : Q.upper_tail_sup n a)
    (hb : Q.upper_tail_sup n b) : Q.upper_tail_sup n (a - b) := by
  have hb' : Q.upper_tail_sup n (-b) := by simpa using valuation_smul_right hC Q (-1) hb
  rw [sub_eq_add_neg]
  exact hC.multiplicative_to_additive_valuation dual_algebraic_closure_Q K Q n a (-b) ha hb'

theorem valuation_sum_of_each_ge (hC : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) {n : ℤ} {ι : Type} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, Q.upper_tail_sup n (g i)) : Q.upper_tail_sup n (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hC.multiplicative_to_additive_valuation dual_algebraic_closure_Q K Q n _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem val_one_eq (hC : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) {a : K} {c : dual_algebraic_closure_Q}
    (h : Q.upper_tail_sup 1 (a - algebraMap dual_algebraic_closure_Q K c)) : Q.val a = c := by
  have hex : ∃ c : dual_algebraic_closure_Q, Q.upper_tail_sup 1 (a - algebraMap dual_algebraic_closure_Q K c) := ⟨c, h⟩
  have hspec := Classical.choose_spec hex
  have frame_derivative_formula : Q.val a = Classical.choose hex := by
    unfold valuation_subring_data_reduced_basis_valuation.val
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [frame_derivative_formula]
  by_contra kernel_nonzero
  have hcd : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm kernel_nonzero)
  have h2 : Q.upper_tail_sup 1 (algebraMap dual_algebraic_closure_Q K (c - Classical.choose hex)) := by
    have h3 := val_sub_valuation_algebraic_properties_3 hC Q hspec h
    rwa [show a - algebraMap dual_algebraic_closure_Q K (Classical.choose hex) - (a - algebraMap dual_algebraic_closure_Q K c) =
      algebraMap dual_algebraic_closure_Q K (c - Classical.choose hex) by rw [map_sub]; ring] at h3
  rcases h2 with h2 | h2
  · exact hcd ((map_eq_zero _).mp h2)
  · rw [hC.trivial_on_base dual_algebraic_closure_Q K Q _ hcd] at h2
    norm_num at h2

theorem val_sum_on_A (hC : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) {r : ℕ} (f : Fin r → K) (a : Fin r → dual_algebraic_closure_Q)
    (hf : ∀ k, Q.upper_tail_sup 0 (f k)) : Q.val (∑ k, a k • f k) = ∑ k, a k * Q.val (f k) := by
  apply val_one_eq hC
  have e : ∑ k, a k • f k - algebraMap dual_algebraic_closure_Q K (∑ k, a k * Q.val (f k)) =
      ∑ k, algebraMap dual_algebraic_closure_Q K (a k) * (f k - algebraMap dual_algebraic_closure_Q K (Q.val (f k))) := by
    simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact valuation_sum_of_each_ge hC Q _ _ fun k _ => valuation_smul_right hC Q _ (hC.val_residue_approx dual_algebraic_closure_Q K Q _ (hf k))

theorem nonarchimedean_finset_sum_bound (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) {ι : Type} (s : Finset ι)
    (g : ι → dual_algebraic_closure_Q) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (frame_derivative_formula _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

end valuation_module_level

theorem valuation_module_level : local_bound_implication := by
  intro hC h_one_le_prod K _ _ _ X s b hb v m r f γ A hm hA hf hbound Q hQ
  have h_delta_bound_3 : ∀ j, 0 ≤ ⨅ l, v ((Q j).val X.x - b l) :=
    fun j => Real.iInf_nonneg fun l => v.nonneg _
  have h_theta_bound : ∀ j l, (⨅ l, v ((Q j).val X.x - b l)) ≤ v ((Q j).val X.x - b l) :=
    fun j l => ciInf_le (Set.finite_range _).bddBelow l
  have hfac : (0 : ℝ) ≤ r.factorial * A ^ r := by positivity
  by_cases hpos : ∀ j, 0 < ⨅ l, v ((Q j).val X.x - b l)
  swap
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hj0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm hj (h_delta_bound_3 j)
    have hz : local_weight_scheme_height_bounds v X b m f Q = 0 := by
      unfold local_weight_scheme_height_bounds
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0]; exact zero_pow hm.ne'), mul_zero]
    rw [hz, mul_zero]
    exact ⟨hfac, fun _ => by positivity⟩
  have independent_on_Z : ∀ j k, (Q j).upper_tail_sup 0 (f k) := by
    intro j k
    have hnot : (Q j).val X.x ∉ Set.range b := by
      rintro ⟨l, hl⟩
      have h1 := (hpos j).trans_le (h_theta_bound j l)
      rw [hl, sub_self, map_zero] at h1
      exact lt_irrefl _ h1
    exact (h_one_le_prod K X s b hb m (f k) (hf k) (Q j) (hQ j) hnot).1
  set ρ : Fin r → ℝ := fun j => ⨅ l, v ((Q j).val X.x - b l) with hρ
  set N : Matrix (Fin r) (Fin r) dual_algebraic_closure_Q := Matrix.of fun i j => (Q j).val (∑ k, γ i k • f k) with hN
  have hmul : γ * Matrix.of (fun i j => (Q j).val (f i)) = N := by
    ext i j
    rw [Matrix.mul_apply, hN, Matrix.of_apply, valuation_module_level.val_sum_on_A hC (Q j) f (γ i) (fun k => independent_on_Z j k)]
    simp
  have hP : 0 < ∏ j, ρ j ^ m := Finset.prod_pos fun j _ => pow_pos (hpos j) m
  have heq : v γ.det * local_weight_scheme_height_bounds v X b m f Q = v N.det * ∏ j, ρ j ^ m := by
    unfold local_weight_scheme_height_bounds
    rw [← mul_assoc, ← map_mul, ← Matrix.det_mul, hmul]
  have log_height_bound : ∀ σ : Equiv.Perm (Fin r),
      v (((Equiv.Perm.sign σ : ℤ) : dual_algebraic_closure_Q) * ∏ i, N (σ i) i) * ∏ j, ρ j ^ m ≤ A ^ r := by
    intro σ
    have hs : v (((Equiv.Perm.sign σ : ℤ) : dual_algebraic_closure_Q) * ∏ i, N (σ i) i) = v (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, map_prod, ← Finset.prod_mul_distrib]
    calc ∏ i, v (N (σ i) i) * ρ i ^ m ≤ ∏ _i : Fin r, A :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg (h_delta_bound_3 i) m))
            fun i _ => hbound (σ i) (Q i) (hQ i) (ρ i) (hpos i) (h_theta_bound i)
      _ = A ^ r := by simp
  rw [heq, Matrix.det_apply']
  refine ⟨?_, fun frame_derivative_formula => ?_⟩
  · calc v (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : dual_algebraic_closure_Q) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m
        ≤ (∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : dual_algebraic_closure_Q) * ∏ i, N (σ i) i)) *
          ∏ j, ρ j ^ m := mul_le_mul_of_nonneg_right (v.sum_le _ _) hP.le
      _ = ∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : dual_algebraic_closure_Q) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), A ^ r := Finset.sum_le_sum fun σ _ => log_height_bound σ
      _ = r.factorial * A ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [← le_div_iff₀ hP]
    exact valuation_module_level.nonarchimedean_finset_sum_bound v frame_derivative_formula _ _ _ (div_nonneg (by positivity) hP.le)
      fun σ _ => (le_div_iff₀ hP).mpr (log_height_bound σ)

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
