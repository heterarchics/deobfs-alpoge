module
public import Proofs.derivation_span_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.symmetric_positive_definite_imag
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance

theorem ht_eq_log_max_num_den_diophantine_approximation_main_6 (q : ℚ) : ht q = Real.log (max q.num.natAbs q.den : ℕ) := by
  unfold ht; rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

theorem max_num_den_eq_exp_ht (q : ℚ) : ((max q.num.natAbs q.den : ℕ) : ℝ) = Real.exp (ht q) := by
  rw [ht_eq_log_max_num_den_diophantine_approximation_main_6, Real.exp_log (Nat.cast_pos.2 (lt_of_lt_of_le q.pos (le_max_right _ _)))]

theorem den_le_exp_ht (q : ℚ) : (q.den : ℝ) ≤ Real.exp (ht q) := by
  rw [← max_num_den_eq_exp_ht]; exact_mod_cast le_max_right _ _

theorem abs_num_le_exp_ht (q : ℚ) : |(q.num : ℝ)| ≤ Real.exp (ht q) := by
  rw [← max_num_den_eq_exp_ht]
  have h : (q.num.natAbs : ℝ) ≤ ((max q.num.natAbs q.den : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  rwa [Nat.cast_natAbs, Int.cast_abs] at h

theorem ht_int_le_log {z : ℤ} {M : ℝ} (hM : 1 ≤ M) (hz : |(z : ℝ)| ≤ M) : ht (z : ℚ) ≤ Real.log M := by
  rw [ht_eq_log_max_num_den_diophantine_approximation_main_6, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
  exact max_le hz hM

def is_integer_bounded_by (q : ℚ) (R : ℝ) : Prop := ∃ z : ℤ, (z : ℚ) = q ∧ |(z : ℝ)| ≤ R

theorem is_integer_bounded_by.mono {q : ℚ} {R R' : ℝ} (h : is_integer_bounded_by q R) (hR : R ≤ R') : is_integer_bounded_by q R' :=
  let ⟨z, hz, hb⟩ := h; ⟨z, hz, hb.trans hR⟩

theorem is_integer_bounded_by.add {a b : ℚ} {R R' : ℝ} (ha : is_integer_bounded_by a R) (hb : is_integer_bounded_by b R') : is_integer_bounded_by (a + b) (R + R') := by
  obtain ⟨z, rfl, hz⟩ := ha
  obtain ⟨z', rfl, hz'⟩ := hb
  exact ⟨z + z', by push_cast; ring, by push_cast; exact (abs_add_le _ _).trans (add_le_add hz hz')⟩

theorem is_integer_bounded_by.mul {a b : ℚ} {R R' : ℝ} (ha : is_integer_bounded_by a R) (hb : is_integer_bounded_by b R') : is_integer_bounded_by (a * b) (R * R') := by
  obtain ⟨z, rfl, hz⟩ := ha
  obtain ⟨z', rfl, hz'⟩ := hb
  refine ⟨z * z', by push_cast; ring, ?_⟩
  push_cast
  rw [abs_mul]
  exact mul_le_mul hz hz' (abs_nonneg _) ((abs_nonneg _).trans hz)

theorem is_integer_bounded_by.natCast (n : ℕ) : is_integer_bounded_by n n := ⟨n, by push_cast; rfl, by simp⟩

theorem is_integer_bounded_by.growth_bound_finset_sum {σ : Type} (S : Finset σ) (f : σ → ℚ) (R : σ → ℝ) (h : ∀ s ∈ S, is_integer_bounded_by (f s) (R s)) :
    is_integer_bounded_by (∑ s ∈ S, f s) (∑ s ∈ S, R s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

theorem is_integer_bounded_by.finset_prod_x {σ : Type} (S : Finset σ) (f : σ → ℚ) (R : σ → ℝ) (h : ∀ s ∈ S, is_integer_bounded_by (f s) (R s)) :
    is_integer_bounded_by (∏ s ∈ S, f s) (∏ s ∈ S, R s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a S)).mul (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

theorem is_integer_bounded_by.pow {a : ℚ} {R : ℝ} (h : is_integer_bounded_by a R) (n : ℕ) : is_integer_bounded_by (a ^ n) (R ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem den_mul_rat_is_integer_bounded (q : ℚ) : is_integer_bounded_by (q.den * q) (Real.exp (ht q)) :=
  ⟨q.num, by rw [mul_comm, Rat.mul_den_eq_num], abs_num_le_exp_ht q⟩

theorem mv_poly_clear_denominator {τ : Type} [Fintype τ] {N : ℕ} (S : τ → Finset (Fin N →₀ ℕ)) (γ : τ → (Fin N →₀ ℕ) → ℚ)
    (g : Fin N → ℚ) (d : ℕ) (B₁ B₂ : ℝ) (hd : ∀ s, ∀ α ∈ S s, ∀ n, α n ≤ d)
    (hγ : ∀ s, ∀ α ∈ S s, ht (γ s α) ≤ B₁) (hg : ∀ n, ht (g n) ≤ B₂) :
    ∃ Q : ℚ, Q ≠ 0 ∧ ∀ s, is_integer_bounded_by (Q * ∑ α ∈ S s, γ s α * ∏ n, g n ^ α n)
      ((S s).card * (Real.exp (((∑ s, (S s).card : ℕ) + 1) * B₁) * Real.exp B₂ ^ (N * d))) := by
  classical
  set Γ : ℕ := ∏ s, ∏ α ∈ S s, (γ s α).den with hΓ
  set Δ : ℕ := ∏ n, (g n).den ^ d with hΔ
  have gamma_pos_2 : 0 < Γ := Finset.prod_pos fun s _ => Finset.prod_pos fun α _ => (γ s α).pos
  have h_delta_abs_pos : 0 < Δ := Finset.prod_pos fun n _ => pow_pos (g n).pos d
  have partial_sum_bound : (Γ : ℝ) ≤ Real.exp ((∑ s, (S s).card : ℕ) * B₁) := by
    rw [Real.exp_nat_mul, hΓ]
    push_cast
    calc ∏ s, ∏ α ∈ S s, ((γ s α).den : ℝ) ≤ ∏ s, ∏ α ∈ S s, Real.exp B₁ := by
          gcongr with s _ α hα
          exact (den_le_exp_ht _).trans (Real.exp_le_exp.2 (hγ s α hα))
      _ = Real.exp B₁ ^ (∑ s, (S s).card) := by
          simp only [Finset.prod_const]; exact Finset.prod_pow_eq_pow_sum _ _ _
  refine ⟨(Γ : ℚ) * Δ, by positivity, fun s => ?_⟩
  have key : ∀ α ∈ S s, is_integer_bounded_by ((Γ : ℚ) * Δ * (γ s α * ∏ n, g n ^ α n))
      (Real.exp (((∑ s, (S s).card : ℕ) + 1) * B₁) * Real.exp B₂ ^ (N * d)) := by
    intro α hα
    have hsplit : (Γ : ℚ) * Δ * (γ s α * ∏ n, g n ^ α n) =
        ((Γ : ℚ) * γ s α) * ∏ n, (((g n).den : ℚ) ^ (d - α n) * (((g n).den : ℚ) * g n) ^ α n) := by
      have h : ∀ n, ((g n).den : ℚ) ^ (d - α n) * (((g n).den : ℚ) * g n) ^ α n =
          ((g n).den : ℚ) ^ d * g n ^ α n := by
        intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (hd s α hα n)]
      simp_rw [h, Finset.prod_mul_distrib, hΔ]
      push_cast
      ring
    rw [hsplit]
    refine is_integer_bounded_by.mul ?_ ?_
    · obtain ⟨Γ', h_step_infimum⟩ : (γ s α).den ∣ Γ :=
        (Finset.dvd_prod_of_mem _ hα).trans
          (Finset.dvd_prod_of_mem (fun s => ∏ α ∈ S s, (γ s α).den) (Finset.mem_univ s))
      have h1 : Γ' ≤ Γ := Nat.le_of_dvd gamma_pos_2 ⟨(γ s α).den, by rw [h_step_infimum, mul_comm]⟩
      have h2 : (Γ' : ℝ) ≤ Real.exp ((∑ s, (S s).card : ℕ) * B₁) := (by exact_mod_cast h1 : (Γ' : ℝ) ≤ Γ).trans partial_sum_bound
      have h3 : (Γ : ℚ) * γ s α = (Γ' : ℚ) * (((γ s α).den : ℚ) * γ s α) := by
        rw [h_step_infimum]; push_cast; ring
      rw [h3, add_mul, one_mul, Real.exp_add]
      exact ((is_integer_bounded_by.natCast Γ').mono h2).mul ((den_mul_rat_is_integer_bounded _).mono (Real.exp_le_exp.2 (hγ s α hα)))
    · have h : Real.exp B₂ ^ (N * d) = ∏ n : Fin N, (Real.exp B₂ ^ (d - α n) * Real.exp B₂ ^ α n) := by
        rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (hd s α hα n), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
      rw [h]
      refine is_integer_bounded_by.finset_prod_x _ _ _ fun n _ => ?_
      exact (((is_integer_bounded_by.natCast _).mono ((den_le_exp_ht _).trans (Real.exp_le_exp.2 (hg n)))).pow _).mul
        (((den_mul_rat_is_integer_bounded _).mono (Real.exp_le_exp.2 (hg n))).pow _)
  have := is_integer_bounded_by.growth_bound_finset_sum (S s) _ _ key
  rw [Finset.sum_const, nsmul_eq_mul] at this
  rwa [Finset.mul_sum]

section Kernel
attribute [local instance] Matrix.seminormedAddCommGroup

theorem siegel_lemma {ρ β : Type} [Fintype ρ] [Fintype β] (M : Matrix ρ β ℤ) (B T : ℝ) (hB : 0 ≤ B)
    (hM : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B) (hcard : Fintype.card ρ < Fintype.card β)
    (hsize : (Fintype.card ρ : ℝ) * (Real.log (Fintype.card β) + B) ≤
      ((Fintype.card β : ℝ) - Fintype.card ρ) * T) :
    ∃ t : β → ℤ, t ≠ 0 ∧ M.mulVec t = 0 ∧ ∀ b, |(t b : ℝ)| ≤ Real.exp T := by
  classical
  have hβ : 0 < Fintype.card β := lt_of_le_of_lt (Nat.zero_le _) hcard
  obtain ⟨b₀⟩ := Fintype.card_pos_iff.1 hβ
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
  have hd : (0 : ℝ) < (Fintype.card β : ℝ) - Fintype.card ρ := by
    have : (Fintype.card ρ : ℝ) < Fintype.card β := by exact_mod_cast hcard
    linarith
  have hT : 0 ≤ T := by
    have hl : 0 ≤ Real.log (Fintype.card β) := Real.log_natCast_nonneg _
    have h0 : 0 ≤ (Fintype.card ρ : ℝ) * (Real.log (Fintype.card β) + B) := by positivity
    by_contra hT
    have : ((Fintype.card β : ℝ) - Fintype.card ρ) * T < 0 := mul_neg_of_pos_of_neg hd (lt_of_not_ge hT)
    linarith
  rcases Nat.eq_zero_or_pos (Fintype.card ρ) with hm | hm
  · have : IsEmpty ρ := Fintype.card_eq_zero_iff.1 hm
    refine ⟨Pi.single b₀ 1, fun h => by simpa using congrFun h b₀, funext fun e => isEmptyElim e, fun b => ?_⟩
    refine le_trans ?_ (Real.one_le_exp hT)
    by_cases hb : b = b₀
    · subst hb; simp
    · simp [hb]
  · obtain ⟨t, height_of_finite_family_nonneg, m_eq_n_mul_two_t, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M hcard hm
    refine ⟨t, height_of_finite_family_nonneg, m_eq_n_mul_two_t, fun b => le_trans ?_ (le_trans hnorm ?_)⟩
    · have := norm_le_pi_norm t b
      rwa [Int.norm_eq_abs] at this
    · have h_power_ineq_3 : max 1 ‖M‖ ≤ Real.exp B := max_le (Real.one_le_exp hB)
        ((Matrix.norm_le_iff (Real.exp_pos B).le).2 fun e b => by rw [Int.norm_eq_abs]; exact hM e b)
      calc _ ≤ ((Fintype.card β : ℝ) * Real.exp B) ^ ((Fintype.card ρ : ℝ) / ((Fintype.card β : ℝ) - Fintype.card ρ)) :=
            Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h_power_ineq_3 hpos.le) (by positivity)
        _ = Real.exp ((Real.log (Fintype.card β) + B) *
              ((Fintype.card ρ : ℝ) / ((Fintype.card β : ℝ) - Fintype.card ρ))) := by
            rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hpos.ne' (Real.exp_pos B).ne', Real.log_exp]
        _ ≤ Real.exp T := by
            refine Real.exp_le_exp.2 ?_
            rw [mul_div_assoc', div_le_iff₀ hd]
            linarith

end Kernel

def fiber_card {m r : ℕ} (a : Fin m → Fin r) (j : Fin r) : ℕ := (List.ofFn a).count j

theorem count_scaled {m r : ℕ} (a : Fin m → Fin r) (j : Fin r) : fiber_card a j ≤ m := by
  unfold fiber_card
  exact List.count_le_length.trans (le_of_eq (List.length_ofFn))

theorem commuting_derivations_implies_commute {K : Type} [Field K] [CharZero K] {D₁ D₂ : Derivation ℚ K K} (h : ⁅D₁, D₂⁆ = 0) :
    Commute (D₁ : Module.End ℚ K) (D₂ : Module.End ℚ K) := by
  show (D₁ : Module.End ℚ K) * D₂ = D₂ * D₁
  refine LinearMap.ext fun x => ?_
  have := congrArg (fun D : Derivation ℚ K K => D x) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  simpa [Module.End.mul_apply, sub_eq_zero] using this

theorem commuting_derivations_equal_count_implies_equal_product {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (fatou_component : ∀ a b, ⁅v a, v b⁆ = 0) {m m' : ℕ} (a : Fin m → Fin r) (a' : Fin m' → Fin r)
    (h : ∀ j, fiber_card a j = fiber_card a' j) : product_eval (v ∘ a) = product_eval (v ∘ a') := by
  have hp : (List.ofFn a).Perm (List.ofFn a') := List.perm_iff_count.2 h
  have e : ∀ {m : ℕ} (a : Fin m → Fin r),
      product_eval (v ∘ a) = ((List.ofFn a).map fun c => (v c : Module.End ℚ K)).prod := by
    intro m a; rw [List.map_ofFn]; rfl
  rw [e, e]
  refine (hp.map _).prod_eq' (List.pairwise_of_forall_mem_list fun x hx y hy => ?_)
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hy
  exact commuting_derivations_implies_commute (fatou_component c c')

theorem aeval_expansion_height_bound_siegel_lemma (values : ultrafilter_limit_field_axioms) {𝒮 : torsion_valuation_setup} (X : structure_submodule_embedding_data 𝒮) {N : ℕ} (G : Fin N → X.K)
    (P : MvPolynomial (Fin N) X.κ) : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι (MvPolynomial.aeval G P)) =
      ∑ α ∈ P.support, 𝒮.𝔸.val i (X.ι (P.coeff α : X.K)) * ∏ n, 𝒮.𝔸.val i (X.ι (G n)) ^ α n := by
  classical
  obtain ⟨-, -, -, -, -, -, h_aeval_zero_11, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let w : Fin N ⊕ X.K → 𝒮.𝔸.L := Sum.elim (fun n => X.ι (G n)) X.ι
  let Φ : MvPolynomial (Fin N ⊕ X.K) ℤ :=
    ∑ α ∈ P.support, MvPolynomial.X (Sum.inr (P.coeff α : X.K)) * ∏ n, MvPolynomial.X (Sum.inl n) ^ α n
  have h2 : MvPolynomial.aeval G P = ∑ α ∈ P.support, (P.coeff α : X.K) * ∏ n, G n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have h1 : MvPolynomial.aeval w Φ = X.ι (MvPolynomial.aeval G P) := by
    rw [h2]
    simp [Φ, w, map_sum, map_mul, map_prod, map_pow]
  filter_upwards [h_aeval_zero_11 _ w Φ] with i hi
  rw [← h1, hi]
  simp [Φ, w]

theorem gen_sub_iterate (values : ultrafilter_limit_field_axioms) (𝒮 : torsion_valuation_setup) {ρ β : Type} [Fintype ρ] [Fintype β]
    (z : ρ → β → 𝒮.𝔸.L) (k : ℕ)
    (h : ∀ᶠ i in 𝒮.U, ∃ s : β → ℤ, s ≠ 0 ∧ (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (z e b) = 0) ∧
      ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i)) :
    ∃ y : β → 𝒮.𝔸.L, y ≠ 0 ∧ (∀ᶠ i in 𝒮.U, ∀ w b, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ e, ∑ b, y b * z e b = 0 := by
  classical
  obtain ⟨log_height_rational_bound, -, -, -, hinj, hsum, -, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : ℕ → (β → ℤ) → Prop := fun i s => s ≠ 0 ∧ (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (z e b) = 0) ∧
    ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i)
  let S : ℕ → β → ℤ := fun i => if hi : ∃ s, P i s then hi.choose else 0
  have hS : ∀ᶠ i in 𝒮.U, P i (S i) := h.mono fun i hi' => by
    have hi : ∃ s, P i s := hi'
    rw [show S i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  have left_kernel_of_one_minus_eps : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  have hy : ∀ b, ∃ y : 𝒮.𝔸.L, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i y = S i b := fun b =>
    𝒮.𝔸.complete (fun i => (S i b : ℚ)) k (by
      filter_upwards [hS, left_kernel_of_one_minus_eps] with i hi hJi
      have := ht_int_le_log (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hJi)) (hi.2.2 b)
      rwa [Real.log_exp] at this)
  choose y hy using hy
  have hy' : ∀ᶠ i in 𝒮.U, ∀ b, 𝒮.𝔸.val i (y b) = S i b := eventually_all.2 hy
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (log_height_rational_bound 0).mono fun i hi => by simpa using hi
  refine ⟨y, fun hy0 => ?_, ?_, fun e => ?_⟩
  · have : ∀ᶠ _ in (𝒮.U : Filter ℕ), False := by
      filter_upwards [hS, hy', house_zero_eq_zero_house_function_and_theta_polynomials] with i hi hyi h0
      apply hi.1
      funext b
      have := hyi b
      rw [hy0, Pi.zero_apply, h0] at this
      show S i b = 0
      exact_mod_cast this.symm
    exact this.exists.elim fun _ h => h
  · filter_upwards [hy', hS] with i hyi hi
    intro w b
    rw [hyi b]
    cases w with
    | none => simpa [weighted_norm_adelic_transcendence_setup, bound] using hi.2.2 b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (S i b)
      simp only [weighted_norm_adelic_transcendence_setup, bound, Option.elim]
      exact_mod_cast this
  · apply hinj
    filter_upwards [hsum β Finset.univ (fun b => y b * z e b), hy', hS, house_zero_eq_zero_house_function_and_theta_polynomials,
      eventually_all.2 fun b => 𝒮.𝔸.val_mul (y b) (z e b)] with i h1 h2 h3 h4 h5
    rw [h1.1, h4]
    simp_rw [h5, h2]
    exact h3.2.1 e

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.symmetric_positive_definite_imag

namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.symmetric_positive_definite_imag

theorem diophantine_vanishing_main_result : lift_preserves_derivation_lift_properties_4 := by
  intro values _ degree 𝒮 X r v t A h_generic hcomm
  classical
  obtain ⟨N, C, G, hG⟩ := degree 𝒮 X r (r + 1) v t h_generic
  have j_squared_eq_neg_one : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  choose cG power_series_homogenized_eval using fun n => 𝒮.𝔸.bounded (X.ι (G n))
  set shifted_distance_log_sum_bound : ℝ := ∑ n, max 0 (cG n) with h_obtained_14
  have sum_bound_nonneg : 0 ≤ shifted_distance_log_sum_bound := Finset.sum_nonneg fun n _ => le_max_left _ _
  have h_extra_prop_2 : ∀ᶠ i in 𝒮.U, ∀ n, ht (𝒮.𝔸.val i (X.ι (G n))) ≤ shifted_distance_log_sum_bound * 𝒮.J i := by
    filter_upwards [eventually_all.2 power_series_homogenized_eval, j_squared_eq_neg_one] with i hi hJi n
    refine (hi n).trans (mul_le_mul_of_nonneg_right ?_ hJi)
    exact (le_max_right 0 (cG n)).trans
      (Finset.single_le_sum (f := fun n => max 0 (cG n)) (fun n _ => le_max_left _ _) (Finset.mem_univ n))
  set D : ℕ := C * (1 + A) with hD
  set C' : ℝ := 2 + N * shifted_distance_log_sum_bound * D with hC'
  have h_nonneg_c_prime : 0 ≤ C' := by rw [hC']; positivity
  set c : ℕ := ⌈C' + 2⌉₊ with hc
  have h_witness_77 : C' + 2 ≤ c := Nat.le_ceil _
  set k : ℕ := A ^ r * c + 1 with hk
  have from_membership : 1 ≤ k := Nat.le_add_left 1 _
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have hlt : (A * k) ^ r < k ^ (r + 1) := by
    have norm_inv_two_complex_le_one : 2 ≤ c := by
      have : (2 : ℝ) ≤ c := by linarith
      exact_mod_cast this
    have integral_sq_bound : A ^ r < k := by rw [hk]; nlinarith [Nat.zero_le (A ^ r)]
    have h_ker_finrank_eq : 0 < k ^ r := pow_pos (by omega) r
    rw [mul_pow, pow_succ]
    nlinarith
  let x : (Fin r → Fin (A * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, fiber_card p.2 j = e j then
      product_eval (v ∘ h.choose.2) (curried_module t b) else 0
  have hx : ∀ m < A * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b, product_eval (v ∘ a) (curried_module t b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (A * k) := fun j => ⟨fiber_card a j, (count_scaled a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, fiber_card p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = product_eval (v ∘ h.choose.2) (curried_module t b) := by simp only [x, dite_eq_left h]
    rw [hxe, commuting_derivations_equal_count_implies_equal_product v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hP : ∀ e b, ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ D * k ∧ MvPolynomial.aeval G P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, fiber_card p.2 j = e j
    · obtain ⟨P, h_divides, hPe⟩ := hG k h.choose.1 h.choose.2 b
      refine ⟨P, h_divides.trans ?_, by rw [hPe]; simp only [x, dite_eq_left h]⟩
      have hm : (h.choose.1 : ℕ) < A * k := h.choose.1.2
      calc C * (k + h.choose.1) ≤ C * ((1 + A) * k) :=
            Nat.mul_le_mul_left C (by rw [add_mul, one_mul]; exact Nat.add_le_add_left hm.le k)
        _ = D * k := by rw [hD, mul_assoc]
    · exact ⟨0, by rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P h_divides hPe using hP
  let T : ℕ := ∑ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k), (P s.1 s.2).support.card
  let ε : ℝ := 1 / ((T : ℝ) + 1)
  have h_eps_pos_2 : 0 < ε := div_pos one_pos (Nat.cast_add_one_pos T)
  have h_deg : ∀ᶠ i in 𝒮.U, ∀ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k), ∀ α ∈ (P s.1 s.2).support,
      ht (𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K))) ≤ ε * 𝒮.J i :=
    eventually_all.2 fun s => (eventually_all_finset _).2 fun α _ =>
      (X.mem_iff _).1 ((P s.1 s.2).coeff α).2 ε h_eps_pos_2
  have h_main_result_3 : ∀ᶠ i in 𝒮.U, ∀ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k),
      𝒮.𝔸.val i (X.ι (x s.1 s.2)) = ∑ α ∈ (P s.1 s.2).support,
        𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K)) * ∏ n, 𝒮.𝔸.val i (X.ι (G n)) ^ α n :=
    eventually_all.2 fun s => by rw [← hPe s.1 s.2]; exact aeval_expansion_height_bound_siegel_lemma values X G _
  have h_dl_witness : ∀ᶠ i in 𝒮.U, (T : ℝ) + (r + 1) * Real.log k ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop _
  have finrank_eq_card_3 : ∀ e b, (P e b).support.card ≤ T := fun e b =>
    Finset.single_le_sum (f := fun s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k) => (P s.1 s.2).support.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e, b))
  have h_solution_exists : ∀ᶠ i in 𝒮.U, ∃ s : (Fin (r + 1) → Fin k) → ℤ, s ≠ 0 ∧
      (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (X.ι (x e b)) = 0) ∧ ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i) := by
    filter_upwards [h_deg, h_main_result_3, h_extra_prop_2, j_squared_eq_neg_one, h_dl_witness] with i hci tendsto_v hgi hJi h_det_product_inverse
    have log_nonneg_7 : 0 ≤ ((r : ℝ) + 1) * Real.log k := mul_nonneg (by positivity) (Real.log_natCast_nonneg k)
    have h_bilinear_action : (T : ℝ) ≤ 𝒮.J i := by linarith
    obtain ⟨Q, hQ, h_val_le_one⟩ := mv_poly_clear_denominator (fun s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k) => (P s.1 s.2).support)
      (fun s α => 𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K))) (fun n => 𝒮.𝔸.val i (X.ι (G n))) (D * k)
      (ε * 𝒮.J i) (shifted_distance_log_sum_bound * 𝒮.J i)
      (fun s α hα n => (MvPolynomial.monomial_le_degreeOf n hα).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ n).trans (h_divides s.1 s.2))) hci hgi
    have hbound : ∀ a T' : ℕ, a ≤ T' → (T' : ℝ) ≤ 𝒮.J i → ε = 1 / ((T' : ℝ) + 1) →
        (a : ℝ) * (Real.exp (((T' : ℝ) + 1) * (ε * 𝒮.J i)) * Real.exp (shifted_distance_log_sum_bound * 𝒮.J i) ^ (N * (D * k))) ≤
          Real.exp (C' * k * 𝒮.J i) := by
      intro a T' h_17 h_extra_24 h_extra_37
      have analytic_approx : (T' : ℝ) + 1 ≠ 0 := by positivity
      have t1_mul_eps_eq : ((T' : ℝ) + 1) * (ε * 𝒮.J i) = 𝒮.J i := by rw [h_extra_37]; field_simp
      have hcard : (a : ℝ) ≤ Real.exp (𝒮.J i) := by
        have : (a : ℝ) ≤ T' := by exact_mod_cast h_17
        linarith [Real.add_one_le_exp (𝒮.J i)]
      rw [t1_mul_eps_eq, ← Real.exp_nat_mul]
      calc (a : ℝ) * (Real.exp (𝒮.J i) * Real.exp (((N * (D * k) : ℕ) : ℝ) * (shifted_distance_log_sum_bound * 𝒮.J i)))
          ≤ Real.exp (𝒮.J i) * (Real.exp (𝒮.J i) * Real.exp (((N * (D * k) : ℕ) : ℝ) * (shifted_distance_log_sum_bound * 𝒮.J i))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = Real.exp ((2 + N * D * k * shifted_distance_log_sum_bound) * 𝒮.J i) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (C' * k * 𝒮.J i) := by
            refine Real.exp_le_exp.2 ?_
            rw [hC']
            nlinarith [mul_nonneg (sub_nonneg.2 h_k_le_d) hJi]
    let M : Matrix (Fin r → Fin (A * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (h_val_le_one (e, b)).choose
    have scaled_torsion_identity : ∀ e b, (M e b : ℚ) = Q * 𝒮.𝔸.val i (X.ι (x e b)) := fun e b =>
      (h_val_le_one (e, b)).choose_spec.1.trans (congrArg (fun u => Q * u) (tendsto_v (e, b)).symm)
    have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp (C' * k * 𝒮.J i) := fun e b =>
      (h_val_le_one (e, b)).choose_spec.2.trans (hbound (P e b).support.card T (finrank_eq_card_3 e b) h_bilinear_action rfl)
    have hsize : (((A * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + C' * k * 𝒮.J i) ≤
        (((k ^ (r + 1) : ℕ) : ℝ) - ((A * k) ^ r : ℕ)) * (k * 𝒮.J i) := by
      have orthogonality_condition : (k : ℝ) = (A : ℝ) ^ r * c + 1 := by rw [hk]; push_cast; ring
      have sieve_nonzero_cond : ((k : ℝ) ^ (r + 1) - ((A : ℝ) * k) ^ r) - ((A : ℝ) * k) ^ r * (C' + 1) =
          (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) := by
        linear_combination ((k : ℝ) ^ r) * orthogonality_condition
      have cone_witt_cond : 0 ≤ (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) := by
        have : 0 ≤ (c : ℝ) - C' - 2 := by linarith
        positivity
      have h_inv_k_le_h_j : 0 ≤ (k : ℝ) * 𝒮.J i := mul_nonneg (Nat.cast_nonneg k) hJi
      have hm0 : 0 ≤ ((A : ℝ) * k) ^ r := by positivity
      have h_log_norm_eq_2 : ((r : ℝ) + 1) * Real.log k ≤ k * 𝒮.J i := by nlinarith
      have key : ((k : ℝ) ^ (r + 1) - ((A : ℝ) * k) ^ r) * (k * 𝒮.J i) =
          ((A : ℝ) * k) ^ r * (C' + 1) * (k * 𝒮.J i) + (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) * (k * 𝒮.J i) := by
        linear_combination ((k : ℝ) * 𝒮.J i) * sieve_nonzero_cond
      push_cast
      rw [Real.log_pow, key]
      push_cast
      nlinarith [mul_nonneg cone_witt_cond h_inv_k_le_h_j, mul_le_mul_of_nonneg_left h_log_norm_eq_2 hm0]
    have card_fin_arrow : Fintype.card (Fin r → Fin (A * k)) = (A * k) ^ r := by simp
    have w_card_bound : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
    obtain ⟨s, hs0, hMs, quadratic_form_bound_by_rank⟩ := siegel_lemma M (C' * k * 𝒮.J i) (k * 𝒮.J i)
      (mul_nonneg (mul_nonneg h_nonneg_c_prime (Nat.cast_nonneg k)) hJi) hMb
      (by rw [card_fin_arrow, w_card_bound]; exact hlt) (by rw [card_fin_arrow, w_card_bound]; exact hsize)
    refine ⟨s, hs0, fun e => ?_, quadratic_form_bound_by_rank⟩
    have h := congrFun hMs e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Q * ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (X.ι (x e b)) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * s b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [scaled_torsion_identity]
      ring
    exact (mul_eq_zero.1 h').resolve_left hQ
  obtain ⟨y, hy0, unique_derivation_implies_homogeneous_irreducibility, second_component_5⟩ := gen_sub_iterate values 𝒮 (fun e b => X.ι (x e b)) k h_solution_exists
  refine ⟨k, y, hy0, unique_derivation_implies_homogeneous_irreducibility, fun m hm a => ?_⟩
  obtain ⟨e, he⟩ := hx m hm a
  rw [show (∑ b, y b * X.ι (product_eval (v ∘ a) (curried_module t b))) = ∑ b, y b * X.ι (x e b) from
    Finset.sum_congr rfl fun b _ => by rw [he b]]
  exact second_component_5 e

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
