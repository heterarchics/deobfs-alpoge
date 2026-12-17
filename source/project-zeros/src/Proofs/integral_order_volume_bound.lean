module

public import Proofs.scaled_valuation_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)]
  [∀ v, Fintype (Wo v)]
variable {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ}

omit [∀ v, Fintype (Wo v)] in
theorem integral_order_exp_bound (hh : has_bounded_moments T ord h) (x) : |(T x : ℝ)| ≤ Real.exp h := by
  obtain ⟨p, hp0, -, hp1, hT⟩ := hh
  refine (hT x).trans (mul_le_of_le_one_right (Real.exp_pos h).le
    (prod_le_one₀ (fun v _ => hp0 v x) fun v _ => ?_))
  have := single_le_sum (fun a _ => hp0 v (Function.update x v (a, (x v).2))) (mem_univ (x v).1)
  simpa using this.trans (hp1 v x)

theorem prime_product_as_exp_log_sum {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (b : ℕ → ℕ) :
    ∏ ℓ ∈ S, (ℓ : ℝ) ^ b ℓ = Real.exp (∑ ℓ ∈ S, b ℓ * Real.log ℓ) := by
  rw [Real.exp_sum]
  exact prod_congr rfl fun ℓ hℓ => by
    rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 (hS ℓ hℓ).pos)]

omit [∀ v, Fintype (Wo v)] in
theorem log_sum_bound_by_order (hT : Integral T) (h0 : T ≠ 0) (hh : has_bounded_moments T ord h) {S : Finset ℕ}
    (hS : ∀ ℓ ∈ S, ℓ.Prime) {b : ℕ → ℕ} (hb : ∀ ℓ ∈ S, ∀ x, ∃ n : ℤ, T x = ℓ ^ b ℓ * n) :
    ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨n, hn⟩ := hT x
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by rintro rfl; simp_all
  have hd : ∏ ℓ ∈ S, (ℓ : ℤ) ^ b ℓ ∣ |n| := (dvd_abs _ _).2 <| prod_dvd_of_coprime
    (fun ℓ hℓ mirror_pair_fn h_mem_prime_factors kernel_nonzero_2 => (Nat.isCoprime_iff_coprime.2
      ((Nat.coprime_primes (hS ℓ hℓ) (hS mirror_pair_fn h_mem_prime_factors)).2 kernel_nonzero_2)).pow) fun ℓ hℓ => by
    obtain ⟨k, hk⟩ := hb ℓ hℓ x
    exact ⟨k, by exact_mod_cast hn.symm.trans hk⟩
  have hle : ∏ ℓ ∈ S, (ℓ : ℝ) ^ b ℓ ≤ |(T x : ℝ)| := by
    rw [hn]; exact_mod_cast Int.le_of_dvd (abs_pos.2 quadratic_form_real_part_nonnegativity) hd
  rw [prime_product_as_exp_log_sum hS] at hle
  exact Real.exp_le_exp.1 (hle.trans (integral_order_exp_bound hh x))

def volume_bound_term (is_integer_matrix_integer_matrix_properties Wo : V → Type) [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)] : ℝ :=
  ∑ v, Real.log (Fintype.card (is_integer_matrix_integer_matrix_properties v × Wo v)) + 1

omit [DecidableEq V] in
theorem lower_bound_special_element_approximation_bounds : 1 ≤ volume_bound_term is_integer_matrix_integer_matrix_properties Wo :=
  le_add_of_nonneg_left (by positivity)

variable {m R ν r : ℕ}

theorem cardinality_bound_special_element_approximation_bounds (a : Fin r → rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m ν) (hr : r ≤ ν) (p : independent_pair_structure V m → euclidean_plane) :
    (mk_problem_instance (singletons_iInf (X := fun _ s => Fin ν → is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2) a) p).bounded_support_condition
      (Fintype.card (independent_pair_structure V m) * (ν * volume_bound_term is_integer_matrix_integer_matrix_properties Wo)) := by
  refine (valuation_data_entropy_decomposition_determinant_3.has_bound _).mono ?_
  unfold valuation_data_entropy_decomposition_determinant_3.log_cardinality
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun s _ => ?_
  have key : ∀ a c : ℕ, Real.log ((a * c : ℕ) : ℝ) ≤ Real.log a + Real.log c := fun a c => by
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne c 0 with rfl | hc <;>
      simp [*, Real.log_mul, Real.log_natCast_nonneg]
  have hr : Real.log r ≤ ν := (Real.log_le_self r.cast_nonneg).trans (by exact_mod_cast hr)
  have hc := single_le_sum (f := fun v => Real.log (Fintype.card (is_integer_matrix_integer_matrix_properties v × Wo v)))
    (fun v _ => Real.log_natCast_nonneg _) (mem_univ s.1.2)
  have := key r (Fintype.card (is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2) ^ ν)
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, sum_const, card_univ,
    smul_eq_mul]
  push_cast at this ⊢
  rw [Real.log_pow] at this
  unfold volume_bound_term
  nlinarith [mul_le_mul_of_nonneg_left hc ν.cast_nonneg]

theorem exists_k_with_log_bound (A : ℝ) {ε : ℝ} (hε : 0 < ε) {w_measure : ℕ} (h0 : 0 < w_measure) (r : ℕ) :
    ∃ ν : ℕ, w_measure ∣ ν ∧ 0 < ν ∧ r ≤ ν ∧ ∀ n ≥ ν, A * Real.log ((n : ℕ) + 1) ≤ ε * n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 <| ((Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_left A).bound
      (half_pos hε)
  refine ⟨w_measure * (n₀ + r + 1), dvd_mul_right _ _, by positivity, by nlinarith, fun n hn => ?_⟩
  have h1 := (Nat.le_mul_of_pos_left (n₀ + r + 1) h0).trans hn
  have h2 := hn₀ n (by omega)
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at h2
  nlinarith [le_abs_self (A * Real.log (n + 1)), mul_le_mul_of_nonneg_left h3 hε.le]

theorem flat_existence_special_element_approximation_bounds [Nonempty V] {F : Flat} (hF : F.diophantine_approximation_main_4) (hT : Integral T) (h0 : T ≠ 0)
    (y : V → euclidean_plane) (hh : has_bounded_moments T ord h) (hR : 0 < R) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {U : ℕ → (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {b : ℕ → ℕ} {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → F.val (mk_problem_instance (U ℓ) y) ≤ F.val (mk_problem_instance T y) - η)) (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    {a : Fin r → rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m ν} (ha : ∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i)) {ε t c : ℝ} (ht : 0 ≤ t)
    (hε : ∀ n ≥ ν, Flat.eval_subst_valuation (eval_section y m) * Real.log ((n : ℕ) + 1) ≤ ε * n)
    (hc : ν * (m + 1) ^ Fintype.card V * (h + Real.log R) + c + ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤
      (1 - κ) * (ν * (m + 1) ^ Fintype.card V) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ) :
    ∃ H, F.flat_diophantine_approximation_condition
      (mk_problem_instance (singletons_iInf (X := fun _ s => Fin ν → is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2) a) fun s => t • eval_section y m s) S
      (t * (ν * (m + 1) ^ Fintype.card V * (F.val (mk_problem_instance T y) + Flat.eval_subst_valuation y * Real.log 4 - κ * η + ε) +
        Flat.eval_subst_valuation (eval_section y m) * Real.log (Fintype.card (Fin r)))) H c := by
  choose! partial_sum_of_derivative_norms h_def_x3 using fun ℓ (hℓ : ℓ ∈ S) => main_approximation_bound_special_element_approximation_bounds F y hT h0 (hU ℓ hℓ).1 (N := ℓ ^ b ℓ)
    (fun x => by exact_mod_cast (hU ℓ hℓ).2.1 x) hη hκ
    (hU ℓ hℓ).2.2 m R
  refine ⟨(∑ ℓ ∈ S, |partial_sum_of_derivative_norms ℓ|) * ν, flat_density_bound hF (eval_section y m) a ht S
    (fun n ℓ => b ℓ * ⌊(1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V)⌋₊)
    (fun n hn ℓ hℓ w => ?_) fun n hn w z => ?_⟩
  · obtain ⟨B, h1, h2, h3, h4⟩ :=
      h_def_x3 ℓ hℓ ν n ε (hε _ (Nat.le_mul_of_pos_left ν hn)) a ha w
    refine ⟨B, h1, fun z => (h2 z).trans (Real.exp_le_exp.2 ?_), fun z => ?_, h4⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (single_le_sum (f := (|partial_sum_of_derivative_norms ·|)) (fun _ _ => abs_nonneg _) hℓ)) ν.cast_nonneg) n.cast_nonneg
    · obtain ⟨k, hk⟩ := h3 z
      exact ⟨k, by rw [hk, pow_mul]; norm_cast⟩
  have hk := Nat.lt_floor_add_one ((1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V))
  generalize ⌊(1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V)⌋₊ = k at hk ⊢
  rw [prime_product_as_exp_log_sum hS]
  have hs : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have e1 := mul_le_mul_of_nonneg_left hc n.cast_nonneg
  have e2 := mul_le_mul_of_nonneg_right hk.le hs
  have eval_rename_sum_inr_eq_aeval_map := mul_nonneg (sub_nonneg.2 hn1) hs
  refine (mul_le_mul_of_nonneg_right (evaluation_exponential_upper_bound ha hh hR w z) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  simp only [Nat.cast_mul, mul_comm (b _ : ℝ) (k : ℝ), mul_assoc, ← mul_sum]
  push_cast at e2 ⊢
  nlinarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
