module

public import Proofs.integral_approximation_height
public import Proofs.lifted_form_approximation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)]
  [∀ v, Fintype (Wo v)]

abbrev rational_valued_function_space (is_integer_matrix_integer_matrix_properties Wo : V → Type) (m ν : ℕ) : Type :=
  (∀ s : independent_pair_structure V m, Fin ν → is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2) → ℚ

abbrev eval_section (y : V → grid_pair) (m : ℕ) (s : independent_pair_structure V m) : grid_pair := weighted_sum_with_offset y s.1

def is_special_element_special_element_approximation_bounds (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (m R ν : ℕ) (a : rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((product_lift_construction T m R).nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ

variable {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def fin_curry_equiv (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem family_scaled_valuation_bound {a : ι → rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m ν} (h : ∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i))
    (w : Fin n → ι) :
    is_special_element_special_element_approximation_bounds T m R (n * ν) fun x => product_over_indexed_family a w fun s => fin_curry_equiv _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h_theta_4, he⟩ := compatible_family_truncated_gauge_approximation.product_decomposition_over_index (product_lift_construction T m R) n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  refine ⟨u', θ', h_theta_4, funext fun x ↦ ?_⟩
  rw [he]
  simp only [product_over_indexed_family, ha]
  rfl

theorem is_special_element_special_element_approximation_bounds.eval_pointwise_exists {a : rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m ν} (h : is_special_element_special_element_approximation_bounds T m R ν a) (h0 : a ≠ 0)
    (n : ℕ) :
    ∃ a' : rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m (n * ν), is_special_element_special_element_approximation_bounds T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : independent_pair_structure V m → grid_pair), G.val (approx_of_leq_R a' p) = n * G.val (approx_of_leq_R a p) := by
  let a' : rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m (n * ν) := fun x ↦
    product_over_indexed_family (fun _ : Unit ↦ a) (fun _ : Fin n ↦ ()) fun s ↦ fin_curry_equiv _ n ν (x s)
  have e : equiv_relation_entropy_decomposition_determinant a' (nat_poly_bound_growth_bound_predicates n a) := equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun s ↦ fin_curry_equiv _ n ν) fun _ ↦ rfl
  exact ⟨a', family_scaled_valuation_bound (fun _ ↦ h) _, e.2.lift_zmod_equidistribution_approximation.equiv_nonzero_T (tensor_power_nonzero h0 n),
    fun G p ↦ (G.congr e p).trans (G.pow a p n)⟩

theorem sub_surjective_between_bounds [Nonempty V] (h0 : T ≠ 0) (y : V → grid_pair) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (h_log_height_bound_2 : ∀ G ∈ K, flat_submodular_inequality G T y c) (hs : ∀ G ∈ K, s < G.val (approx_of_leq_R T y))
    (m : ℕ) :
    ∃ (r w_measure : ℕ), 0 < w_measure ∧ ∀ ν, w_measure ∣ ν → ∃ a : Fin r → rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m ν,
      (∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (approx_of_leq_R (a i) (eval_section y m)) := by
  classical
  have hM := pow_pos (Nat.cast_add_one_pos (α := ℝ) m) (Fintype.card V)
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (is_special_element_special_element_approximation_bounds T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ Fintype.card V * s < G.val (approx_of_leq_R b (eval_section y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos hM (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, kernel_nonzero, diag_conjugator_low_eigenvalue⟩ := existence_of_nonzero_evaluation G h0 y (h_log_height_bound_2 G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, kernel_nonzero⟩, by nlinarith [mul_pos (Nat.cast_pos.2 hν) hε]⟩
  choose! nu norm_sq_eq_4 b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ Fintype.card V * s < G'.val (approx_of_leq_R (b G.1) (eval_section y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.flat_val_continuous_flat_convexity_interpolation_3 _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) (ν : ℕ), nu i.1 ∣ ν → ∃ c, (is_special_element_special_element_approximation_bounds T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (approx_of_leq_R c (eval_section y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    obtain ⟨a', ha', hne', complex_sign_to_zmod2⟩ := (hb G hG).1.eval_pointwise_exists (hb G hG).2 k
    refine ⟨a', ⟨ha', hne'⟩, fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (le_of_lt hG') (Nat.cast_nonneg (α := ℝ) k)
    rw [complex_sign_to_zmod2]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ norm_sq_eq_4 i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, coeff_zero_ne⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G coeff_zero_ne⟩

theorem evaluation_exponential_upper_bound {a : ι → rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m ν} (ha : ∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i))
    {ord : V → ℕ} {h : ℝ} (hT : has_bounded_moments T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(product_over_indexed_family a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  choose u θ hθ e using ha
  simp only [product_over_indexed_family, Rat.cast_prod, abs_prod]
  calc _ ≤ ∏ _k : Fin n, Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [e]; exact bound_on_construction hT hR (hθ _) _
    _ = _ := by rw [Fin.prod_const, ← Real.exp_nat_mul]; ring_nf

theorem main_approximation_bound_special_element_approximation_bounds (F : Flat) (y : V → grid_pair) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ}
    (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (approx_of_leq_R Y y) ≤ F.val (approx_of_leq_R T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ),
      Flat.eval_subst_valuation (eval_section y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → rational_valued_function_space is_integer_matrix_integer_matrix_properties Wo m ν), (∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, witt_congruence_pair F (eval_section y m) (product_over_indexed_family a w) B
        (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊) (H * ν * n)
        (ν * (m + 1) ^ Fintype.card V *
          (F.val (approx_of_leq_R T y) + Flat.eval_subst_valuation y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := main_approximation_theorem_indexed_norm_entropy_fiber F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w ↦ ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := family_scaled_valuation_bound ha w
  obtain ⟨b, h_b_in_ideal, h_bounded_height_3n, h_base_param_eq, le_valuation_subring⟩ := hH (n * ν) u θ hθ
  refine ⟨fun z ↦ b fun s ↦ (fin_curry_equiv _ n ν).symm (z s), fun z ↦ h_b_in_ideal _,
    fun z ↦ (h_bounded_height_3n _).trans_eq (by push_cast; ring_nf), fun z ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h_base_param_eq fun s ↦ (fin_curry_equiv _ n ν).symm (z s)
    exact ⟨k, by rw [← hk, ← congrFun he]; simp⟩
  have hres : approximation_data_structure_inner_product_convergence _ b := approximation_data_structure_inner_product_convergence.sub' (fun s ↦ (fin_curry_equiv _ n ν).symm) fun _ ↦ rfl
  have := le_valuation_subring (hres.equiv_nonzero_T hB)
  have := mul_le_mul_of_nonneg_left hε (pow_nonneg (Nat.cast_add_one_pos (α := ℝ) m).le
    (Fintype.card V))
  refine (F.lift_zmod_equidistribution_approximation hres _).trans ?_
  push_cast at *
  nlinarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
