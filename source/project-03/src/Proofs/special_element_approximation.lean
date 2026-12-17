module

public import Proofs.bounded_moments_approximation
public import Proofs.sigma_product_approximation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)]

abbrev test_function_type (is_integer_matrix_integer_matrix_properties Wo : V → Type) (m ν : ℕ) : Type := (∀ s : independent_pair_structure V m, Fin ν → is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2) → ℚ

abbrev eval_section (y : V → euclidean_plane) (m : ℕ) (s : independent_pair_structure V m) : euclidean_plane := weighted_sum_with_vertex y s.1

def is_special_element_special_element_approximation_bounds (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (m R ν : ℕ) (a : test_function_type is_integer_matrix_integer_matrix_properties Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((product_decomposition_multilinear_map T m R).power_2 ν).symmetric_set_bound_for_p_adic_transfer u θ

variable {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def fin_curry_equiv (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem is_special_preserved_under_reindexing {a : ι → test_function_type is_integer_matrix_integer_matrix_properties Wo m ν} (h : ∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i)) (w : Fin n → ι) :
    is_special_element_special_element_approximation_bounds T m R (n * ν) fun x => product_over_indexed_family a w fun s => fin_curry_equiv _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h_theta_4, h'⟩ := (product_decomposition_multilinear_map T m R).product_decomposition_binary_function n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', h_theta_4, funext fun x => ?_⟩
  rw [h', product_over_indexed_family]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem is_special_element_special_element_approximation_bounds.hensel_derivative_val_one_power_divisibility {a : test_function_type is_integer_matrix_integer_matrix_properties Wo m ν} (h : is_special_element_special_element_approximation_bounds T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : test_function_type is_integer_matrix_integer_matrix_properties Wo m (n * ν), is_special_element_special_element_approximation_bounds T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : independent_pair_structure V m → euclidean_plane), G.val (mk_valuation_data_entropy_decomposition_determinant a' p) = n * G.val (mk_valuation_data_entropy_decomposition_determinant a p) := by
  have e : equiv_relation_entropy_decomposition_determinant (fun x => product_over_indexed_family (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => fin_curry_equiv _ n ν (x s))
      (power_2 n a) := equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => fin_curry_equiv _ n ν) fun _ => rfl
  exact ⟨_, is_special_preserved_under_reindexing (fun _ => h) _, e.2.project_x.ne_zero_of_equiv (tensor_power_nonzero_in_good_family h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem surjective_onto_interval [Nonempty V] (h0 : T ≠ 0) (y : V → euclidean_plane) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (h_log_height_bound_4 : ∀ G ∈ K, flat_submodular_inequality G T y c) (hs : ∀ G ∈ K, s < G.val (mk_valuation_data_entropy_decomposition_determinant T y)) (m : ℕ) :
    ∃ (r w_measure : ℕ), 0 < w_measure ∧ ∀ ν, w_measure ∣ ν → ∃ a : Fin r → test_function_type is_integer_matrix_integer_matrix_properties Wo m ν, (∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (mk_valuation_data_entropy_decomposition_determinant (a i) (eval_section y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : test_function_type is_integer_matrix_integer_matrix_properties Wo m ν, is_special_element_special_element_approximation_bounds T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (mk_valuation_data_entropy_decomposition_determinant a (eval_section y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, boolean_component_weight⟩ := existence_of_nonvanishing_evaluation G h0 y (h_log_height_bound_4 G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ boolean_component_weight⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ha boolean_component_weight using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (mk_valuation_data_entropy_decomposition_determinant (a G) (eval_section y m))})
    (fun G => isOpen_lt continuous_const (Flat.flat_val_continuous_flat_convexity_interpolation_2 _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, boolean_component_weight _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : test_function_type is_integer_matrix_integer_matrix_properties Wo m ν', (is_special_element_special_element_approximation_bounds T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (mk_valuation_data_entropy_decomposition_determinant (a G) (eval_section y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (mk_valuation_data_entropy_decomposition_determinant a' (eval_section y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat G).hensel_derivative_val_one_power_divisibility (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem special_element_coefficient_bound {a : ι → test_function_type is_integer_matrix_integer_matrix_properties Wo m ν} (ha : ∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : has_bounded_moments T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(product_over_indexed_family a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := is_special_preserved_under_reindexing ha w
  have := absolute_value_bound_indexed_norm_entropy_fiber (u := u) hT hR hθ fun s => (fin_curry_equiv _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem special_element_approximation (F : Flat) (y : V → euclidean_plane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant Y y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.eval_subst_valuation (eval_section y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → test_function_type is_integer_matrix_integer_matrix_properties Wo m ν), (∀ i, is_special_element_special_element_approximation_bounds T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, witt_congruence_pair F (eval_section y m) (product_over_indexed_family a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (mk_valuation_data_entropy_decomposition_determinant T y) + Flat.eval_subst_valuation y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := flat_approximation_bound_indexed_norm_entropy_fiber_2 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := is_special_preserved_under_reindexing ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : approximation_data_structure_inner_product_convergence (fun z => A fun s => (fin_curry_equiv _ n ν).symm (z s)) A :=
    approximation_data_structure_inner_product_convergence.sub' (fun _ => (fin_curry_equiv _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (fin_curry_equiv _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun kernel_nonzero => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (fin_curry_equiv _ n ν).symm (z s)
  · refine (F.project_x res _).trans ((h4 (res.ne_zero_of_equiv kernel_nonzero)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
