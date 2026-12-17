module
public import Proofs.minpoly_height_transfer
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norm
public import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open diophantine_approximation_height_bounds NumberField Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup.weighted_family bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open Fintype (card)

section Values
variable {K L : Type} [Field K] [Field L] (z : valuation_data_diophantine_approximation_framework_2 K L)

private theorem val_agrees_with_phi_valuation_filtration_derivatives {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem ha hb), val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, ← map_mul]
  rfl

private theorem add_preserves_val {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (z.A.add_mem ha hb), val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, ← map_add]
  rfl

private theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
    exact map_zero z.φ
  | insert a s ha ih =>
    have hs : ∑ i ∈ s, f i ∈ z.A := z.A.sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)
    have bilinear_form_add_left_pointwise_product_bilinear_shift : f a ∈ z.A := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_preserves_val z bilinear_form_add_left_pointwise_product_bilinear_shift hs, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private theorem val_map_det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := fun i j => ⟨M i j, h i j⟩
  have det_bound_divisibility : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  have hmem : M.det ∈ z.A := det_bound_divisibility ▸ SetLike.coe_mem _
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hmem, show (⟨M.det, hmem⟩ : z.A) = M'.det from Subtype.ext det_bound_divisibility, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, val_agrees_with_phi_valuation_filtration_derivatives z (h i j)]

private theorem val_ne_zero_2 {a : K} (h0 : a ≠ 0) (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  intro h
  have h1 := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha hi
  rw [mul_inv_cancel₀ h0, h, zero_mul, val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

end Values

section approximation_condition_weighted_triple_approximation

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : bounded_dependence_with_constant e y x) : bounded_dependence_with_constant e' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem integral_condition_ring_hom_map {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {y : τ → A} {x : A}
    (h : bounded_dependence_with_constant e y x) : bounded_dependence_with_constant e (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h_sum_elim_eq : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [h_sum_elim_eq, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem pred_holds_at_one_for_zero_one {τ K : Type} [Field K] (y : τ → K) {a : K} (ha : a = 0 ∨ a = 1) :
    bounded_dependence_with_constant 1 y a := by
  rcases ha with rfl | rfl
  · simpa using (size_bound_class.main_theorem_wrapper_bounded_complexity_framework y 0 0).2.2 0 (by simp)
  · simpa using (size_bound_class.main_theorem_wrapper_bounded_complexity_framework y 0 0).2.2 1 (by simp)

private theorem derivation_image_zero_or_one (E : alg_indep_data_algebraic_independence_bounding) (D : Derivation ℚ E.K E.K) {e : ℕ} (he : 1 ≤ e) (hc : card E.τ ≤ e)
    (hD : ∀ i, D (E.y i) = 0 ∨ D (E.y i) = 1) : E.good_tuple_structure_truncated_gauge_approximation e fun i => D (E.y i) :=
  ⟨hc, hc, fun i => approximation_monotone_in_degree_approximation_ring_operations he (pred_holds_at_one_for_zero_one E.y (hD i))⟩

end approximation_condition_weighted_triple_approximation

section Linear

private theorem constrained_decomposition_preserved_under_linear_change {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : constrained_linear_decomposition ℓ m Q) (E : τ → σ → F) {mirror_pair_fn : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, mirror_pair_fn a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : constrained_linear_decomposition mirror_pair_fn m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem number_field_predicate_preserved_under_linear_change {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : power_series_converges_to_power_series_convergence N x ℓ f m) (E : τ → σ → F) {mirror_pair_fn : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, mirror_pair_fn a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    power_series_converges_to_power_series_convergence N x mirror_pair_fn f m' :=
  ⟨fun v => constrained_decomposition_preserved_under_linear_change (h.1 v) E hℓ hm, fun w => constrained_decomposition_preserved_under_linear_change (h.2 w) E hℓ hm⟩

private theorem pred_preserved_under_index_map {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : controlled_padic_approximation E Λ f m) (I : τ → σ) : controlled_padic_approximation E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, h_rho_le_q, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => h_rho_le_q (I a), fun φ a => hm φ (I a)⟩

private theorem injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have house_zero_eq_zero_house_function_and_theta_polynomials : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g house_zero_eq_zero_house_function_and_theta_polynomials)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, h_deformation, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, h_deformation, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

private theorem nonsingular_submatrix_implies_trivial_kernel_height_bounds_transfer {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

private theorem linear_independent_columns_implies_trivial_kernel {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Linear

section parameter_constraints_structure_lattice_approximation_construction

private theorem height_rational_coe_le {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) ≤ 2 * ht q := by
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [Int.cast_natCast, ← div_eq_mul_inv, Rat.cast_def]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h1 : ht (q : F) ≤ ht (q.num : F) + ht ((q.den : ℤ) : F) := by
    simp only [ht]
    rw [hq, ← add_div]
    refine div_le_div_of_nonneg_right ((Height.logHeight₁_mul_le _ _).trans ?_) hd.le
    rw [Height.logHeight₁_inv]
  rw [valuation_height_bounds_4.ht_int_eq_log_max, valuation_height_bounds_4.ht_int_eq_log_max] at h1
  have hq' : ht q = Real.log ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
    exact Rat.logHeight₁_eq_log_max q
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hmax : ((max q.num.natAbs q.den : ℕ) : ℝ) = max (q.num.natAbs : ℝ) (q.den : ℝ) := Nat.cast_max _ _
  have hA : Real.log (max |(q.num : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, habs]
    exact Real.log_le_log (lt_max_of_lt_right one_pos) (max_le_max le_rfl hden)
  have hB : Real.log (max |((q.den : ℤ) : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_left hden]
    exact Real.log_le_log (by linarith) (le_max_right _ _)
  linarith

private def primes_up_to_height_bounds_transfer (N : ℕ) : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime

private theorem prime_dvd_mem_primes_up_to {N : ℕ} (hN : 0 < N) (q : Nat.Primes) (hq : (q : ℕ) ∣ N) : q ∈ primes_up_to_height_bounds_transfer N :=
  Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN hq)))

private theorem card_primes_up_to_bound (N : ℕ) : top_val (primes_up_to_height_bounds_transfer N) ≤ ((N + 1) * N : ℕ) := by
  unfold top_val
  have hq : ∀ q ∈ primes_up_to_height_bounds_transfer N, Real.log (q : ℕ) ≤ N := fun q hq => by
    have h1 : (q : ℕ) ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_subtype.1 hq))
    have h2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h3 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    linarith [Real.log_le_sub_one_of_pos h2]
  have hc : (primes_up_to_height_bounds_transfer N).card ≤ N + 1 := by
    exact (Finset.card_subtype Nat.Prime (Finset.range (N + 1))).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  calc ∑ q ∈ primes_up_to_height_bounds_transfer N, Real.log (q : ℕ) ≤ ∑ _q ∈ primes_up_to_height_bounds_transfer N, (N : ℝ) := Finset.sum_le_sum hq
    _ = (primes_up_to_height_bounds_transfer N).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1) * N : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end parameter_constraints_structure_lattice_approximation_construction

section height_bound_specialization

private def extend_indep_same_field (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) : alg_indep_data_algebraic_independence_bounding :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := Field.basis_structure.indep hX }

private def extend_indep_algebra (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁] :
    alg_indep_data_algebraic_independence_bounding :=
  { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K K₁ ∘ X.y,
    indep := (Field.basis_structure.indep hX).map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective }

private theorem c_in_kappa (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) (k : X.γ) : X.c k ∈ X.κ := by
  rw [Field.basis_structure.base hX]
  exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩

private theorem D_binary_values (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    X.D a (X.y i) = 0 ∨ X.D a (X.y i) = 1 := by
  rcases i with i | i
  · exact Or.inl (X.vertical a _ (c_in_kappa X hX (X.j i)))
  · change X.D a (X.T i) = 0 ∨ X.D a (X.T i) = 1
    rw [X.dual]
    split_ifs <;> simp

private theorem D_binary_values_extended (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) {K₁ : Type} [Field K₁] [CharZero K₁]
    [Algebra X.K K₁] (𝒯 : tower_data_probabilistic_independence_bounds X.K K₁ X.s) (hO : type_extension_compatible X 𝒯) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    𝒯.D a (algebraMap X.K K₁ (X.y i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.y i)) = 1 := by
  rcases i with i | i
  · exact Or.inl (𝒯.vertical a _ (hO.1 ▸ c_in_kappa X hX (X.j i)))
  · change 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 1
    rw [← hO.2, 𝒯.dual]
    split_ifs <;> simp

end height_bound_specialization

section Bounds

private theorem inf_step_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g n N c γ : ℕ} (hn : n ≤ g) (hN : N ≤ G g) (hc : c ≤ G g)
    (hγ : γ ≤ g) : 4 * n * (g + 1) ≤ G^[4] g ∧
      4 * (g + 1) * (n * ((N + 1) * N) + G (n + N + c) + G g) ≤ G^[99] g ∧ 8 * (g + 1) * (G g * γ) ≤ G^[99] g := by
  have relative_measure_of_cell_submodule : n ≤ G^[0] g := hn
  have g1 : g + 1 ≤ G^[1] g := hG.lower_tail_sup g
  have quadratic_distance_inequality_spec : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have hN1 : N ≤ G^[1] g := hN
  have hc1 : c ≤ G^[1] g := hc
  have wronskian_valuation_bounds_2 : G g ≤ G^[1] g := le_rfl
  have unit_witt_vector : 1 ≤ G^[1] g := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * n ≤ G^[3] g := hG.entropy_subadditive (by omega : 4 ≤ G^[2] g) (hG.up relative_measure_of_cell_submodule (by norm_num))
    exact hG.entropy_subadditive h1 (hG.up g1 (by norm_num))
  · have a1 : N + 1 ≤ G^[2] g := hG.c_plus_8_le_C hN1 unit_witt_vector
    have a2 : (N + 1) * N ≤ G^[3] g := hG.entropy_subadditive a1 (hG.up hN1 (by norm_num))
    have a3 : n * ((N + 1) * N) ≤ G^[4] g := hG.entropy_subadditive (hG.up relative_measure_of_cell_submodule (by norm_num)) a2
    have exponential_size_bound : n + N ≤ G^[2] g := hG.c_plus_8_le_C (hG.up relative_measure_of_cell_submodule (by norm_num)) hN1
    have product_le_exponential : n + N + c ≤ G^[3] g := hG.c_plus_8_le_C exponential_size_bound (hG.up hc1 (by norm_num))
    have s1 : n * ((N + 1) * N) + G (n + N + c) ≤ G^[5] g := hG.c_plus_8_le_C a3 (hG.iterate_bound_apply_g product_le_exponential)
    have s2 : n * ((N + 1) * N) + G (n + N + c) + G g ≤ G^[6] g := hG.c_plus_8_le_C s1 (hG.up wronskian_valuation_bounds_2 (by norm_num))
    have f1 : 4 * (g + 1) ≤ G^[3] g := hG.entropy_subadditive (by omega) (hG.up g1 (by norm_num))
    exact hG.up (hG.entropy_subadditive (hG.up f1 (by norm_num)) s2) (by norm_num)
  · have e1 : 8 * (g + 1) ≤ G^[3] g := hG.entropy_subadditive quadratic_distance_inequality_spec (hG.up g1 (by norm_num))
    have e2 : G g * γ ≤ G^[2] g := hG.entropy_subadditive wronskian_valuation_bounds_2 (hG.up (hγ.trans (le_refl (G^[0] g))) (by norm_num))
    exact hG.up (hG.entropy_subadditive e1 (hG.up e2 (by norm_num))) (by norm_num)

private theorem fourteen_over_lo_bound {g n N γ L Gg diophantine_bounded_span W : ℕ} {J m S : ℝ} (hn : 4 * n * (g + 1) ≤ L)
    (hc : 4 * (g + 1) * (n * ((N + 1) * N) + diophantine_bounded_span + Gg) ≤ W) (hγ : 8 * (g + 1) * (Gg * γ) ≤ W) (h_weighted_bound_3 : (W : ℝ) ≤ J)
    (hW : 0 < W) (hm : m ≤ ((N + 1) * N : ℕ)) (hS : W * S ≤ γ * (2 * J)) :
    n * (m + J / (L + 1)) + diophantine_bounded_span + Gg * (1 + S) ≤ J / (g + 1) := by
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_weighted_bound_3
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [le_div_iff₀ hg]
  have hn' : (4 * n * (g + 1) : ℝ) ≤ L + 1 := by
    have : ((4 * n * (g + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast hn
    push_cast at this
    linarith
  have ceiling_quotient_formula : n * (J / (L + 1)) * (g + 1) ≤ J / 4 := by
    have hx : 0 ≤ J / (L + 1) := div_nonneg left_kernel_of_one_minus_eps hL.le
    have hxL : J / (L + 1) * (L + 1) = J := div_mul_cancel₀ J hL.ne'
    nlinarith [mul_le_mul_of_nonneg_left hn' hx]
  have hc' : (4 * (g + 1) * (n * ((N + 1) * N) + diophantine_bounded_span + Gg) : ℝ) ≤ W := by exact_mod_cast hc
  have hm' : n * m ≤ n * ((N + 1) * N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
    push_cast at this
    exact this
  have degree_formula_local_embedding_approximation : (n * m + diophantine_bounded_span + Gg) * (g + 1) ≤ J / 4 := by nlinarith
  have hγ' : (8 * (g + 1) * (Gg * γ) : ℝ) ≤ W := by exact_mod_cast hγ
  have unit_shift_lemma : Gg * S * (g + 1) ≤ J / 4 := by
    have h1 : W * (Gg * S * (g + 1)) ≤ W * (J / 4) := by
      have h2 : W * (Gg * S * (g + 1)) ≤ (Gg : ℝ) * (g + 1) * (γ * (2 * J)) := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ Gg * (g + 1))
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hγ' left_kernel_of_one_minus_eps]
    exact le_of_mul_le_mul_left h1 hW'
  nlinarith

end Bounds

theorem size_bound_implies_iterated_bound_main : size_depth_complexity_upper_bounds := by
  classical
  intro h_mult_jacobian G G' hL hS hV hC hE hF hSB X g J K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n shift_deriv B _ u h_bound_mono_exp hO hD hgen hcard hx hu hlj
    F _ _ z hz h_weight_eq a b
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨hX, -, g', hg', height_and_eval_zero, -⟩ := id h_bound_mono_exp
  have c_le_x := Field.basis_structure.card_le hX
  have deep : ∀ k ≤ 96, X.existence_condition_embedding_conditions_and_enumeration G (G^[k] g) J := fun k hk =>
    h_mult_jacobian G G' X g _ k J hG (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g) le_rfl (fun b _ => hL.le le_rfl (by omega)) h_bound_mono_exp
  have h_g_dominates : g ≤ G g := (hG.lower_tail_sup g).le
  have h_iso : ∀ {k : ℕ}, 1 ≤ k → G g ≤ G^[k] g := fun hk => hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) hk le_rfl
  set Y := algebraMap X.K K₁ ∘ X.y with hY
  let E₁ := extend_indep_algebra X hX K₁
  obtain ⟨h_extra_19, h_intro_var_28, -, -, -, -, -, h_theta_transform, -⟩ := hS
  have h_bounded_dependence : ∀ {k : ℕ} (y : K₁), k ≤ 4 → bounded_dependence_with_constant (G^[k] g) Y y → y ∈ z.A := fun y hk hy =>
    hz y (approximation_monotone_in_degree_approximation_ring_operations (hL.le le_rfl (by omega)) hy)
  have h_exponent_bound : exponent_bound_membership (G g) Y z := fun y hy => hz y (approximation_monotone_in_degree_approximation_ring_operations (hL.le (i := 1) le_rfl (by norm_num)) hy)
  have truncated_gauge_approx : ∀ c, E₁.good_tuple_structure_truncated_gauge_approximation (G g) fun i => 𝒯.D c (E₁.y i) := fun c =>
    derivation_image_zero_or_one E₁ (𝒯.D c) (by have := hG.lower_tail_sup g; omega) (by simp only [E₁, extend_indep_algebra]; omega) (D_binary_values_extended X hX 𝒯 hO c)
  have h_iterated_bounded_dep : ∀ c y, bounded_dependence_with_constant (G g) Y y → bounded_dependence_with_constant (G^[2] g) Y (𝒯.D c y) := fun c y hy =>
    h_theta_transform E₁ (G g) (𝒯.D c) y (truncated_gauge_approx c) hy
  obtain ⟨n', B', _, t, u', A, hn', hli, hA, hfr⟩ := hC X g K₁ 𝒯 K₀ μ ι x n shift_deriv B u hX hO hgen hcard hx hu hlj
  have n_prime_le_g : n' ≤ g := by omega
  obtain ⟨Φ, N, valuation_bound_submodule_2, three_n_le_gn, h_extra_24, phi_zero, exp_nilpotent_intertiner⟩ := hE X g K₁ 𝒯 hX hO
  obtain ⟨e, he, degree_bound_eq_2⟩ := hF X (primes_up_to_height_bounds_transfer N) Φ (G^[4] g) J (deep 4 (by norm_num))
    ⟨h_extra_24.1.trans (h_iso (by norm_num)), fun f hf => approximation_monotone_in_degree_approximation_ring_operations (h_iso (by norm_num)) (h_extra_24.2 f hf)⟩ phi_zero
  let E₀ := extend_indep_same_field X hX
  have zmod4_eval_ring_hom : X.valuation_compatibility_state_machine_expansion (G^[4] g) (G^[4] g) J := (hV X _ J).1 (deep 4 (by norm_num))
  have real_inequality_convexity : X.valuation_compatibility_state_machine_expansion (G^[3] g) (G (G^[3] g)) J :=
    ⟨(deep 3 (by norm_num)).1, (deep 3 (by norm_num)).2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact zmod4_eval_ring_hom.2.2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact zmod4_eval_ring_hom.2.2.2⟩
  have h_gauge_approx_2 : ∀ c, E₀.good_tuple_structure_truncated_gauge_approximation (G g) fun i => X.D c (E₀.y i) := fun c =>
    derivation_image_zero_or_one E₀ (X.D c) (by have := hG.lower_tail_sup g; omega) (by simp only [E₀, extend_indep_same_field]; omega) (D_binary_values X hX c)
  have h_bounded_dep_12 : ∀ f ∈ Φ, ∀ c, bounded_dependence_with_constant (G^[3] g) X.y (X.D c f / f) := fun f hf c => by
    have h1 : bounded_dependence_with_constant (G g) E₀.y f := h_extra_24.2 f hf
    have h2 := h_theta_transform E₀ (G g) (X.D c) f (h_gauge_approx_2 c) h1
    have h3 := (h_extra_19 E₀ (G g) f f h1 h1).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_extra_19 E₀ (G (G g)) _ _ h2 h3).2.1
  have scalar_multiple_in_eigenspace : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf =>
    zmod4_eval_ring_hom.2.2.2 f (approximation_monotone_in_degree_approximation_ring_operations (h_iso (by norm_num)) (h_extra_24.2 f hf))
  have f_over_f_in_z : ∀ f ∈ Φ, ∀ c, X.D c f / f ∈ X.z.A := fun f hf c =>
    zmod4_eval_ring_hom.2.2.2 _ (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) (h_bounded_dep_12 f hf c))
  have rational_in_zmultiples_implies_zero : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ =>
    ((hV X _ J).2 real_inequality_convexity φ (approximation_monotone_in_degree_approximation_ring_operations (h_iso (by norm_num)) (h_extra_24.2 φ φ.2))).1 (phi_zero φ φ.2)
  have hzf : ∀ f ∈ Φ, z.val (algebraMap X.K K₁ f) = (X.z.val f : F) := fun f hf => h_weight_eq f (scalar_multiple_in_eigenspace f hf)
  have obtain_decomp : ∀ f ∈ Φ, ∀ c, z.val (𝒯.D c (algebraMap X.K K₁ f) / algebraMap X.K K₁ f) =
      (X.z.val (X.D c f / f) : F) := fun f hf c => by
    rw [hD, ← map_div₀]
    exact h_weight_eq _ (f_over_f_in_z f hf c)
  have h_lt_bound : ∀ β k, bounded_dependence_with_constant (G g) Y (u' β k) := fun β k => approximation_monotone_in_degree_approximation_ring_operations h_g_dominates ((hA β).2 k).2.1
  have h_alg_indep_6 : ∀ β k, bounded_dependence_with_constant (G g) Y (u' β k)⁻¹ := fun β k =>
    (h_extra_19 E₁ g _ _ ((hA β).2 k).2.1 ((hA β).2 k).2.1).2.2.2.1
  have submatrix_from_rows : ∀ β l k, bounded_dependence_with_constant (G g) Y (A β l k) := fun β l k => ((hA β).2 k).2.2.1 l
  have h_val_nonneg : ∀ β, bounded_dependence_with_constant (G^[2] g) Y (A β).det := fun β =>
    (h_intro_var_28 E₁ (G g) (Fin n')).2 (A β) (by rw [Fintype.card_fin]; omega) fun l k => submatrix_from_rows β l k
  have h_bounded_dep_det : ∀ β, bounded_dependence_with_constant (G^[3] g) Y (A β).det⁻¹ := fun β => (h_extra_19 E₁ _ _ _ (h_val_nonneg β) (h_val_nonneg β)).2.2.2.1
  let approximation_admissibility : Matrix (Fin X.s) (Fin n') K₁ := fun c l => 𝒯.D c (ι (x (t l)))
  have h_diff_det_2 : ∀ c l, bounded_dependence_with_constant (G^[2] g) Y (approximation_admissibility c l) := fun c l => h_iterated_bounded_dep c _ (approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hx (t l)))
  obtain ⟨I₀, hI₀⟩ := injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination approximation_admissibility (linear_independent_columns_implies_trivial_kernel hli)
  have hδ : bounded_dependence_with_constant (G^[3] g) Y (approximation_admissibility.submatrix I₀ id).det :=
    (h_intro_var_28 E₁ (G^[2] g) (Fin n')).2 _ (by rw [Fintype.card_fin]; have := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g; omega)
      fun i j => h_diff_det_2 _ _
  have h_small_denom : bounded_dependence_with_constant (G^[4] g) Y (approximation_admissibility.submatrix I₀ id).det⁻¹ := (h_extra_19 E₁ _ _ _ hδ hδ).2.2.2.1
  have mem_adjoin : ∀ β l k, A β l k ∈ z.A := fun β l k => h_bounded_dependence (k := 1) _ (by norm_num) (submatrix_from_rows β l k)
  have h_joint_witness : ∀ c l, approximation_admissibility c l ∈ z.A := fun c l => h_bounded_dependence _ (by norm_num) (h_diff_det_2 c l)
  let h_structure : Matrix (Fin X.s) (Fin n') F := approximation_admissibility.map z.val
  have hDz : (h_structure.submatrix I₀ id).det ≠ 0 := by
    have h := val_map_det z (approximation_admissibility.submatrix I₀ id) fun i j => h_joint_witness _ _
    rw [show h_structure.submatrix I₀ id = (approximation_admissibility.submatrix I₀ id).map z.val from rfl, ← h]
    exact val_ne_zero_2 z hI₀ (h_bounded_dependence _ (by norm_num) hδ) (h_bounded_dependence _ le_rfl h_small_denom)
  let lift_upper_half_plane : Matrix (Fin X.s) (Fin X.s) F := (Rat.castHom F).mapMatrix e
  have heF : lift_upper_half_plane.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).2 he
  let M := lift_upper_half_plane * h_structure
  have hM : ∀ v, M *ᵥ v = 0 → v = 0 := fun v boolean_component_weight =>
    nonsingular_submatrix_implies_trivial_kernel_height_bounds_transfer hDz v
      (Matrix.eq_zero_of_mulVec_eq_zero heF (by rw [Matrix.mulVec_mulVec]; exact boolean_component_weight))
  obtain ⟨I, hI⟩ := injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination M hM
  let ℓ : B' → Matrix (Fin n') (Fin n') F := fun β i k => ∑ c, lift_upper_half_plane (I i) c * z.val (𝒯.D c (u' β k) / u' β k)
  have hℓ : ∀ β, ℓ β = M.submatrix I id * (A β).map z.val := by
    intro β
    ext i k
    have boolean_component_weight : ∀ c, z.val (𝒯.D c (u' β k) / u' β k) = ∑ l, h_structure c l * z.val (A β l k) := by
      intro c
      rw [((hA β).2 k).2.2.2 c, val_sum_on_A z _ _ fun l _ => z.A.mul_mem (h_joint_witness c l) (mem_adjoin β l k)]
      exact Finset.sum_congr rfl fun l _ => valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (h_joint_witness c l) (mem_adjoin β l k)
    simp only [ℓ, M, boolean_component_weight, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  have det_eq_prod : ∀ β, (ℓ β).det = (M.submatrix I id).det * z.val (A β).det := fun β => by
    rw [hℓ, Matrix.det_mul, val_map_det z (A β) (mem_adjoin β)]
  have h_psi_bound : ∀ β k, power_series_converges_to_power_series_convergence N (z.val (u' β k)) (fun i => ℓ β i k) (fun φ : Φ => ((X.z.val φ : ℚ) : F))
      fun (φ : Φ) i => (((e *ᵥ X.row X.D φ) (I i) : ℚ) : F) := by
    intro β k
    have hx' := exp_nilpotent_intertiner F z h_exponent_bound (u' β k) ((hA β).2 k).2.1
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((X.z.val φ : ℚ) : F) :=
      funext fun φ => hzf φ φ.2
    have hm : (fun (φ : Φ) c => z.val (𝒯.D c (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) =
        fun (φ : Φ) c => ((X.z.val (X.D c φ / φ) : ℚ) : F) := funext fun φ => funext fun c => obtain_decomp φ φ.2 c
    rw [hf, hm] at hx'
    refine number_field_predicate_preserved_under_linear_change hx' (fun i c => lift_upper_half_plane (I i) c) (fun i => rfl) fun φ i => ?_
    simp only [Matrix.mulVec, dotProduct, filtration_data_structure_submodule_filtration_floor_decomposition.row, lift_upper_half_plane, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.coe_castHom]
  obtain ⟨a', b', h1⟩ := hfr F z h_exponent_bound a b
  have hsum := hSB n' N F B' Φ (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) ℓ (M.submatrix I id).det
    (fun φ => X.z.val φ) (fun φ i => (e *ᵥ X.row X.D φ) (I i)) (primes_up_to_height_bounds_transfer N)
    (top_val (primes_up_to_height_bounds_transfer N) + J / ((G^[4] g : ℕ) + 1)) valuation_bound_submodule_2 hI
    (fun β => ⟨val_ne_zero_2 z (hA β).1 (h_bounded_dependence _ (by norm_num) (h_val_nonneg β)) (h_bounded_dependence _ (by norm_num) (h_bounded_dep_det β)),
      fun k => val_ne_zero_2 z ((hA β).2 k).1 (h_bounded_dependence (k := 1) _ (by norm_num) (h_lt_bound β k))
        (h_bounded_dependence (k := 1) _ (by norm_num) (h_alg_indep_6 β k)), (det_eq_prod β).symm⟩)
    rational_in_zmultiples_implies_zero (prime_dvd_mem_primes_up_to valuation_bound_submodule_2) (pred_preserved_under_index_map degree_bound_eq_2 I) h_psi_bound a' b'
  rw [Fintype.card_coe] at hsum
  have hS' : (G' g' : ℝ) * ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ card X.γ * (2 * J) := by
    rw [Finset.mul_sum]
    calc ∑ k, (G' g' : ℝ) * ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ ∑ _k : X.γ, 2 * J :=
          Finset.sum_le_sum fun k _ => by
            rw [h_weight_eq _ (X.mem.1 k)]
            have := height_and_eval_zero.2 k
            nlinarith [height_rational_coe_le (F := F) (X.z.val (X.c k)), (Nat.cast_nonneg (α := ℝ) (G' g'))]
      _ = card X.γ * (2 * J) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨g_indexed_property_equiv, inf_step_bound_mid, compatible_structure_from_base⟩ := inf_step_bound hG n_prime_le_g three_n_le_gn h_extra_24.1 (show card X.γ ≤ g by omega)
  have hW : G^[99] g ≤ G' g' := (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hg').trans (hL.2 g')
  have w_pos_3 : 0 < G' g' := by have := hG.sum_le_iterate_bound 99 g; omega
  have key := fourteen_over_lo_bound g_indexed_property_equiv (inf_step_bound_mid.trans hW) (compatible_structure_from_base.trans hW) height_and_eval_zero.1 w_pos_3 (card_primes_up_to_bound N) hS'
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left key hd
  have degree_formula_local_embedding_approximation : (finrank ℚ F : ℝ) * (n' * (top_val (primes_up_to_height_bounds_transfer N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card)) +
      finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) =
      finrank ℚ F * (n' * (top_val (primes_up_to_height_bounds_transfer N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card) +
        G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) := by ring
  linarith

end bounded_height_framework.V.height_bound_framework_2.weighted_family
