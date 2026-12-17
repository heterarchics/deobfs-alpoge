import Proofs.symplectic_embedding_props
import Proofs.theta_series_sesquilinear
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {g : ℕ} {σ : ℂ ≃+* ℂ}

def galois_condition : Prop := ∀ g, chain_threshold_structure fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ symm_implies g, ∃ τ' ∈ symm_implies g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : fin_g_coproduct g → ℤ, σ (coefficient_true_branch τ fun i => (y i : ℚ) / L) =
      κ * coefficient_true_branch τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : real_matrix g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem exponent_divisibility_transfer {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  have := ring_aut_integer_multiple_exponent h e
  convert this using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem mvpoly_mul_total_degree_bound (a b : ℤ) : bound_sum_involving_T6 g a * bound_sum_involving_T6 g b = bound_sum_involving_T6 g (a * b) := by simp [bound_sum_involving_T6, fromBlocks_multiply, smul_smul, -zsmul_eq_mul, mul_comm]
theorem congruence_preserves_matrix_relation {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) : analytic_group_data N (bound_sum_involving_T6 g a) (bound_sum_involving_T6 g b) := by
  have : sq_2 N (a • (1 : Matrix (Fin g) (Fin g) ℤ)) = sq_2 N (b • 1) := by rw [int_matrix_to_zmod_smul, int_matrix_to_zmod_smul, h]
  rw [congruent_mod_iff_zmod_eq]; ext (i | i) (j | j)
  exacts [congrFun (congrFun this i) j, rfl, rfl, rfl]
theorem matrix_conjugates_symplectic_form (k : ℤ) : (bound_sum_involving_T6 g k)ᵀ * J (Fin g) ℤ * bound_sum_involving_T6 g k = k • J (Fin g) ℤ := by
  simp [bound_sum_involving_T6, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, -zsmul_eq_mul]
theorem product_in_via_sigma {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : analytic_group_data N (bound_sum_involving_T6 g k * bound_sum_involving_T6 g k') 1 := by
  rw [mvpoly_mul_total_degree_bound, ← block_scalar_one_eq_id]
  have := ring_aut_integer_multiple_exponent h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  exact congruence_preserves_matrix_relation (exp_rational_eq_implies_zmod_eq hN (by push_cast; rw [this, mul_comm (k : ℂ), mul_div_assoc]))
theorem theta_negation_symmetry_torus_fourier_theta_series (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℂ) : base_scale_factor τ (-y) = base_scale_factor τ y := by
  rw [base_scale_factor, base_scale_factor, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ Sum.inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ Sum.inr) := rfl
  simp only [term, Equiv.neg_apply, e1, e2, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
theorem coefficient_sum_formula (M : ℕ) (τ : valuation_ring_structure g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : rational_theta_series M τ c = base_scale_factor τ ((M : ℂ)⁻¹ • mv_poly_zero_coeff fun i => (c i : ℕ)) := by
  rw [← avg_eq_smul_inv, rational_theta_series]; simp
theorem scaled_sum_in_lattice {M : ℕ} (hM : 0 < M) (m : fin_g_coproduct g → ℤ) : (M : ℂ) • (M : ℂ)⁻¹ • mv_poly_zero_coeff m ∈ three_way_index_sum_type (fin_g_coproduct g) := by
  rw [smul_inv_smul₀ (by exact_mod_cast hM.ne')]; exact integer_vector_in_lattice m

theorem lift_with_alg_closed_base (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (hB : base_transfer_along_lift) (hC : galois_condition) : field_automorphism_compatibility := by
  intro g
  obtain ⟨M₁, p₁, hB⟩ := hB g 1 one_pos
  obtain ⟨M₂, p₂, hC⟩ := hC g
  refine ⟨M₁ * M₂, by positivity, fun M hM hd σ τ hτ => ?_⟩
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have h_reg_cond : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have lv_dvd_mono : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h_reg_cond h) 2)
  have complexification_tensor_lift_2 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => ring_aut_maps_rational_exponent σ (hL2 n)
  have : ∀ n, ∃ t ∈ symm_implies g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ three_way_index_sum_type (fin_g_coproduct g) →
      σ (base_scale_factor τ y) = s * base_scale_factor t (relation_compose (bound_sum_involving_T6 g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [avg_eq_smul_inv, avg_eq_smul_inv, ← int_matrix_vec_mul_compat_complex, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs ratio_le_sum_cross using this
  have : ∀ n, ∃ δ : real_matrix g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ analytic_group_data (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, base_scale_factor (t (n + 1)) y = κ * base_scale_factor (t n) (relation_compose δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := ring_aut_maps_rational_exponent σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ three_way_index_sum_type (fin_g_coproduct g) → σ (base_scale_factor τ (relation_compose (bound_sum_involving_T6 g k') *ᵥ z)) = s m * base_scale_factor (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (product_in_via_sigma (hL2 n) (exponent_divisibility_transfer (hL2 m) (lv_dvd_mono hm) (hk m)) hk').congruent_mod_implies_quadratic_form_approx_2N dvd_rfl hz
        rw [ratio_le_sum_cross m _ (scalar_matrix_commute_lattice _ (divisor_scalar_preserves_lattice (h_reg_cond hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (lattice_polarization_property l1 (ht m)).affine_transform hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, coefficient_sum_formula, coefficient_sum_formula, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (scaled_sum_in_lattice (hL n) _), a (n + 1) n.le_succ _ (scaled_sum_in_lattice (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := eigenvalue_scaling_under_conj l1 sum_type_cardinality_bound γ (ht (n + 1)) (norm_preservation_mod_2N l1 (B.poly_congruent_mod_uniformizer_implies_divisibility γ hγ))
    rw [← e] at h
    have homogeneous_submodule_as_span := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.poly_congruent_mod_uniformizer_implies_divisibility γ hγ with c | c
    · exact ⟨γ.1, homogeneous_submodule_as_span, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using homogeneous_submodule_as_span, congruent_mod_iff_zmod_eq.2 (by rw [map_neg, congruent_mod_iff_zmod_eq.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, theta_negation_symmetry_torus_fourier_theta_series, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → real_matrix g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have poly_q : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, base_scale_factor (t n) y = c * base_scale_factor (t 0) (relation_compose (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → real_matrix g ℤ := fun n => P n * bound_sum_involving_T6 g (k n)
  have v1 : ∀ a b, a ≤ b → analytic_group_data (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : sq_2 (2 * Lv a) (P a) = sq_2 (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, congruent_mod_iff_zmod_eq.1 ((d2 b).val_aeval_dvd (Nat.mul_dvd_mul_left 2 (h_reg_cond h))), map_one, mul_one]
    have h2 := (congruence_preserves_matrix_relation (g := g) (exp_rational_eq_implies_zmod_eq (hL2 a) ((hk a).symm.trans (exponent_divisibility_transfer (hL2 b) (lv_dvd_mono h) (hk b))))).val_aeval_dvd (complexification_tensor_lift_2 a)
    rw [congruent_mod_iff_zmod_eq, map_mul, map_mul, h1, congruent_mod_iff_zmod_eq.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ three_way_index_sum_type (fin_g_coproduct g) → σ (base_scale_factor τ y) = s 0 * base_scale_factor (t 0) (relation_compose (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := poly_q n
    have a : ∀ y, (Lv n : ℂ) • y ∈ three_way_index_sum_type (fin_g_coproduct g) → σ (base_scale_factor τ y) = s n * c * base_scale_factor (t 0) (relation_compose (v n) *ᵥ y) := fun y hy => by
      rw [ratio_le_sum_cross n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.chi_extended τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [coefficient_sum_formula, ← map_ne_zero σ] at h0
    have hy := scaled_sum_in_lattice hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).congruent_mod_implies_quadratic_form_approx_2N (N := M) (by simp [Lv]) hy
    have a1 := ratio_le_sum_cross 0 _ (divisor_scalar_preserves_lattice (hML 0) hy)
    have a2 := a _ (divisor_scalar_preserves_lattice (hML n) hy)
    rw [← one_mul (bound_sum_involving_T6 g (k 0)), ← P0, e, (lattice_polarization_property l1 (ht 0)).affine_transform (scalar_matrix_commute_lattice _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let index_reindexing_map : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have choice_I2_lower_bound : ∀ N, 0 < N → N ∣ 2 * Lv (index_reindexing_map N) := fun N hN => by
    simp only [index_reindexing_map]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (index_reindexing_map N), equiv_iff_symplectic_conj.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (index_reindexing_map N),
    exponent_divisibility_transfer (hL2 _) ((choice_I2_lower_bound N hN).trans (complexification_tensor_lift_2 _)) (hk _), congruent_mod_iff_zmod_eq.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (divisor_scalar_preserves_lattice ?_ hy)⟩, k 0, by simp [index_reindexing_map, v, P0, bound_sum_involving_T6], ?_⟩
  · rcases le_total (index_reindexing_map N) (index_reindexing_map N') with h | h
    · exact (v1 _ _ h).val_aeval_dvd (choice_I2_lower_bound N (Nat.pos_of_dvd_of_pos b a))
    · exact congruent_mod_iff_zmod_eq.2 (congruent_mod_iff_zmod_eq.1 ((v1 _ _ h).val_aeval_dvd (b.trans (choice_I2_lower_bound N' a)))).symm
  · calc _ = (bound_sum_involving_T6 g (k (index_reindexing_map N)))ᵀ * ((P (index_reindexing_map N))ᵀ * J (Fin g) ℤ * P (index_reindexing_map N)) * bound_sum_involving_T6 g (k (index_reindexing_map N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(poly_q _).1, matrix_conjugates_symplectic_form]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (choice_I2_lower_bound N' a)))
  · have := exponent_divisibility_transfer (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (complexification_tensor_lift_2 0)) (hk 0)
    exact_mod_cast this

theorem sigma_relation_extension (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (h1 : field_automorphism_compatibility) (τ τ' : valuation_ring_structure g) (u : ℕ → real_matrix g ℤ) (h : is_Galois_equivariant_pair σ τ τ' u) (N : ℕ) (hN : 0 < N)
    (τ₁ : valuation_ring_structure g) (hτ₁ : τ₁ ∈ symm_implies g) : ∃ τ₁' u₁, is_Galois_equivariant_pair σ τ₁ τ₁' u₁ ∧ approx_mod_integer N (u₁ N) (u N) := by
  obtain ⟨M₀, h0, h1⟩ := h1 g
  have hM : 0 < M₀ * N := by positivity
  have hM2 : 0 < 2 * (M₀ * N) ^ 2 := by positivity
  have hd : N ∣ 2 * (M₀ * N) ^ 2 := ((Dvd.intro_left _ rfl).trans (dvd_pow_self _ two_ne_zero)).mul_left _
  obtain ⟨s, v, m, k, e, hk⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ h.src
  obtain ⟨s₁, v₁, m₁, k₁, e₁, hk₁⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ₁ hτ₁
  obtain ⟨B, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := F_b_relation (lattice_polarization_property l1 h.src) (lattice_polarization_property l1 h.src) (lattice_polarization_property l1 m.tgt) (lattice_polarization_property l1 h.tgt)
    (equiv_iff_symplectic_conj.1 m).2.2 (equiv_iff_symplectic_conj.1 h).2.2 (A := 1) one_pos (by simp) (by simp)
  replace box_power : Bᵀ * J (Fin g) ℤ * B = J (Fin g) ℤ := by simpa using box_power
  obtain ⟨w, complement_wrt_subalgebra_sup, hw⟩ := (equiv_iff_symplectic_conj.1 m).2.2.inv_2 (lattice_polarization_property l1 m.tgt)
  obtain ⟨κ, -, hκ⟩ := (complement_wrt_subalgebra_sup.trans (equiv_iff_symplectic_conj.1 h).2.2).val
  have hχ := character_equality_from_proportionality (lattice_polarization_property l1 m.tgt) (lattice_polarization_property l1 h.tgt) box_power (κ := κ) (by
    rintro y ⟨n, hn, hy⟩
    have c : 0 < 2 * n ^ 2 := by positivity
    have : analytic_group_data (2 * n ^ 2) (u (2 * n ^ 2) * w (2 * n ^ 2)) B := congruent_mod_iff_zmod_eq.2 (by
      rw [map_mul, ← mul_one (u _), congruent_mod_iff_zmod_eq.1 (box_scalar_multiple _ c), map_mul, mul_assoc, (hw _ c).2, mul_one])
    obtain ⟨z, hz, int_mv_polynomial_eval⟩ := this.congruent_mod_implies_quadratic_form_approx_2N dvd_rfl hy
    have := hκ n _ c dvd_rfl y hy
    rw [int_mv_polynomial_eval, (lattice_polarization_property l1 h.tgt).affine_transform (scalar_matrix_commute_lattice _ hy) hz] at this
    simpa using this)
  refine ⟨_, _, (automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 sum_type_cardinality_bound g).1 _ _ _ _ _ _ _ m₁ (conj_equiv_refl_under_invariance l1 sum_type_cardinality_bound ⟨B, SymplecticGroup.mem_iff'.2 box_power⟩ m₁.tgt hχ),
    congruent_mod_iff_zmod_eq.2 ?_⟩
  have a := (congruence_preserves_matrix_relation (g := g) (exp_rational_eq_implies_zmod_eq hM2 (a := k₁) (b := k) (by exact_mod_cast hk₁.symm.trans hk))).val_aeval_dvd hd
  rw [← mul_one (u N), congruent_mod_iff_zmod_eq.1 (box_scalar_multiple N hN), map_mul, map_mul, congruent_mod_iff_zmod_eq.1 (m.zmod_cast_compatibility N _ hM2 hd), congruent_mod_iff_zmod_eq.1 (m₁.zmod_cast_compatibility N _ hM2 hd),
    e, e₁]
  exact congrArg _ (congruent_mod_iff_zmod_eq.1 a)

theorem theta_shift_by_integer (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℚ) (m : fin_g_coproduct g → ℤ) : coefficient_true_branch τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * coefficient_true_branch τ y := by
  have : (fun i => ((y i + m i : ℚ) : ℂ)) = (fun i => (y i : ℂ)) + mv_poly_zero_coeff m := by ext i; simp [int_vec_to_complex_entry]
  rw [formula_submodule_weight_bounds, formula_submodule_weight_bounds, this, theta_shift_formula_torus_fourier_theta_series, chi_extended, ← ex_additive_law, symplectic_form_on_fin_g]
  congr 2
  simp only [dotProduct, int_vec_to_complex_entry, Function.comp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (y _ : ℂ)]
  ring
theorem level_set_inclusion_and_rank_bound (M M' : ℕ) (h : 0 < M') (hd : M ∣ M') :
    (unrestricted_homogeneous_eval_set M : Set (valuation_ring_structure g → ℂ)) ⊆ unrestricted_homogeneous_eval_set M' ∧ stab_u g M' ≤ stab_u g M := by
  obtain ⟨e, rfl⟩ := hd
  have he := Nat.pos_of_mul_pos_left h
  let φ : extended_index_type_sieve_bilinear_intersection_axioms g M → extended_index_type_sieve_bilinear_intersection_axioms g (M * e) := fun c i => ⟨c i * e, Nat.mul_lt_mul_of_pos_right (c i).2 he⟩
  have hφ : ∀ τ, rational_theta_series (M * e) τ ∘ φ = rational_theta_series M τ := fun τ => by
    ext c; simp only [rational_theta_series, Function.comp, φ]; congr 1; ext i
    push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
  refine ⟨?_, Subgroup.closure_mono fun γ hγ τ hτ => ?_⟩
  · rintro f ⟨k, P, hP, -, rfl⟩
    exact ⟨k, MvPolynomial.rename φ P, hP.rename_isHomogeneous, fun _ => trivial, by
      simp only [MvPolynomial.eval_rename, hφ]⟩
  · obtain ⟨s, hs, h⟩ := hγ τ hτ
    exact ⟨s, hs, by rw [← hφ, ← hφ, h]; rfl⟩

end matrix_quadratic_form_bounds.torus_fourier_theta_series
