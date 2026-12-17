import Proofs.theta_series_torus_fourier
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def congruent_mod_n (N : ℕ) (A B : Matrix ι ι ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def t_pow_r_eq (N : ℕ) : Matrix ι ι ℤ →+* Matrix ι ι (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem int_matrix_to_zmod_entrywise (N : ℕ) (X : Matrix ι ι ℤ) (i j : ι) : t_pow_r_eq N X i j = X i j := rfl
theorem int_matrix_to_zmod_transpose (N : ℕ) (X : Matrix ι ι ℤ) : t_pow_r_eq N Xᵀ = (t_pow_r_eq N X)ᵀ := rfl
theorem int_matrix_to_zmod_smul (N : ℕ) (n : ℤ) (X : Matrix ι ι ℤ) : t_pow_r_eq N (n • X) = (n : ZMod N) • t_pow_r_eq N X := by
  ext i j; rw [int_matrix_to_zmod_entrywise, Matrix.smul_apply, Matrix.smul_apply, int_matrix_to_zmod_entrywise]; simp
theorem zmod_matrix_equiv_iff {N : ℕ} {A B : Matrix ι ι ℤ} : congruent_mod_n N A B ↔ t_pow_r_eq N A = t_pow_r_eq N B := by
  simp only [congruent_mod_n, ← Matrix.ext_iff, int_matrix_to_zmod_entrywise, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem congruent_mod_n.congruent_mod_divisor {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : congruent_mod_n N' A B) (hd : N ∣ N') : congruent_mod_n N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)
theorem congruent_mod_n.fin_enum_to_poly_ring {N N' e : ℕ} {A B : Matrix ι ι ℤ} (h : congruent_mod_n N' A B) (hd : e * N ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ three_way_index_sum_type ι) : ∃ v ∈ three_way_index_sum_type ι, map_ofReal_formula A *ᵥ y = map_ofReal_formula B *ᵥ y + (e : ℂ) • v := by
  choose K hK using h.congruent_mod_divisor hd
  have : A = B + ((e * N : ℕ) : ℤ) • Matrix.of K := by
    ext i j; have := hK i j; rw [Matrix.sub_apply] at this; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply]; linarith
  refine ⟨_, scalar_matrix_commute_lattice (Matrix.of K) hy, ?_⟩
  rw [this, map_add, numerator_map_smul, add_mulVec, smul_mulVec, smul_smul]; push_cast; rfl
theorem congruent_mod_n.congruent_mod_implies_quadratic_form_approx_2N {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : congruent_mod_n N' A B) (hd : 2 * N ^ 2 ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ three_way_index_sum_type ι) : ∃ v ∈ three_way_index_sum_type ι, map_ofReal_formula A *ᵥ y = map_ofReal_formula B *ᵥ y + (2 * N : ℂ) • v := by
  simpa using h.fin_enum_to_poly_ring (e := 2 * N) (by rwa [mul_assoc, ← sq]) hy
theorem int_div_all_naturals_is_zero {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd (h (a.natAbs + 1) (by omega)) (by push_cast; omega)
omit [Fintype ι] [DecidableEq ι] in
theorem congruent_mod_all_implies_eq {A B : Matrix ι ι ℤ} (h : ∀ N, 0 < N → congruent_mod_n N A B) : A = B := by
  ext i j; exact sub_eq_zero.1 (int_div_all_naturals_is_zero fun N hN => h N hN i j)

theorem ring_aut_maps_rational_exponent (σ : ℂ ≃+* ℂ) {N : ℕ} (hN : 0 < N) : ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h := isPrimitiveRoot_exp N hN.ne'
  have e : ex (1 / N) = exp (2 * Real.pi * I / N) := by unfold ex; congr 1; ring
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / N))) (by rw [← map_pow, e, h.pow_eq_one, map_one])
  exact ⟨i, by rw [← hi, ← e, ← zpow_natCast, ← exp_mul_int]; congr 1; ring⟩
theorem ring_aut_integer_multiple_exponent {σ : ℂ ≃+* ℂ} {a b : ℂ} (h : σ (ex a) = ex b) (j : ℤ) : σ (ex (j * a)) = ex (j * b) := by
  rw [exp_mul_int, exp_mul_int, map_zpow₀, h]
theorem exp_rational_eq_implies_zmod_eq {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : ex (a / N) = ex (b / N)) : (a : ZMod N) = b := by
  obtain ⟨n, hn⟩ := ex_eq_ad_exp h
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : a = b + n * N := by
    have : (a : ℂ) = b + n * N := by field_simp at hn; linear_combination hn
    exact_mod_cast this
  simp [h2]

structure spectral_data_structure_torus_fourier_theta_series (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ tiling_type : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop where
  galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧ congruent_mod_n N ((u N)ᵀ * Ω * u N) (k • Ω)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ three_way_index_sum_type ι →
    σ (Θ y) = κ * tiling_type (map_ofReal_formula (u N') *ᵥ y)

variable {Ω : Matrix ι ι ℤ} {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type : (ι → ℂ) → ℂ} {σ : ℂ ≃+* ℂ}
  {u : ℕ → Matrix ι ι ℤ}

theorem spectral_data_structure_torus_fourier_theta_series.action_preserves_membership (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (D : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) :
    ∃ w, spectral_data_structure_torus_fourier_theta_series Ω σ.symm tiling_type Θ w ∧ ∀ N, 0 < N → t_pow_r_eq N (w N) * t_pow_r_eq N (u N) = 1 ∧ t_pow_r_eq N (u N) * t_pow_r_eq N (w N) = 1 := by
  have : ∀ N, ∃ w, 0 < N → t_pow_r_eq N w * t_pow_r_eq N (u N) = 1 ∧ t_pow_r_eq N (u N) * t_pow_r_eq N w = 1 ∧
      ∃ k : ℤ, σ.symm (ex (1 / N)) = ex (k / N) ∧ congruent_mod_n N (wᵀ * Ω * w) (k • Ω) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    obtain ⟨k, hk, hu⟩ := h.mul N hN
    obtain ⟨k', hk'⟩ := ring_aut_maps_rational_exponent σ.symm hN
    have degree_le_x : (k' : ZMod N) * k = 1 := by
      have := ring_aut_integer_multiple_exponent hk k'
      rw [mul_one_div, ← hk', RingEquiv.apply_symm_apply] at this
      have := exp_rational_eq_implies_zmod_eq hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
      push_cast at this; exact this.symm
    rw [zmod_matrix_equiv_iff, map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul] at hu
    have sym_implies : t_pow_r_eq N Ω * t_pow_r_eq N Ω = -1 := by rw [← map_mul, D.form.sq]; simp
    have h1 : t_pow_r_eq N ((-k') • (Ω * ((u N)ᵀ * Ω))) * t_pow_r_eq N (u N) = 1 := by
      rw [int_matrix_to_zmod_smul, map_mul, map_mul, int_matrix_to_zmod_transpose, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, sym_implies, smul_smul]
      simp [degree_le_x]
    refine ⟨_, fun _ => ⟨h1, mul_eq_one_comm.1 h1, k', hk', ?_⟩⟩
    replace h1 := mul_eq_one_comm.1 h1
    rw [zmod_matrix_equiv_iff, map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul N k']
    generalize t_pow_r_eq N ((-k') • (Ω * ((u N)ᵀ * Ω))) = W at h1 ⊢
    calc Wᵀ * t_pow_r_eq N Ω * W = (k' : ZMod N) • (Wᵀ * ((k : ZMod N) • t_pow_r_eq N Ω) * W) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, degree_le_x, one_smul]
      _ = (k' : ZMod N) • ((t_pow_r_eq N (u N) * W)ᵀ * t_pow_r_eq N Ω * (t_pow_r_eq N (u N) * W)) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [h1]; simp
  choose w hw using this
  obtain ⟨κ, hκ, boolean_component_weight⟩ := h.val
  refine ⟨w, ⟨fun N N' hN' hd => ?_, fun N hN => (hw N hN).2.2, σ.symm κ⁻¹, by simpa using hκ,
    fun N N' hN' hd y hy => ?_⟩, fun N hN => ⟨(hw N hN).1, (hw N hN).2.1⟩⟩
  · have hN := Nat.pos_of_dvd_of_pos hd hN'
    have h1 : congruent_mod_n N' (u N' * w N') 1 := zmod_matrix_equiv_iff.2 (by simpa using (hw N' hN').2.1)
    have h2 := zmod_matrix_equiv_iff.1 (h1.congruent_mod_divisor hd)
    rw [map_mul, map_one, ← zmod_matrix_equiv_iff.1 (h.galois_equivariant_pair_implies_approx_sequence N N' hN' hd)] at h2
    rw [zmod_matrix_equiv_iff, ← mul_one (t_pow_r_eq N (w N)), ← h2, ← mul_assoc, (hw N hN).1, one_mul]
  · have h1 : congruent_mod_n N' (u N' * w N') 1 := zmod_matrix_equiv_iff.2 (by simpa using (hw N' hN').2.1)
    obtain ⟨v, hv', e⟩ := h1.congruent_mod_implies_quadratic_form_approx_2N hd hy
    have := boolean_component_weight N N' hN' hd _ (scalar_matrix_commute_lattice (w N') hy)
    rw [mulVec_mulVec, ← map_mul, e, map_one, one_mulVec, D.affine_transform hy hv'] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]

theorem spectral_data_structure_torus_fourier_theta_series.spectral_data_preserves_quadratic_form (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) {N N' : ℕ} (hN' : 0 < N') (hd : 2 * N ^ 2 ∣ N') {x y : ι → ℂ}
    (hx : (N : ℂ) • x ∈ three_way_index_sum_type ι) (hy : (N : ℂ) • y ∈ three_way_index_sum_type ι) :
    σ (ex (-alternating_bilinear_form_siegel_parabolic_covering Ω x y / 2)) = ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (map_ofReal_formula (u N') *ᵥ x) (map_ofReal_formula (u N') *ᵥ y) / 2) := by
  obtain ⟨k, hk, hu⟩ := h.mul N' hN'
  obtain ⟨v, boolean_component_weight, e⟩ := hu.congruent_mod_implies_quadratic_form_approx_2N hd hy
  obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω hx hy
  obtain ⟨n', hn'⟩ := sesquilinear_form_integer_valued 1 hx boolean_component_weight
  obtain ⟨c, hc⟩ := hd
  have h0 : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hc' : (N' : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right] at hn
  have h1 : -alternating_bilinear_form_siegel_parabolic_covering Ω x y / 2 = (-(n * c) : ℤ) * (1 / N' : ℂ) := by
    push_cast; field_simp; rw [hc', ← hn]; ring
  rw [h1, ring_aut_integer_multiple_exponent hk, sesquilinear_form_matrix_transform, ← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, e, numerator_map_smul, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  refine ex_periodic_mod_two n' ?_
  simp only [alternating_bilinear_form_siegel_parabolic_covering, map_one, one_mulVec, smul_dotProduct, smul_eq_mul] at hn' h1 ⊢
  linear_combination -k * h1 + hn'

def projection_pair_data (Ω : Matrix ι ι ℤ) (J' : Matrix ι ι ℝ) (σ : ℂ ≃+* ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f' ∈ theta_submodule Ω J', ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ three_way_index_sum_type ι →
    σ (f y) = f' (map_ofReal_formula (u N') *ᵥ y) ∧ ∀ v ∈ three_way_index_sum_type ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem spectral_data_structure_torus_fourier_theta_series.l_function_satisfies_modular_property (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (D : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) {x : ι → ℂ} (hx : has_rational_scaling x) :
    projection_pair_data Ω J' σ u (L Ω x Θ) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨κ, -, boolean_component_weight⟩ := h.val
  have hx' := scalar_matrix_commute_lattice (u (2 * d ^ 2)) hx
  refine ⟨κ • L Ω (map_ofReal_formula (u (2 * d ^ 2)) *ᵥ x) tiling_type, Submodule.smul_mem _ _ (L_preserves_theta_submodule D.form D.jet_implies _), d, hd,
    fun N N' h1 h2 h3 y hy => ⟨?_, fun v boolean_component_weight => ?_⟩⟩
  · obtain ⟨v, hv', e⟩ := (h.galois_equivariant_pair_implies_approx_sequence _ N' h2 ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h1 2)).trans h3)).congruent_mod_implies_quadratic_form_approx_2N dvd_rfl hx
    obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω hv' (scalar_matrix_commute_lattice (u N') hx)
    rw [L_apply_x, map_mul, h.spectral_data_preserves_quadratic_form h2 h3 (divisor_scalar_preserves_lattice h1 hx) hy,
      boolean_component_weight N N' h2 h3 _ (by rw [smul_add]; exact add_mem hy (divisor_scalar_preserves_lattice h1 hx)), Pi.smul_apply, L_apply_x, e, ← add_assoc,
      mul_smul, D.joint_step_measure (nat_scalar_preserves_lattice d hv'), ← mul_assoc (ex _) (ex _), ← exp_addition_formula, mulVec_add, smul_eq_mul, mul_left_comm]
    congr 2
    refine (ex_periodic_mod_two n ?_).symm
    simp only [sesquilinear_form_add_left_torus_fourier_theta_series, sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right] at hn ⊢
    linear_combination hn
  · obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω (divisor_scalar_preserves_lattice h1 hx') boolean_component_weight
    rw [Pi.smul_apply, Pi.smul_apply, L_apply_x, L_apply_x, add_right_comm,
      D.affine_transform (by rw [smul_add]; exact add_mem hy (divisor_scalar_preserves_lattice h1 hx')) boolean_component_weight]
    congr 2
    refine (ex_periodic_mod_two n ?_).symm
    simp only [sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right] at hn ⊢
    linear_combination hn
theorem rel_eq_N_construction {S : Set ((ι → ℂ) → ℂ)} (T : (ι → ℂ) → ι → ℂ) (hS : ∀ f ∈ S, projection_pair_data Ω J' σ u fun y => f (T y))
    {f : (ι → ℂ) → ℂ} (hf : f ∈ Submodule.span ℂ S) : projection_pair_data Ω J' σ u fun y => f (T y) := by
  induction hf using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero => exact ⟨0, zero_mem _, 1, one_pos, by simp⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', add_mem hf' hg', N₀ * N₁, by positivity, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' ((Dvd.intro _ rfl).trans a) b c y hy
    obtain ⟨p', q'⟩ := h' N N' ((Dvd.intro_left _ rfl).trans a) b c y hy
    exact ⟨by simp only [Pi.add_apply, map_add, p, p'], fun v boolean_component_weight => by simp only [Pi.add_apply, q v boolean_component_weight, q' v boolean_component_weight]⟩
  | smul c f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ c • f', Submodule.smul_mem _ _ hf', N₀, h0, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' a b c y hy
    exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, map_mul, p], fun v boolean_component_weight => by simp only [Pi.smul_apply, q v boolean_component_weight]⟩

def fast_growing_structure (b : ℕ → Matrix ι ι ℤ) (t t' : ι → ℂ) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N, 0 < N → N₀ ∣ N → t' - map_ofReal_formula (b N) *ᵥ t ∈ three_way_index_sum_type ι
theorem fast_growing_structure.add {b : ℕ → Matrix ι ι ℤ} {s s' t t' : ι → ℂ} (h : fast_growing_structure b s s') (h' : fast_growing_structure b t t') :
    fast_growing_structure b (s + t) (s' + t') := by
  obtain ⟨N₀, h0, h⟩ := h
  obtain ⟨N₁, h1, h'⟩ := h'
  refine ⟨N₀ * N₁, by positivity, fun N hN a => ?_⟩
  convert add_mem (h N hN ((Dvd.intro _ rfl).trans a)) (h' N hN ((Dvd.intro_left _ rfl).trans a)) using 1
  rw [mulVec_add]; abel
theorem integer_approximation_mod_n (a : ℤ) {N : ℕ} (hN : 0 < N) : ∃ r : ℤ, (N : ℤ) ∣ r - a ∧ 2 * |r| ≤ N := by
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg a h0.ne'
  have h2 := Int.emod_lt_of_pos a h0
  have h3 := Int.emod_add_mul_ediv a N
  by_cases h : 2 * (a % N) ≤ N
  · exact ⟨a % N, ⟨-(a / N), by linarith⟩, by rwa [abs_of_nonneg h1]⟩
  · exact ⟨a % N - N, ⟨-(a / N) - 1, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩

theorem theta_structure_torus_fourier_theta_series.matrix_content (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) {b : ℕ → Matrix ι ι ℤ} (galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (b N) (b N'))
    {G : (ι → ℂ) → ℝ} (hG : Continuous G) (H : ∀ t t', has_rational_scaling t → has_rational_scaling t' → fast_growing_structure b t t' → ‖Θ t'‖ = G t)
    (surj_onto_image : ∀ t', has_rational_scaling t' → ∃ t, has_rational_scaling t ∧ fast_growing_structure b t t') : ∃ B, ∀ N, 0 < N → congruent_mod_n N B (b N) := by
  suffices h : ∀ i j, ∃ r : ℤ, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ r - b N i j by
    choose B hB using h
    exact ⟨Matrix.of B, fun N hN i j => hB i j N hN⟩
  intro i j
  have A : ∃ K : ℕ, ∀ (N s : ℕ) (z : ι → ℤ), 0 < N → s * (K + 1) ≤ N → (∀ i, (N : ℤ) ∣ z i - b N i j * s) →
      (∀ i, 2 * |z i| ≤ N) → ∀ i, 4 * |z i| < N := by
    by_contra! h
    choose N s z hN hs hz hz' l hl using h
    have term_hjesdr : ∀ K, (0 : ℝ) < N K := fun K => by exact_mod_cast hN K
    let p : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • cast_vec_int_to_rat (z K)
    let t : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • cast_vec_int_to_rat (Pi.single j (s K))
    have hpq : ∀ K, has_rational_scaling (p K) := fun K => (lattice_implies_rational_scaling (integer_vector_in_lattice _)).bounded_div_instance (hN K)
    have specialization_condition_convergence : ∀ K, has_rational_scaling (t K) := fun K => (lattice_implies_rational_scaling (integer_vector_in_lattice _)).bounded_div_instance (hN K)
    have hpn : ∀ K i, ‖p K i‖ = ((|z K i| : ℤ) : ℝ) / N K := fun K i => by
      simp [p, int_vec_to_complex_entry, div_eq_inv_mul]
    have hp1 : ∀ K, p K ∈ Metric.closedBall (0 : ι → ℂ) (1 / 2) := fun K => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have : (2 : ℝ) * ((|z K i| : ℤ) : ℝ) ≤ N K := by exact_mod_cast hz' K i
      rw [hpn, div_le_iff₀ (term_hjesdr K)]; linarith
    have hp2 : ∀ K, 1 / 4 ≤ ‖p K‖ := fun K => by
      refine le_trans ?_ (norm_le_pi_norm _ (l K))
      have : (N K : ℝ) ≤ 4 * ((|z K (l K)| : ℤ) : ℝ) := by exact_mod_cast hl K
      rw [hpn, le_div_iff₀ (term_hjesdr K)]; linarith
    have hgr : ∀ K, fast_growing_structure b (t K) (p K) := fun K => by
      have h0 : (N K : ℂ) ≠ 0 := by exact_mod_cast (hN K).ne'
      refine ⟨N K, hN K, fun N' hN' hd => ?_⟩
      obtain ⟨v, boolean_component_weight, e⟩ := (galois_equivariant_pair_implies_approx_sequence _ _ hN' hd).fin_enum_to_poly_ring (e := 1) (N := N K) (by simp) (y := t K)
        (by simp only [t, smul_inv_smul₀ h0]; exact integer_vector_in_lattice _)
      choose k hk using hz K
      have : p K - map_ofReal_formula (b (N K)) *ᵥ t K = cast_vec_int_to_rat k := by
        simp only [p, t]
        rw [mulVec_smul, int_matrix_vec_mul_compat_complex, ← smul_sub, ← map_sub, inv_smul_eq_iff₀ h0, ← Int.cast_natCast (R := ℂ) (N K), ← int_vec_to_complex_smul]
        congr 1; ext i; simpa using hk i
      convert add_mem (integer_vector_in_lattice k) boolean_component_weight using 1
      rw [← this, e, Nat.cast_one, one_smul]; abel
    have ht : Tendsto t atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : (s K : ℝ) * (K + 1) ≤ N K := by exact_mod_cast hs K
      have h2 : (s K : ℝ) / N K ≤ 1 / (K + 1) := by rw [div_le_div_iff₀ (term_hjesdr K) (by positivity)]; linarith
      by_cases h : i = j
      · subst h; simpa [t, int_vec_to_complex_entry, div_eq_inv_mul] using h2
      · simp [t, int_vec_to_complex_entry, h]; positivity
    obtain ⟨q, hq, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) (1 / 2)).tendsto_subseq hp1
    have norm_inv_two_rat_le_one : 1 / 4 ≤ ‖q‖ := ge_of_tendsto' hlim.norm fun K => hp2 _
    have hqr : is_real_vector q := fun i =>
      tendsto_nhds_unique ((continuous_im.tendsto _).comp (tendsto_pi_nhds.1 hlim i))
        (tendsto_const_nhds.congr fun K => ((hpq (φ K)).threshold_count i).symm)
    have zero_character_bounded_denominator : q = 0 := by
      ext i
      obtain ⟨n, hn⟩ := D.norm_invariant_implies_integer hqr (fun y hy => by
        obtain ⟨x, hx, hxy⟩ := surj_onto_image y hy
        have h1 := ((D.jet_implies.1.1.tendsto _).comp (hlim.const_add y)).norm
        have h2 := (hG.tendsto _).comp ((ht.comp hφ.tendsto_atTop).const_add x)
        rw [add_zero, ← H _ _ hx hy hxy] at h2
        exact tendsto_nhds_unique h1 (h2.congr fun K =>
          (H _ _ (hx.add (specialization_condition_convergence _)) (hy.add (hpq _)) (hxy.add (hgr _))).symm)) i
      have h1 := (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 hq)
      rw [hn, norm_intCast] at h1
      have h2 : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) < 1 := by push_cast; linarith
        exact_mod_cast this
      rw [hn, Int.abs_lt_one_iff.1 h2]; simp
    rw [zero_character_bounded_denominator, norm_zero] at norm_inv_two_rat_le_one; linarith
  obtain ⟨K, A⟩ := A
  have B : ∀ N : ℕ, 0 < N → ∃ r ∈ Finset.Icc (-(K : ℤ)) K, (N : ℤ) ∣ r - b N i j := fun N hN => by
    have hN' : 0 < N * (K + 1) := by positivity
    choose r hr hr' using fun i => integer_approximation_mod_n (b (N * (K + 1)) i j) hN'
    have : ∀ s : ℕ, s ≤ N → ∀ i, 4 * (|r i| * s) < (N * (K + 1) : ℕ) := fun s => by
      induction s with
      | zero => intro _ i; simpa using hN
      | succ s ih =>
        intro hs i
        have := A _ (s + 1) (fun i => r i * (s + 1 : ℕ)) hN' (Nat.mul_le_mul_right _ hs)
          (fun i => by rw [← sub_mul]; exact (hr i).mul_right _) (fun i => by
            have h1 := ih (by omega) i
            have h2 := hr' i
            have h3 := abs_nonneg (r i)
            rw [abs_mul, Nat.abs_cast, Nat.cast_succ s]
            rcases s.eq_zero_or_pos with rfl | h
            · simpa using h2
            · have : (1 : ℤ) ≤ s := by exact_mod_cast h
              nlinarith) i
        rwa [abs_mul, Nat.abs_cast] at this
    have h1 := this N le_rfl i
    have h0 : (0 : ℤ) < N := by exact_mod_cast hN
    have h2 : |r i| ≤ K := by
      push_cast at h1
      by_contra! h
      nlinarith [abs_nonneg (r i)]
    refine ⟨r i, Finset.mem_Icc.2 (abs_le.1 h2), ?_⟩
    have h3 := galois_equivariant_pair_implies_approx_sequence N _ hN' (Dvd.intro _ rfl) i j
    have h4 := (Int.natCast_dvd_natCast.2 (Dvd.intro (K + 1) rfl : N ∣ _)).trans (hr i)
    have := dvd_sub h4 h3
    rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  by_contra! h
  choose N hN hN' using h
  have hp : 0 < ∏ r ∈ Finset.Icc (-(K : ℤ)) K, N r := Finset.prod_pos fun r _ => hN r
  obtain ⟨r, hr, h⟩ := B _ hp
  have hd := Finset.dvd_prod_of_mem N hr
  apply hN' r
  have := dvd_sub ((Int.natCast_dvd_natCast.2 hd).trans h) (galois_equivariant_pair_implies_approx_sequence _ _ hp hd i j)
  rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this

end matrix_quadratic_form_bounds.torus_fourier_theta_series
