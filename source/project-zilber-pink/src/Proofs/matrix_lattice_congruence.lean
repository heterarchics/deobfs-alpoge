import Proofs.root_of_unity_lattice
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {Θ tiling_type : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def lifting_with_ring_hom {a b : Type} (X : Matrix a b ℤ) : Matrix a b ℂ := X.map Int.cast
def matrix_is_real {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ i j, (X i j).im = 0
def matrices_congruent_mod_n {a b : Type} (N : ℕ) (X Y : Matrix a b ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (X - Y) i j
theorem scalar_mul_preserves_lattice_membership {a b : Type} [Fintype b] (X : Matrix a b ℤ) {c : ℂ} {v : b → ℂ} (h : c • v ∈ three_way_index_sum_type b) : c • lifting_with_ring_hom X *ᵥ v ∈ three_way_index_sum_type a := by
  obtain ⟨m, hm⟩ := h
  exact ⟨X *ᵥ m, by rw [← mulVec_smul, ← hm]; ext i; simp [lifting_with_ring_hom, mulVec, dotProduct, int_vec_to_complex_entry]⟩
theorem matrix_is_real.fin_enum_to_poly_ring {a b : Type} [Fintype b] {X : Matrix a b ℂ} (h : matrix_is_real X) {v : b → ℂ} (boolean_component_weight : is_real_vector v) : is_real_vector (X *ᵥ v) :=
  fun i => by simp [mulVec, dotProduct, h i, boolean_component_weight _]
theorem integer_matrix_is_integral_torus_fourier_theta_series {a b : Type} (X : Matrix a b ℤ) : matrix_is_real (lifting_with_ring_hom X) := fun _ _ => by simp [lifting_with_ring_hom]
theorem matrix_is_real.sub_2 {a b : Type} {X Y : Matrix a b ℂ} (h : matrix_is_real X) (h' : matrix_is_real Y) : matrix_is_real (X - Y) := fun i j => by simp [h i j, h' i j]
def approximation_condition_torus_fourier_theta_series (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ tiling_type : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) (v v' : Matrix ι ρ ℂ)
    (s s' : Matrix ρ ρ ℂ) (B : ℕ → Matrix ι ρ ℤ) (C : ℕ → Matrix ρ ρ ℤ) : Prop :=
  ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ three_way_index_sum_type ρ → matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N (v *ᵥ m) ((v' - lifting_with_ring_hom (B K)) *ᵥ m)
    (κ * ex ((m ⬝ᵥ (s' - lifting_with_ring_hom (C K)) *ᵥ m + alternating_bilinear_form_siegel_parabolic_covering Ω (lifting_with_ring_hom (B K) *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)))
theorem symmetric_entry_divisibility {S : Matrix ρ ρ ℂ} {K : ℕ} (hK : 0 < K) (h : ∀ m, (K : ℂ) • m ∈ three_way_index_sum_type ρ → ex (m ⬝ᵥ S *ᵥ m / 2) = 1)
    (i j : ρ) : ∃ z : ℤ, S i j + S j i = 2 * K * z := by
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : ∀ n : ρ → ℤ, ∃ z : ℤ, cast_vec_int_to_rat n ⬝ᵥ S *ᵥ cast_vec_int_to_rat n = 2 * K ^ 2 * z := fun n => by
    obtain ⟨z, hz⟩ := complex_exp_eq_one_iff_int (h ((K : ℂ)⁻¹ • cast_vec_int_to_rat n) (by rw [smul_inv_smul₀ h0]; exact integer_vector_in_lattice n))
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hz
    exact ⟨z, by field_simp at hz; linear_combination hz⟩
  have h2 : ∀ i : ρ, cast_vec_int_to_rat (Pi.single i 1 : ρ → ℤ) = Pi.single i 1 := fun i => by ext; simp [int_vec_to_complex_entry, Pi.single_apply]
  obtain ⟨a, ha⟩ := h1 (Pi.single i 1)
  obtain ⟨b, hb⟩ := h1 (Pi.single j 1)
  obtain ⟨c, hc⟩ := h1 (Pi.single i 1 + Pi.single j 1)
  simp only [map_add, h2, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul,
    col_apply] at ha hb hc
  exact ⟨K * (c - a - b), by push_cast; linear_combination hc - ha - hb⟩
theorem isotropic_form_vanishing (F : complex_structure_matrix Ω) (X : Matrix ι ρ ℤ) (m : ρ → ℂ) : m ⬝ᵥ lifting_with_ring_hom (Xᵀ * Ω * X) *ᵥ m = 0 := by
  have : lifting_with_ring_hom (Xᵀ * Ω * X) = (lifting_with_ring_hom X)ᵀ * map_ofReal_formula Ω * lifting_with_ring_hom X := by ext; simp [lifting_with_ring_hom, mul_apply, int_matrix_to_complex_entry]
  rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]; exact F.self _

theorem lifting_data_structure_torus_fourier_theta_series.lift (S : lifting_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u κ) {v : Matrix ι ρ ℂ} (boolean_component_weight : matrix_is_real v) (s : Matrix ρ ρ ℂ) {L₀ : ℕ} (hL : 0 < L₀) :
    ∃ (v' : Matrix ι ρ ℂ) (s' : Matrix ρ ρ ℂ) (B : ℕ → Matrix ι ρ ℤ) (C : ℕ → Matrix ρ ρ ℤ), matrix_is_real v' ∧ s'.IsSymm ∧
      B L₀ = 0 ∧ C L₀ = 0 ∧ (∀ N N', 0 < N' → N ∣ N' → matrices_congruent_mod_n N (B N) (B N') ∧ matrices_congruent_mod_n N (C N) (C N')) ∧
      (∀ N, 0 < N → C N - (C N)ᵀ = -((B N)ᵀ * Ω * B N)) ∧ approximation_condition_torus_fourier_theta_series Ω σ Θ tiling_type u κ v v' s s' B C := by
  obtain ⟨χ', J', D'⟩ := S.D'
  have : ∀ K j, ∃ w, is_real_vector w ∧ ∀ hK : 0 < K, (v.col j, w) ∈ S.six_zero_instance hK := fun K j => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact ⟨0, fun _ => rfl, by simp⟩
    obtain ⟨w, c, a, b⟩ := S.doubling_step_existence hK (y := v.col j) fun i => boolean_component_weight i j
    exact ⟨w, a, fun _ => ⟨fun i => boolean_component_weight i j, a, c, b⟩⟩
  choose w wr hw using this
  let W : ℕ → Matrix ι ρ ℂ := fun K => (Matrix.of (w K))ᵀ
  have special_element_condition_special_element_closure_congruence : ∀ K, matrix_is_real (W K) := fun K i j => wr K j i
  have ax_schining_main : ∀ K K', 0 < K' → K ∣ K' → ∃ Δ, W K = W K' + (2 * K : ℂ) • lifting_with_ring_hom Δ := fun K K' h hd => by
    have hK := Nat.pos_of_dvd_of_pos hd h
    have : ∀ j, ∃ m, w K j = w K' j + (2 * K : ℂ) • cast_vec_int_to_rat m := fun j => by
      obtain ⟨a, b, c, p⟩ := hw K j hK
      obtain ⟨-, b', c', p'⟩ := hw K' j h
      obtain ⟨_, ⟨m, rfl⟩, e, -⟩ := S.is_lift_unique hK a b' b (p'.divisibility_lift_from_elements S.h D' (by omega) (Nat.mul_dvd_mul_left 2 hd)) p
      exact ⟨m, e⟩
    choose m hm using this
    exact ⟨(Matrix.of m)ᵀ, by ext i j; exact congrFun (hm j) i⟩
  have matrix_determinant_diophantine_approximation : ∀ K, ∃ X, 0 < K → W K = W L₀ - lifting_with_ring_hom ((2 : ℤ) • X) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    obtain ⟨a, ha⟩ := ax_schining_main K (K * L₀) (by positivity) (Dvd.intro _ rfl)
    obtain ⟨b, hb⟩ := ax_schining_main L₀ (K * L₀) (by positivity) (Dvd.intro_left _ rfl)
    exact ⟨(L₀ : ℤ) • b - (K : ℤ) • a, fun _ => by rw [ha, hb]; ext; simp [lifting_with_ring_hom, -zsmul_eq_mul]; ring⟩
  choose X hX using matrix_determinant_diophantine_approximation
  let Q : ℕ → ℕ → (ρ → ℂ) → ℂ → Prop := fun N K m e => matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) (v *ᵥ m) (W K *ᵥ m)
    (κ * e * ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)))
  have s0 : ∀ a, σ (ex a) ≠ 0 := fun a => (map_ne_zero σ).2 (complex_exp_ne_zero_torus_fourier_theta_series a)
  have kappa_injective := S.v.1
  have bad_prime_condition : ∀ N K : ℕ, 0 < N → 0 < K → N * N ∣ K → ∀ m, (N : ℂ) • m ∈ three_way_index_sum_type ρ → ∃ e, Q N K m e := by
    rintro N K hN hK hd m ⟨n, hn⟩
    have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : (v *ᵥ cast_vec_int_to_rat n, W K *ᵥ cast_vec_int_to_rat n) ∈ S.six_zero_instance hK := by
      convert (S.six_zero_instance hK).sum_mem fun j (_ : j ∈ Finset.univ) => (S.six_zero_instance hK).zsmul_mem (hw K j hK) (n j) using 1
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, mulVec, dotProduct, int_vec_to_complex_entry, W, mul_comm]
    obtain ⟨-, -, c, p⟩ := S.quotient_in_local_ring hN hK hd h1
    simp only [hn, mulVec_smul, inv_smul_smul₀ h0] at p
    refine ⟨c * σ (ex (m ⬝ᵥ s *ᵥ m / 2)) / κ / ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2), ?_⟩
    convert p using 1
    have := s0 (m ⬝ᵥ s *ᵥ m / 2)
    have := complex_exp_ne_zero_torus_fourier_theta_series (-(alternating_bilinear_form_siegel_parabolic_covering Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2))
    field_simp
  have matrix_auxiliary_linear_relation_existence : ∀ {N K m e e'}, is_real_vector m → Q N K m e → Q N K m e' → e ≠ 0 ∧ e = e' := fun {N K m e e'} hm p p' => by
    obtain ⟨a, b⟩ := p.const p' (S.F.spectrum_ncard N (boolean_component_weight.fin_enum_to_poly_ring hm))
    exact ⟨fun h => a (by simp [h]), mul_left_cancel₀ kappa_injective (mul_right_cancel₀ (complex_exp_ne_zero_torus_fourier_theta_series _) ((div_left_inj' (s0 _)).1 b))⟩
  have bounded_rational_combination : ∀ {N K N₁ K₁ : ℕ} {m e}, 0 < N₁ → 0 < K₁ → N ∣ N₁ → K ∣ K₁ → N * N ∣ K → (N : ℂ) • m ∈ three_way_index_sum_type ρ → Q N₁ K₁ m e →
      Q N K m e := by
    rintro N _ N₁ K₁ m e h1 h2 d1 d2 ⟨t, rfl⟩ hm p
    obtain ⟨Δ, hΔ⟩ := ax_schining_main _ _ h2 d2
    have hl := nat_scalar_preserves_lattice t (scalar_mul_preserves_lattice_membership Δ hm)
    obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω hl (scalar_mul_preserves_lattice_membership ((2 : ℤ) • X K₁) hm)
    have e1 : W (N * N * t) *ᵥ m = W K₁ *ᵥ m + (2 * N : ℂ) • (t : ℂ) • (N : ℂ) • lifting_with_ring_hom Δ *ᵥ m := by
      rw [hΔ, add_mulVec, smul_mulVec, smul_smul, smul_smul]; congr 2; push_cast; ring
    have e2 : W L₀ *ᵥ m = W K₁ *ᵥ m + lifting_with_ring_hom ((2 : ℤ) • X K₁) *ᵥ m := by rw [hX K₁ h2, ← add_mulVec, sub_add_cancel]
    have := (p.divisibility_lift_from_elements S.h D' (by omega) (Nat.mul_dvd_mul_left 2 d1)).shift D' hl
    rw [div_mul_eq_mul_div, mul_assoc (κ * e), ← exp_addition_formula, ex_periodic_mod_two n (b := -alternating_bilinear_form_siegel_parabolic_covering Ω (W (N * N * t) *ᵥ m) (W L₀ *ᵥ m) / 2) (by
      rw [e1, sesquilinear_form_add_left_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series _ _ _ (2 * N), ← hn, sesquilinear_form_smul_right, e2, sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_add_right_torus_fourier_theta_series]; ring), ← e1] at this
    exact this
  have wirtinger_coefficients : ∀ {N K N' K' : ℕ} {m e}, 0 < N → 0 < K → 0 < N' → 0 < K' → N * N ∣ K → N' * N' ∣ K' → (N : ℂ) • m ∈ three_way_index_sum_type ρ →
      (N' : ℂ) • m ∈ three_way_index_sum_type ρ → Q N K m e → Q N' K' m e := fun {N K N' K' m e} a b c d f f' g g' p => by
    obtain ⟨e', p'⟩ := bad_prime_condition (N * N') (K * K') (by positivity) (by positivity)
      (by rw [mul_mul_mul_comm]; exact Nat.mul_dvd_mul f f') m (divisor_scalar_preserves_lattice (Dvd.intro _ rfl) g)
    rw [(matrix_auxiliary_linear_relation_existence (has_rational_scaling.threshold_count ⟨N, a, g⟩) p (bounded_rational_combination (by positivity) (by positivity) (Dvd.intro _ rfl) (Dvd.intro _ rfl) f g p')).2]
    exact bounded_rational_combination (by positivity) (by positivity) (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl) f' g' p'
  have pullback_positivity_and_local_frame_existence : ∀ N : ℕ, ∃ A : Matrix ρ ρ ℂ, A.IsSymm ∧ (0 < N → ∀ N' K' : ℕ, 0 < N' → 0 < K' → N' * N' ∣ K' → ∀ m,
      (N : ℂ) • m ∈ three_way_index_sum_type ρ → (N' : ℂ) • m ∈ three_way_index_sum_type ρ → Q N' K' m (ex (m ⬝ᵥ A *ᵥ m / 2))) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨0, isSymm_zero, by simp⟩
    have h4 : 0 < 4 * N := by omega
    have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hz : ∀ n : ρ → ℤ, ((4 * N : ℕ) : ℂ) • ((4 * N : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat n ∈ three_way_index_sum_type ρ := fun n => by
      rw [smul_inv_smul₀ (by exact_mod_cast h4.ne')]; exact integer_vector_in_lattice n
    have hr := fun n => has_rational_scaling.threshold_count ⟨_, h4, hz n⟩
    choose f hf using fun n => bad_prime_condition _ _ h4 (by positivity) dvd_rfl _ (hz n)
    obtain ⟨a, as, ha⟩ := product_upper_set (f := f) (fun n => (matrix_auxiliary_linear_relation_existence (hr n) (hf n) (hf n)).1)
      (matrix_auxiliary_linear_relation_existence (hr 0) (hf 0) (by simpa [Q, sesquilinear_form_zero_left, complex_exponential_at_zero_equals_one] using S.v.pm (Ω := Ω) (N := 2 * (4 * N)) (by omega))).2
      fun x y => by
        obtain ⟨c, d, p1, p2, e⟩ := S.theta_proportionality h4 (boolean_component_weight.fin_enum_to_poly_ring (hr x)) (boolean_component_weight.fin_enum_to_poly_ring (hr y)) ((special_element_condition_special_element_closure_congruence _).fin_enum_to_poly_ring (hr x)) ((special_element_condition_special_element_closure_congruence _).fin_enum_to_poly_ring (hr y))
          (hf x) (hf y)
        have q_bracket_bound := hf (x + y)
        have pm_identity := hf (x - y)
        have r1 := boolean_component_weight.fin_enum_to_poly_ring (hr (x + y))
        have r2 := boolean_component_weight.fin_enum_to_poly_ring (hr (x - y))
        simp only [Q, map_add, map_sub, smul_add, smul_sub] at q_bracket_bound pm_identity r1 r2
        rw [← mulVec_add, ← mulVec_add] at p1
        rw [← mulVec_sub, ← mulVec_sub] at p2
        rw [(p1.const q_bracket_bound (S.F.spectrum_ncard _ r1)).2, (p2.const pm_identity (S.F.spectrum_ncard _ r2)).2] at e
        generalize ((4 * N : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat x = p at e
        generalize ((4 * N : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat y = q at e
        generalize W (4 * N * (4 * N)) = Y at e
        have e1 : σ (ex ((p + q) ⬝ᵥ s *ᵥ (p + q) / 2)) * σ (ex ((p - q) ⬝ᵥ s *ᵥ (p - q) / 2)) =
            σ (ex (p ⬝ᵥ s *ᵥ p / 2)) ^ 2 * σ (ex (q ⬝ᵥ s *ᵥ q / 2)) ^ 2 := by
          simp only [sq, ← map_mul, ← exp_addition_formula, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
            dotProduct_sub]
          congr 2; ring
        have e2 : ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (Y *ᵥ (p + q)) (W L₀ *ᵥ (p + q)) / 2) * ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (Y *ᵥ (p - q)) (W L₀ *ᵥ (p - q)) / 2) =
            ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (Y *ᵥ p) (W L₀ *ᵥ p) / 2) ^ 2 * ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (Y *ᵥ q) (W L₀ *ᵥ q) / 2) ^ 2 := by
          simp only [sq, ← exp_addition_formula, alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
            dotProduct_sub]
          congr 1; ring
        rw [div_mul_div_comm, e1, mul_mul_mul_comm, e2] at e
        have := s0 (p ⬝ᵥ s *ᵥ p / 2)
        have := s0 (q ⬝ᵥ s *ᵥ q / 2)
        have := complex_exp_ne_zero_torus_fourier_theta_series (-(alternating_bilinear_form_siegel_parabolic_covering Ω (Y *ᵥ p) (W L₀ *ᵥ p) / 2))
        have := complex_exp_ne_zero_torus_fourier_theta_series (-(alternating_bilinear_form_siegel_parabolic_covering Ω (Y *ᵥ q) (W L₀ *ᵥ q) / 2))
        field_simp at e
        linear_combination e
    refine ⟨(2 * N ^ 2 : ℂ) • a, as.smul _, fun _ N' K' c d f' m ⟨n, hn⟩ g' => ?_⟩
    have e : ((4 * N : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat ((4 : ℤ) • n) = m := by
      rw [int_vec_to_complex_smul, hn, smul_smul, smul_smul]; convert one_smul ℂ m; push_cast; field_simp
    have p := hf ((4 : ℤ) • n)
    rw [e, ha, hn] at p
    convert wirtinger_coefficients h4 (by positivity) c d dvd_rfl f' (e ▸ hz _) g' p using 2
    simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  choose A As hA using pullback_positivity_and_local_frame_existence
  have A1 : ∀ K K', 0 < K' → K ∣ K' → ∀ i j, ∃ z : ℤ, A K i j - A K' i j = K * z := fun K K' h hd i j => by
    have hK := Nat.pos_of_dvd_of_pos hd h
    obtain ⟨z, hz⟩ := symmetric_entry_divisibility (S := A K - A K') hK (fun m hm => by
      have := (matrix_auxiliary_linear_relation_existence (has_rational_scaling.threshold_count ⟨K, hK, hm⟩) (hA K hK K _ hK (by positivity) dvd_rfl m hm hm)
        (hA K' h K _ hK (by positivity) dvd_rfl m (divisor_scalar_preserves_lattice hd hm) hm)).2
      refine mul_right_cancel₀ (complex_exp_ne_zero_torus_fourier_theta_series (m ⬝ᵥ A K' *ᵥ m / 2)) ?_
      rw [← exp_addition_formula, one_mul, ← this, sub_mulVec, dotProduct_sub]; congr 1; ring) i j
    simp only [Matrix.sub_apply, (As K).apply i j, (As K').apply i j] at hz
    exact ⟨z, by linear_combination hz / 2⟩
  have A2 : ∀ K i j, ∃ z : ℤ, 0 < K → A L₀ i j - A K i j = z := fun K i j => by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    obtain ⟨a, ha⟩ := A1 K (K * L₀) (by positivity) (Dvd.intro _ rfl) i j
    obtain ⟨b, hb⟩ := A1 L₀ (K * L₀) (by positivity) (Dvd.intro_left _ rfl) i j
    exact ⟨L₀ * b - K * a, fun _ => by push_cast; linear_combination hb - ha⟩
  choose T hT using A2
  have schwarz_form_and_metric_smoothness : X L₀ = 0 := by
    ext i j; simpa [lifting_with_ring_hom, -zsmul_eq_mul] using congrFun (congrFun (sub_eq_self.1 (hX L₀ hL).symm) i) j
  refine ⟨W L₀, A L₀, fun K => (2 : ℤ) • X K, fun K => Matrix.of (T K) - (2 : ℤ) • ((X K)ᵀ * Ω * X K), special_element_condition_special_element_closure_congruence _, As _,
    by simp [schwarz_form_and_metric_smoothness], ?_, fun N N' h hd => ?_, fun N hN => ?_, fun N K hK hd m hm => ?_⟩
  · ext i j; have := hT L₀ i j hL; simpa [schwarz_form_and_metric_smoothness] using this.symm
  · have hN := Nat.pos_of_dvd_of_pos hd h
    obtain ⟨Δ, e⟩ := ax_schining_main N N' h hd
    have e1 : X N' = X N + (N : ℤ) • Δ := by
      ext i j
      have := congrFun (congrFun e i) j
      rw [hX N hN, hX N' h] at this
      simp only [lifting_with_ring_hom, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
      refine Int.cast_injective (α := ℂ) ?_
      push_cast at this ⊢; linear_combination this / 2
    refine ⟨fun i j => ⟨-2 * Δ i j, by simp [e1, -zsmul_eq_mul]; ring⟩, fun i j => ?_⟩
    obtain ⟨z, hz⟩ := A1 N N' h hd i j
    have e2 : T N i j - T N' i j = N * -z := Int.cast_injective (α := ℂ) (by
      push_cast; linear_combination hT N' i j h - hT N i j hN - hz)
    refine ⟨-z + 2 * (Δᵀ * Ω * X N + (X N)ᵀ * Ω * Δ + (N : ℤ) • (Δᵀ * Ω * Δ)) i j, ?_⟩
    simp only [e1, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
    linear_combination e2
  · have e1 : (Matrix.of (T N))ᵀ = Matrix.of (T N) := by
      ext i j
      exact Int.cast_injective (α := ℂ) ((hT N j i hN).symm.trans (by rw [(As _).apply i j, (As N).apply i j]; exact hT N i j hN))
    simp only [transpose_sub, e1, transpose_smul, transpose_mul, transpose_transpose, D'.form.ad_L_anticommutes_with, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    module
  · have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    have d : N * N ∣ K := Dvd.dvd.trans ⟨2, by ring⟩ hd
    have p := (hA K hK N K hN hK d m (divisor_scalar_preserves_lattice ((Dvd.intro _ rfl).trans d) hm) hm).divisibility_lift_from_elements S.h D' (by omega)
      (Dvd.intro_left 2 rfl)
    have e : A L₀ - lifting_with_ring_hom (Matrix.of (T K) - (2 : ℤ) • ((X K)ᵀ * Ω * X K)) = A K + (2 : ℂ) • lifting_with_ring_hom ((X K)ᵀ * Ω * X K) := by
      ext i j
      simp only [lifting_with_ring_hom, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, of_apply]
      push_cast; linear_combination hT K i j hK
    rw [mul_assoc, ← exp_addition_formula, hX K hK] at p
    convert p using 4
    rw [e, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, isotropic_form_vanishing D'.form, sub_mulVec, alternating_bilinear_form_siegel_parabolic_covering, alternating_bilinear_form_siegel_parabolic_covering, sub_dotProduct,
      ← alternating_bilinear_form_siegel_parabolic_covering, ← alternating_bilinear_form_siegel_parabolic_covering, D'.form.self]
    simp only [smul_zero]; ring

end matrix_quadratic_form_bounds.torus_fourier_theta_series
