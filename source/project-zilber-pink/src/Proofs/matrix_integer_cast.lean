import Proofs.torus_theta_kernel
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def theta_function_properties_trace_identities_and_valuation_bounds {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∃ Z, X K = (N : ℂ) • lifting_with_ring_hom Z
def shift_le_out {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop := ∃ D : ℕ, 0 < D ∧ ∀ K, ∃ Z, (D : ℂ) • X K = lifting_with_ring_hom Z
section
variable {a b c : Type} {X X' : ℕ → Matrix a b ℂ} {Y : ℕ → Matrix b c ℂ}
theorem cast_matrix_add (A B : Matrix a b ℤ) : lifting_with_ring_hom (A + B) = lifting_with_ring_hom A + lifting_with_ring_hom B := by ext; simp [lifting_with_ring_hom]
theorem cast_matrix_sub (A B : Matrix a b ℤ) : lifting_with_ring_hom (A - B) = lifting_with_ring_hom A - lifting_with_ring_hom B := by ext; simp [lifting_with_ring_hom]
theorem cast_matrix_neg (A : Matrix a b ℤ) : lifting_with_ring_hom (-A) = -lifting_with_ring_hom A := by ext; simp [lifting_with_ring_hom]
theorem cast_matrix_smul (n : ℤ) (A : Matrix a b ℤ) : lifting_with_ring_hom (n • A) = (n : ℂ) • lifting_with_ring_hom A := by ext; simp [lifting_with_ring_hom, -zsmul_eq_mul]
theorem map_mul_int_to_complex [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : lifting_with_ring_hom (A * B) = lifting_with_ring_hom A * lifting_with_ring_hom B := by ext; simp [lifting_with_ring_hom, mul_apply]
theorem map_transpose_int_to_complex (A : Matrix a b ℤ) : lifting_with_ring_hom Aᵀ = (lifting_with_ring_hom A)ᵀ := rfl
theorem theta_function_properties_trace_identities_and_valuation_bounds.congr (h : theta_function_properties_trace_identities_and_valuation_bounds X) (e : ∀ K, 0 < K → X' K = X K) : theta_function_properties_trace_identities_and_valuation_bounds X' := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN; ⟨K₀, h0, fun K p q => e K p ▸ h K p q⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.add (h : theta_function_properties_trace_identities_and_valuation_bounds X) (h' : theta_function_properties_trace_identities_and_valuation_bounds X') : theta_function_properties_trace_identities_and_valuation_bounds fun K => X K + X' K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h N hN
  obtain ⟨K₁, h1, h'⟩ := h' N hN
  refine ⟨K₀ * K₁, by positivity, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p ((Dvd.intro _ rfl).trans q)
  obtain ⟨Z', e'⟩ := h' K p ((Dvd.intro_left _ rfl).trans q)
  exact ⟨Z + Z', by rw [cast_matrix_add, smul_add, ← e, ← e']⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.neg_2 (h : theta_function_properties_trace_identities_and_valuation_bounds X) : theta_function_properties_trace_identities_and_valuation_bounds fun K => -X K := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨-Z, by rw [cast_matrix_neg, smul_neg, ← e]⟩⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.sub_2 (h : theta_function_properties_trace_identities_and_valuation_bounds X) (h' : theta_function_properties_trace_identities_and_valuation_bounds X') : theta_function_properties_trace_identities_and_valuation_bounds fun K => X K - X' K := (h.add h'.neg_2).congr fun _ _ => sub_eq_add_neg _ _
theorem theta_function_properties_trace_identities_and_valuation_bounds.submatrix_2 {a' b' : Type} (h : theta_function_properties_trace_identities_and_valuation_bounds X) (f : a' → b' → a) (f' : a' → b' → b) :
    theta_function_properties_trace_identities_and_valuation_bounds fun K => Matrix.of fun i j => X K (f i j) (f' i j) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by simp only [e]; rfl⟩⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.T (h : theta_function_properties_trace_identities_and_valuation_bounds X) : theta_function_properties_trace_identities_and_valuation_bounds fun K => (X K)ᵀ := h.submatrix_2 (fun _ j => j) fun i _ => i
theorem theta_function_properties_trace_identities_and_valuation_bounds.bounded_div_instance (h : theta_function_properties_trace_identities_and_valuation_bounds X) {D : ℕ} (hD : 0 < D) : theta_function_properties_trace_identities_and_valuation_bounds fun K => (D : ℂ)⁻¹ • X K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h (D * N) (by positivity)
  refine ⟨K₀, h0, fun K p q => (h K p q).imp fun Z e => ?_⟩
  beta_reduce
  rw [e, Nat.cast_mul, mul_smul, inv_smul_smul₀ (by exact_mod_cast hD.ne')]
theorem theta_function_properties_trace_identities_and_valuation_bounds.mul [Fintype b] (h : theta_function_properties_trace_identities_and_valuation_bounds X) (h' : shift_le_out Y) : theta_function_properties_trace_identities_and_valuation_bounds fun K => X K * Y K := fun N hN => by
  obtain ⟨D, hD, h'⟩ := h'
  obtain ⟨K₀, h0, h⟩ := h (N * D) (by positivity)
  refine ⟨K₀, h0, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p q
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [e, map_mul_int_to_complex, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, mul_smul]⟩
theorem shift_le_out.submatrix_2 {a' b' : Type} (h : shift_le_out X) (f : a' → b' → a) (f' : a' → b' → b) :
    shift_le_out fun K => Matrix.of fun i j => X K (f i j) (f' i j) :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by
    ext i j; exact congrFun (congrFun e _) _⟩⟩
theorem shift_le_out.T (h : shift_le_out X) : shift_le_out fun K => (X K)ᵀ := h.submatrix_2 (fun _ j => j) fun i _ => i
theorem shift_le_out.pred_mul_right [Fintype b] (h : shift_le_out X) (h' : theta_function_properties_trace_identities_and_valuation_bounds Y) : theta_function_properties_trace_identities_and_valuation_bounds fun K => X K * Y K :=
  (h'.T.mul h.T).T.congr fun K _ => by simp
theorem pred2_of_int_matrix_seq (Z : ℕ → Matrix a b ℤ) : shift_le_out fun K => lifting_with_ring_hom (Z K) := ⟨1, one_pos, fun K => ⟨Z K, by simp⟩⟩
theorem shift_le_out.add (h : shift_le_out X) (h' : shift_le_out X') : shift_le_out fun K => X K + X' K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨(D' : ℤ) • Z + (D : ℤ) • Z', by rw [cast_matrix_add, cast_matrix_smul, cast_matrix_smul, ← e, ← e']; push_cast; module⟩
theorem shift_le_out.pred2_smul_int (h : shift_le_out X) (k : ℕ → ℤ) : shift_le_out fun K => (k K : ℂ) • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨k K • Z, by rw [cast_matrix_smul, ← e, smul_comm]⟩⟩
theorem shift_le_out.neg_2 (h : shift_le_out X) : shift_le_out fun K => -X K := by simpa using h.pred2_smul_int fun _ => -1
theorem shift_le_out.sub_2 (h : shift_le_out X) (h' : shift_le_out X') : shift_le_out fun K => X K - X' K := by simpa only [sub_eq_add_neg] using h.add h'.neg_2
theorem shift_le_out.bounded_div_instance (h : shift_le_out X) {E : ℕ} (hE : 0 < E) : shift_le_out fun K => (E : ℂ)⁻¹ • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D * E, by positivity, fun K => (h K).imp fun Z e => by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (by exact_mod_cast hE.ne'), e]⟩
theorem shift_le_out.mul [Fintype b] (h : shift_le_out X) (h' : shift_le_out Y) : shift_le_out fun K => X K * Y K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [map_mul_int_to_complex, ← e, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, smul_smul, mul_comm]⟩
theorem constant_matrix_bounded {A : Matrix a b ℂ} (h : theta_function_properties_trace_identities_and_valuation_bounds fun K => A - X K) (h' : shift_le_out X) : shift_le_out fun _ => A := by
  obtain ⟨K, h0, h⟩ := h 1 one_pos
  obtain ⟨Z, e⟩ := h K h0 dvd_rfl
  obtain ⟨D, hD, h⟩ := h'.add (pred2_of_int_matrix_seq fun _ => Z)
  refine ⟨D, hD, fun _ => (h K).imp fun Z' e' => ?_⟩
  rw [← e', show A = X K + lifting_with_ring_hom Z by simpa [sub_eq_iff_eq_add'] using e]
theorem int_matrix_diff_converges {A B : ℕ → Matrix a b ℤ} (h : ∀ K, 0 < K → matrices_congruent_mod_n K (A K) (B K)) : theta_function_properties_trace_identities_and_valuation_bounds fun K => lifting_with_ring_hom (A K) - lifting_with_ring_hom (B K) :=
  fun N hN => ⟨N, hN, fun K p q => by
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun i j => (Int.natCast_dvd_natCast.2 q).trans (h K p i j)
    exact ⟨Matrix.of Z, by beta_reduce; rw [← cast_matrix_sub]; ext i j; simp [lifting_with_ring_hom, one_point_weighted_sum_probabilistic_independence_bounds, -Matrix.sub_apply]⟩⟩
theorem congruence_from_scalar_eq {A B Z : Matrix a b ℤ} {N : ℕ} (h : lifting_with_ring_hom A - lifting_with_ring_hom B = (N : ℂ) • lifting_with_ring_hom Z) : matrices_congruent_mod_n N A B := fun i j =>
  ⟨Z i j, Int.cast_injective (α := ℂ) (by simpa [lifting_with_ring_hom] using congrFun (congrFun h i) j)⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.integrable_zero_2 {A : Matrix a b ℂ} (h : theta_function_properties_trace_identities_and_valuation_bounds fun _ => A) : A = 0 := by
  obtain ⟨K, h0, h1⟩ := h 1 one_pos
  obtain ⟨Z, rfl⟩ := h1 K h0 dvd_rfl
  ext i j
  have : Z i j = 0 := int_div_all_naturals_is_zero fun N hN => by
    obtain ⟨K, h0, h1⟩ := h N hN
    obtain ⟨Z', e⟩ := h1 K h0 dvd_rfl
    exact ⟨Z' i j, Int.cast_injective (α := ℂ) (by simpa [lifting_with_ring_hom] using congrFun (congrFun e i) j)⟩
  simp [lifting_with_ring_hom, this]
end

def asymptotic_quotient (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ tiling_type : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop :=
  ∀ (N : ℕ) (y p q : ι → ℂ) (a b : ℂ), 0 < N → is_real_vector y → is_real_vector p → is_real_vector q → matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) y p a →
    matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) y q b → ∃ v ∈ three_way_index_sum_type ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω v p))
omit [DecidableEq ρ] in
theorem bilinear_form_identity_torus_fourier_theta_series_3 (p q : Matrix ι ρ ℂ) (m : ρ → ℂ) : m ⬝ᵥ (pᵀ * map_ofReal_formula Ω * q) *ᵥ m = alternating_bilinear_form_siegel_parabolic_covering Ω (p *ᵥ m) (q *ᵥ m) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, alternating_bilinear_form_siegel_parabolic_covering]
theorem main_convergence_result_torus_fourier_theta_series {χ₁ χ₂ chi_fn chi_two : (ι → ℤ) → ℂ} {J₁ J₂ J₁' j_matrix : Matrix ι ι ℝ} {hp_decomp h_witness_97 f_aux h_functional : (ι → ℂ) → ℂ}
    {u₁ sum_problem_instance_parameters : ℕ → Matrix ι ι ℤ} (D₁ : theta_structure_torus_fourier_theta_series Ω χ₁ J₁ hp_decomp) (D₂ : theta_structure_torus_fourier_theta_series Ω χ₂ J₂ h_witness_97) (D₁' : theta_structure_torus_fourier_theta_series Ω chi_fn J₁' f_aux)
    (D₂' : theta_structure_torus_fourier_theta_series Ω chi_two j_matrix h_functional) (h₁ : spectral_data_structure_torus_fourier_theta_series Ω σ hp_decomp f_aux u₁) (h₂ : spectral_data_structure_torus_fourier_theta_series Ω σ h_witness_97 h_functional sum_problem_instance_parameters) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ hp_decomp f_aux u₁ κ₁) (v₂ : Val σ h_witness_97 h_functional sum_problem_instance_parameters κ₂) (relation_B_unique : asymptotic_quotient Ω σ h_witness_97 h_functional sum_problem_instance_parameters) {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (left_kernel_of_one_minus_eps : over_morphism_component_properties A * J₁ = J₂ * over_morphism_component_properties A) (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → congruent_mod_n N (sum_problem_instance_parameters N * A) (A' * u₁ N)) {v v' w w' b : Matrix ι ρ ℂ} {s s' t t' c : Matrix ρ ρ ℂ}
    {γ β : Matrix ι ι ℂ} (hγ : γ = (D : ℂ)⁻¹ • map_ofReal_formula A) (hβ : β = (D : ℂ)⁻¹ • map_ofReal_formula A') (h_lower_bound_5 : matrix_is_real v') (h_bounded_support : matrix_is_real w) (scaled_matrix_entry : matrix_is_real w')
    (hb : shift_le_out fun _ => b) (hc : shift_le_out fun _ => c) (hw : w = γ * v + b)
    (ht : ∀ m, m ⬝ᵥ t *ᵥ m = m ⬝ᵥ (s + c - bᵀ * map_ofReal_formula Ω * (γ * v)) *ᵥ m) {k : ℕ → ℤ}
    (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) {B B' : ℕ → Matrix ι ρ ℤ} {C C' : ℕ → Matrix ρ ρ ℤ}
    (l₁ : approximation_condition_torus_fourier_theta_series Ω σ hp_decomp f_aux u₁ κ₁ v v' s s' B C) (l₂ : approximation_condition_torus_fourier_theta_series Ω σ h_witness_97 h_functional sum_problem_instance_parameters κ₂ w w' t t' B' C') {Δ : ℕ → Matrix ρ ρ ℂ}
    (hΔ : ∀ K, Δ K = t' - s' + (w' - β * v')ᵀ * map_ofReal_formula Ω * (β * (v' - lifting_with_ring_hom (B K))) + lifting_with_ring_hom (C K) +
      (lifting_with_ring_hom (B' K))ᵀ * map_ofReal_formula Ω * (map_ofReal_formula (sum_problem_instance_parameters K) * b) - (k K : ℂ) • c - lifting_with_ring_hom (C' K)) :
    (theta_function_properties_trace_identities_and_valuation_bounds fun K => w' - β * v' - (lifting_with_ring_hom (B' K) + map_ofReal_formula (sum_problem_instance_parameters K) * b - β * lifting_with_ring_hom (B K))) ∧ theta_function_properties_trace_identities_and_valuation_bounds fun K => Δ K + (Δ K)ᵀ := by
  obtain ⟨N₀, h0, H⟩ := transfer_multiplicative_relation D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ hD hA left_kernel_of_one_minus_eps hB link
  obtain ⟨d, hd, hb⟩ := hb
  obtain ⟨d', hd', hc⟩ := hc
  obtain ⟨b₀, hb⟩ := hb 0
  obtain ⟨c₀, hc⟩ := hc 0
  have F := D₁.form
  have sβ := scaled_matrix_preserves_complex_bilinear_form hD hB
  rw [← hβ] at sβ
  have rβ : matrix_is_real β := fun i j => by simp [hβ, int_matrix_to_complex_entry]
  have main : ∀ N K : ℕ, 0 < N → 0 < K → 2 * (2 * (N * (d * d')) * N₀) ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ three_way_index_sum_type ρ →
      (∃ l ∈ three_way_index_sum_type ι, (w' - β * v' - (lifting_with_ring_hom (B' K) + map_ofReal_formula (sum_problem_instance_parameters K) * b - β * lifting_with_ring_hom (B K))) *ᵥ m = (N : ℂ) • l) ∧
        ex (m ⬝ᵥ Δ K *ᵥ m / 2) = 1 := fun N K hN hK h_forall_k_j m hm => by
    have z : ∀ {a : Type} (x : Matrix a ρ ℂ) (x₀) (e e' : ℕ), (e : ℂ) • x = lifting_with_ring_hom x₀ →
        ((N * (e * e') : ℕ) : ℂ) • x *ᵥ m ∈ three_way_index_sum_type a := fun x x₀ e e' h => by
      have := nat_scalar_preserves_lattice e' (scalar_mul_preserves_lattice_membership x₀ hm)
      rw [← h, smul_mulVec, smul_smul, smul_smul] at this
      convert this using 2; push_cast; ring
    have map_to_V := z b b₀ d d' hb
    have zc := z c c₀ d' d hc
    rw [mul_comm d'] at zc
    have hM : 0 < N * (d * d') := by positivity
    have diagonal_twist : N ∣ N * (d * d') := Dvd.intro _ rfl
    generalize N * (d * d') = M at *
    replace hm := divisor_scalar_preserves_lattice diagonal_twist hm
    have d2 : 2 * (2 * M) ^ 2 ∣ K := (divisibility_double_square (Dvd.intro _ rfl)).trans h_forall_k_j
    have d1 : M ∣ 2 * M := Dvd.intro_left _ rfl
    have multiplicative_theta_operator_algebra := has_rational_scaling.threshold_count ⟨M, hM, hm⟩
    have p1 := (H (2 * M) _ _ _ (by omega) (l₁ _ K hK h_forall_k_j m (divisor_scalar_preserves_lattice (d1.mul_right _) hm))).transpose_2 h₂ F (by omega)
      (divisor_scalar_preserves_lattice d1 map_to_V)
    obtain ⟨ν, hν, f_def⟩ := (h₂.galois_equivariant_pair_implies_approx_sequence _ _ hK d2).congruent_mod_implies_quadratic_form_approx_2N (divisibility_double_square d1) map_to_V
    have twist_unit := scalar_matrix_commute_lattice (sum_problem_instance_parameters (2 * (2 * M) ^ 2)) map_to_V
    rw [← smul_mulVec, ← smul_mulVec, ← hγ, ← hβ, mulVec_mulVec m γ, ← add_mulVec, ← hw] at p1
    obtain ⟨l, hl, e1, e2⟩ := relation_B_unique M _ _ _ _ _ hM (h_bounded_support.fin_enum_to_poly_ring multiplicative_theta_operator_algebra) ((rβ.fin_enum_to_poly_ring ((h_lower_bound_5.sub_2 (integer_matrix_is_integral_torus_fourier_theta_series _)).fin_enum_to_poly_ring multiplicative_theta_operator_algebra)).add (has_rational_scaling.threshold_count ⟨M, hM, twist_unit⟩))
      ((scaled_matrix_entry.sub_2 (integer_matrix_is_integral_torus_fourier_theta_series _)).fin_enum_to_poly_ring multiplicative_theta_operator_algebra) p1 (l₂ _ K hK d2 m (divisor_scalar_preserves_lattice d1 hm))
    have mapped_submodule_le_z0 := scalar_mul_preserves_lattice_membership (B' K) hm
    obtain ⟨n₁, h1⟩ := sesquilinear_form_integer_valued Ω hl mapped_submodule_le_z0
    obtain ⟨n₂, h2⟩ := sesquilinear_form_integer_valued Ω hl twist_unit
    obtain ⟨n₃, h3⟩ := sesquilinear_form_integer_valued Ω hν mapped_submodule_le_z0
    have s1 : σ (ex (m ⬝ᵥ t *ᵥ m / 2)) = σ (ex (m ⬝ᵥ s *ᵥ m / 2)) * ex (k K * (m ⬝ᵥ c *ᵥ m) / 2) *
        σ (ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (b *ᵥ m) ((γ * v) *ᵥ m) / 2)) := by
      rw [← sigma_exponent_inner_product hK ((divisibility_double_square d1).trans d2) (hk K hK) hm zc, ← map_mul, ← map_mul, ← exp_addition_formula, ← exp_addition_formula, ht, sub_mulVec,
        add_mulVec, dotProduct_sub, dotProduct_add, bilinear_form_identity_torus_fourier_theta_series_3]
      congr 2; ring
    have alg : ∀ {E E' G H I a a' : ℂ}, a ≠ 0 → a' ≠ 0 →
        κ₂ * ex E / (a * ex I * a') = κ₁ * ex E' / a * κ₂ / κ₁ * ex G / a' * ex H → ex E = ex (E' + G + H + I) :=
      fun {E E' G H I a a'} p q h => by
        have := complex_exp_ne_zero_torus_fourier_theta_series I
        have := v₁.1
        have := v₂.1
        simp only [exp_addition_formula]; field_simp at h; linear_combination h
    rw [s1] at e2
    obtain ⟨n, hn⟩ := ex_eq_ad_exp (alg ((map_ne_zero σ).2 (complex_exp_ne_zero_torus_fourier_theta_series _)) ((map_ne_zero σ).2 (complex_exp_ne_zero_torus_fourier_theta_series _)) e2)
    have one_le_I_one : alternating_bilinear_form_siegel_parabolic_covering Ω (lifting_with_ring_hom (B K) *ᵥ m) (v' *ᵥ m) = alternating_bilinear_form_siegel_parabolic_covering Ω (β *ᵥ lifting_with_ring_hom (B K) *ᵥ m) (β *ᵥ v' *ᵥ m) := by rw [sesquilinear_form_matrix_transform, sβ, alternating_bilinear_form_siegel_parabolic_covering]
    rw [one_le_I_one] at hn
    simp only [hΔ, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, bilinear_form_identity_torus_fourier_theta_series_3] at hn e1 ⊢
    simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub] at hn e1 ⊢
    rw [sub_eq_iff_eq_add.1 e1] at hn ⊢
    rw [f_def] at hn h2 ⊢
    generalize β *ᵥ v' *ᵥ m = V at *
    generalize β *ᵥ lifting_with_ring_hom (B K) *ᵥ m = X at *
    generalize lifting_with_ring_hom (B' K) *ᵥ m = Y at *
    generalize map_ofReal_formula (sum_problem_instance_parameters K) *ᵥ b *ᵥ m = Z at *
    obtain ⟨e, rfl⟩ := diagonal_twist
    refine ⟨⟨_, nat_scalar_preserves_lattice (2 * e) (add_mem hl hν), by push_cast; module⟩, (ex_periodic_mod_two (n + n₁ - n₂ + n₃) ?_).trans complex_exponential_at_zero_equals_one⟩
    have c1 := F.special_perm_commutes_with_product Y l
    have c2 := F.special_perm_commutes_with_product Y ν
    have abs_le_one_cases := F.self Y
    have main_result_step_three := F.self X
    simp only [alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn h1 h2 h3 c1 c2 abs_le_one_cases main_result_step_three ⊢
    push_cast at hn h1 h2 h3 ⊢
    linear_combination hn + h1 - h2 + h3 - N * e * c1 - N * e * c2 - abs_le_one_cases / 2 + main_result_step_three / 2
  refine ⟨fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩,
    fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩⟩
  · choose l hl e using fun j => (main N K hN hK hd _ (nat_scalar_preserves_lattice N (integer_vector_in_lattice (Pi.single j 1)))).1
    choose z hz using hl
    refine ⟨(Matrix.of z)ᵀ, ?_⟩
    ext i j
    have := congrFun (e j) i
    rw [← hz] at this
    simpa [mulVec, dotProduct, int_vec_to_complex_entry, Pi.single_apply, lifting_with_ring_hom] using this
  · choose z hz using symmetric_entry_divisibility hN fun m hm => (main N K hN hK hd m hm).2
    exact ⟨(2 : ℤ) • Matrix.of z, by ext i j; simp [lifting_with_ring_hom, hz, -zsmul_eq_mul]; ring⟩

def ad_cubed_eq_ad (Ω : Matrix ι ι ℤ) (γ : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ) : block_matrix_type ι ρ ℂ :=
  general_block_matrix γ b (-(bᵀ * map_ofReal_formula Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * map_ofReal_formula Ω * b))
omit [DecidableEq ι] in
theorem affine_transformation_mul {R : Type} [CommRing R] (a a' : Matrix ι ι R) (b b' : Matrix ι ρ R) (q q' : Matrix ρ ι R) (k k' : R)
    (c c' : Matrix ρ ρ R) : general_block_matrix a b q k c * general_block_matrix a' b' q' k' c' =
      general_block_matrix (a * a') (a * b' + b) (q * a' + k • q') (k * k') (q * b' + k • c' + c) := by
  ext (i | i | i) (j | j | j) <;> simp [general_block_matrix, mul_apply, one_apply, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem affine_transformation_continuous {a a' : ℕ → Matrix ι ι ℂ} {b b' : ℕ → Matrix ι ρ ℂ} {q q' : ℕ → Matrix ρ ι ℂ} {k : ℕ → ℂ}
    {c c' : ℕ → Matrix ρ ρ ℂ} (h1 : theta_function_properties_trace_identities_and_valuation_bounds fun K => a K - a' K) (h2 : theta_function_properties_trace_identities_and_valuation_bounds fun K => b K - b' K) (h3 : theta_function_properties_trace_identities_and_valuation_bounds fun K => q K - q' K)
    (h4 : theta_function_properties_trace_identities_and_valuation_bounds fun K => c K - c' K) :
    theta_function_properties_trace_identities_and_valuation_bounds fun K => general_block_matrix (a K) (b K) (q K) (k K) (c K) - general_block_matrix (a' K) (b' K) (q' K) (k K) (c' K) := fun N hN => by
  obtain ⟨K₁, p1, h1⟩ := h1 N hN
  obtain ⟨K₂, p2, h2⟩ := h2 N hN
  obtain ⟨K₃, two_pow_le_ack_three, h3⟩ := h3 N hN
  obtain ⟨field_data_2, pow_four_le_two_pow, h4⟩ := h4 N hN
  refine ⟨K₁ * K₂ * (K₃ * field_data_2), by positivity, fun K p d => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K p (((Dvd.intro _ rfl).mul_right _).trans d)
  obtain ⟨Z₂, e2⟩ := h2 K p (((Dvd.intro_left _ rfl).mul_right _).trans d)
  obtain ⟨Z₃, g_inverse_lipschitz⟩ := h3 K p (((Dvd.intro _ rfl).mul_left _).trans d)
  obtain ⟨four_vector_data, eventually_property_c_at_top⟩ := h4 K p (((Dvd.intro_left _ rfl).mul_left _).trans d)
  refine ⟨fromBlocks Z₁ (fromCols 0 Z₂) (fromRows Z₃ 0) (fromBlocks 0 four_vector_data 0 0), ?_⟩
  ext (i | i | i) (j | j | j) <;> first
    | exact congrFun (congrFun e1 i) j | exact congrFun (congrFun e2 i) j | exact congrFun (congrFun g_inverse_lipschitz i) j
    | exact congrFun (congrFun eventually_property_c_at_top i) j | simp [general_block_matrix, lifting_with_ring_hom]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem bounded_affine_transformation {a : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {q : ℕ → Matrix ρ ι ℂ} {c : ℕ → Matrix ρ ρ ℂ}
    (h1 : shift_le_out a) (h2 : shift_le_out b) (h3 : shift_le_out q) (h4 : shift_le_out c) : shift_le_out fun K => general_block_matrix (a K) (b K) (q K) 1 (c K) := by
  obtain ⟨K₁, p1, h1⟩ := h1
  obtain ⟨K₂, p2, h2⟩ := h2
  obtain ⟨K₃, two_pow_le_ack_three, h3⟩ := h3
  obtain ⟨field_data_2, pow_four_le_two_pow, h4⟩ := h4
  refine ⟨K₁ * K₂ * K₃ * field_data_2, by positivity, fun K => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K
  obtain ⟨Z₂, e2⟩ := h2 K
  obtain ⟨Z₃, g_inverse_lipschitz⟩ := h3 K
  obtain ⟨four_vector_data, eventually_property_c_at_top⟩ := h4 K
  simp only [← Matrix.ext_iff, lifting_with_ring_hom, map_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 g_inverse_lipschitz eventually_property_c_at_top
  refine ⟨fromBlocks ((K₂ * K₃ * field_data_2 : ℤ) • Z₁) (fromCols 0 ((K₁ * K₃ * field_data_2 : ℤ) • Z₂)) (fromRows ((K₁ * K₂ * field_data_2 : ℤ) • Z₃) 0)
    (fromBlocks (diagonal fun _ => K₁ * K₂ * K₃ * field_data_2) ((K₁ * K₂ * K₃ : ℤ) • four_vector_data) 0 (diagonal fun _ => K₁ * K₂ * K₃ * field_data_2)), ?_⟩
  ext (i | i | i) (j | j | j) <;> simp [general_block_matrix, lifting_with_ring_hom, -zsmul_eq_mul, ← e1, ← e2, ← g_inverse_lipschitz, ← eventually_property_c_at_top, one_apply, diagonal_apply] <;> ring
theorem inverse_integer_matrix_bounded (Z : ℕ → Matrix ι ι ℤ) : shift_le_out fun K => map_ofReal_formula (Z K) := pred2_of_int_matrix_seq Z
theorem bounded_matrix_product_preserves_boundedness {γ : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {c : ℕ → Matrix ρ ρ ℂ} (h1 : shift_le_out γ) (h2 : shift_le_out b) (h3 : shift_le_out c) :
    shift_le_out fun K => ad_cubed_eq_ad Ω (γ K) (b K) (c K) :=
  bounded_affine_transformation h1 h2 ((h2.T.mul (inverse_integer_matrix_bounded fun _ => Ω)).mul h1).neg_2
    (h3.sub_2 (by simpa using ((h2.T.mul (inverse_integer_matrix_bounded fun _ => Ω)).mul h2).bounded_div_instance two_pos))
theorem symplectic_family_condition.submatrix_2 {Θ tiling_type : (ι → ℂ) → ℂ} {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → block_matrix_type ι ρ ℤ}
    (M : symplectic_family_condition Ω σ Θ tiling_type v v' s s' U) (F : complex_structure_matrix Ω) {k : ℕ → ℤ} (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) :
    (theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (U K) - general_block_matrix (map_ofReal_formula (U K).toBlocks₁₁) (lifting_with_ring_hom (matrix_offdiag_left (U K)))
      (-((lifting_with_ring_hom (matrix_offdiag_left (U K)))ᵀ * map_ofReal_formula Ω * map_ofReal_formula (U K).toBlocks₁₁)) (k K) (lifting_with_ring_hom (matrix_offdiag_right (U K)))) ∧
    (theta_function_properties_trace_identities_and_valuation_bounds fun K => (map_ofReal_formula (U K).toBlocks₁₁)ᵀ * map_ofReal_formula Ω * map_ofReal_formula (U K).toBlocks₁₁ - (k K : ℂ) • map_ofReal_formula Ω) ∧
    theta_function_properties_trace_identities_and_valuation_bounds fun K => lifting_with_ring_hom (matrix_offdiag_right (U K)) - (lifting_with_ring_hom (matrix_offdiag_right (U K)))ᵀ + (lifting_with_ring_hom (matrix_offdiag_left (U K)))ᵀ * map_ofReal_formula Ω * lifting_with_ring_hom (matrix_offdiag_left (U K)) := by
  choose! l a b c d using fun K (hK : 0 < K) => M.product_sum_eval F hK
  have e := fun K hK => exp_rational_eq_implies_zmod_eq hK ((a K hK).symm.trans (hk K hK))
  refine ⟨(int_matrix_diff_converges (B := fun K => projective_three_points Ω _ _ (k K) _) fun K hK => zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 (b K hK)).trans ?_)).congr
    fun K _ => by rw [← symplectic_matrix_reduction_commutes]; rfl, (int_matrix_diff_converges (B := fun K => k K • Ω) fun K hK =>
      zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 (c K hK)).trans ?_)).congr fun K _ => by rw [map_mul_int_to_complex, map_mul_int_to_complex, cast_matrix_smul]; rfl,
    (int_matrix_diff_converges d).congr fun K _ => by rw [cast_matrix_sub, cast_matrix_neg, map_mul_int_to_complex, map_mul_int_to_complex, sub_neg_eq_add]; rfl⟩
  · simp only [projective_three_points, reduce_mod_n_eq_map, block_matrix_map_ring_hom, eq_intCast, e K hK]
  · rw [int_matrix_to_zmod_smul, int_matrix_to_zmod_smul, e K hK]
theorem riccati_equivalence_under_integral_transform {χ₁ χ₂ chi_fn chi_two : (ι → ℤ) → ℂ} {J₁ J₂ J₁' j_matrix : Matrix ι ι ℝ} {hp_decomp h_witness_97 f_aux h_functional : (ι → ℂ) → ℂ}
    (D₁ : theta_structure_torus_fourier_theta_series Ω χ₁ J₁ hp_decomp) (D₂ : theta_structure_torus_fourier_theta_series Ω χ₂ J₂ h_witness_97) (D₁' : theta_structure_torus_fourier_theta_series Ω chi_fn J₁' f_aux) (D₂' : theta_structure_torus_fourier_theta_series Ω chi_two j_matrix h_functional)
    (F₂ : good_pair_conditions_torus_fourier_theta_series Ω h_witness_97) (F₂' : good_pair_conditions_torus_fourier_theta_series Ω h_functional) {v v' w w' b b' : Matrix ι ρ ℂ} {s s' t t' c c' : Matrix ρ ρ ℂ}
    {U₁ U₂ : ℕ → block_matrix_type ι ρ ℤ} (M₁ : symplectic_family_condition Ω σ hp_decomp f_aux v v' s s' U₁) (M₂ : symplectic_family_condition Ω σ h_witness_97 h_functional w w' t t' U₂)
    {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (left_kernel_of_one_minus_eps : over_morphism_component_properties A * J₁ = J₂ * over_morphism_component_properties A)
    (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → congruent_mod_n N ((U₂ N).toBlocks₁₁ * A) (A' * (U₁ N).toBlocks₁₁)) {γ β : Matrix ι ι ℂ}
    (hγ : γ = (D : ℂ)⁻¹ • map_ofReal_formula A) (hβ : β = (D : ℂ)⁻¹ • map_ofReal_formula A') (h_lower_bound_5 : matrix_is_real v') (h_bounded_support : matrix_is_real w) (scaled_matrix_entry : matrix_is_real w')
    (hb : shift_le_out fun _ => b) (hc : shift_le_out fun _ => c) (sc : c.IsSymm) (sc' : c'.IsSymm) (hw : w = γ * v + b)
    (ht : t = s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * map_ofReal_formula Ω * b - bᵀ * map_ofReal_formula Ω * (γ * v)))) (hw' : w' = β * v' + b')
    (ht' : t' = s' + (c' + (2 : ℂ)⁻¹ • ((β * v')ᵀ * map_ofReal_formula Ω * b' - b'ᵀ * map_ofReal_formula Ω * (β * v')))) :
    (shift_le_out fun _ => b') ∧ (shift_le_out fun _ => c') ∧ theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (U₂ K) * ad_cubed_eq_ad Ω γ b c - ad_cubed_eq_ad Ω β b' c' * map_ofReal_formula (U₁ K) := by
  have F := D₁.form
  obtain ⟨κ₁, V₁⟩ := M₁.am.val
  obtain ⟨κ₂, V₂⟩ := M₂.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M₁.homogenize_with_none D₁' V₁
  obtain ⟨v₂, h₂, l₂⟩ := M₂.homogenize_with_none D₂' V₂
  choose! k hk using fun K (hK : 0 < K) => ring_aut_maps_rational_exponent σ hK
  have S : lifting_data_structure_torus_fourier_theta_series Ω σ h_witness_97 h_functional _ κ₂ := ⟨⟨_, _, D₂⟩, ⟨_, _, D₂'⟩, h₂, v₂, F₂, F₂'⟩
  obtain ⟨e₃, h_deficiency_eq⟩ := main_convergence_result_torus_fourier_theta_series D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ (fun N _ _ _ _ _ hN => S.is_lift_unique hN) hD hA left_kernel_of_one_minus_eps hB link hγ hβ h_lower_bound_5 h_bounded_support scaled_matrix_entry
    hb hc hw (fun m => by
      simp only [ht, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, bilinear_form_identity_torus_fourier_theta_series_3,
        smul_eq_mul]
      linear_combination (1 / 2) * F.special_perm_commutes_with_product (b *ᵥ m) ((γ * v) *ᵥ m)) hk l₁ l₂ fun _ => rfl
  obtain ⟨n₁, -, f₁⟩ := M₁.submatrix_2 F hk
  obtain ⟨n₂, e₄, f₂⟩ := M₂.submatrix_2 F hk
  have e₁ : theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (U₂ K).toBlocks₁₁ * γ - β * map_ofReal_formula (U₁ K).toBlocks₁₁ :=
    ((int_matrix_diff_converges link).bounded_div_instance hD).congr fun K _ => by rw [hγ, hβ, map_mul_int_to_complex, map_mul_int_to_complex, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  have block_diag_support : shift_le_out fun _ : ℕ => γ := hγ ▸ (inverse_integer_matrix_bounded fun _ => A).bounded_div_instance hD
  have h_log_level : shift_le_out fun _ : ℕ => β := hβ ▸ (inverse_integer_matrix_bounded fun _ => A').bounded_div_instance hD
  have sβ : ∀ {a : Type} (Z : Matrix ι a ℂ), βᵀ * (map_ofReal_formula Ω * (β * Z)) = map_ofReal_formula Ω * Z := fun Z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hβ, scaled_matrix_preserves_complex_bilinear_form hD hB]
  have hO : (map_ofReal_formula Ω)ᵀ = -map_ofReal_formula Ω := by rw [← int_to_complex_matrix_transpose, F.ad_L_anticommutes_with, map_neg]
  have unit_submodule_one := inverse_integer_matrix_bounded fun _ => Ω
  have bu := inverse_integer_matrix_bounded fun K => (U₁ K).toBlocks₁₁
  have h_shift_le_out := inverse_integer_matrix_bounded fun K => (U₂ K).toBlocks₁₁
  have left_gap_positive_part_langlands_T_sequence_bounds := pred2_of_int_matrix_seq fun K => matrix_offdiag_left (U₁ K)
  have right_gap_positive_part_langlands_T_sequence_bounds := pred2_of_int_matrix_seq fun K => matrix_offdiag_left (U₂ K)
  have embed_left_real := pred2_of_int_matrix_seq fun K => matrix_offdiag_right (U₁ K)
  have factorial_bound_le := pred2_of_int_matrix_seq fun K => matrix_offdiag_right (U₂ K)
  simp only [hw', ht', add_sub_cancel_left] at e₃ h_deficiency_eq
  have conditional_selector := right_gap_positive_part_langlands_T_sequence_bounds.add (h_shift_le_out.mul hb)
  have anticommutator_eq_scalar := constant_matrix_bounded e₃ (conditional_selector.sub_2 (h_log_level.mul left_gap_positive_part_langlands_T_sequence_bounds))
  have h_wp_le_mu := anticommutator_eq_scalar.add (h_log_level.mul left_gap_positive_part_langlands_T_sequence_bounds)
  have h_eval_expand : theta_function_properties_trace_identities_and_valuation_bounds fun K => (-((lifting_with_ring_hom (matrix_offdiag_left (U₂ K)))ᵀ * map_ofReal_formula Ω * map_ofReal_formula (U₂ K).toBlocks₁₁) * b +
      (k K : ℂ) • (c - (2 : ℂ)⁻¹ • (bᵀ * map_ofReal_formula Ω * b)) + lifting_with_ring_hom (matrix_offdiag_right (U₂ K))) -
      (-(b'ᵀ * map_ofReal_formula Ω * β) * lifting_with_ring_hom (matrix_offdiag_left (U₁ K)) + (1 : ℂ) • lifting_with_ring_hom (matrix_offdiag_right (U₁ K)) + (c' - (2 : ℂ)⁻¹ • (b'ᵀ * map_ofReal_formula Ω * b'))) :=
    ((((((h_deficiency_eq.sub_2 ((e₃.T.mul unit_submodule_one).mul h_wp_le_mu)).sub_2 ((conditional_selector.T.mul unit_submodule_one).pred_mul_right e₃)).add f₁).sub_2 f₂).sub_2
      ((hb.T.pred_mul_right e₄).mul hb)).bounded_div_instance two_pos).neg_2.congr fun K _ => by
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_smul, transpose_transpose, hO, sc.eq, sc'.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, sβ, Nat.cast_ofNat]
      module
  have unit_factor_two : ∀ {X : ℕ → Matrix ρ ρ ℂ}, shift_le_out X → shift_le_out fun K => (2 : ℂ)⁻¹ • X K := fun h => by simpa using h.bounded_div_instance two_pos
  have h_ceil_bound_6 : shift_le_out fun _ : ℕ => c' := constant_matrix_bounded (h_eval_expand.neg_2.congr fun K _ => by module)
    (((((((right_gap_positive_part_langlands_T_sequence_bounds.T.mul unit_submodule_one).mul h_shift_le_out).neg_2.mul hb).add ((hc.sub_2 (unit_factor_two ((hb.T.mul unit_submodule_one).mul hb))).pred2_smul_int k)).add factorial_bound_le).sub_2
      ((((anticommutator_eq_scalar.T.mul unit_submodule_one).mul h_log_level).neg_2.mul left_gap_positive_part_langlands_T_sequence_bounds).add embed_left_real)).add (unit_factor_two ((anticommutator_eq_scalar.T.mul unit_submodule_one).mul anticommutator_eq_scalar)))
  refine ⟨anticommutator_eq_scalar, h_ceil_bound_6, (((n₂.mul (bounded_matrix_product_preserves_boundedness block_diag_support hb hc)).sub_2 ((bounded_matrix_product_preserves_boundedness h_log_level anticommutator_eq_scalar h_ceil_bound_6).pred_mul_right n₁)).add (affine_transformation_continuous (k := fun K => k K) e₁
    (e₃.neg_2.congr fun K _ => ?_) ((((((e₃.T.mul unit_submodule_one).mul h_log_level).mul bu).sub_2 ((conditional_selector.T.mul unit_submodule_one).pred_mul_right e₁)).add
      ((hb.T.pred_mul_right e₄).mul block_diag_support)).congr fun K _ => ?_) h_eval_expand)).congr fun K _ => by
      rw [sub_mul, mul_sub, ad_cubed_eq_ad, ad_cubed_eq_ad, affine_transformation_mul, affine_transformation_mul, mul_one, one_mul, sub_sub_sub_comm, sub_add_cancel]⟩
  · module
  · simp only [transpose_add, transpose_sub, transpose_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, sβ]
    module

end matrix_quadratic_form_bounds.torus_fourier_theta_series
