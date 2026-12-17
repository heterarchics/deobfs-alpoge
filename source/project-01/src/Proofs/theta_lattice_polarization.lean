import Proofs.tau_matrix_decomposition
import Proofs.complex_exp_torus
import Proofs.lie_module_zeta_dependence
import Proofs.linear_map_extension

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.polarization_and_intertwining_lift
open Matrix vanishing_ideal_cone_geometry ring_automorphism_lifting.K generic_point_structure
open matrix_quadratic_form_bounds (fin_g_coproduct is_Galois_equivariant_pair symm_implies)
open galois_stabilizer_arithmetic (algebraic_closure_Q_galois_stabilizer_arithmetic)
variable {h : ℕ}

def co : (fin_g_coproduct h → ℚ) ≃ₗ[ℚ] pair_of_rational_vectors (Fin h) where
  toFun y := (-(y ∘ .inr), y ∘ .inl)
  invFun a := Sum.elim a.2 (-a.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv y := by ext (i | i) <;> simp
  right_inv a := by ext <;> simp
theorem co_decomposition (y : fin_g_coproduct h → ℚ) : co y = (-(y ∘ .inr), y ∘ .inl) := rfl

theorem co_mem_lattice_iff_int {y : fin_g_coproduct h → ℚ} : co y ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) ↔ ∃ m : fin_g_coproduct h → ℤ, y = fun i => (m i : ℚ) := by
  simp only [growth_condition_transcendence_degree_bounds_6, AddSubgroup.mem_prod, co_decomposition, neg_mem_iff, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one, Function.comp]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨m, e⟩ => e ▸ ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩⟩
  choose a ha using a
  choose b hb using b
  exact ⟨Sum.elim b a, by ext (i | i) <;> simp [ha, hb]⟩
theorem co_formula (x y : fin_g_coproduct h → ℚ) : cross_term_matrix (co x) (co y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y) := by
  simp [cross_term_matrix, co_decomposition, J, dotProduct, mulVec, one_apply]
theorem complex_embedding_polarization_and_intertwining_lift (W : matrix_quadratic_form_bounds.valuation_ring_structure h) (y : fin_g_coproduct h → ℚ) : affine_transform W (replace_form (co y)) = matrix_quadratic_form_bounds.tau_matrix W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [affine_transform, replace_form, co_decomposition, matrix_quadratic_form_bounds.tau_matrix, ring_automorphism_lifting.K.cast_to_complex, mulVec, dotProduct, one_apply, add_comm]
theorem ex_double_angle (z : ℂ) : matrix_quadratic_form_bounds.ex z = ring_automorphism_lifting.K.ex (2 * z) := by rw [matrix_quadratic_form_bounds.ex, ring_automorphism_lifting.K.ex]; congr 1; ring
theorem eq_polarization_and_intertwining_lift {W : matrix_quadratic_form_bounds.valuation_ring_structure h} (s : W.IsSymm) (y : fin_g_coproduct h → ℚ) : matrix_quadratic_form_bounds.coefficient_true_branch W y = relation_data_fast_growing_bounds_algebraic W (replace_form (co y)) := by
  rw [matrix_quadratic_form_bounds.coefficient_true_branch, relation_data_fast_growing_bounds_algebraic, root_element, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : ring_automorphism_lifting.K.cast_to_complex (replace_form (co y)).1 = fun j => -(y (.inr j) : ℂ) := by ext; simp [ring_automorphism_lifting.K.cast_to_complex, replace_form, co_decomposition]
  have e₂ : ring_automorphism_lifting.K.cast_to_complex (replace_form (co y)).2 = fun j => (y (.inl j) : ℂ) := by ext; simp [ring_automorphism_lifting.K.cast_to_complex, replace_form, co_decomposition]
  rw [affine_transform, e₁, e₂, ring_automorphism_lifting.K.ex, ring_automorphism_lifting.K.ex, ← Complex.exp_add]
  generalize (fun j => -(y (.inr j) : ℂ)) = a
  generalize (fun j => (y (.inl j) : ℂ)) = b
  change matrix_quadratic_form_bounds.ex (((fun j => (n j : ℂ)) + a) ⬝ᵥ W *ᵥ ((fun j => (n j : ℂ)) + a) / 2 + ((fun j => (n j : ℂ)) + a) ⬝ᵥ b -
    a ⬝ᵥ b / 2) = _
  generalize (fun j => (n j : ℂ)) = l
  have e : a ⬝ᵥ W *ᵥ l = l ⬝ᵥ W *ᵥ a := by rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  rw [matrix_quadratic_form_bounds.ex]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, e]
  ring
theorem mul_toC_eq_negI_smul {W : matrix_quadratic_form_bounds.valuation_ring_structure h} (s : W ∈ symm_implies h) :
    matrix_quadratic_form_bounds.tau_matrix W * (-matrix_quadratic_form_bounds.cast_to_complex W).map Complex.ofReal = Complex.I • matrix_quadratic_form_bounds.tau_matrix W := by
  obtain ⟨-, a, -, -, b⟩ := (matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds h).1 W s
  have c : (matrix_quadratic_form_bounds.cast_to_complex W).map Complex.ofReal * fromRows W (1 : matrix_quadratic_form_bounds.valuation_ring_structure h) = _ := (b _).2 rfl
  have e : matrix_quadratic_form_bounds.tau_matrix W = (fromRows W (1 : matrix_quadratic_form_bounds.valuation_ring_structure h))ᵀ * J (Fin h) ℂ := by
    ext a (b | b) <;> simp [matrix_quadratic_form_bounds.tau_matrix, J, Matrix.mul_apply, one_apply, s.1.apply, eq_comm]
  have d : J (Fin h) ℂ * (-matrix_quadratic_form_bounds.cast_to_complex W).map Complex.ofReal = ((matrix_quadratic_form_bounds.cast_to_complex W).map Complex.ofReal)ᵀ * J (Fin h) ℂ := by
    have := congrArg Complex.ofRealHom.mapMatrix (eq_neg_of_add_eq_zero_left a)
    have j : Complex.ofRealHom.mapMatrix (J (Fin h) ℝ) = J (Fin h) ℂ := by
      ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite Complex.ofReal]
    rw [← Matrix.mul_neg, map_mul, map_mul, j] at this
    exact this.symm
  rw [e, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← transpose_mul, c, transpose_smul, Matrix.smul_mul]

theorem matrix_vec_mul_div_commute {α β : Type} [Fintype β] (u : Matrix α β ℤ) (y : β → ℤ) (N : ℚ) :
    (fun i => ((u *ᵥ y) i : ℚ) / N) = u.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (y i : ℚ) / N := by
  ext i; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem symplectic_pairing_scaling (x y : fin_g_coproduct h → ℤ) (N : ℕ) : -((fun i => (x i : ℚ) / N) ⬝ᵥ J (Fin h) ℚ *ᵥ
    fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)) = 2 * ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := by
  have j : J (Fin h) ℚ = (J (Fin h) ℤ).map Int.cast := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [j, ← matrix_vec_mul_div_commute, mulVec_smul]
  generalize J (Fin h) ℤ *ᵥ y = w
  simp only [dotProduct, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem poly_congruent_mod_uniformizer_implies_divisibility {N : ℕ} (a : 0 < N) {k : ℤ} {u : matrix_quadratic_form_bounds.real_matrix h ℤ} {i l : fin_g_coproduct h}
    (q : matrix_quadratic_form_bounds.ex ((Pi.single i 1 ⬝ᵥ J (Fin h) ℤ *ᵥ Pi.single l 1 : ℤ) * (k / N)) =
      matrix_quadratic_form_bounds.ex (((u *ᵥ Pi.single i 1) ⬝ᵥ J (Fin h) ℤ *ᵥ u *ᵥ Pi.single l 1 : ℤ) * (1 / N))) :
    (N : ℤ) ∣ (uᵀ * J (Fin h) ℤ * u - k • J (Fin h) ℤ) i l := by
  have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.ne'
  obtain ⟨m, hm⟩ := matrix_quadratic_form_bounds.torus_fourier_theta_series.ex_equals_exp_ratio q.symm
  rw [← vecMul_transpose u (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hm
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at hm
  field_simp at hm
  refine ⟨m, ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_iff_eq_add', mul_comm k]
  exact_mod_cast hm
theorem pair_of_fin2 {a : ℚ} (n : a ≠ 0) (m : ℤ) : (2 * a)⁻¹ * a ≠ m := fun this => by
  field_simp at this
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega
theorem scaled_rational_vector_in_lattice {N N' : ℕ} (d : N ∣ N') (n : N' ≠ 0) (y : fin_g_coproduct h → ℤ) : N' • co (fun i => (y i : ℚ) / N) ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) := by
  obtain ⟨k, rfl⟩ := d
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul n)
  rw [← map_nsmul, co_mem_lattice_iff_int]
  exact ⟨k • y, by ext i; simp; field_simp⟩

theorem log_val_sum_bound {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε θ c} {W : matrix_quadratic_form_bounds.valuation_ring_structure h} (ex_mem_degree_sum : noetherian_condition e W c ε θ) {σ : ℂ ≃+* ℂ} {γ : algebraic_closure_Q_galois_stabilizer_arithmetic → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hσ : ∀ x, e (γ x) = σ (e x)) (U : ℕ → pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin h)) (act : ∀ N ≠ 0, group_action_lifting.commutes_with_family ε θ γ N (U N))
    (zmod_cast_compatibility : ∀ N N', N' ≠ 0 → N ∣ N' → ∀ a, N • a ∈ growth_condition_transcendence_degree_bounds_6 _ → U N a - U N' a ∈ growth_condition_transcendence_degree_bounds_6 _) :
    ∃ u, is_Galois_equivariant_pair σ W W u ∧ ∀ N ≠ 0, ∀ y, co ((u N).map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := by
  have key : ∀ N, ∃ u : matrix_quadratic_form_bounds.real_matrix h ℤ, N ≠ 0 → ∀ y, co (u.map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := fun N => by
    by_cases n : N = 0
    · exact ⟨0, fun a => absurd n a⟩
    choose m hm using fun k : fin_g_coproduct h => co_mem_lattice_iff_int.1 (show co (co.symm (U N (co (Pi.single k 1)))) ∈ _ by
      rw [co.apply_symm_apply]
      exact (act N n).1 _ (co_mem_lattice_iff_int.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
    refine ⟨(of m)ᵀ, fun _ y => ?_⟩
    have : (of m)ᵀ.map (Int.cast : ℤ → ℚ) = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ U N ∘ₗ co.toLinearMap) := by
      ext i k
      simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
    rw [this, LinearMap.toMatrix'_mulVec]
    exact co.apply_symm_apply _
  choose u hu using key
  have c0 : c ≠ 0 := (nonvanishing_bilinear_form ex_mem_degree_sum 0).elim fun _ => left_ne_zero_of_mul
  refine ⟨u, ⟨ex_mem_degree_sum.sg, ex_mem_degree_sum.sg, fun N N' a b i k => ?_, fun N a => ?_, σ c / c, div_ne_zero ((map_ne_zero σ).2 c0) c0,
    fun N N' a b y => ?_⟩, hu⟩
  · have n := (Nat.pos_of_dvd_of_pos b a).ne'
    have := zmod_cast_compatibility N N' a.ne' b _ (scaled_rational_vector_in_lattice dvd_rfl n (Pi.single k 1))
    rw [← hu N n, ← hu N' a.ne', ← map_sub, ← matrix_vec_mul_div_commute, ← matrix_vec_mul_div_commute, co_mem_lattice_iff_int] at this
    obtain ⟨m, hm⟩ := this
    have := congrFun hm i
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at this
    have n' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n
    field_simp at this
    exact ⟨m i, by exact_mod_cast this⟩
  · have : NeZero N := ⟨a.ne'⟩
    have pr := matrix_quadratic_form_bounds.matrix_bound_from_data.primitive_root_exp_one_over_n (n := N) a
    obtain ⟨k, -, hk⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (matrix_quadratic_form_bounds.ex (1 / N))) (by rw [← map_pow, pr.pow_eq_one, map_one])
    have hk' : σ (matrix_quadratic_form_bounds.ex (1 / N)) = matrix_quadratic_form_bounds.ex ((k : ℤ) / N) := by
      rw [← hk, ← zpow_natCast, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.exp_integer_power, mul_one_div]
    refine ⟨k, hk', fun i l => ?_⟩
    have q := congrArg e (((act N a.ne').2 _ (scaled_rational_vector_in_lattice dvd_rfl a.ne' (Pi.single i 1))).2 _
      (scaled_rational_vector_in_lattice (N := 1) (one_dvd N) a.ne' (Pi.single l (-2))))
    have v : ∀ x y : fin_g_coproduct h → ℤ, e (ε (cross_term_matrix (co fun i => (x i : ℚ) / N) (co fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)))) =
        matrix_quadratic_form_bounds.ex ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := fun x y => by
      rw [ex_mem_degree_sum.ex, ex_double_angle, co_formula, symplectic_pairing_scaling]
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have s2 : (Pi.single l (-2) : fin_g_coproduct h → ℤ) = (-2 : ℤ) • Pi.single l 1 := by rw [← Pi.single_smul]; simp
    rw [hσ, ← hu N a.ne', ← hu N a.ne', ← matrix_vec_mul_div_commute, ← matrix_vec_mul_div_commute, s2, mulVec_smul, v, v, matrix_quadratic_form_bounds.torus_fourier_theta_series.exp_integer_power, map_zpow₀, hk',
      ← matrix_quadratic_form_bounds.torus_fourier_theta_series.exp_integer_power] at q
    exact poly_congruent_mod_uniformizer_implies_divisibility a q
  · rw [eq_polarization_and_intertwining_lift ex_mem_degree_sum.sg.1, eq_polarization_and_intertwining_lift ex_mem_degree_sum.sg.1, matrix_vec_mul_div_commute, hu N' a.ne', ex_mem_degree_sum.coefficient_true_branch, ex_mem_degree_sum.coefficient_true_branch, map_mul, ← hσ,
      ((act N' a.ne').2 _ (scaled_rational_vector_in_lattice (Dvd.dvd.trans ⟨2 * N, by ring⟩ b) a.ne' y)).1]
    field_simp

end complex_torus_lattice.P.polarization_and_intertwining_lift
