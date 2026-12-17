import Proofs.lattice_number_field_bound
import Proofs.alternating_decomposition
import Proofs.period_matrix_symplectic
import Proofs.polynomial_root_bounds

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Module Height NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

omit [DecidableEq κ] in
theorem star_analytic_gauge_data.bipartition_cardinality (h : star_analytic_gauge_data P j) : Fintype.card κ = Fintype.card (Fin g ⊕ Fin g) := by
  let f : (κ → ℝ) →ₗ[ℝ] Fin g → ℂ := P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealAm.toLinearMap.compLeft κ
  simpa [finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective f h.2).finrank_eq

theorem star_analytic_gauge_data.matrix_integrality_from_intertwining (h : star_analytic_gauge_data P j) {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ}
    (k : P * U.map ((↑) : ℤ → ℂ) = A * P) : U ∈ integer_centralizer_subring j := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P * (j * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) =
      P * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ rfl
  ext a b
  exact congrFun (h.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

omit [DecidableEq κ] in
theorem star_analytic_gauge_data.shifted_n {Ω : Matrix (Fin g) (Fin g) ℂ} {j} (h : star_analytic_gauge_data (extend_omega Ω) j) :
    star_analytic_gauge_data (block_diagonal_matrix_expansion Ω) (blockDiagonal fun _ : Fin 4 => j) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_map _ _ Complex.ofReal_zero]
    change ((blockDiagonal fun _ : Fin 4 => extend_omega Ω) * blockDiagonal fun _ : Fin 4 =>
      j.map ((↑) : ℝ → ℂ)).submatrix finProdFinEquiv.symm id =
        (Complex.I • blockDiagonal fun _ : Fin 4 => extend_omega Ω).submatrix finProdFinEquiv.symm id
    rw [← blockDiagonal_mul, h.1, ← blockDiagonal_smul]
    rfl
  have e (x : (Fin g ⊕ Fin g) × Fin 4 → ℝ) (i k) : (block_diagonal_matrix_expansion Ω *ᵥ fun i => (x i : ℂ)) (finProdFinEquiv (i, k)) =
      (extend_omega Ω *ᵥ fun a => (x (a, k) : ℂ)) i := by
    simp [block_diagonal_matrix_expansion, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, -Fintype.sum_sum_type]
  refine ⟨fun x y q => funext fun ⟨a, k⟩ => congrFun (h.2.1 (a₁ := fun a => x (a, k)) (a₂ := fun a => y (a, k))
    (funext fun i => (e x i k).symm.trans ((congrFun q _).trans (e y i k)))) a, fun z => ?_⟩
  choose x hx using fun k => h.2.2 fun i => z (finProdFinEquiv (i, k))
  refine ⟨fun a => x a.2 a.1, funext fun i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (e _ i k).trans (congrFun (hx k) i)

theorem valid_polarization_structure.existence_of_lattice_decomposition (h : star_analytic_gauge_data P j) (p : valid_polarization_structure j E) :
    ∃ (W N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      periodicity_data P W ∧ N.det ≠ 0 ∧ N * (extend_omega W * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = 1 := by
  obtain ⟨W, N, C, s, d, e, f⟩ := full_factorization_with_polarization h p.alternating p.positive
  have inv : C * (E⁻¹ * (Cᵀ * -J (Fin g) ℤ)) = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.bipartition_cardinality)).1 (by
    rw [Matrix.mul_assoc, f, nonsing_inv_mul _ p.det_is_unit_5])
  have cast (m : κ → ℤ) : (P *ᵥ fun i => (m i : ℂ)) = N *ᵥ extend_omega W *ᵥ fun i => ((C *ᵥ m) i : ℂ) := by
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  refine ⟨W, N, C, _, ⟨s, N, d, fun z => ⟨?_, ?_⟩⟩, d, e, f, inv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_ *ᵥ a, by rw [cast, mulVec_mulVec a, inv, one_mulVec]; rfl⟩
  · rintro ⟨m, q⟩
    exact ⟨C *ᵥ m, (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m))).symm⟩

def height_bound_exponent_matrix_quadratic_forms (g M H : ℕ) : ℕ := ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

theorem linear_dependence_of_periods (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) {n : ℕ} (hn : height_bound_exponent_matrix_quadratic_forms g M H ≤ n) (L : Fin (n + 1) → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] (z : ∀ i, theta_data_structure g M (L i)) (hd : ∀ i, finrank ℚ (L i) ≤ H)
    (hy : ∀ i, mulHeight (z i).y ≤ H) : ∃ a b, a ≠ b ∧ ∃ c : ℂ, evaluate_quadratic_form M (z b).Ω = c • evaluate_quadratic_form M (z a).Ω := by
  classical
  obtain ⟨Z, c, m⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨a, -, b, -, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Fintype.piFinset fun _ => Z)
    (f := fun i (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) => evaluate_quadratic_form M (z i).Ω b.1 / evaluate_quadratic_form M (z i).Ω b.2)
    (by simpa [Nat.lt_succ_iff] using (Nat.pow_le_pow_left c _).trans hn) fun i _ => by
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun b => ?_)
      obtain ⟨κ, infinite_place_coefficient_data, e⟩ := (z i).polarization_condition_dual_rational_subgroup
      obtain ⟨l, a, o, r⟩ := integer_relation_from_height_bound (z i).i (hd i) ((quotient_mul_height_bound (z i).y b.1 b.2).trans (hy i))
      refine m _ l a o ?_
      simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_coefficient_data, Function.comp_apply] using r
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients (z b).symm_implies (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀ 0)
  replace hr : evaluate_quadratic_form M (z b).Ω r ≠ 0 := fun q => hr (by
    rw [theta_shift_identity_matrix_quadratic_forms_2 (z b).symm_implies, sqrt_eight_lambda_eta, zero_add, show relation_data_fast_growing_bounds_algebraic _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine ⟨a, b, ne, evaluate_quadratic_form M (z b).Ω r / evaluate_quadratic_form M (z a).Ω r, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun q (s, r), div_mul_cancel₀ _ hr]

theorem star_analytic_gauge_data.isotropic_implies_rank_bound (h : star_analytic_gauge_data P j) (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (level : bounding_constant_definition g ∣ M) {n : ℕ}
    (hn : height_bound_exponent_matrix_quadratic_forms g M H ≤ n) (k : ∀ W, periodicity_data P W → ∃ (L : galois_stabilizer_spec.field_structure_def) (_ : NumberField L) (z : theta_data_structure g M L),
      z.Ω = W ∧ finrank ℚ L ≤ H ∧ mulHeight z.y ≤ H) : equivalence_under_conjugation_matrix_quadratic_forms j n := fun F p => by
  choose W N C D form det affine_transform map_aeval_2 inv using fun i => (p i).existence_of_lattice_decomposition h
  choose L _ z e hd hy using fun i => k _ (form i)
  obtain ⟨a, b, ne, c, q⟩ := linear_dependence_of_periods M₀ z_sub_x_ne_zero hn (fun i => L i) z hd hy
  obtain ⟨T, U, t, u⟩ := equivalence_of_period_matrices (z b) M₀ level (z a).symm_implies q
  rw [e, e] at t
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨X, cancel⟩ : ∃ X : Matrix κ κ ℤ, C a * X = U * C b :=
    ⟨D a * (U * C b), by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]⟩
  refine ⟨a, b, ne, X, h.matrix_integrality_from_intertwining (A := N a * T * (N b)⁻¹) ?_, ?_⟩
  · conv_lhs => rw [← affine_transform a, Matrix.mul_assoc, Matrix.mul_assoc, ← m, cancel, m, ← Matrix.mul_assoc _ (U.map _), ← t]
    conv_rhs => rw [← affine_transform b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det b).isUnit]
    simp only [Matrix.mul_assoc]
  · rw [← map_aeval_2 a, ← map_aeval_2 b, Matrix.mul_assoc, Matrix.mul_assoc, cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

theorem computable_main_result {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : computable_lattice_number_field_bound) (hM : Computable M) (hC : Computable₂ C)
    (h : height_bound_family M C) (level : ∀ g, bounding_constant_definition g ∣ M g) : computable_lattice_reduction := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (n + M g) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.1 + M x.2)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => le_sum_range_map_matrix_quadratic_forms_2 _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map computability_bounded_lists_params (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_length_computable_function_closure_5 .snd)), fun _ => rfl⟩
  obtain ⟨R, hR, r⟩ : ∃ R : ℕ × ℕ → ℕ, Computable R ∧
      ∀ x, R x = height_bound_exponent_matrix_quadratic_forms x.2 (M x.2) (3 ^ ((B x + 1) * (1 + E x))) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => W (3 ^ ((B x + 1) * (1 + E x))) ^
      (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2))), fun _ => by rw [w, height_bound_exponent_matrix_quadratic_forms]⟩
  refine ⟨fun n => ((List.range (8 * n * 4 + 1)).map fun g => R (n, g)).sum, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A * 4)
  obtain ⟨Ω, f, k⟩ := p n _ M₀ z_sub_x_ne_zero K A σ U t u hK hA good x
  refine ⟨Ω, f, fun j q => q.shifted_n.isotropic_implies_rank_bound M₀ z_sub_x_ne_zero (level _) ((r (n, _)).ge.trans
    (le_sum_range_map_matrix_quadratic_forms_2 (fun g => R (n, g)) (by gcongr))) fun V s => ?_⟩
  obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := k V s
  rw [← e] at deg field_sum_sq_bound
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨L, ‹_›, z, rfl, (deg.trans (by nlinarith)).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_from_log_height ((θ L z).trans ?_)⟩
  push_cast
  gcongr
  exact_mod_cast (b _ _ deg).trans (Nat.le_succ _)

end matrix_quadratic_forms_2
