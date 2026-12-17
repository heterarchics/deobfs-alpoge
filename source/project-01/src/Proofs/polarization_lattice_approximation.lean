import Proofs.computable_lattice_bounds
import Proofs.matrix_integral_factorization
import Proofs.period_matrix_symplectic
import Proofs.tower_degree_vanishing

namespace matrix_quadratic_forms_2

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem finite_hitting_set_from_pigeonhole {X T : Type} [Nonempty X] (S : Finset T) {R : X → X → Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x, hx⟩)⟩⟩

open ring_automorphism_lifting.K Module Height in
theorem bounded_height_matrix_approximation (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (level : bounding_constant_definition g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ height_bound_exponent_matrix_quadratic_forms g M H ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : theta_data_structure g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * extend_omega z.Ω = extend_omega Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ := finite_hitting_set_from_pigeonhole (Fintype.piFinset fun _ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M => Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => symmetric_positive_definite_imaginary Ω' ∧ ∃ c : ℂ, evaluate_quadratic_form M Ω = c • evaluate_quadratic_form M Ω')
    (code := fun Ω t => symmetric_positive_definite_imaginary Ω ∧ t = fun b => evaluate_quadratic_form M Ω b.1 / evaluate_quadratic_form M Ω b.2) fun Ω Ω' t ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients s (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀ 0)
      replace hb : evaluate_quadratic_form M Ω b ≠ 0 := fun q => hb (by
        rw [theta_shift_identity_matrix_quadratic_forms_2 s, sqrt_eight_lambda_eta, zero_add, show relation_data_fast_growing_bounds_algebraic _ _ = 0 from q, mul_zero, Pi.zero_apply])
      refine ⟨s', evaluate_quadratic_form M Ω b / evaluate_quadratic_form M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [height_bound_exponent_matrix_quadratic_forms] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, infinite_place_coefficient_data, e⟩ := z.polarization_condition_dual_rational_subgroup
    obtain ⟨l, a, o, r⟩ := integer_relation_from_height_bound z.i hd ((quotient_mul_height_bound z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_coefficient_data, Function.comp_apply] using r)
    ⟨z.symm_implies, rfl⟩
  exact ⟨Ω, mem, equivalence_of_period_matrices z M₀ level s q⟩

omit [DecidableEq κ] in
theorem star_analytic_gauge_data.polarization_uniqueness {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : star_analytic_gauge_data P j) (h' : star_analytic_gauge_data P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) : intertwining_matrix j j' U := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

theorem inverse_matrix_commutes {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) : C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def lattice_image_mod_k (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) := Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem equal_image_implies_factorization {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : lattice_image_mod_k k C = lattice_image_mod_k k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def compatible_polarization_data_matrix_quadratic_forms_3 (k : ℕ) (x : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ × Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (frobenius_energy_measure g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ), IsUnit N.det ∧
    star_analytic_gauge_data (N * (extend_omega t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧ D * C = k • 1 ∧
      lattice_image_mod_k k C = t.2

theorem compatible_polarization_data_matrix_quadratic_forms_3.unique_2 (k₀ : k ≠ 0) {x y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ × Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} {t}
    (hx : compatible_polarization_data_matrix_quadratic_forms_3 k x t) (hy : compatible_polarization_data_matrix_quadratic_forms_3 k y t) : ∃ a, IsUnit a ∧ intertwining_matrix x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := equal_image_implies_factorization (inverse_matrix_commutes k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := equal_image_implies_factorization (inverse_matrix_commutes k₀ d) (r'.trans r.symm)
  have a_anticommutes_with_b : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b a_anticommutes_with_b, p.polarization_uniqueness p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem construct_compatible_data {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} {j}
    (d : N.det ≠ 0) (p : star_analytic_gauge_data (N * (extend_omega Ω * C.map ((↑) : ℤ → ℂ))) j) (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * extend_omega Ω = extend_omega Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) : compatible_polarization_data_matrix_quadratic_forms_3 k (j, E) (Ω', lattice_image_mod_k k (U * C)) := by
  have m (X Y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := extend_omega Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (frobenius_energy_measure g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (extend_omega Ω'), ← m, mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module discriminant_bound_number_field galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure generic_point_structure in
theorem lattice_matrix_approximation.descent_to_intermediate_field {K : galois_stabilizer_spec.field_structure_def} [NumberField K] {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {U}
    {t : Fin (galois_stabilizer_spec.dim A) → _} {u : _ →+ galois_stabilizer_spec.valuation_ring_structure A σ} {b n : ℕ} {Ω} (h : lattice_matrix_approximation u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : galois_stabilizer_spec.dim A ≤ b)
    (good : ∀ (w : galois_stabilizer_spec.rule_entry K) (E : galois_stabilizer_spec.padic_data w), n < E.p → galois_stabilizer_spec.ramification_condition_ramification_uniformization A w)
    (x : galois_stabilizer_spec.schematization_data (U := U) t u) : ∃ (L : galois_stabilizer_spec.field_structure_def) (_ : NumberField L) (z : theta_data_structure _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ iterated_bound_fn (b + M + k) := by
  obtain ⟨sym_implies, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := finite_split_primes_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_extension_with_discriminant_bound (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by omega) z_sub_x_ne_zero (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.unit_is_type_fn k₀ r)
    (by omega) k₀ le_add_self fun _ => B.torus_section k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem computable_arithmetic_combination_matrix_quadratic_forms_3 {α : Type} [Primcodable α] {b m f h g : α → ℕ} (hb : Computable b) (hm : Computable m)
    (hf : Computable f) (hh : Computable h) (hg : Computable g) : ∃ Y : α → ℕ, Computable Y ∧
      ∀ x, iterated_bound_fn (b x + m x + f x) + h x + (g x + g x + 1 + m x) = Y x :=
  have := iterated_bound_fn_is_computable
  ⟨fun x => iterated_bound_fn (b x + m x + f x) + h x + (g x + g x + 1 + m x), by fun_prop, fun _ => rfl⟩

theorem bounding_constant_computability : Computable bounding_constant_definition := by
  have h : Computable fun g => tower_degree_bound_matrix_quadratic_forms g 2 := tower_degree_bound_computable.comp .id (.const 2)
  unfold bounding_constant_definition
  exact number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (.const 2) (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (by fun_prop) h))

theorem computable_bound_expression_matrix_quadratic_forms {α : Type} [Primcodable α] {m f h g : α → ℕ} (hm : Computable m) (hf : Computable f)
    (hh : Computable h) (hg : Computable g) : ∃ R : α → ℕ, Computable R ∧
      ∀ x, R x = height_bound_exponent_matrix_quadratic_forms (g x) (m x) (3 ^ h x) * 2 ^ f x ^ (g x + g x) := by
  refine ⟨_, ?_, fun _ => rfl⟩
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H,
      ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum = W H :=
    ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map computability_bounded_lists_params (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_length_computable_function_closure_5 .snd)), fun _ => rfl⟩
  simp only [height_bound_exponent_matrix_quadratic_forms, e]
  fun_prop

theorem growth_condition_preservation_matrix_quadratic_forms {β : ℕ → ℕ} (hβ : Computable β) (l : computable_two_arg_lattice_bound β) : computable_finite_set_bound β := by
  classical
  obtain ⟨H, hH, low⟩ := l
  obtain ⟨Q, hQ, q⟩ := computable_height_bound_matrix_quadratic_forms_3
  obtain ⟨M, hM, M₀, z_sub_x_ne_zero, level⟩ : ∃ M : ℕ → ℕ, Computable M ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, bounding_constant_definition g ∣ M g :=
    ⟨fun g => 8 * bounding_constant_definition g, number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (.const 8) bounding_constant_computability,
      fun g => by unfold bounding_constant_definition; positivity, fun _ => dvd_mul_right _ _, fun _ => dvd_mul_left _ _⟩
  obtain ⟨G, hG, bound⟩ : ∃ G : ℕ × ℕ → ℕ, Computable G ∧ ∀ n k, H n k = G (n, k) := ⟨_, hH, fun _ _ => rfl⟩
  simp only [bound] at low
  obtain ⟨Y, hY, y⟩ := computable_arithmetic_combination_matrix_quadratic_forms_3 (α := (ℕ × ℕ) × ℕ) (b := fun x => β x.1.1) (m := fun x => M x.2)
    (f := fun x => x.1.2.factorial) (h := fun x => G x.1) (g := fun x => x.2) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) .snd
  obtain ⟨R, hR, r⟩ := computable_bound_expression_matrix_quadratic_forms (α := (ℕ × ℕ) × ℕ) (m := fun x => M x.2) (f := fun x => x.1.2.factorial)
    (h := fun x => Q (Y x) + Y x) (g := fun x => x.2) (by fun_prop) (by fun_prop) (by fun_prop) .snd
  obtain ⟨B, hB, sum⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ g ≤ β x.1, R (x, g) ≤ B x :=
    ⟨fun x => ((List.range (β x.1 + 1)).map fun g => R (x, g)).sum, by fun_prop,
      fun x g => le_sum_range_map_matrix_quadratic_forms_2 fun g => R (x, g)⟩
  refine ⟨fun n k => B (n, k), hB, fun n k => ?_⟩
  replace y := fun g => y ((n, k), g)
  dsimp only at y
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose S c m using fun g =>
    bounded_height_matrix_approximation (M₀ g) (z_sub_x_ne_zero g) (level g) (3 ^ (Q (Y ((n, k), g)) + Y ((n, k), g)))
  choose S' c' m' using fun g => finite_hitting_set_from_pigeonhole (S g ×ˢ Finset.univ)
    fun x y t => compatible_polarization_data_matrix_quadratic_forms_3.unique_2 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β n then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum (n, k) g hg))
      rw [Finset.card_product, r]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, affine_transform, f⟩ := full_factorization_with_polarization F.period_complex hE.alternating hE.positive
  obtain ⟨E', h_k_exists_2⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, h_k_exists_2]
  have cast (m : frobenius_energy_measure _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ extend_omega Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← affine_transform, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : lattice_matrix_approximation F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, inverse_matrix_commutes k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((extend_omega Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low n k K A _ _ _ _ hb hg hK good F.schematization_data_2 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.descent_to_intermediate_field k₀ (M₀ (galois_stabilizer_spec.dim A)) (z_sub_x_ne_zero _) hb hg good F.schematization_data_2
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_from_log_height ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.symm_implies
      (small.mono (y _ ▸ le_add_right le_add_self)) (matrix_integral_factorization_condition_holds _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (construct_compatible_data d (affine_transform ▸ F.period_complex) f i t u)

end matrix_quadratic_forms_2
