import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.antisymmetric_bilinear_lattice
import Proofs.integer_valued_lattice_forms
import Proofs.theta_product_identity
import Proofs.eigenvalue_quotient_action

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : pair_of_rational_vectors n → k} {a a' b b' : pair_of_rational_vectors n}

theorem period_lattice_transport {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω c} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} (h : noetherian_condition e Ω c E θ) : quadratic_fourier_condition E θ :=
  ⟨theta_function_axiomatization.independence_descend e.injective (RingHom.id _) (big_o_power.coefficient_nonzero_theta_product_identities h) (by
    simpa only [h.ex, ← h.coefficient_true_branch] using linear_form_preservation h.sg (r := 2) two_ne_zero), big_o_power.theta_product_identity_theta_product_identities h⟩

theorem quadratic_fourier_condition.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k} (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : pair_of_rational_vectors n → R} {c : k} (c₀ : c ≠ 0)
    (h : quadratic_fourier_condition (fun t => f (E t)) fun a => c * f (θ a)) : quadratic_fourier_condition (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨theta_function_axiomatization.independence_descend i φ c₀ h.left_mult_conjugation, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : extended_index_type_sieve_bilinear_intersection_axioms n 2, E (cross_term_matrix (project_to_tail b) (∑ j, a j)) * ∏ i, θ (a i + project_to_tail b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.differentiable_division_holds a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem root_of_unity_from_condition (h : theta_function_axiomatization 2 E θ) (t : ℚ) : ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (integer_valued_sequences.exp_mul_pow_eq h _ t).1, ← antisymmetric_bilinear_lattice.e_two_mul_eq_one_of_mem h t.num, ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem abs_val_of_root_of_unity {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K} (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem theta_decomposition_under_condition (h : theta_function_axiomatization 2 E θ) {m : ℕ} (z : m ≠ 0) (l : m • a ∈ growth_condition_transcendence_degree_bounds_6 n) :
    ∃ (c : extended_index_type_sieve_bilinear_intersection_axioms n m) (t : ℚ), θ a = E t * θ (project_to_tail c) := by
  obtain ⟨c, e⟩ := integer_valued_sequences.exists_representative_decomposition z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (project_to_tail c) a).symm).trans (h.affine_transform _ _ e)⟩

theorem quartic_identity_from_multiplicative (h : quadratic_fourier_condition E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : extended_index_type_sieve_bilinear_intersection_axioms n m → extended_index_type_sieve_bilinear_intersection_axioms n 2 → extended_index_type_sieve_bilinear_intersection_axioms n m) (w : extended_index_type_sieve_bilinear_intersection_axioms n m → extended_index_type_sieve_bilinear_intersection_axioms n 2 → ℚ), ∀ t,
      2 ^ Fintype.card n * θ (project_to_tail t) ^ 4 = ∑ b, E (w t b) * (θ (project_to_tail (s t b)) * θ (project_to_tail b) ^ 3) := by
  choose s w e using fun (x : extended_index_type_sieve_bilinear_intersection_axioms n m) (b : extended_index_type_sieve_bilinear_intersection_axioms n 2) =>
    theta_decomposition_under_condition h.left_mult_conjugation z (a := 2 • project_to_tail x + project_to_tail b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (antisymmetric_bilinear_lattice.smul_representative_mem z x) 2) (integer_valued_sequences.up d (antisymmetric_bilinear_lattice.smul_representative_mem two_ne_zero b)))
  refine ⟨s, fun t b => cross_term_matrix (project_to_tail b) (2 • project_to_tail t) + w t b, fun t => ?_⟩
  have := h.differentiable_division_holds ![2 • project_to_tail t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • project_to_tail t, 0, 0, 0] : Fin 4 → pair_of_rational_vectors n) j = 2 • project_to_tail t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • project_to_tail t = project_to_tail t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.left_mult_conjugation.even,
    show 2 • project_to_tail t - project_to_tail t = project_to_tail t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.left_mult_conjugation.add]
  ring

theorem abs_val_bound_from_quartic {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B] {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem explicit_abs_val_bound {K T : Type} [Field K] [Fintype T] {X : T → K} {a : extended_index_type_sieve_bilinear_intersection_axioms n 2 → K}
    {s : T → extended_index_type_sieve_bilinear_intersection_axioms n 2 → T} {w : T → extended_index_type_sieve_bilinear_intersection_axioms n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨abs_val_bound_from_quartic h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using abs_val_bound_from_quartic (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem exists_nonscalar_multiple_in_lattice_algebraic_lattice_fourier_analysis (a : pair_of_rational_vectors n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ growth_condition_transcendence_degree_bounds_6 n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have theta_nonvanishing_bound : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ growth_condition_transcendence_degree_bounds_6 n := antisymmetric_bilinear_lattice.membership_via_pair_embedding.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 theta_nonvanishing_bound, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem quadratic_fourier_condition.le (h : quadratic_fourier_condition E θ) (v : AbsoluteValue k ℝ) (a : pair_of_rational_vectors n) :
    (∃ b : extended_index_type_sieve_bilinear_intersection_axioms n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v (θ (project_to_tail b))) ∧
      (IsNonarchimedean v → ∃ b : extended_index_type_sieve_bilinear_intersection_axioms n 2, v (2 ^ Fintype.card n * θ a) ≤ v (θ (project_to_tail b))) := by
  obtain ⟨N, z, l⟩ := exists_nonscalar_multiple_in_lattice_algebraic_lattice_fourier_analysis a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := quartic_identity_from_multiplicative h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ := theta_decomposition_under_condition h.left_mult_conjugation z' (integer_valued_sequences.up (dvd_mul_left N 2) l)
  have := explicit_abs_val_bound (X := fun t => θ (project_to_tail t)) (a := fun b => θ (project_to_tail b)) e v
    (fun t b => abs_val_of_root_of_unity v (root_of_unity_from_condition h.left_mult_conjugation _)) c
  rwa [u, mul_left_comm, map_mul, abs_val_of_root_of_unity v (root_of_unity_from_condition h.left_mult_conjugation _), one_mul]

theorem exists_correction_nonvanishing (h : quadratic_fourier_condition E θ) (t : (2 : k) ≠ 0) (c : Fin 4 → pair_of_rational_vectors n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ growth_condition_transcendence_degree_bounds_6 n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.differentiable_division_holds fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨project_to_tail b, antisymmetric_bilinear_lattice.smul_representative_mem two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem quadratic_fourier_condition.card_product_bound_T (h : quadratic_fourier_condition E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r) (z : r ≠ 0)
    (s : bounded_matrix_structure fun b : extended_index_type_sieve_bilinear_intersection_axioms n r => θ (project_to_tail b) ≠ 0) : multiplicative_submultiplicative θ := by
  let P : pair_of_rational_vectors n → Prop := fun a => ∃ b, 2 • b ∈ growth_condition_transcendence_degree_bounds_6 n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have pointwise_subset_of_family_eq : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, C0prime_lower_bound⟩ ⟨y, parameter_y_at_least_one, y2⟩
    obtain ⟨b, box_power, box_scalar_multiple⟩ := exists_correction_nonvanishing h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [C0prime_lower_bound, C0prime_lower_bound, y2, (h.left_mult_conjugation.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem parameter_y_at_least_one x1) box_power
    · convert box_scalar_multiple using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ growth_condition_transcendence_degree_bounds_6 n → ∃ b, 4 • b ∈ growth_condition_transcendence_degree_bounds_6 n ∧ θ (a + b) ≠ 0 := fun a l => by
    obtain ⟨c, e⟩ := integer_valued_sequences.exists_representative_decomposition z (integer_valued_sequences.up d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨project_to_tail c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ pointwise_subset_of_family_eq (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ growth_condition_transcendence_degree_bounds_6 n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have primrec2_pair_fst : ∀ {b}, 4 • b ∈ growth_condition_transcendence_degree_bounds_6 n → P b := fun {b} l => by
    obtain ⟨x, x1, C0prime_lower_bound⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert pointwise_subset_of_family_eq (pointwise_subset_of_family_eq (p0 C0prime_lower_bound) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 C0prime_lower_bound) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, C0prime_lower_bound⟩
    have := exists_correction_nonvanishing h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [C0prime_lower_bound, f2, (h.left_mult_conjugation.even _).trans_ne f2, f2]) 0
    convert pointwise_subset_of_family_eq (primrec2_pair_fst (b := (2 : ℚ)⁻¹ • (x - f)) (by convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end lattice_reindexing_linear_maps.K

end
