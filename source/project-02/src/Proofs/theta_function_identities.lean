import Mathlib.NumberTheory.Height.MvPolynomial
import Proofs.padic_alg_closed_embedding
import Proofs.theta_function_identities_2
import Proofs.gaussian_product_identity

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : rational_pair_type n → k} {a a' b b' : rational_pair_type n}

theorem roots_of_unity_implies_special_property {e : alg_closure_Q →+* ℂ} {Ω c} {E : ℚ →
    alg_closure_Q} {θ : rational_pair_type n → alg_closure_Q} (h : embedding_compatibility_gaussian_sum_identities e Ω c E θ) :
    theta_function_product_identity E θ :=
  ⟨weil_representation_structure.map_of_injective_2 e.injective (RingHom.id _) (c_nonzero h) (by
    simpa only [h.ex, ← h.coefficient_true_branch] using theta_function_satisfies_condition h.sg (r := 2) two_ne_zero),
      product_identity_r2 h⟩

theorem theta_function_product_identity.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k}
    (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : rational_pair_type n → R} {c : k} (c₀ : c ≠ 0)
    (h : theta_function_product_identity (fun t => f (E t)) fun a => c * f (θ a)) :
      theta_function_product_identity (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨weil_representation_structure.map_of_injective_2 i φ c₀ h.left_mult_conjugation, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : pair_of_fin_functions n 2, E (rational_symplectic_form (scale_lattice_point_rat b) (∑ j, a j)) * ∏ i,
        θ (a i + scale_lattice_point_rat b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.exists_beta_product_norm_inequality a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem root_of_unity_power_theta_function_identities (h : weil_representation_structure 2 E θ) (t : ℚ) :
    ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (exponential_multiplicative_integer_power h _ t).1, ← e_two_mul_int_eq_one_gaussian_sum_identities h t.num,
    ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem absolute_value_roots_of_unity_eq_one {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K}
    (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem theta_decomposition_under_scalar (h : weil_representation_structure 2 E θ) {m : ℕ} (z : m ≠ 0)
    (l : m • a ∈ integer_lattice_subgroup n) :
    ∃ (c : pair_of_fin_functions n m) (t : ℚ), θ a = E t * θ (scale_lattice_point_rat c) := by
  obtain ⟨c, e⟩ := lattice_decomposition_exists z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (scale_lattice_point_rat c) a).symm).trans (h.galois_action_period _ _ e)⟩

theorem quartic_identity_from_special_property (h : theta_function_product_identity E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : pair_of_fin_functions n m → pair_of_fin_functions n 2 → pair_of_fin_functions n m) (w : pair_of_fin_functions n m → pair_of_fin_functions n 2 →
      ℚ), ∀ t,
      2 ^ Fintype.card n * θ (scale_lattice_point_rat t) ^ 4 = ∑ b,
        E (w t b) * (θ (scale_lattice_point_rat (s t b)) * θ (scale_lattice_point_rat b) ^ 3) := by
  choose s w e using fun (x : pair_of_fin_functions n m) (b : pair_of_fin_functions n 2) =>
    theta_decomposition_under_scalar h.left_mult_conjugation z (a := 2 • scale_lattice_point_rat x + scale_lattice_point_rat b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (scalar_mul_mem_sublattice z x) 2)
        (divisibility_preserves_lattice_membership d (scalar_mul_mem_sublattice two_ne_zero b)))
  refine ⟨s, fun t b => rational_symplectic_form (scale_lattice_point_rat b) (2 • scale_lattice_point_rat t) + w t b,
    fun t => ?_⟩
  have := h.exists_beta_product_norm_inequality ![2 • scale_lattice_point_rat t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • scale_lattice_point_rat t, 0, 0, 0] : Fin 4 →
    rational_pair_type n) j = 2 • scale_lattice_point_rat t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • scale_lattice_point_rat t = scale_lattice_point_rat t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.left_mult_conjugation.even,
    show 2 • scale_lattice_point_rat t - scale_lattice_point_rat t = scale_lattice_point_rat t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.left_mult_conjugation.add]
  ring

theorem absolute_value_quartic_bound {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B]
    {X : T → K} {a : B → K}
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

theorem power_of_two_quartic_bound {K T : Type} [Field K] [Fintype T] {X : T →
    K} {a : pair_of_fin_functions n 2 → K}
    {s : T → pair_of_fin_functions n 2 → T} {w : T → pair_of_fin_functions n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨absolute_value_quartic_bound h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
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
  · simpa only [one_mul] using absolute_value_quartic_bound (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem lattice_scalar_multiple (a : rational_pair_type n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ integer_lattice_subgroup n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have valuation_bound_submodule : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ integer_lattice_subgroup n :=
    mem_lattice_iff_mk.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 valuation_bound_submodule, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem theta_function_product_identity.theta_absolute_value_bound (h : theta_function_product_identity E θ) (v : AbsoluteValue k ℝ)
    (a : rational_pair_type n) :
    (∃ b : pair_of_fin_functions n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v
      (θ (scale_lattice_point_rat b))) ∧
      (IsNonarchimedean v → ∃ b : pair_of_fin_functions n 2,
        v (2 ^ Fintype.card n * θ a) ≤ v (θ (scale_lattice_point_rat b))) := by
  obtain ⟨N, z, l⟩ := lattice_scalar_multiple a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := quartic_identity_from_special_property h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ :=
    theta_decomposition_under_scalar h.left_mult_conjugation z' (divisibility_preserves_lattice_membership (dvd_mul_left N 2) l)
  have := power_of_two_quartic_bound (X := fun t => θ (scale_lattice_point_rat t)) (a := fun b =>
    θ (scale_lattice_point_rat b)) e v
    (fun t b => absolute_value_roots_of_unity_eq_one v (root_of_unity_power_theta_function_identities h.left_mult_conjugation _)) c
  rwa [u, mul_left_comm, map_mul,
    absolute_value_roots_of_unity_eq_one v (root_of_unity_power_theta_function_identities h.left_mult_conjugation _), one_mul]

theorem nonvanishing_shift_theta_function_identities (h : theta_function_product_identity E θ) (t : (2 : k) ≠ 0) (c : Fin 4 →
    rational_pair_type n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ integer_lattice_subgroup n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.exists_beta_product_norm_inequality fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i
    (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨scale_lattice_point_rat b, scalar_mul_mem_sublattice two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem theta_function_product_identity.nonvanishing_property_from_r_divisibility (h : theta_function_product_identity E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r)
    (z : r ≠ 0)
    (s : quadradic_density_property fun b : pair_of_fin_functions n r => θ (scale_lattice_point_rat b) ≠ 0) :
      theta_nonvanishing_on_torsion θ := by
  let P : rational_pair_type n → Prop := fun a => ∃ b, 2 • b ∈ integer_lattice_subgroup n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have eval_sum_poly : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, C0prime_lower_bound⟩ ⟨y, parameter_y_at_least_one, y2⟩
    obtain ⟨b, exponential_size_bound, product_le_exponential⟩ :=
      nonvanishing_shift_theta_function_identities h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [C0prime_lower_bound, C0prime_lower_bound, y2, (h.left_mult_conjugation.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem parameter_y_at_least_one x1) exponential_size_bound
    · convert product_le_exponential using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ integer_lattice_subgroup n → ∃ b, 4 • b ∈ integer_lattice_subgroup n ∧ θ (a + b) ≠ 0 :=
    fun a l => by
    obtain ⟨c, e⟩ := lattice_decomposition_exists z (divisibility_preserves_lattice_membership d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨scale_lattice_point_rat c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ eval_sum_poly (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ integer_lattice_subgroup n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have pow_four_le_two_pow : ∀ {b}, 4 • b ∈ integer_lattice_subgroup n → P b := fun {b} l => by
    obtain ⟨x, x1, C0prime_lower_bound⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert eval_sum_poly (eval_sum_poly (p0 C0prime_lower_bound) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 C0prime_lower_bound) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, C0prime_lower_bound⟩
    have := nonvanishing_shift_theta_function_identities h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [C0prime_lower_bound, f2, (h.left_mult_conjugation.even _).trans_ne f2, f2]) 0
    convert eval_sum_poly (pow_four_le_two_pow (b := (2 : ℚ)⁻¹ • (x - f)) (by
      convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : intermediate_field_Q_galois_automorphisms_alg_closure}
  {ε : alg_closure_Q →+* PadicAlgCl p} {E : ℚ → alg_closure_Q} {θ θ' : rational_pair_type n → alg_closure_Q}
  {τ : field_fixing_subgroup L}

theorem uniform_theta_factorization {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : rational_pair_type n}
    (h : m • a ∈ integer_lattice_subgroup n) :
    ∃ (b : pair_of_fin_functions n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : rational_pair_type n → k},
      theta_function_product_identity E θ →
      θ a = E s * θ (scale_lattice_point_rat b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ :=
    mem_lattice_iff_mk.1 (show (m * c) • a ∈ integer_lattice_subgroup n by
      rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := exists_mod_reduction z e
  exact ⟨b, _, fun k =>
    (congrArg _ (add_sub_cancel _ _).symm).trans (k.left_mult_conjugation.galois_action_period (scale_lattice_point_rat b) _ l)⟩

theorem norm_eps_eval_eq_one (h : theta_function_product_identity E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [e_zero_eq_one_gaussian_sum_identities h.left_mult_conjugation]
    | succ N ih => rw [pow_succ, ih, ← h.left_mult_conjugation.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    e_two_mul_int_eq_one_gaussian_sum_identities h.left_mult_conjugation] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

section
variable {R : Subring alg_closure_Q} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔
    ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem two_ne_zero_in_F_theta_function_identities : (2 : F) ≠ 0 :=
  fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem factor_theta_via_divisibility (h : theta_function_product_identity E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : alg_closure_Q}
    (m0 : m ≠ 0)
    (b : ∀ b : pair_of_fin_functions n r, ‖ε (θ (scale_lattice_point_rat b) / m)‖ ≤ 1) :
      ∃ ϑ : rational_pair_type n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    two_ne_zero_in_F_theta_function_identities (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ :=
    (h.theta_absolute_value_bound ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ :=
    uniform_theta_factorization z ((by
      norm_num : 2 ∣ 8).trans d) (scalar_mul_mem_sublattice two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow,
    norm_eps_eval_eq_one h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem exists_preimage_rho_power (f : near_identity_mod_p ε q τ.1) (y : R) :
    ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : alg_closure_Q) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem rho_power_proportional {ι : Type} (h_q_ne_zero_4 : q ≠ 0) (f : near_identity_mod_p ε q τ.1)
    {x x' : ι →
    R} {κ : alg_closure_Q}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have h_kappa_witness : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := exists_preimage_rho_power hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, h_kappa_witness⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := exists_preimage_rho_power hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, h_kappa_witness⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

theorem factor_theta_with_nonvanishing_rho (h : theta_function_product_identity E θ) (d : 8 ∣ r) (z : r ≠ 0)
    (u : p_adic_maximal_valuation ε fun b : pair_of_fin_functions n r => θ (scale_lattice_point_rat b)) :
    ∃ (m : alg_closure_Q) (ϑ : rational_pair_type n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧
      quadradic_density_property fun b : pair_of_fin_functions n r => ρ (ϑ (scale_lattice_point_rat b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, interleave_sequences_transcendental_element_existence⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := factor_theta_via_divisibility hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact interleave_sequences_transcendental_element_existence b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (scale_lattice_point_rat b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem ring_hom_preserves_theta_function_identities {R : Subring alg_closure_Q} {F : Type} [Field F] (ρ : R →+* F)
    (h : theta_function_product_identity E θ) {e : ℚ → R} {ϑ : rational_pair_type n → R}
    {m : alg_closure_Q} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    theta_function_product_identity (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  theta_function_product_identity.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Matrix Module

noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {e : alg_closure_Q →+* ℂ} {ε : ℚ → alg_closure_Q}

theorem padic_power_composition {L : intermediate_field_Q_galois_automorphisms_alg_closure} {p q : ℕ} [Fact p.Prime]
    {ι : alg_closure_Q →+* PadicAlgCl p} {γ : field_fixing_subgroup L} (f : near_identity_mod_p ι q γ.1)
    (r : ℕ) : near_identity_mod_p ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := padic_surjective_alg_closed_factorization ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := exists_preimage_rho_power hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open Matrix Polynomial
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem ultrametric_norm_one_existence [NormedField k] [IsUltrametricDist k] {E : ℚ →
    k} {θ : rational_pair_type n → k} (h : theta_function_product_identity E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, dyadic_torsion_element a → ∃ b,
      2 • b ∈ integer_lattice_subgroup n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : pair_of_fin_functions n 4, θ (a + scale_lattice_point_rat b) ≠ 0) (a : rational_pair_type n) :
      ∃ b : pair_of_fin_functions n 4, ‖θ (a + scale_lattice_point_rat b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : pair_of_fin_functions n 4 =>
    ‖θ (A + scale_lattice_point_rat i)‖
  have interleave_sequences_transcendental_element_existence (A β) (m : 4 • β ∈ integer_lattice_subgroup n) :
    ‖θ (A + β)‖ ≤ ‖θ (A + scale_lattice_point_rat (ν A))‖ := by
    obtain ⟨i, w, e⟩ := scalar_beta_factorization E m
    simpa [gauss_sum_factor, u] using (congrArg norm (e θ h.left_mult_conjugation A)).trans_le (by
      simpa [gauss_sum_factor, u] using hν A i)
  have m := fun i : pair_of_fin_functions n 4 => scalar_mul_mem_sublattice four_ne_zero i
  have up {A A'} (l : A - A' ∈ integer_lattice_subgroup n) :
    ‖θ (A + scale_lattice_point_rat (ν A))‖ ≤ ‖θ (A' + scale_lattice_point_rat (ν A'))‖ := by
    convert interleave_sequences_transcendental_element_existence A' (A - A' + scale_lattice_point_rat (ν A)) (smul_add 4 (A - A') _ ▸ add_mem
      (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := lattice_scalar_multiple a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ :=
    Finite.exists_min fun c : pair_of_fin_functions n N =>
    ‖θ (scale_lattice_point_rat c + scale_lattice_point_rat (ν (scale_lattice_point_rat c)))‖
  have lo (A) (o : N • A ∈ integer_lattice_subgroup n) :
    ‖θ (scale_lattice_point_rat c + scale_lattice_point_rat (ν (scale_lattice_point_rat c)))‖ ≤ ‖θ
    (A + scale_lattice_point_rat (ν A))‖ :=
    (lattice_decomposition_exists z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • scale_lattice_point_rat c) (smul_comm N 2 (scale_lattice_point_rat c) ▸ nsmul_mem
    (scalar_mul_mem_sublattice z c) 2)
  generalize scale_lattice_point_rat c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-scale_lattice_point_rat (ν (2 • B))) (dyadic_torsion_element.neg_mem_2 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize scale_lattice_point_rat (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ integer_lattice_subgroup n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.exists_beta_product_norm_inequality ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ),
    -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t,
    show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by
      module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + scale_lattice_point_rat (ν B))‖ :=
    (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + scale_lattice_point_rat (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := double_beta_in_set (scalar_mul_mem_sublattice two_ne_zero b)
      have x₃ := double_beta_in_set x₁
      have neg_index_shift (γ) (o : 4 • γ ∈ integer_lattice_subgroup n) :
        ‖θ (-(B + γ) + scale_lattice_point_rat b)‖ ≤ ‖θ (B + scale_lattice_point_rat (ν B))‖ := by
        rw [← h.left_mult_conjugation.even, show -(-(B + γ) + scale_lattice_point_rat b) = B + (γ - scale_lattice_point_rat b) by
          abel]
        exact interleave_sequences_transcendental_element_existence _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := interleave_sequences_transcendental_element_existence B (β - δ - x + scale_lattice_point_rat b) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := neg_index_shift (β - δ + x) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := neg_index_shift δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem field_property_theta_function_identities [Field k] {E : ℚ → k} {θ : rational_pair_type n → k} (h : theta_function_product_identity E θ)
    (t : (2 : k) ≠ 0) (s : theta_nonvanishing_on_torsion θ)
    (ne : ∀ a, ∃ b : pair_of_fin_functions n 4, θ (a + scale_lattice_point_rat b) ≠ 0) : theta_nonvanishing_gaussian_sum_identities 2 θ :=
      fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (scale_lattice_point_rat i) ⟨2, scalar_mul_mem_sublattice four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ :=
    nonvanishing_shift_theta_function_identities h t ![-a + scale_lattice_point_rat i, -a + scale_lattice_point_rat i,
    scale_lattice_point_rat i + x, -(scale_lattice_point_rat i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.left_mult_conjugation.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end
