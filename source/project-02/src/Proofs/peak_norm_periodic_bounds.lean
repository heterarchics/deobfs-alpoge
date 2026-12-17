import Proofs.shafarevich_lattice_norm

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix NumberField IntermediateField

def padi_norm_dominance_condition {p g : ℕ} [Fact p.Prime] (ι : dual_algebraic_closure_Q →+* PadicAlgCl p) (y : pair_of_fin_functions (Fin g) 9 →
    dual_algebraic_closure_Q) : Prop :=
  ∀ a b : pair_of_fin_functions (Fin g) 9, ∃ b' t, pair_nat_to_int_cast b' = pair_nat_to_int_cast b + 3 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

def peak_norm_shift_property {p g : ℕ} [Fact p.Prime] (ι : dual_algebraic_closure_Q →+* PadicAlgCl p) (θ : rational_pair_type (Fin g) →
    dual_algebraic_closure_Q) (a₀ : rational_pair_type (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ integer_lattice_subgroup (Fin g) ∧
    ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def algebra_solvability_property {K : intermediate_field_Q_galois_scheme_definitions} (A : proper_integral_group_obj K) : Prop :=
  ∀ e g (F : abelian_var_structure A e g), ∃ k, ∃ X : abelian_data g k _ _, F.degree_d_covering X

structure construction_data_structure_matrix_quadratic_forms.table_class_structure {g k m : ℕ} (c : construction_data_structure_matrix_quadratic_forms g k m) (K : intermediate_field_Q_galois_scheme_definitions) (δ : dual_algebraic_closure_Q) :
    Prop where
  distance_is_little_o : ∀ l, pair_nat_to_int_cast l = 0 → ∀ a b : pair_of_fin_functions (Fin g) (16 * k),
    (∃ t, pair_nat_to_int_cast a = (16 * k / 9) • t) →
    (∃ t, pair_nat_to_int_cast b = (16 * k / 9) • t) →
      p_adic_approximation_property_matrix_quadratic_forms δ (c.table l a) (c.table l '' {b' | ∃ t,
        pair_nat_to_int_cast b' = pair_nat_to_int_cast b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    pair_nat_to_int_cast l = (16 * scaled_tower_exponent_bound g k / 3) • (pair_nat_to_int_cast a + k • t) →
    ∀ i j, p_adic_fixed_point_property K δ (c.value i l / c.value j l)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField L] {e : alg_closure_Q →+* ℂ} {E : ℚ →
    alg_closure_Q} {g p : ℕ} {X : shimura_data_gaussian_sum_identities L e E (Fin g)} [Fact p.Prime]
  {ι : alg_closure_Q →+* PadicAlgCl p} {a₀ : rational_pair_type (Fin g)}

private theorem product_inequality_six_terms {α : Type} {f : α → ℝ} (pair_zero_eq_encode_decode_state : ∀ x, 0 ≤ f x) {a b c d u v : α}
    {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i =>
    f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => pair_zero_eq_encode_decode_state _) fun i _ => by fin_cases i <;> simp [h]

private theorem membership_transport_eq {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S)
    (e : y = x) : y ∈ S :=
  e ▸ h

section Size
variable {n : Type} [Fintype n] {f : rational_pair_type n → ℝ} {m : ℝ} {t : rational_pair_type n} (pair_zero_eq_encode_decode_state : ∀ a,
    0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (exists_beta_product_norm_inequality : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ nsmul_add_subgroup n 3,
    f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include pair_zero_eq_encode_decode_state even exists_beta_product_norm_inequality m0

private theorem periodic_function_bound_matrix_quadratic_forms (galois_action_period : ∀ a, ∀ l ∈ integer_lattice_subgroup n,
    f (a + l) = f a) (nine : ∀ b ∈ nsmul_add_subgroup n 9, f b ≤ m)
    (t₁ : t ∈ nsmul_add_subgroup n 9) (sum_problem_instance_parameters : f (3 • t) = m) (a' : rational_pair_type n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ nsmul_add_subgroup n 3 → x ∈ nsmul_add_subgroup n 9 :=
    fun h => nsmul_subgroup_monotone (by decide) h
  classical
  obtain ⟨N, valuation_bound_submodule, o⟩ := multivariate_ideal_membership.lattice_scalar_multiple a'
  obtain ⟨a, a₁, a₂⟩ :=
    lattice_periodic_max_exists (mul_ne_zero valuation_bound_submodule (by decide : 9 ≠ 0)) galois_action_period
  refine (a₂ a' (nsmul_subgroup_monotone (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := exists_beta_product_norm_inequality a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ nsmul_add_subgroup n 9 → x ∈ nsmul_add_subgroup n (N * 9) :=
    fun h => nsmul_subgroup_monotone (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (sum_problem_instance_parameters ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, sum_problem_instance_parameters] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (product_inequality_six_terms pair_zero_eq_encode_decode_state ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_
    (by positivity))
  linarith

omit [Fintype n] in
private theorem square_bound_via_shift (le : ∀ a, f a ≤ m) (sum_problem_instance_parameters : f (3 • t) = m) (a b : rational_pair_type n)
    (o : f b = m) :
    ∃ β ∈ nsmul_add_subgroup n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := exists_beta_product_norm_inequality a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, sum_problem_instance_parameters] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (product_inequality_six_terms pair_zero_eq_encode_decode_state ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem mul_le_pow_add_two (le : ∀ a, f a ≤ m) (top : ∀ b ∈ nsmul_add_subgroup n 9, ∃ c,
    c - b ∈ nsmul_add_subgroup n 3 ∧ f c = m) {a x : rational_pair_type n}
    {N : ℝ} (interleave_sequences_transcendental_element_existence : ∀ y, y - a ∈ nsmul_add_subgroup n 9 → f y ≤ N) (hx : x ∈ nsmul_add_subgroup n 9) :
      f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ nsmul_add_subgroup n 3 → x ∈ nsmul_add_subgroup n 9 :=
    fun h => nsmul_subgroup_monotone (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ nsmul_add_subgroup n 9, 3 • y = c - x :=
    ⟨_, (rational_scaling_membership three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := exists_beta_product_norm_inequality (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ nsmul_add_subgroup n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ nsmul_add_subgroup n 9, f (x - (y - a) + β) ≤ N := fun x h => interleave_sequences_transcendental_element_existence _
    (membership_transport_eq (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (product_inequality_six_terms pair_zero_eq_encode_decode_state ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem global_bound_and_attainment {j : ℕ} (galois_action_period : ∀ a, ∀ l ∈ integer_lattice_subgroup n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ integer_lattice_subgroup n ∧
      f (a + x) ≠ 0) (nine : ∀ b ∈ nsmul_add_subgroup n 9, f b ≤ m)
    (top : ∀ b ∈ nsmul_add_subgroup n 9, ∃ c, c - b ∈ nsmul_add_subgroup n 3 ∧
      f c = m) (a : rational_pair_type n) :
    f a ≤ m ∧ ∃ b ∈ nsmul_add_subgroup n 3, f (a + b) = m := by
  obtain ⟨u, u₁, sum_problem_instance_parameters⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ nsmul_add_subgroup n 9, 3 • t = u :=
    ⟨_, (rational_scaling_membership three_ne_zero
      (sub_zero u ▸ u₁ : u ∈ nsmul_add_subgroup n 3) :), by module⟩
  have le := periodic_function_bound_matrix_quadratic_forms pair_zero_eq_encode_decode_state even exists_beta_product_norm_inequality m0 galois_action_period nine t₁ sum_problem_instance_parameters
  have step := square_bound_via_shift pair_zero_eq_encode_decode_state even exists_beta_product_norm_inequality m0 le sum_problem_instance_parameters
  choose B B₁ B₂ using fun a => lattice_periodic_max_exists (n := n) (by
    decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, galois_action_period _ l hl]
  have interleave_sequences_transcendental_element_existence : ∀ a x, x - a ∈ nsmul_add_subgroup n 9 → f x ≤ f (a + B a) :=
    fun a x h => by simpa using B₂ a _ h
  have triple := fun a => mul_le_pow_add_two pair_zero_eq_encode_decode_state even exists_beta_product_norm_inequality m0 le top (interleave_sequences_transcendental_element_existence a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ integer_lattice_subgroup n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero =>
      exact fun a h =>
        sum_problem_instance_parameters ▸ interleave_sequences_transcendental_element_existence a _ (sub_mem (nsmul_mem t₁ 3) (nsmul_subgroup_monotone (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (pair_zero_eq_encode_decode_state _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((pair_zero_eq_encode_decode_state _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le
      (interleave_sequences_transcendental_element_existence a _ ?_)
    exact membership_transport_eq (sub_mem (nsmul_subgroup_monotone (by decide) b₁) (add_mem (B₁ x) t₁)) (by
      abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, valuation_bound_submodule, o⟩ := multivariate_ideal_membership.lattice_scalar_multiple a
    obtain ⟨c, c₁, c₂⟩ :=
      lattice_periodic_max_exists valuation_bound_submodule (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ nsmul_add_subgroup n 9 := nsmul_mem hl 9
      exact congrArg _ ((interleave_sequences_transcendental_element_existence a _ (membership_transport_eq (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (interleave_sequences_transcendental_element_existence _ _ (membership_transport_eq (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (pair_zero_eq_encode_decode_state _) (le_of_mul_le_mul_left ?_ (pos c)))
      (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁,
    (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem weight_shift_equiv {b b' : pair_of_fin_functions (Fin g) 9} :
    (∃ t, pair_nat_to_int_cast b' = pair_nat_to_int_cast b + 3 • t) ↔
      3 • (scale_lattice_point_rat b' - scale_lattice_point_rat b) ∈ integer_lattice_subgroup (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z :=
    fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [mem_lattice_iff_mk, Prod.ext_iff, funext_iff, pair_nat_to_int_cast,
    scale_lattice_point_rat, mk_lattice_elem, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Nat.cast_ofNat, k]

omit [NumberField L] in
theorem peak_norm_iff_dominance (t : p ≠ 3) : (∃ a₀, peak_norm_shift_property ι X.θ a₀) ↔ padi_norm_dominance_condition ι fun c =>
    X.θ (scale_lattice_point_rat c) := by
  have h := character_field_extension (X.valuation_to_absolute_value_valuation_norm_height_bounds.left_mult_conjugation 3 (by decide)) ι
  have galois_action_period : ∀ a, ∀ l ∈ integer_lattice_subgroup (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.galois_action_period a l hl, norm_mul, unit_norm_of_character h, one_mul]
  have red : ∀ x, 9 • x ∈ integer_lattice_subgroup (Fin g) → ∃ d : pair_of_fin_functions (Fin g) 9,
    x - scale_lattice_point_rat d ∈ integer_lattice_subgroup (Fin g) ∧
    ‖ι (X.θ x)‖ = ‖ι (X.θ (scale_lattice_point_rat d))‖ :=
    fun x o => (lattice_decomposition_exists (by decide) o).imp fun d l => ⟨l, by
      rw [← galois_action_period (scale_lattice_point_rat d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (scale_lattice_point_rat b)).2
    obtain ⟨d, d₁, d₂⟩ :=
      red (scale_lattice_point_rat b + β) (smul_add 9 _ β ▸ add_mem (scalar_mul_mem_sublattice (by
        decide) b) (divisor_preserves_torsion_gaussian_sum_identities (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (weight_shift_equiv (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : pair_of_fin_functions (Fin g) 9 => ‖ι (X.θ (scale_lattice_point_rat c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (scale_lattice_point_rat c))‖ :=
    (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := transcendence_criterion_gaussian_sum_identities X.half_dim_intersection.sg (r := 3) (by decide) e X.half_dim_intersection.coefficient_true_branch ι
  refine ⟨scale_lattice_point_rat c, fun z => by
    simp [z] at m0, global_bound_and_attainment (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 galois_action_period
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := product_norm_shift_bound h three_ne_zero
      (padic_norm_of_coprime_nat fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨scale_lattice_point_rat d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ integer_lattice_subgroup _
    convert sub_mem (weight_shift_equiv.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField L] {e : alg_closure_Q →+* ℂ} {E : ℚ →
    alg_closure_Q} {g p : ℕ} {X : shimura_data_gaussian_sum_identities L e E (Fin g)} [Fact p.Prime]
  {ι : alg_closure_Q →+* PadicAlgCl p} {a₀ : rational_pair_type (Fin g)}

omit [NumberField L] in
theorem peak_norm_shift_property.subgroup_membership_from_norm (h : peak_norm_shift_property ι X.θ a₀) (t : p ≠ 3) {a a' : rational_pair_type (Fin g)} {N : ℕ}
    (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ integer_lattice_subgroup _) {κ : alg_closure_Q} (k : ∀ b,
      ‖ι (weil_summand 9 E X.θ a b - κ * weil_summand 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ integer_lattice_subgroup _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := padic_surjective_alg_closed_factorization ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R :=
    ⟨E s, (hR _).2 (multivariate_ideal_membership.norm_eps_eval_eq_one (multivariate_ideal_membership.roots_of_unity_implies_special_property X.half_dim_intersection) s).le⟩
  let ϑ (c : rational_pair_type (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have left_mult_conjugation : weil_representation_structure 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    weil_representation_structure.map_of_injective_2 (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.valuation_to_absolute_value_valuation_norm_height_bounds.left_mult_conjugation 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : theta_nonvanishing_gaussian_sum_identities 3 fun c => ρ (ϑ c) :=
    fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : all_m_th_roots_are_primitive fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.half_dim_intersection.ex, complex_exponential_factor]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : rational_pair_type (Fin g) → pair_of_fin_functions (Fin g) 9 → R,
      (∀ c b, weil_summand 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b,
        weil_summand 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (rational_symplectic_form (scale_lattice_point_rat b) (9 • c)) * ϑ (9 • c + scale_lattice_point_rat b),
      fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [weil_summand, hθ (9 • c + scale_lattice_point_rat b), mul_left_comm, MulMemClass.coe_mul]⟩
  have of_target (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : weighted_homogeneous_polynomial_law_differentiable_lattice_structure 3 (weil_summand 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) :=
    rank_r_squared_property_field left_mult_conjugation (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (of_target b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := proportional_shift_preservation law (a := a) (a' :=
    a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (of_target b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact lattice_membership_field_version left_mult_conjugation Nat.prime_three three supp prim
    (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem theta_scalar_multiple_under_eq {τ : field_fixing_subgroup L} (f : fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ (2 * 9 ^ 2))
    {a a' : rational_pair_type (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : alg_closure_Q, ∀ b, τ.1 (weil_summand 9 E X.θ a b) = c * weil_summand 9 E X.θ a' b := by
  have h := X.valuation_to_absolute_value_valuation_norm_height_bounds.left_mult_conjugation 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := multivariate_ideal_membership.exists_nonzero_scalar_in_lattice a
  obtain ⟨U, u₁, sum_problem_instance_parameters, u₃⟩ := existence_of_unipotent_decomposition X.valuation_to_absolute_value_valuation_norm_height_bounds τ (N := 2 * 9 ^ 2 * m) (by
    positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ integer_lattice_subgroup _ :=
    divisor_preserves_torsion_gaussian_sum_identities (dvd_mul_left _ _) hm
  have w := quadratic_form_shift_lattice h nine a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((sum_problem_instance_parameters a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := scalar_mul_mem_sublattice nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := linear_map_shift_with_norm_condition h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • scale_lattice_point_rat b ∈ integer_lattice_subgroup _ :=
    divisor_preserves_torsion_gaussian_sum_identities ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ integer_lattice_subgroup _ :=
    smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [weil_summand, weil_summand, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.galois_action_period _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (E (rational_symplectic_form (scale_lattice_point_rat b) _)), ← y₃, ← h.add]
  congr 2
  simp only [lattice_form_coerces_to_bilinear, map_add, LinearMap.add_apply]
  linear_combination pairing_is_antisymmetric y (9 • U a)

theorem peak_norm_shift_property.phi_propagation_coprime (h : peak_norm_shift_property ι X.θ a₀) (t : p ≠ 3) {τ : field_fixing_subgroup L}
    (f : near_identity_mod_p ι 1 τ.1) (fx : fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := theta_scalar_multiple_under_eq fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2
    (h.subgroup_membership_from_norm t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero,
      sub_zero]
  have := f (weil_summand 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, weil_summand, map_mul, norm_mul,
      multivariate_ideal_membership.norm_eps_eval_eq_one (multivariate_ideal_membership.roots_of_unity_implies_special_property X.half_dim_intersection), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul,
    map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem phi_mul_power_three {τ : field_fixing_subgroup L} {A : ℕ} (hA : A ≠ 0)
    (h₁ : fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ A)
    (h₂ : ∀ j, fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ (3 ^ j)) (j : ℕ) : fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := factor_coprime_power (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem exists_theta_satisfying_condition (t : p ≠ 3) (u : ∀ τ : field_fixing_subgroup L, near_identity_mod_p ι 1 τ.1 → ∀ j,
    fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ integer_lattice_subgroup _ ∧ peak_norm_shift_property ι X.θ a₀ := by
  obtain ⟨a₀, z₀, interleave_sequences_transcendental_element_existence⟩ :=
    (character_field_extension (X.valuation_to_absolute_value_valuation_norm_height_bounds.left_mult_conjugation 3 (by decide)) ι).max_norm_attainment (by
      decide)
    (padic_norm_of_coprime_nat fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (transcendence_criterion_gaussian_sum_identities X.half_dim_intersection.sg (by decide) e X.half_dim_intersection.coefficient_true_branch ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := existence_of_number_field_extension_gaussian_sum_identities X.valuation_to_absolute_value_valuation_norm_height_bounds (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := p_adic_embedding_valuation_discrete ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := valuation_subring_data_reduced_basis_valuation.main_result_instance_padic_norm_valuation_ideals K p ι (X.θ a) fun σ hσ =>
        g_fixes_theta_on_torsion X.valuation_to_absolute_value_valuation_norm_height_bounds (g := restrict_embedding_to_smaller_subalgebra le σ) (m := N * 3 ^ j) (by
          positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact phi_mul_power_three (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (interleave_sequences_transcendental_element_existence 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end matrix_quadratic_forms

end
