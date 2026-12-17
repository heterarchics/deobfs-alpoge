import Proofs.p_adic_field_theta
import Proofs.padic_norm_computable_bound

namespace matrix_quadratic_forms_2

open Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.K

variable {L : field_structure_def} [NumberField L] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {a₀ : pair_of_rational_vectors (Fin g)}

private theorem product_bound_six_factors {α : Type} {f : α → ℝ} (pair_zero_eq_eq : ∀ x, 0 ≤ f x) {a b c d u v : α} {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i => f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => pair_zero_eq_eq _) fun i _ => by fin_cases i <;> simp [h]

private theorem membership_transport_eq {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S) (e : y = x) : y ∈ S :=
  e ▸ h

section Size

variable {n : Type} [Fintype n] {f : pair_of_rational_vectors n → ℝ} {m : ℝ} {t : pair_of_rational_vectors n} (pair_zero_eq_eq : ∀ a, 0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (differentiable_division_holds : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ torsion_subgroup_estimates.T n 3, f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include pair_zero_eq_eq even differentiable_division_holds m0

private theorem periodic_function_upper_bound (affine_transform : ∀ a, ∀ l ∈ growth_condition_transcendence_degree_bounds_6 n, f (a + l) = f a) (nine : ∀ b ∈ torsion_subgroup_estimates.T n 9, f b ≤ m)
    (t₁ : t ∈ torsion_subgroup_estimates.T n 9) (sum_problem_instance_parameters : f (3 • t) = m) (a' : pair_of_rational_vectors n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ torsion_subgroup_estimates.T n 3 → x ∈ torsion_subgroup_estimates.T n 9 := fun h => torsion_subgroup_estimates.sum_bound_delta_pow_674 (by decide) h
  classical
  obtain ⟨N, theta_nonvanishing_bound, o⟩ := exists_nonscalar_multiple_in_lattice_algebraic_lattice_fourier_analysis a'
  obtain ⟨a, a₁, a₂⟩ := torsion_subgroup_estimates.torsion_max_exists (mul_ne_zero theta_nonvanishing_bound (by decide : 9 ≠ 0)) affine_transform
  refine (a₂ a' (torsion_subgroup_estimates.sum_bound_delta_pow_674 (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := differentiable_division_holds a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ torsion_subgroup_estimates.T n 9 → x ∈ torsion_subgroup_estimates.T n (N * 9) := fun h => torsion_subgroup_estimates.sum_bound_delta_pow_674 (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (sum_problem_instance_parameters ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, sum_problem_instance_parameters] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (product_bound_six_factors pair_zero_eq_eq ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_ (by positivity))
  linarith

omit [Fintype n] in
private theorem existence_of_torsion_element (le : ∀ a, f a ≤ m) (sum_problem_instance_parameters : f (3 • t) = m) (a b : pair_of_rational_vectors n) (o : f b = m) :
    ∃ β ∈ torsion_subgroup_estimates.T n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := differentiable_division_holds a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, sum_problem_instance_parameters] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (product_bound_six_factors pair_zero_eq_eq ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem mul_le_pow_add_two (le : ∀ a, f a ≤ m) (top : ∀ b ∈ torsion_subgroup_estimates.T n 9, ∃ c, c - b ∈ torsion_subgroup_estimates.T n 3 ∧ f c = m) {a x : pair_of_rational_vectors n}
    {N : ℝ} (max_valuation : ∀ y, y - a ∈ torsion_subgroup_estimates.T n 9 → f y ≤ N) (hx : x ∈ torsion_subgroup_estimates.T n 9) : f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ torsion_subgroup_estimates.T n 3 → x ∈ torsion_subgroup_estimates.T n 9 := fun h => torsion_subgroup_estimates.sum_bound_delta_pow_674 (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ torsion_subgroup_estimates.T n 9, 3 • y = c - x := ⟨_, (torsion_subgroup_estimates.rational_scaling_torsion three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := differentiable_division_holds (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ torsion_subgroup_estimates.T n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ torsion_subgroup_estimates.T n 9, f (x - (y - a) + β) ≤ N := fun x h => max_valuation _
    (membership_transport_eq (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (product_bound_six_factors pair_zero_eq_eq ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem attainment_of_maximum {j : ℕ} (affine_transform : ∀ a, ∀ l ∈ growth_condition_transcendence_degree_bounds_6 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ growth_condition_transcendence_degree_bounds_6 n ∧ f (a + x) ≠ 0) (nine : ∀ b ∈ torsion_subgroup_estimates.T n 9, f b ≤ m)
    (top : ∀ b ∈ torsion_subgroup_estimates.T n 9, ∃ c, c - b ∈ torsion_subgroup_estimates.T n 3 ∧ f c = m) (a : pair_of_rational_vectors n) :
    f a ≤ m ∧ ∃ b ∈ torsion_subgroup_estimates.T n 3, f (a + b) = m := by
  obtain ⟨u, u₁, sum_problem_instance_parameters⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ torsion_subgroup_estimates.T n 9, 3 • t = u :=
    ⟨_, (torsion_subgroup_estimates.rational_scaling_torsion three_ne_zero (sub_zero u ▸ u₁ : u ∈ torsion_subgroup_estimates.T n 3) :), by module⟩
  have le := periodic_function_upper_bound pair_zero_eq_eq even differentiable_division_holds m0 affine_transform nine t₁ sum_problem_instance_parameters
  have step := existence_of_torsion_element pair_zero_eq_eq even differentiable_division_holds m0 le sum_problem_instance_parameters
  choose B B₁ B₂ using fun a => torsion_subgroup_estimates.torsion_max_exists (n := n) (by decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, affine_transform _ l hl]
  have max_valuation : ∀ a x, x - a ∈ torsion_subgroup_estimates.T n 9 → f x ≤ f (a + B a) := fun a x h => by simpa using B₂ a _ h
  have triple := fun a => mul_le_pow_add_two pair_zero_eq_eq even differentiable_division_holds m0 le top (max_valuation a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ growth_condition_transcendence_degree_bounds_6 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero => exact fun a h => sum_problem_instance_parameters ▸ max_valuation a _ (sub_mem (nsmul_mem t₁ 3) (torsion_subgroup_estimates.sum_bound_delta_pow_674 (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (pair_zero_eq_eq _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((pair_zero_eq_eq _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le (max_valuation a _ ?_)
    exact membership_transport_eq (sub_mem (torsion_subgroup_estimates.sum_bound_delta_pow_674 (by decide) b₁) (add_mem (B₁ x) t₁)) (by abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, theta_nonvanishing_bound, o⟩ := exists_nonscalar_multiple_in_lattice_algebraic_lattice_fourier_analysis a
    obtain ⟨c, c₁, c₂⟩ := torsion_subgroup_estimates.torsion_max_exists theta_nonvanishing_bound (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ torsion_subgroup_estimates.T n 9 := nsmul_mem hl 9
      exact congrArg _ ((max_valuation a _ (membership_transport_eq (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (max_valuation _ _ (membership_transport_eq (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (pair_zero_eq_eq _) (le_of_mul_le_mul_left ?_ (pos c))) (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁, (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem torsion_equivalence {b b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9} :
    (∃ t, approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up b + 3 • t) ↔ 3 • (project_to_tail b' - project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z := fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [antisymmetric_bilinear_lattice.membership_via_pair_embedding, Prod.ext_iff, funext_iff, approximation_hypotheses_valuation_definitions.up, project_to_tail, antisymmetric_bilinear_lattice.pair_to_vector_embedding, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Nat.cast_ofNat, k]

omit [NumberField L] in
theorem theta_existence_iff (t : p ≠ 3) : (∃ a₀, padic_max_norm_attainment ι X.θ a₀) ↔ padic_norm_dominance_condition ι fun c => X.θ (project_to_tail c) := by
  have h := exponential_ring_homomorphism_preservation (X.to_algebra_object.left_mult_conjugation 3 (by decide)) ι
  have affine_transform : ∀ a, ∀ l ∈ growth_condition_transcendence_degree_bounds_6 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.affine_transform a l hl, norm_mul, torsion_subgroup_estimates.unit_norm_of_embedding h, one_mul]
  have red : ∀ x, 9 • x ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) → ∃ d : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9, x - project_to_tail d ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) ∧ ‖ι (X.θ x)‖ = ‖ι (X.θ (project_to_tail d))‖ :=
    fun x o => (integer_valued_sequences.exists_representative_decomposition (by decide) o).imp fun d l => ⟨l, by rw [← affine_transform (project_to_tail d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (project_to_tail b)).2
    obtain ⟨d, d₁, d₂⟩ := red (project_to_tail b + β) (smul_add 9 _ β ▸ add_mem (integer_valued_sequences.smul_representative_mem (by decide) b) (divisor_preserves_torsion_sigma_decomposition_and_lattice (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (torsion_equivalence (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9 => ‖ι (X.θ (project_to_tail c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (project_to_tail c))‖ := (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := multiplicative_function_from_gaussian X.ex_mem_degree_sum.sg (r := 3) (by decide) e X.ex_mem_degree_sum.coefficient_true_branch ι
  refine ⟨project_to_tail c, fun z => by simp [z] at m0, attainment_of_maximum (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 affine_transform
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := torsion_subgroup_estimates.differentiable_division_holds h three_ne_zero (padic_norm_of_coprime fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨project_to_tail d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ growth_condition_transcendence_degree_bounds_6 _
    convert sub_mem (torsion_equivalence.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end matrix_quadratic_forms_2
