import Proofs.adic_norm_module_bounds
import Proofs.group_action_eigenspace

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.with_gamma_bound
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Finset
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (theta_linear_map)
open lie_adjugation_intertwining (abs_val_le_pow unitary_condition option_elim_nat closure_transfer_across_spans)
open weight_decomposition_proximity (e7_structure algebraic_group_decomposition degree_bound_transfer shifted_finsupp_construction parameterized_level_map)
open weight_decomposition_proximity.Ab (group_action_analytic_chart_data)
open A (ball_norm_equivalence contraction_matrix_vector_bound norm_add_le_of_norm_le norm_sub_le_max ramsey_countable_set_all unit_iff_two_sided_inverse_norm_one)
open form_preservation_diophantine (integer_matrix_norm_bound norm_le_pow_of_pow_dvd integral_element_norm_le_one_form_preservation_diophantine scaled_sequence_is_cauchy)
section
variable {n l : ℕ} [Fact l.Prime] {u x : degree_bound_transfer n l} {α β : algebraic_group_decomposition n} {q M : ℕ}
variable (n l) in
def units_subgroup : Subgroup (degree_bound_transfer n l) := (ramsey_countable_set_all n l).toSubmonoid.units
theorem ceil_t_pow : x ∈ units_subgroup n l ↔ ‖x.1‖ ≤ 1 ∧ ‖x⁻¹.1‖ ≤ 1 := Submonoid.mem_units_iff _ x
def bounded_unit (u : degree_bound_transfer n l) : Prop := ‖u.1‖ ≤ l ^ n ∧ ‖u⁻¹.1‖ ≤ l ^ n
theorem Z_satisfies_relation (h : ‖x.1 - 1‖ < 1) : x ∈ units_subgroup n l := let ⟨_, a, b, c⟩ := unit_near_one_has_bounded_inverse h; ceil_t_pow.2 ⟨b, Units.inv_eq_of_mul_eq_one_right a ▸ c⟩
theorem conjugation_norm_bound_unit_norm_integrality (h : bounded_unit u) {X : sq_matrix n ℚ_[l]} {r : ℝ} (e : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ (2 * n) * r) : ‖u⁻¹.1 * X * u.1‖ ≤ r := by
  refine (norm_mul_le_of_le (norm_mul_le_of_le h.2 e) h.1).trans_eq ?_
  rw [Padic.norm_p, inv_pow, mul_right_comm, ← pow_add, ← two_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))]
theorem conjugation_preserves_units (h : bounded_unit u) (d : l ^ (2 * n + 1) ∣ M) (e : ‖x.1 - 1‖ ≤ ‖(M : ℚ_[l])‖) : u⁻¹ * x * u ∈ units_subgroup n l := Z_satisfies_relation (by
  have := (conjugation_norm_bound_unit_norm_integrality h ((e.trans (norm_le_pow_of_pow_dvd d)).trans_eq (pow_succ _ _))).trans_lt height_one_real
  rwa [mul_sub, sub_mul, mul_one, Units.inv_mul] at this)
theorem span_eps_image {y : degree_bound_transfer n l} (h : x ∈ units_subgroup n l) {r : ℝ} (e : ‖(x * y).1‖ ≤ r) : ‖y.1‖ ≤ r := by simpa using (coordinate_cell (ceil_t_pow.1 h).2 _).trans e
theorem norm_le_of_product_norm_le {y : degree_bound_transfer n l} (h : x ∈ units_subgroup n l) {r : ℝ} (e : ‖(y * x).1‖ ≤ r) : ‖y.1‖ ≤ r := by
  have := (fiber_norm_scaling (ceil_t_pow.1 h).2 _).trans e
  rwa [← Units.val_mul, mul_inv_cancel_right] at this
theorem norm_smul_eq_mul_norm (c : ℕ) (X : sq_matrix n ℚ) : ‖(theta_linear_map ((c : ℚ) • X) : sq_matrix n ℚ_[l])‖ = ‖(c : ℚ_[l])‖ * ‖(theta_linear_map X : sq_matrix n ℚ_[l])‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact congrArg _ (map_nsmul (le_pow_base_bound ℚ_[l]) _ _)
theorem map_conjugation_equivariance (α : algebraic_group_decomposition n) (X : sq_matrix n ℚ) : theta_linear_map (α⁻¹.1 * X * α.1) = (shifted_finsupp_construction l α)⁻¹.1 * theta_linear_map X * (shifted_finsupp_construction l α).1 :=
  (map_mul (le_pow_base_bound ℚ_[l]) (α⁻¹.1 * X) α.1).trans (congrArg (· * (shifted_finsupp_construction l α).1) (map_mul (le_pow_base_bound ℚ_[l]) α⁻¹.1 X))
theorem evaluation_norm_bound {A : sq_matrix n ℤ} (e : (q : ℚ) • (α.1 - 1) = (M : ℚ) • map_int_to_rat A) (d : ¬ l ∣ q) : ‖(shifted_finsupp_construction l α).1 - 1‖ ≤ ‖(M : ℚ_[l])‖ := by
  have := norm_smul_eq_mul_norm (l := l) q (α.1 - 1)
  rw [e, norm_smul_eq_mul_norm, form_preservation_diophantine.p_adic_norm_of_coprime_nat d, one_mul] at this
  rw [show (shifted_finsupp_construction l α).1 - 1 = theta_linear_map (α.1 - 1) from ((map_sub (le_pow_base_bound ℚ_[l]) _ _).trans (congrArg _ (map_one _))).symm, ← this]
  exact mul_le_of_le_one_right (norm_nonneg _) (integer_matrix_norm_bound A)
theorem integral_element_membership_unit_norm_integrality (h : is_clearable_by_scaling q α.1) (d : ¬ l ∣ q) : shifted_finsupp_construction l α ∈ units_subgroup n l := by
  obtain ⟨-, -, A, B, a, b⟩ := h
  have a' := integer_matrix_norm_bound (l := l) A
  have b' := integer_matrix_norm_bound (l := l) B
  rw [← coe_units_inv] at b
  simp only [a, b, norm_smul_eq_mul_norm, form_preservation_diophantine.p_adic_norm_of_coprime_nat d, one_mul] at a' b'
  exact ceil_t_pow.2 ⟨a', b'⟩
theorem norm_mul_product (h : is_clearable_by_scaling q α.1) (h' : is_clearable_by_scaling M β.1) : is_clearable_by_scaling (q * M) (α * β).1 := by
  obtain ⟨p, -, A, B, a, b⟩ := h
  obtain ⟨p', -, A', B', a', b'⟩ := h'
  have z : ∀ A B : sq_matrix n ℤ, map_int_to_rat (A * B) = map_int_to_rat A * map_int_to_rat B := map_mul (integer_cast_bound_at_level ℚ)
  exact ⟨Nat.mul_pos p p', (α * β).det_ne_zero, A * A', B' * B, by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul],
    by rw [z, b, b', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul, Matrix.mul_inv_rev, mul_comm]⟩
theorem bounded_norm_implies_integral {X : sq_matrix n ℚ} (h : ∀ l : e7_structure, ‖(theta_linear_map X : sq_matrix n ℚ_[l])‖ ≤ 1) : ∃ A, map_int_to_rat A = X :=
  ⟨of fun i j => (X i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a =>
    haveI := Fact.mk a; a.coprime_iff_not_dvd.1 (weight_decomposition_proximity.padic_centralizer_bound.p_adic_unit_denominator_coprime ((nat_le_pow_T zero_le_one).1 (h ⟨p, a⟩) i j)))⟩
theorem uniqueness_of_w {p : ℕ} {w : ℕ → gl_int n} {W W' : sq_matrix n ℚ_[l]} (h : contraction_like_map p w W) (h' : contraction_like_map p w W') (pp : p.Prime) (two_pow_le_ack_three : 3 < p) (ne : l ≠ p) : W = W' :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨j, hj⟩ := (reversed_projection (l := l) 1 e).exists
    have lv := form_preservation_diophantine.compatible_structure_from_base pp two_pow_le_ack_three fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (theta_linear_map (map_int_to_rat (w (3 * l ^ j)).1))]
    exact ((norm_sub_le_max ((ball_norm_equivalence (norm_nonneg _)).1 (h _ lv)) ((ball_norm_equivalence (norm_nonneg _)).1 (h' _ lv))).trans (norm_le_pow_of_pow_dvd (dvd_mul_left _ _))).trans
      (by rw [mul_one] at hj; exact hj.le)
end
theorem distance_bound_for_approximants_probabilistic_independence_bounds {l : e7_structure} {T : Finset e7_structure} (h : l ∉ T) (k : ℕ) : (∏ a ∈ T, a.1 ^ k).Coprime l :=
  Nat.Coprime.prod_left fun a m => ((Nat.coprime_primes a.2 l.2).2 fun e => h (Subtype.ext e ▸ m)).pow_left k
variable {n : ℕ} (𝒢 : Submonoid (algebraic_group_decomposition n)) (u : ∀ l : e7_structure, degree_bound_transfer n l) (T : Finset e7_structure)
theorem lift_concat (h : ∀ l ∈ T, bounded_unit (u l) ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, (u l)⁻¹ * shifted_finsupp_construction l α ∈ units_subgroup n l ∧
      ∀ l' : e7_structure, l' ≠ l → shifted_finsupp_construction l' α ∈ units_subgroup n l' ∧ ‖(shifted_finsupp_construction l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) :
    ∃ g ∈ 𝒢, ∀ l, (l ∈ T → (u l)⁻¹ * shifted_finsupp_construction l g ∈ units_subgroup n l) ∧ (l ∉ T → shifted_finsupp_construction l g ∈ units_subgroup n l) := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, fun l => ⟨by simp, fun _ => by rw [map_one]; exact one_mem _⟩⟩
  | cons l T m i =>
    obtain ⟨g, g1, g2⟩ := i fun a b => h a (mem_cons_of_mem b)
    obtain ⟨α, a1, a2, a3⟩ := (h l (mem_cons_self _ _)).2 _ (prod_pos fun a _ => pow_pos a.2.pos _) (distance_bound_for_approximants_probabilistic_independence_bounds m (2 * n + 1))
    refine ⟨α * g, mul_mem a1 g1, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;> rw [map_mul]
    · rcases mem_cons.1 b with rfl | c
      · rw [← mul_assoc]; exact mul_mem a2 ((g2 a).2 m)
      · simpa [mul_assoc] using mul_mem (conjugation_preserves_units (h a b).1 (dvd_prod_of_mem (fun a : e7_structure => a.1 ^ (2 * n + 1)) c) (a3 a fun e => m (e ▸ c)).2) ((g2 a).1 c)
    · rw [mem_cons, not_or] at b
      exact mul_mem (a3 a b.1).1 ((g2 a).2 b.2)
theorem cone_module_from_family (h : ∀ l ∈ T, ∃ s ∈ 𝒢, ¬ ‖((u l)⁻¹ * shifted_finsupp_construction l s * u l).1‖ ≤ 1 ∧ ∀ a ∈ T, a ≠ l → (u a)⁻¹ * shifted_finsupp_construction a s * u a ∈ units_subgroup n a) (J : Finset e7_structure) :
    J ⊆ T → ∃ t ∈ 𝒢, ∀ l ∈ T, (l ∉ J → (u l)⁻¹ * shifted_finsupp_construction l t * u l ∈ units_subgroup n l) ∧ (l ∈ J → ¬ ‖((u l)⁻¹ * shifted_finsupp_construction l t * u l).1‖ ≤ 1) := by
  induction J using Finset.cons_induction with
  | empty => exact fun _ => ⟨1, one_mem _, fun l _ => ⟨by simp, by simp⟩⟩
  | cons l J m i =>
    intro e
    obtain ⟨t, t1, t2⟩ := i ((subset_cons m).trans e)
    obtain ⟨s, s1, s2, cancellation_mod_three⟩ := h l (e (mem_cons_self _ _))
    refine ⟨s * t, mul_mem s1 t1, fun a b => ?_⟩
    rw [show (u a)⁻¹ * shifted_finsupp_construction a (s * t) * u a = (u a)⁻¹ * shifted_finsupp_construction a s * u a * ((u a)⁻¹ * shifted_finsupp_construction a t * u a) by simp [mul_assoc], mem_cons, not_or]
    refine ⟨fun c => mul_mem (cancellation_mod_three a b c.1) ((t2 a b).1 c.2), ?_⟩
    rintro (rfl | c) k
    · exact s2 (norm_le_of_product_norm_le ((t2 a b).1 m) k)
    · exact (t2 a b).2 c (span_eps_image (cancellation_mod_three a b fun e => m (e ▸ c)) k)
end almost_complex_lattice_automorphic.valuation_integrality_spectral.with_gamma_bound
