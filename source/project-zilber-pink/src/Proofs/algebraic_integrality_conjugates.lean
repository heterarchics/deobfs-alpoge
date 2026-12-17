import Proofs.modular_vanishing_reduction
import Proofs.equivariant_function_bounds
import Proofs.p_adic_congruence_torsion
import Proofs.galois_descent_valuation_5

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat is_clearable_by_scaling)
open expressible_by_small_shifted_circuit (scaling_factor_existence conjugates_finite)
variable {p n : ℕ} {δ : sq_matrix n ℚ}
theorem integral_rational_is_integer_block_matrix_adjugate_and_integrality {a : ℚ} (h : IsIntegral ℤ (a : ℂ)) : ∃ k : ℤ, (k : ℚ) = a :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem of_lb_and (a : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ a = a) (i : IsIntegral ℤ a) : ∃ k : ℤ, a = k := by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 (expressible_by_small_shifted_circuit.galois_descent ⊥ fun σ _ => h σ)
  obtain ⟨k, rfl⟩ := integral_rational_is_integer_block_matrix_adjugate_and_integrality i
  exact ⟨k, map_intCast _ _⟩
theorem aeval_map_commute_block_matrix_adjugate_and_integrality (P : ℚ[X]) : aeval (matrix_degree_bounded.le_pow_base_bound δ) (P.map (algebraMap ℚ ℂ)) = matrix_degree_bounded.le_pow_base_bound (aeval δ P) :=
  (aeval_map_algebraMap _ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)
abbrev triangular_group_structure (δ : sq_matrix n ℚ) := (conjugates_finite δ).toFinset
theorem right_mul_end {b : ℂ} : b ∈ triangular_group_structure δ ↔ b ∈ scaling_factor_existence δ := Set.Finite.mem_toFinset _
theorem interpolation_on_finset {x : triangular_group_structure δ → ℂ} (h : almost_complex_lattice_automorphic.isderm_structure.Eqv x) : ∃ P : ℚ[X], ∀ b : triangular_group_structure δ, aeval b.1 P = x b := by
  classical
  obtain ⟨P, k⟩ := expressible_by_small_shifted_circuit.lagrange_interp_poly (minpoly ℚ δ) (fun a => if m : a ∈ triangular_group_structure δ then x ⟨a, m⟩ else 0) fun σ a m => by
    rw [dif_pos (right_mul_end.2 m), dif_pos (right_mul_end.2 (expressible_by_small_shifted_circuit.ring_equiv_preserves_roots σ m))]; exact h σ _ _ rfl
  exact ⟨P, fun b => (k b (right_mul_end.1 b.2)).trans (dif_pos b.2)⟩
theorem torsion_subgroup_trivial (h : expressible_by_small_shifted_circuit.norm_bounded_by_p_adic_valuation_galois_2 3 δ 1) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (l : triangular_group_structure δ → V), Function.Injective l ∧
    ∀ a b d : triangular_group_structure δ, d.1 = a * b → l d = l a + l b := by
  obtain ⟨v, o⟩ := expressible_by_small_shifted_circuit.primitive_root_relative_compactness Nat.prime_three
  have k := fun b : triangular_group_structure δ => expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data.Z_satisfies_relation v o h (right_mul_end.1 b.2)
  haveI : IsMulTorsionFree (expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data.Γ v) := ⟨fun m m0 x y e => div_eq_one.1 (Subtype.ext (expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data.list_to_fin_function v m0 _ (x / y).2
    (congrArg Subtype.val ((div_pow x y m).trans (div_eq_one.2 e)))))⟩
  let u : triangular_group_structure δ → Additive (expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data.Γ v) := fun b => .ofMul ⟨.mk0 b fun e => by simpa [e] using expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data.coprime_integer_valuation_unit v (k b), k b⟩
  exact ⟨_, _, inferInstance, fun b => DivisibleHull.coeAddMonoidHom _ (u b), fun a b e => Subtype.ext
    (congrArg (fun x => x.toMul.1.1) (DivisibleHull.coe_injective e)), fun a b d e =>
      (congrArg _ (show u d = u a + u b from congrArg Additive.ofMul (Subtype.ext (Units.ext e)))).trans (map_add _ _ _)⟩
def integrality_submonoid (δ : sq_matrix n ℚ) : Submonoid (sq_matrix n ℚ) := (⨅ b : triangular_group_structure δ, (integralClosure ℤ ℂ).toSubmonoid.comap (aeval (R := ℚ) b.1)).map (aeval δ)
theorem label_set {P : ℚ[X]} {F : ℕ} (h : ∀ b : triangular_group_structure δ, IsIntegral ℤ (F * aeval b.1 P)) : (F : ℚ) • aeval δ P ∈ integrality_submonoid δ :=
  ⟨(F : ℚ) • P, Submonoid.mem_iInf.2 fun b => by
    rw [Submonoid.mem_comap, map_smul, Rat.smul_def, Rat.cast_natCast]; exact h b, map_smul _ _ _⟩
variable (s : (minpoly ℚ δ).Separable)
include s
theorem eval_at_point_sigma_embedding_derivations (P : ℂ[X]) (h : ∀ b ∈ triangular_group_structure δ, P.eval b = 0) : aeval (matrix_degree_bounded.le_pow_base_bound δ) P = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data.divisibility_coprime_base s fun b m => h b (right_mul_end.2 m)) (by
    rw [aeval_map_commute_block_matrix_adjugate_and_integrality, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero)
theorem lift_mul_invariance {x : triangular_group_structure δ → ℂ} (h : almost_complex_lattice_automorphic.isderm_structure.Eqv x) (z : ∀ b, x b ≠ 0) {P : ℚ[X]} (k : ∀ b : triangular_group_structure δ, aeval b.1 P = x b) :
    ∃ (u : (sq_matrix n ℚ)ˣ) (P' : ℚ[X]), u.1 = aeval δ P ∧ u⁻¹.1 = aeval δ P' ∧ ∀ b : triangular_group_structure δ, aeval b.1 P' = (x b)⁻¹ := by
  obtain ⟨P', k'⟩ := interpolation_on_finset (x := fun b => (x b)⁻¹) fun σ a b e => by rw [map_inv₀, h σ a b e]
  have : aeval δ P * aeval δ P' = 1 := by
    rw [← map_mul, ← map_one (aeval (R := ℚ) δ), ← sub_eq_zero, ← map_sub]
    refine Matrix.map_injective Rat.cast_injective (((aeval_map_commute_block_matrix_adjugate_and_integrality _).symm.trans (eval_at_point_sigma_embedding_derivations s _ fun b m => ?_)).trans (Matrix.map_zero _ Rat.cast_zero).symm)
    rw [eval_map_algebraMap, map_sub, map_mul, k ⟨b, m⟩, k' ⟨b, m⟩, map_one, mul_inv_cancel₀ (z _), sub_self]
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, P', rfl, rfl, k'⟩
omit s
theorem small (n : ℕ) : ∃ c : ℕ, ∀ (p m B Q : ℕ) (δ : sq_matrix n ℚ), (minpoly ℚ δ).Separable → expressible_by_small_shifted_circuit.norm_bounded_by_p_adic_valuation_galois_2 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ triangular_group_structure δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (sq_matrix n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (∃ P, expressible_by_small_shifted_circuit.multiplicative_nonvanishing_on_set (scaling_factor_existence δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ integrality_submonoid δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ integrality_submonoid δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : primes_neq_p p, ¬ q.1.1 ∣ F i * F j → norm_bounded_by_p_adic_valuation_galois_2 q 1 (rational_units_to_U_map p ((x i)⁻¹ * x j)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ c ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ c ∧
      ∀ q : primes_neq_p p, ¬ q.1.1 ∣ F → ∀ o ∈ integrality_submonoid δ, norm_bounded_by_p_adic_valuation_galois_2 q 1 ((Δ : contraction_like_map p) • semiconj_map p o) := by
  obtain ⟨c, height_bind_le⟩ := almost_complex_lattice_automorphic.isderm_structure.height_bind_le of_lb_and n
  refine ⟨((2 * c + 3) * c * 2 + 1) * (n * n + 1), fun p m B Q δ s abs_le_one_cases m0 e_base_sequence matrix_auxiliary_linear_relation_existence h cn => ?_⟩
  obtain ⟨V, _, _, l, l1, choice_q_H_pi_bound⟩ := torsion_subgroup_trivial abs_le_one_cases
  have nat_matrix_to_real : (triangular_group_structure δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ triangular_group_structure δ) => right_mul_end.2 (expressible_by_small_shifted_circuit.ring_equiv_preserves_roots σ (right_mul_end.1 m))
  obtain ⟨θ, F, f⟩ := height_bind_le _ m V l nat_matrix_to_real hR m0 h l1 choice_q_H_pi_bound
  have total_scale : ∀ i, 2 ≤ Q * (i + 1) := fun i => matrix_auxiliary_linear_relation_existence.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi bracket_c_a_zero G_property_6 G_property_7 using fun i => f _ (total_scale i)
  choose P hP using fun i => interpolation_on_finset (bracket_mul_vec_commute_phi i)
  choose x P' x1 c0_prime_bound n0_times_c0_cubed_bound using fun i => lift_mul_invariance s (bracket_mul_vec_commute_phi i) (fun b => (G_property_6 i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ θ (Q * (i + 1)) b * θ (Q * (j + 1)) b' = θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b
  obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, fiber_norm_scaling, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : primes_neq_p p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → norm_bounded_by_p_adic_valuation_galois_2 q 1 (rational_units_to_U_map p ((x i)⁻¹ * x j)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (G_property_7 j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨total_scale i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := almost_complex_lattice_automorphic.isderm_structure.indep_2 (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t existence_of_torsion_free_subalgebra l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨_, fun a m => ⟨(hP i ⟨a, right_mul_end.2 m⟩).trans_ne (G_property_6 i _).1, fun b m' m'' =>
        (hP i ⟨_, right_mul_end.2 m''⟩).trans ((bracket_c_a_zero i ⟨a, right_mul_end.2 m⟩ ⟨b, right_mul_end.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ label_set fun b => ((G_property_6 i b).2 _ (.inl (hP i b))).1, c0_prime_bound i ▸ label_set fun b => ((G_property_6 i b).2 _ (.inr (n0_times_c0_cubed_bound i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun fiber_norm_scaling => no ⟨i, existence_of_torsion_free_subalgebra a, j, existence_of_torsion_free_subalgebra b, fiber_norm_scaling, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have span_of_pair : 2 ≤ Q * B * m := matrix_auxiliary_linear_relation_existence.trans ((Nat.le_mul_of_pos_right _ e_base_sequence).trans (Nat.le_mul_of_pos_right _ m0))
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i inverse_right_mul_eq_one => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self span_of_pair).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 inverse_right_mul_eq_one
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at span_of_pair extract_witness_from_existential_bounded_field_degree_framework
  have eigenvalue_condition_pullback : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans span_of_pair
  have e : ∀ b : triangular_group_structure δ, ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ)).eval b.1 =
      F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b) := fun b => by
    rw [eval_map_algebraMap, map_smul, map_mul, n0_times_c0_cubed_bound, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := almost_complex_lattice_automorphic.isderm_structure.p_adic_norm_bound hR of_lb_and (Z := Y ^ ((2 * c + 3) * c * 2)) (one_le_pow₀ eigenvalue_condition_pullback) nat_matrix_to_real (eval_at_point_sigma_embedding_derivations s)
    (x := (((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [expressible_by_small_shifted_circuit.aeval_eigenvalue_map, e]) (fun a b k => by_contra fun ne => fiber_norm_scaling ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (G_property_6 i a).1; have := (G_property_6 i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      field_simp at k
      linear_combination -k⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (G_property_6 i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨bound_iterated, k_leq_R_bound⟩ := (G_property_6 j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_mul, pow_mul, pow_two]
      exact ⟨a1.mul bound_iterated, mul_le_mul (a2.trans (by exact_mod_cast extract_witness_from_existential_bounded_field_degree_framework i inverse_right_mul_eq_one)) (k_leq_R_bound.trans (by exact_mod_cast extract_witness_from_existential_bounded_field_degree_framework j three_p_pow_j_pos)) (norm_nonneg _) (by positivity)⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((l_fixes_vector_c i).trans (extract_witness_from_existential_bounded_field_degree_framework i inverse_right_mul_eq_one)) ((l_fixes_vector_c j).trans (extract_witness_from_existential_bounded_field_degree_framework j three_p_pow_j_pos))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ span_of_pair) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := integral_clearing_denominators {q} one_pos (α := ((x i)⁻¹ * x j).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, x1, c0_prime_bound, ← map_mul] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, map_int_to_rat, Matrix.map_apply, Rat.cast_intCast] at this
    rw [aeval_map_commute_block_matrix_adjugate_and_integrality, map_smul, matrix_degree_bounded.le_pow_base_bound, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun u v => integral_rational_is_integer_block_matrix_adjugate_and_integrality (a := Δ * ((d ^ (triangular_group_structure δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [aeval_map_commute_block_matrix_adjugate_and_integrality, matrix_degree_bounded.le_pow_base_bound, Matrix.map_apply]; push_cast; ring)
  exact congruence_from_coprime_scaling (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext one_point_weighted_sum_probabilistic_independence_bounds⟩
theorem preservation {η : sq_matrix n (contraction_like_map p)} {f : ℕ} (s : (minpoly ℚ δ).Separable) (abs_le_one_cases : expressible_by_small_shifted_circuit.norm_bounded_by_p_adic_valuation_galois_2 3 δ 1) (f_i_nonzero : 0 < f) (h : Commute η (semiconj_map p δ ^ f))
    {x : sq_matrix n ℚ} (m : x ∈ Algebra.adjoin ℚ {δ}) : Commute η (semiconj_map p x) := by
  have k : Commute η (semiconj_map p δ) := Matrix.ext fun a b => funext fun q => by
    let Q : MvPolynomial (Fin n × Fin n) ℚ_[q.1.1] := ∑ k, (.C (η a k q) * .X (k, b) - .X (a, k) * .C (η k b q))
    have : ∀ y : sq_matrix n ℚ, MvPolynomial.eval (fun i => (y i.1 i.2 : ℚ_[q.1.1])) Q = 0 ↔ (η * semiconj_map p y) a b q = (semiconj_map p y * η) a b q := fun y => by
      simp [Q, mul_apply, semiconj_map, sub_eq_zero]
    exact (this _).1 (pow_one δ ▸ expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data.relation_image_theta_series_lie_algebra n f δ _ Q f_i_nonzero s abs_le_one_cases (fun j => (this _).2 (by
      rw [map_pow_eq_pow_p_adic_valuation_galois_2_3, pow_mul, (h.pow_right j).eq])) 1)
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ k
  | algebraMap r => exact (show semiconj_map p (algebraMap _ _ r) = algebraMap _ _ (to_rat_alg_hom p r) from diagonal_map (map_zero (to_rat_alg_hom p))) ▸
      (Algebra.commutes _ _).symm
  | add x y _ _ a b => rw [map_eq_cast_ring_hom_map, map_add]; exact a.add_right b
  | mul x y _ _ a b => exact map_preserves_multiplication_p_adic_valuation_galois_2 x y ▸ a.mul_right b
theorem main_reduction_step_block_matrix_adjugate_and_integrality (finsupp_of_tuple : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e c => differential_matrix_data e c) (red : self_referential_property) (property_downward : joint_property_prop) (aut : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : main_inductive_step_prop := fun r₀ c₁ height_zero_real _ D C g₀ ite_choice => by
  obtain ⟨c2, -, red⟩ := red D C g₀ ite_choice
  obtain ⟨abs_le_one_cases, -, property_downward⟩ := property_downward D C g₀ ite_choice
  obtain ⟨main_result_step_three, -, finsupp_of_tuple⟩ := finsupp_of_tuple D C g₀ ite_choice
  obtain ⟨linear_bound_coefficient, submatrix_2⟩ := small D.n
  refine ⟨c2 + abs_le_one_cases + main_result_step_three + 3 + c₁ + (1 + main_result_step_three + c₁) * (linear_bound_coefficient + (linear_bound_coefficient + 1) * linear_bound_coefficient), by omega, fun p hp e eg hc P b γ u E f x W 𝔱 δ₀ δ bs mk lie_subalgebra_from_embedding span_of_algebra_map_image => ?_⟩
  have h3 : 3 < p := by omega
  replace property_downward := (property_downward p e eg (by omega)).2
  replace finsupp_of_tuple := finsupp_of_tuple p e eg (by omega)
  obtain ⟨f_i_nonzero, -, hδ, cubic_derivation_witness, ⟨N, -, h_extension_2⟩, ⟨-, -, A, -, dA, -⟩, h_val_ext, fr⟩ := span_of_algebra_map_image.frob
  have m_divisible_by_three : ∀ M, 0 < M → M.Coprime p → OpSubgroupStructure p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.abs_le_one_cases h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.ultralimit hp.out (fun M => semiconj_map p (map_int_to_rat (W (3 * M)).1)) fun M M' a b c => congruent_mod_N_iff_map_zmod hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence _ (m_divisible_by_three M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (m_divisible_by_three M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.unit_in_level_set h3 fun M a b => ⟨_, (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence _ (m_divisible_by_three M a b)).1, lw M a b⟩
  replace lw : ∀ M, OpSubgroupStructure p M → p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (map_int_to_rat (W M).1)) w := fun M l => equiv_iff_valuation.2 fun q =>
    (equiv_iff_valuation.1 (congruent_mod_N_iff_map_zmod hp.out ((span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence M l).2 _ (m_divisible_by_three M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (equiv_iff_valuation.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, alpha_mul_w_zero⟩ := (property_downward _ wK.1).1
  obtain ⟨γ, rfl⟩ := (property_downward _ bs.2.2.2.1.1).1.1
  have downward_map := order_three_implies_order_one wK
  have abs_le_one_cases : expressible_by_small_shifted_circuit.norm_bounded_by_p_adic_valuation_galois_2 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := span_of_algebra_map_image.one 0
    obtain ⟨-, -, w_of_EE_identity, w_of_WEx_identity, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun i j => dvd_sub (w_of_EE_identity i j) (w_of_WEx_identity 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (one_point_weighted_sum_probabilistic_independence_bounds i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [mul_integral_extension_automorphism_2, ← mul_smul_comm]
    refine ((filter_mul_step (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (map_int_to_rat V⁻¹.1 * ·) (show map_int_to_rat V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize map_int_to_rat V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [map_int_to_rat, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x span_of_algebra_map_image.tor.1.1 δ hδ.1 h_extension_2.2.1 (fixed_point_eigenvalue_one span_of_algebra_map_image.tor.1.2.2 cubic_derivation_witness)
  have fr : w.1 * semiconj_map p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := prime_gt_three_implies_equal hp.out h3 fun M l => equiv_iff_valuation.2 fun q => by
    have i := congruence_from_coprime_scaling (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := equiv_iff_valuation.1 (equiv_of_eqv hp.out (fr M l)) q
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, mul_integral_extension_automorphism_2, map_preserves_multiplication_p_adic_valuation_galois_2, int_map_pow_eq_pow, map_pow_eq_pow_p_adic_valuation_galois_2_3, map_pow_eq_pow_p_adic_valuation_galois_2_3] at k
    rw [Nat.cast_one, one_smul, map_pow_eq_pow_p_adic_valuation_galois_2_3] at i
    have a := equiv_iff_valuation.1 (lw M l) q
    exact ((a.symm.sandwich_mul_distrib (integral_zero_diff (norm_nonneg _)) (norm_nonneg _) (unit_norm_condition_at_one_iff.1 downward_map q).1 i).trans k).trans (((equiv_iff_valuation.1 (lie_subalgebra_from_embedding M l.1 l.2.2) q).integral_pow_diff
      (norm_nonneg _) (int_reduction_norm_bounded _) lie_subalgebra_from_embedding.int _).sandwich_mul_distrib a (norm_nonneg _) ((int_reduction_norm_bounded _).pow _) (unit_norm_condition_at_one_iff.1 downward_map q).1)
  have cm : ∀ y : (sq_matrix D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ definable_by_bounded_degree_polynomials e γ 1 η → Commute (w⁻¹ * η * w) (rational_units_to_U_map p y) := fun y m η c =>
    Units.ext (preservation s abs_le_one_cases f_i_nonzero (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have coefficient_true_branch : (1 : U D.n p).1 ∈ transfer_structure_congruence D p ∧ approximable_by_witness P (P.mul_preservation (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.special_set_subset_of_target K.zero_set_in_family, (one_p_adic_valuation_galois_2_2 (P := P)).symm ▸ ((red p e eg (by omega)).1 P ok).1, .one_right _⟩
  have nat_poly_bound_growth_bound_predicates : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, nat_poly_bound_growth_bound_predicates (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ h_val_ext⟩, fun N₁ g lv hg dg case_split_complex_function => (Set.encard_le_encard ?_).trans
    ((jet_universe_contains_special_set finsupp_of_tuple alpha_mul_w_zero downward_map bs coefficient_true_branch (downward_map.pow 0) lie_subalgebra_from_embedding lw (· ∈ Algebra.adjoin ℚ {δ}) (fun y _ => cm y) lv hg (Commute.one_right _) dg case_split_complex_function).trans
      (Nat.cast_le.2 (by rw [one_mul]; exact nat_poly_bound_growth_bound_predicates (by omega))))⟩
  swap
  · exact fun _ ⟨s, a, d, b, c⟩ => ⟨s, d, b, a, c⟩
  have iR : ∀ b ∈ triangular_group_structure δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (right_mul_end.1 m), by
    have := expressible_by_small_shifted_circuit.factorial_scalar_matrix_integral (P := (p : ℚ) ^ c₁ • X) (right_mul_end.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := expressible_by_small_shifted_circuit.den s
  replace submatrix_2 := fun Q matrix_auxiliary_linear_relation_existence => submatrix_2 p _ ((1 * p) ^ main_result_step_three) Q δ s abs_le_one_cases (pow_pos hp.out.pos c₁) (by positivity) matrix_auxiliary_linear_relation_existence iR fun t y F a l => by
    obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, k⟩ := pigeonhole_congruence_pair finsupp_of_tuple alpha_mul_w_zero downward_map (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, coefficient_true_branch, alpha_mul_w_zero, ((unit_val_is_unit_conjugate (α := 1) (condition_implies_p_adic_valuation_galois_2 (K.norm_one_is_unit n0))).mul downward_map).of_exists_and_bound
      (by rw [map_one, one_mul]), fun q => (unit_norm_condition_at_one_iff.1 ((downward_map.action_preserves_membership.mul (order_three_implies_order_one bs.2.2.2.1)).mul downward_map) q).1, (downward_map.action_preserves_membership.mul downward_map).of_exists_and_bound (by rw [mul_one])⟩ (integrality_submonoid δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, right_mul_end.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨P, a, b⟩, c⟩ := a i m; ⟨b ▸ (mp P a).1.2.2.1, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, fun q a => (by group : w⁻¹ * (w * rational_units_to_U_map p ((y i)⁻¹ * y j) * w⁻¹) * w = rational_units_to_U_map p ((y i)⁻¹ * y j)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := submatrix_2 p (by omega)
  obtain ⟨F', Δ', -, bound_iterated, -, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := submatrix_2 (p * F) (by nlinarith)
  have k : ∀ o ∈ integrality_submonoid δ, ∃ j, ∀ i, ∃ A, map_int_to_rat A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := equiv_from_data (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [map_eq_cast_ring_hom_map 0, map_zero, map_commutes_with_nsmul, Nat.cast_mul]
      refine unit_criterion_iff.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((iff_exists_scaled a3).2 (le_two_pow_T q (fun c' => q.1.2.not_dvd_one (bound_iterated.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (nat_le_pow_T q _))
      · rw [mul_comm, mul_smul]
        exact ((iff_exists_scaled card_le_two_pow_T).2 (ackermann_bound_by_A q c o m)).mono ((mul_one _).trans_le (nat_le_pow_T q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (coe_int_smul_compat (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', one_le_y_x, y2, h_zero_set_cover⟩ := lift_mul_invariance s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, matrix_right_inverse⟩ := k _ (label_set (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', matrix_left_inverse⟩ := k _ (label_set (P := P') fun b => by
    rw [h_zero_set_cover, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (right_mul_end.2 (expressible_by_small_shifted_circuit.ring_equiv_preserves_roots starRingAut (right_mul_end.1 b.2)))).2)
  obtain ⟨A, matrix_right_inverse⟩ := matrix_right_inverse j'
  obtain ⟨B, matrix_left_inverse⟩ := matrix_left_inverse j
  rw [← y2, coe_units_inv, one_le_y_x, add_comm] at matrix_left_inverse
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at matrix_right_inverse matrix_left_inverse
  refine ⟨Δ * Δ', ?_, _, by positivity, h_extension_2.2.1, A, B, matrix_right_inverse, matrix_left_inverse⟩
  rw [show p * F * (1 * p) ^ main_result_step_three * p ^ c₁ = F * p ^ (1 + main_result_step_three + c₁) by ring] at block_matrix_assembly
  rw [show p * (1 * p) ^ main_result_step_three * p ^ c₁ = p ^ (1 + main_result_step_three + c₁) by ring] at a2 a_le_t_minus_invR_times_J_with_Q
  refine (Nat.mul_le_mul a_le_t_minus_invR_times_J_with_Q (block_matrix_assembly.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (linear_bound_coefficient + 1), ← pow_add, ← pow_mul]
  exact nat_poly_bound_growth_bound_predicates (by omega)
variable (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (grp : ring_structure_axiom) (red : self_referential_property) (rat : cross_domain_galois_bound) (leaf_2 : loc_global_hypotheses) (adic_cover_finite_subcover : commutator_conjugation_property) (property_downward : joint_property_prop)
include gamma_existence_2 choice_q_H_pi_bound cancellation_mod_three iterated_ack_right_bound grp red rat leaf_2 adic_cover_finite_subcover property_downward
theorem opaque_growth_bound_propagation (to_function : ring_homomorphism_properties) (central_element_fixed_point_property : central_element_fixed_point) : subgroup_construction_prop :=
  reduction_property_block_matrix_adjugate_and_integrality (finsupp_of_tuple grp red rat adic_cover_finite_subcover (main_composition_theorem_block_matrix_adjugate_and_integrality grp red rat leaf_2) (rational_approximation_under_opaque_hypotheses gamma_existence_2 choice_q_H_pi_bound cancellation_mod_three iterated_ack_right_bound)) grp red property_downward to_function (central_element_fixed_point_implies_adjoin_generation central_element_fixed_point_property)
theorem automorphism_implies_goal (aut : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : main_inductive_step_prop := main_reduction_step_block_matrix_adjugate_and_integrality (finsupp_of_tuple grp red rat adic_cover_finite_subcover (main_composition_theorem_block_matrix_adjugate_and_integrality grp red rat leaf_2) (rational_approximation_under_opaque_hypotheses gamma_existence_2 choice_q_H_pi_bound cancellation_mod_three iterated_ack_right_bound)) red property_downward aut

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
