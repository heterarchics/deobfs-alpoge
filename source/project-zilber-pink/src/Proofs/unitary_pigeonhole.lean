import Proofs.padic_root_norm

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix data_bundle_almost_complex_lattice_automorphic
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat is_clearable_by_scaling)
open fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds (factorial_power_bound_inductive_growth_and_conjugacy_bounds)
section
variable {n p : ℕ}
theorem divisibility_scalar_extension {q : primes_neq_p p} {N M : ℕ} {a : sq_matrix n (contraction_like_map p)} (d : N ∣ M) (h : norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N : contraction_like_map p) • a)) : norm_bounded_by_p_adic_valuation_galois_2 q 1 ((M : contraction_like_map p) • a) := fun i j =>
  ((norm_mul (M : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_right (norm_monotone_divisibility q d) (norm_nonneg _))).trans
    ((norm_mul (N : ℚ_[q.1.1]) _).symm.trans_le (h i j))
theorem commute_conjugate_swap {G : Type} [Group G] {w η t : G} (h : Commute (w⁻¹ * η * w) t) : Commute η (w * t * w⁻¹) := by
  have := h.map (MulAut.conj w)
  rwa [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
theorem finite_subgroup_with_torsion_and_centralizer {ι : Type} (t : ι → U n p) (Z : U n p → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, (∃ M, ∀ k : ℕ, dual_basis_pair_for_submodule M (t i ^ k)) ∧ Z (t i) ∧ ∀ η, Z η → Commute η (t i)) :
    ∃ (T : Subgroup (U n p)) (N : ℕ), (∀ i ∈ s, t i ∈ T) ∧ ∀ a ∈ T, dual_basis_pair_for_submodule N a ∧ ∀ η, Z η → Commute η a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, 1, by simp, by
      rintro _ rfl
      exact ⟨unit_norm_condition_at_one_iff.2 fun _ => ⟨rho_identity_quotient_lift_trivial, rho_identity_quotient_lift_trivial⟩, fun _ _ => .one_right _⟩⟩
  | cons i s m ih =>
    obtain ⟨T, N, a, b⟩ := ih fun j k => h j (Finset.mem_cons_of_mem k)
    obtain ⟨⟨M, c⟩, z, d⟩ := h i (Finset.mem_cons_self _ _)
    refine ⟨⟨⟨⟨{x | ∃ a ∈ T, ∃ k : ℤ, x = a * t i ^ k}, ?_⟩, 1, one_mem _, 0, by simp⟩, ?_⟩, N * M,
      (Finset.forall_mem_cons _ _).2 ⟨⟨1, one_mem _, 1, by simp⟩, fun j k => ⟨_, a j k, 0, by simp⟩⟩, ?_⟩
    · rintro _ _ ⟨x, u, k, rfl⟩ ⟨y, v, l, rfl⟩
      exact ⟨_, mul_mem u v, k + l, by rw [_root_.zpow_add, (((b y v).2 _ z).zpow_left k).mul_mul_mul_comm]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      exact ⟨_, inv_mem u, -k, by rw [← (((b x u).2 _ z).zpow_left k).eq, _root_.mul_inv_rev, _root_.zpow_neg]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      refine ⟨(b x u).1.mul ?_, fun η e => ((b x u).2 η e).mul_right ((d η e).zpow_right k)⟩
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [(c k).of_exists_and_bound (_root_.zpow_natCast _ _).symm, (c k).action_preserves_membership.of_exists_and_bound (by rw [_root_.zpow_neg, _root_.zpow_natCast])]
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ}
theorem p_power_coprime_condition {x : (sq_matrix D.n ℚ)ˣ} {d : ℕ} (h : D.Hom D x.1) (d0 : 0 < d) (a : ∃ A, map_int_to_rat A = (d : ℚ) • x.1) (b : ∃ A, map_int_to_rat A = (d : ℚ) • x⁻¹.1) :
    matrix_degree_bounded.multiplier_structure D D d x.1 := K.iff_integral_extension_automorphism.2 ⟨d0, coe_units_inv x ▸ x.mul_inv, h, B.hom_of_inverse_matrix h ((isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero, a,
  coe_units_inv x ▸ b⟩

theorem main_inductive_claim_pigeonhole : fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.property_with_bound := fun D C p hp e h3 c1 c2 abs_le_one_cases main_result_step_three linear_bound_coefficient grp red rat adic_cover_finite_subcover main_composition_theorem_block_matrix_adjugate_and_integrality P γ θ g N N₁ N₂ T ⟨⟨b, bs⟩, coefficient_true_branch, hg⟩ energy_function_graded_submodule_complex_bounds hT ι s t ht l =>
    by_contra fun no => by
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => (red.2.1 P Q).2
  have d_composed := conjugate_satisfies_predicate_block_matrix_adjugate_and_integrality hp.out hg.2.1 (order_three_implies_order_one bs.2.2.2.1) hg.2.2.1
  have gamma_is_integer_matrix : definable_by_bounded_degree_polynomials e γ θ γ := ⟨approximation_subgroup_membership_from_level3 bs.2.2.2.1, .refl _, coefficient_true_branch.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | definable_by_bounded_degree_polynomials e γ θ η ∧ approximable_by_witness P (P.mul_preservation η.1) ∧ ∃ t ∈ T, dual_basis_pair_for_submodule 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (mul_p_adic_valuation_galois_2_5 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').of_exists_and_bound (conjugate_product_simplify ((hT _ c').2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (one_p_adic_valuation_galois_2_2 (P := P)).symm ▸ (r2 _ _ coefficient_true_branch.2.1).2.1 _ (.inl (r2 _ _ coefficient_true_branch.2.1).1), 1, T.one_mem,
        (d_composed.pow 0).of_exists_and_bound (by group)⟩ }
  have hS := main_composition_theorem_block_matrix_adjugate_and_integrality P b γ (S.map (Units.coeHom _)) (N₂ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).1.action_preserves_membership.mul ((hg.2.1.mul d).mul hg.2.1.action_preserves_membership)).of_exists_and_bound (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have := almost_complex_lattice_automorphic.isderm_structure.indep_2 s (fun i j => ∃ η ∈ S, dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g)) (B := (3 * N * p) ^ main_result_step_three) (fun s' at_5 l => ?_) fun j _ =>
    ⟨(encard_injection_bound _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.action_preserves_membership).of_exists_and_bound (by group))).trans hS,
      (encard_injection_bound _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.action_preserves_membership.mul d).of_exists_and_bound (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have c0_prime_bound : 3 * N * p ≤ N * p * (N * p) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have n0_times_c0_cubed_bound : 2 * p ^ linear_bound_coefficient + 1 ≤ N * p * (N * p) ^ linear_bound_coefficient := (show _ ≤ 3 * p ^ linear_bound_coefficient by have := pow_pos hp.out.pos linear_bound_coefficient; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    exact l.not_ge (this.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left c0_prime_bound _) n0_times_c0_cubed_bound).trans_eq (by generalize N * p = X; ring)))
  have zero_label := fun i (m : i ∈ s') => (ht i (at_5 m)).1
  have key : ∀ i x M, Commute x (t i) → dual_basis_pair_for_submodule M (g⁻¹ * x * g) → unit_norm_condition_p_adic_valuation_galois_2 M ((t i * g).1⁻¹ * x.1 * (t i * g).1) :=
    fun i x M c d => coe_units_inv (t i * g) ▸ d.of_exists_and_bound (y := (t i * g)⁻¹ * x * (t i * g)) (by
      conv_lhs => rw [← c.symm.inv_mul_cancel]
      group) rfl
  obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, κ, splitting_field_prop, h⟩ := adic_cover_finite_subcover _ _ γ θ ι _ (fun _ => P) (fun i => (t i * g).1) ⟨three_pos, dvd_rfl, K.abs_le_one_cases h3⟩
    l coefficient_true_branch.1 fun i m => ⟨(rat P b γ bs).1, coefficient_true_branch.2.1, K.target_set_mul_closed (ht i (at_5 m)).2 energy_function_graded_submodule_complex_bounds, key i γ 1 ((hT _ (zero_label i m)).2 _ (.inr gamma_is_integer_matrix)) d_composed,
      key i θ N ((hT _ (zero_label i m)).2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ splitting_field_prop
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h
  have d : dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * (t i * g * κ * (t j * g)⁻¹) * t j) * g) := (order_three_implies_order_one splitting_field_prop).of_exists_and_bound (by group)
  have z : definable_by_bounded_degree_polynomials e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _, T.mul_mem (T.inv_mem (zero_label i inverse_right_mul_eq_one)) (zero_label j three_p_pow_j_pos),
    d.of_exists_and_bound (by rw [mul_assoc (t i)⁻¹, ((hT _ (zero_label j three_p_pow_j_pos)).2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

section
variable [hp : Fact p.Prime] (map_preserves_matrix : E.nilpotent_exp_approximation) (implies_E : E.is_constructible_curve D) (h3 : 3 < p)
include map_preserves_matrix implies_E h3
theorem complement_mul_mu {x : (sq_matrix D.n ℚ)ˣ} {F N₁ : ℕ} (hx : D.Hom D x.1) (sp : (minpoly ℚ x.1).Separable) (ackermann_13 : 0 < F) (n0 : 0 < N₁)
    {𝒪 : Submonoid (sq_matrix D.n ℚ)} (b : ∀ o ∈ 𝒪, ∃ A, map_int_to_rat A = (N₁ : ℚ) • o) (o : (F : ℚ) • x.1 ∈ 𝒪 ∧ (F : ℚ) • x⁻¹.1 ∈ 𝒪) :
    ∃ t : U D.n p, t.1 ∈ transfer_structure_congruence D p ∧ (∀ q : primes_neq_p p, ¬ q.1.1 ∣ F → ev q t = ev q (rational_units_to_U_map p (x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n))) ∧
      (∀ η, Commute η (rational_units_to_U_map p x) → Commute η t) ∧ ∃ M, ∀ k : ℕ, dual_basis_pair_for_submodule M (t ^ k) := by
  classical
  choose τ t1 t2 j sum_bounded_by_next_growth using fun q : primes_neq_p p => fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.separable_element_conjugacy_bound_instance _ D.L q.1.1 (ev q (rational_units_to_U_map p x)) (L.M_nonsingular D.mem) (ad_intertwining_map _ (ad_intertwining_map _ hx.1))
    ⟨_, sp.map (f := algebraMap ℚ _), by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℚ_[q.1.1]).mapMatrix x.1 _).trans (by rw [minpoly.aeval, map_zero])⟩
  have ind : ∀ S : Finset (primes_neq_p p), ∃ σ : U D.n p, σ.1 ∈ transfer_structure_congruence D p ∧ ∀ q, ev q σ = if q ∈ S then τ q else 1 := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact ⟨1, K.special_set_subset_of_target K.zero_set_in_family, by simp⟩
    | cons q S m ih =>
      obtain ⟨σ, a, c⟩ := ih
      obtain ⟨ρ, r1, r2⟩ := B.exists_tau_in_set_satisfying_relation h3 map_preserves_matrix implies_E (t1 q)
      obtain ⟨ρ, rfl⟩ := (B.mem_set_implies_property h3 r1).1
      refine ⟨σ * ρ, K.target_set_mul_closed a r1, fun q' => ?_⟩
      rw [map_mul, c]
      obtain rfl | ne := eq_or_ne q' q
      · rw [if_neg m, if_pos (Finset.mem_cons_self _ _), one_mul]; exact Units.ext r2.1
      · rw [show ev q' ρ = 1 from Units.ext (r2.2 q' ne), mul_one]; simp [ne]
  obtain ⟨S, hS⟩ : ∃ S : Finset (primes_neq_p p), ∀ q, q ∈ S ↔ q.1.1 ∣ F := ⟨F.divisors.preimage (·.1.1) fun _ _ _ _ e => Subtype.ext (Subtype.ext e),
    fun q => Finset.mem_preimage.trans (Nat.mem_divisors.trans (and_iff_left ackermann_13.ne'))⟩
  obtain ⟨σ, a, c⟩ := ind S
  have e1 : ∀ q : primes_neq_p p, ¬ q.1.1 ∣ F → ev q (rational_units_to_U_map p x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * σ) = ev q (rational_units_to_U_map p (x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)) := fun q m => by
    rw [map_mul, c, if_neg (mt (hS q).1 m), mul_one, map_pow (rational_units_to_U_map p)]
  refine ⟨rational_units_to_U_map p x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * σ, K.target_set_mul_closed (B.mem_set_pow_closed (K.alpha_construction_in_target_set (p_power_coprime_condition hx (mul_pos n0 ackermann_13) (by rw [Nat.cast_mul, mul_smul]; exact b _ o.1)
    (by rw [Nat.cast_mul, mul_smul]; exact b _ o.2))) _) a, e1, fun η k => (k.pow_right _).mul_right (Units.ext (eigenvector_separation fun q =>
      congrArg Units.val (show ev q _ = ev q _ from ?_))), N₁ * ∏ q ∈ S, q.1.1 ^ j q, fun k => omega_T_property.2 ⟨mul_pos n0 (Finset.prod_pos fun q _ =>
        pow_pos q.1.2.pos _), fun q => ?_⟩⟩
  · rw [map_mul, map_mul, c]
    split_ifs
    exacts [t2 q _ (k.map (ev q)), Commute.one_right _]
  by_cases m : q.1.1 ∣ F
  · have e2 : ev q ((rational_units_to_U_map p x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * σ) ^ k) = (ev q (rational_units_to_U_map p x) ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * τ q) ^ k := by
      rw [map_pow, map_mul, c, if_pos ((hS q).2 m), map_pow]
    have : ∀ y : U D.n p, (∀ u v, ‖(ev q y).1 u v‖ ≤ q.1.1 ^ j q) → norm_bounded_by_p_adic_valuation_galois_2 q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : contraction_like_map p) • y.1) := fun y r =>
      divisibility_scalar_extension ((Finset.dvd_prod_of_mem (fun q : primes_neq_p p => q.1.1 ^ j q) ((hS q).2 m)).mul_left _) fun u v =>
        ((norm_mul ((q.1.1 ^ j q : ℕ) : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_left (r u v) (norm_nonneg _))).trans_eq (by
          rw [Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.1.2.ne_zero), one_pow])
    exact ⟨this _ fun u v => e2 ▸ (sum_bounded_by_next_growth q k u v).1, this _ fun u v => by rw [map_inv, e2]; exact (sum_bounded_by_next_growth q k u v).2⟩
  have : ∀ (y : (sq_matrix D.n ℚ)ˣ) t, (F : ℚ) • y.1 ∈ 𝒪 → ev q (rational_units_to_U_map p (y ^ (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * k))) = ev q t →
      norm_bounded_by_p_adic_valuation_galois_2 q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : contraction_like_map p) • t.1) := fun y t r e => divisibility_scalar_extension (dvd_mul_right _ _) (eval_preserves_congruence_block_matrix_adjugate_and_integrality e
    (congruence_from_coprime_scaling (F := F ^ (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * k)) (fun d => m (q.1.2.dvd_of_dvd_pow d)) (b _ (by
      rw [Nat.cast_pow, Units.val_pow_eq_pow_val, ← smul_pow]; exact pow_mem r _))))
  have e2 : ev q (rational_units_to_U_map p (x ^ (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * k))) = ev q ((rational_units_to_U_map p x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * σ) ^ k) := by rw [map_pow _ _ k, e1 q m, pow_mul, map_pow _ _ k, map_pow _ _ k]
  exact ⟨this x _ o.1 e2, this x⁻¹ _ o.2 (by rw [inv_pow, map_inv, map_inv, map_inv, e2])⟩

variable {e : p_adic_data_structure D C p} {P : triplet_structure e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.differential_matrix_data e c) (hw : w.1 ∈ transfer_structure_congruence D p) (downward_map : dual_basis_pair_for_submodule 1 w)
include h hw downward_map
theorem pigeonhole_eigenvalue_collision (d : quaternion_structure e P γ θ g N N₁) (energy_function_graded_submodule_complex_bounds : g.1 ∈ transfer_structure_congruence D p) (𝒪 : Submonoid (sq_matrix D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, map_int_to_rat A = (N₁ : ℚ) • o) {ι : Type}
    (s : Finset ι) (x : ι → (sq_matrix D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, (D.Hom D (x i).1 ∧ (minpoly ℚ (x i).1).Separable ∧ 0 < F i ∧
      ∀ j ∈ s, Commute (rational_units_to_U_map p (x j)) (rational_units_to_U_map p (x i))) ∧ (∀ η, η = θ ∨ definable_by_bounded_degree_polynomials e γ θ η → Commute (w⁻¹ * η * w) (rational_units_to_U_map p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : primes_neq_p p, ¬ q.1.1 ∣ F i * F j → norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * (w * rational_units_to_U_map p ((x i ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)⁻¹ * x j ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) * w⁻¹) * g).1 ∧
        norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * (w * rational_units_to_U_map p ((x j ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)⁻¹ * x i ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) * w⁻¹) * g).1 := by
  choose! t t1 t2 sum_bounded_by_next_growth M opaque_implication_3 using fun i m => complement_mul_mu map_preserves_matrix implies_E h3 (hx i m).1.1 (hx i m).1.2.1 (hx i m).1.2.2.1 d.hg.2.1.1 b (hx i m).2.2
  obtain ⟨T, N₂, T1, iterated_tower_bounds⟩ := finite_subgroup_with_torsion_and_centralizer (fun i => w * t i * w⁻¹) (fun η => (η = θ ∨ definable_by_bounded_degree_polynomials e γ θ η) ∨ ∃ j ∈ s, η = w * t j * w⁻¹) s fun i m =>
    ⟨⟨M i, fun k => ((downward_map.mul (opaque_implication_3 i m k)).mul downward_map.action_preserves_membership).of_exists_and_bound conj_pow.symm⟩, .inr ⟨i, m, rfl⟩, fun η a => commute_conjugate_swap (sum_bounded_by_next_growth i m _ (a.elim
      ((hx i m).2.1 η) fun ⟨j, m', a⟩ => by
        rw [a, show w⁻¹ * (w * t j * w⁻¹) * w = t j by group]
        exact (sum_bounded_by_next_growth j m' _ ((hx j m').1.2.2.2 i m)).symm))⟩
  obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, r⟩ := h P γ θ g N N₁ N₂ T d energy_function_graded_submodule_complex_bounds (fun t m => ⟨(iterated_tower_bounds t m).1, fun η a => (iterated_tower_bounds t m).2 η (.inl a)⟩) ι s _
    (fun i m => ⟨T1 i m, K.target_set_mul_closed (K.target_set_mul_closed hw (t1 i m)) (coe_units_inv w ▸ (K.inverse_in_units_set h3 hw).2)⟩) l
  refine ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, fun q a => ?_⟩
  have a1 := t2 i inverse_right_mul_eq_one q fun b => a (b.mul_right _)
  have a2 := t2 j three_p_pow_j_pos q fun b => a (b.mul_left _)
  have : ∀ i j, ev q (t i) = ev q (rational_units_to_U_map p (x i ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)) → ev q (t j) = ev q (rational_units_to_U_map p (x j ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)) →
      dual_basis_pair_for_submodule 1 (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) → norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * (w * rational_units_to_U_map p ((x i ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)⁻¹ * x j ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) * w⁻¹) * g).1 :=
    fun i j a b r u v => eval_injective_on_entries (show ev q (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) =
      ev q (g⁻¹ * (w * rational_units_to_U_map p ((x i ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)⁻¹ * x j ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) * w⁻¹) * g) by simp only [map_mul, map_inv, a, b]) u v ▸ (unit_norm_condition_at_one_iff.1 r q).1 u v
  exact ⟨this i j a1 a2 (r.of_exists_and_bound (by group)), this j i a2 a1 (r.action_preserves_membership.of_exists_and_bound (by group))⟩
theorem encard_bound_specialized_sets {b u} {W : ℕ → gl_int D.n} (bs : cartan_matrix_condition P b γ.1) (coefficient_true_branch : θ.1 ∈ transfer_structure_congruence D p ∧ approximable_by_witness P (P.mul_preservation θ.1) ∧ Commute γ θ) (h_total_degree_6 : dual_basis_pair_for_submodule N θ) (lie_subalgebra_from_embedding : structure_good_function u γ.1)
    (lw : ∀ M, OpSubgroupStructure p M → p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (map_int_to_rat (W M).1)) w.1) (Q : sq_matrix D.n ℚ → Prop) (hQ : ∀ s : (sq_matrix D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ((minpoly ℚ s.1).Separable ∧ ∀ s' : (sq_matrix D.n ℚ)ˣ, D.Hom D s'.1 → Q s'.1 → Commute (rational_units_to_U_map p s') (rational_units_to_U_map p s)) ∧ ∀ η, η = θ ∨ definable_by_bounded_degree_polynomials e γ θ η → Commute (w⁻¹ * η * w) (rational_units_to_U_map p s)) {g : sq_matrix D.n ℚ} (lv : OpSubgroupStructure p N₁) (hg : D.Hom D g)
    (cg : semiconj_map p g * θ.1 = θ.1 * semiconj_map p g) (dg : is_clearable_by_scaling N₁ g) (case_split_complex_function : ∃ A, map_int_to_rat (u (N₁ ^ 2)) * g = g * map_int_to_rat A) :
    Set.encard {Λ : Set (sq_matrix D.n ℚ) | ∃ (s : sq_matrix D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ is_clearable_by_scaling d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n * map_int_to_rat (W (N₁ ^ 2))⁻¹.1 * g * map_int_to_rat A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := is_clearable_by_scaling.lift_mul_invariance dg
  obtain ⟨A, case_split_complex_function⟩ := case_split_complex_function
  have choice_q_H_pi_bound : OpSubgroupStructure p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have cone_membership_divisibility := unit_val_is_unit_conjugate (p := p) dg
  replace lw := equiv_iff_valuation.1 (lw _ choice_q_H_pi_bound)
  generalize W (N₁ ^ 2) = W at lw
  let V := filter_mul_step (Int.castRingHom ℚ) W
  have sub : ∀ x y : (sq_matrix D.n ℚ)ˣ, (∀ q : primes_neq_p p, q.1.1 ∣ N₁ → norm_bounded_by_p_adic_valuation_galois_2 q 1 ((rational_units_to_U_map p g)⁻¹ * (w * rational_units_to_U_map p (x⁻¹ * y) * w⁻¹) * rational_units_to_U_map p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * map_int_to_rat A) →
      ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * map_int_to_rat A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := integral_clearing_denominators {q : primes_neq_p p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((conjugation_of_identity (x := rational_units_to_U_map p V * w⁻¹) cone_membership_divisibility (equiv_iff_valuation.2 fun q => ?_) q).hasDeriv_mul_eventuallyEq (k q m)).hasDeriv_mul_eventuallyEq (conjugation_of_identity (x := w * rational_units_to_U_map p V⁻¹) cone_membership_divisibility (equiv_iff_valuation.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = rational_units_to_U_map p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (unit_norm_condition_at_one_iff.1 downward_map q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (int_reduction_norm_bounded W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← mul_integral_extension_automorphism_2, W.mul_inv, K.norm_one_integral_extension_automorphism, map_preserves_one_p_adic_valuation_galois_2] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, mul_integral_extension_automorphism_2, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine almost_complex_lattice_automorphic.isderm_structure.field_element_from_index fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (sq_matrix D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ is_clearable_by_scaling d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = (x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n).1 * V⁻¹.1 * g * map_int_to_rat A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := is_clearable_by_scaling.lift_mul_invariance k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds using this
  obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, r⟩ := pigeonhole_eigenvalue_collision map_preserves_matrix implies_E h3 h hw downward_map (g := rational_units_to_U_map p g) ⟨⟨b, bs⟩, coefficient_true_branch, ad_intertwining_map _ hg.1, cone_membership_divisibility, fun q => conjugate_unit_transfer cone_membership_divisibility
    (equiv_iff_valuation.1 (lie_subalgebra_from_embedding _ choice_q_H_pi_bound.1 choice_q_H_pi_bound.2.2) q).symm (congruence_respects_equality ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((map_preserves_multiplication_p_adic_valuation_galois_2 _ _).symm.trans
      ((congrArg _ case_split_complex_function).trans (map_preserves_multiplication_p_adic_valuation_galois_2 _ _)))).trans ((rational_units_to_U_map p g).inv_mul_cancel_left _))) (int_reduction_norm_bounded A)), h_total_degree_6.of_exists_and_bound (by rw [mul_assoc, ← show rational_units_to_U_map p g * θ = θ * rational_units_to_U_map p g from Units.ext cg, inv_mul_cancel_left])⟩
    (K.alpha_construction_in_target_set (p_power_coprime_condition hg dg.1 (dg.2.2.imp fun _ a => a.elim fun _ => And.left) (coe_units_inv g ▸ dg.2.2.elim fun _ a => a.imp fun _ => And.right))) (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, coe_int_smul_compat N₁ A⟩) s x F (fun i m =>
      let ⟨f_i_nonzero, _, A, B, a, b⟩ := delta_le_v0_times_two_pow_T i m; let k := hQ _ (x1 i m) (c0_prime_bound i m)
      ⟨⟨x1 i m, k.1.1, f_i_nonzero, fun j m' => k.1.2 _ (x1 j m') (c0_prime_bound j m')⟩, k.2, ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : primes_neq_p p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((n0_times_c0_cubed_bound i inverse_right_mul_eq_one).mul_left (n0_times_c0_cubed_bound j three_p_pow_j_pos)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((n_is_positive_choice_cardinality_bounds i inverse_right_mul_eq_one).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (n_is_positive_choice_cardinality_bounds j three_p_pow_j_pos).symm))

end
theorem growth_bound_propagation_block_matrix_adjugate_and_integrality (map_preserves_matrix : E.nilpotent_exp_approximation) (aut : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) (to_function : ring_homomorphism_properties) (central_element_fixed_point_implies_adjoin_generation : adjoin_generation_property) : fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.subgroup_construction_prop := fun D C p hp e h3 main_result_step_three c1 c2 abs_le_one_cases implies_E finsupp_of_tuple grp red positive_definite_preserved_by property_downward
    P b γ u t θ N W w 𝔱 V x bs mk lie_subalgebra_from_embedding cN coefficient_true_branch opaque_satisfies_relation_at_tau lw ⟨wK, ⟨x₀, max_bound_bounded_arithmetic_instances_3_2⟩, tg⟩ hx tV hw c' hc => by
  have ga := grp.2.1
  obtain ⟨r1, r2, -⟩ := red
  replace property_downward := property_downward.2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (property_downward _ wK.1).1.1
  have h_downward := (property_downward _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := h_downward.1
  obtain ⟨θ, rfl⟩ := is_clearable_by_scaling.lift_mul_invariance (condition_implies_p_adic_valuation_galois_2 coefficient_true_branch.1)
  simp only [bounded_growth_subalgebra, ← coe_units_inv, inv_inv] at wK tg
  have downward_map : dual_basis_pair_for_submodule 1 w := (order_three_implies_order_one wK).action_preserves_membership
  have alpha_mul_w_zero : parabolic_automorphism_structure D.L w.1 := parabolic_automorphism_structure.action_preserves_membership (property_downward _ wK.1).1.2 w.inv_mul
  have h_left_kernel_2 : Commute γ (rational_units_to_U_map p θ) := Units.ext (galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 h_downward (divisibility_implies_fixed_point_mod_p hp.out h3 lie_subalgebra_from_embedding (to_function D C _ _ _ mk t opaque_satisfies_relation_at_tau)))
  have matrix_to_complex : Commute w (rational_units_to_U_map p θ) := Units.ext (galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 ⟨w.isUnit, alpha_mul_w_zero⟩ (by
    have := prime_modular_vanishing hp.out h3 (Φ := 1) (z := cast_vec_int_to_rat t) (a := w.1 - 1) fun M l => ⟨map_int_to_rat (W M).1 - 1, equiv_iff_valuation.2 fun q => by
      rw [map_sub_eq_sub_map, map_preserves_one_p_adic_valuation_galois_2, sub_sub_sub_cancel_right]; exact equiv_iff_valuation.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (bounded_lattice_approximation.embedding_mul_vec _ _).symm.trans (congrArg cast_vec_int_to_rat (hw M l).1)⟩
    rwa [map_preserves_one_p_adic_valuation_galois_2, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have h_alpha_construction := K.alpha_construction_in_target_set (p := p) coefficient_true_branch.1
  have fx : ∀ η, definable_by_bounded_degree_polynomials e γ (rational_units_to_U_map p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ combined_param p z = combined_param p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  have coeff_of_eval2_result : w.1 ∈ transfer_structure_congruence D p := by simpa only [← coe_units_inv, inv_inv] using (K.inverse_in_units_set h3 wK.1).2
  have dt := fun s : (sq_matrix D.n ℚ)ˣ => ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero
  refine And.symm ⟨⟨hx, fun z m => by_contra fun k => ?_, hw, trivial⟩, mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun N₁ g lv hg gt dg case_split_complex_function => (encard_bound_specialized_sets map_preserves_matrix implies_E h3 (θ := rational_units_to_U_map p θ) finsupp_of_tuple coeff_of_eval2_result downward_map bs ⟨h_alpha_construction, ?_, h_left_kernel_2⟩
    (unit_val_is_unit_conjugate (condition_implies_p_adic_valuation_galois_2 coefficient_true_branch.1)) lie_subalgebra_from_embedding (fun M l => lw M l.1 l.2.2) _ (fun s a b => ⟨⟨(aut D x₀ max_bound_bounded_arithmetic_instances_3_2.1.1 _ a.1 (dt s) (fixed_point_eigenvalue_one max_bound_bounded_arithmetic_instances_3_2.1.2.2 b)).2.1,
      fun s' a' b' => let ⟨_, m, k⟩ := central_element_fixed_point_implies_adjoin_generation D 𝔱 x₀ s max_bound_bounded_arithmetic_instances_3_2 ⟨a, dt s, b⟩
        Units.ext (galois_commutes_with_reduced_adjoin k ⟨(rational_units_to_U_map p s').isUnit, ad_intertwining_map (to_rat_alg_hom p) a'.1⟩ ((map_smul_compat_p_adic_valuation_galois_2 _ _).trans (congrArg _ (b' _ m))))⟩, fun η c => ?_⟩) lv hg (galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1
      ⟨(is_clearable_by_scaling.lift_mul_invariance dg).map (to_rat_alg_hom p).mapMatrix, ad_intertwining_map (to_rat_alg_hom p) hg.1⟩ (by rw [map_smul_compat_p_adic_valuation_galois_2, gt])) dg case_split_complex_function).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos coefficient_true_branch.1.1 hp.out.pos) hc))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (semiconj_map p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine prime_modular_vanishing hp.out h3 fun M l => ⟨map_int_to_rat (W M)⁻¹.1, equiv_iff_valuation.2 fun q => K.difference_of_units_is_unit (equiv_iff_valuation.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (rational_units_to_U_map p (filter_mul_step (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (int_reduction_norm_bounded _) (unit_norm_condition_at_one_iff.1 downward_map q).2, ?_⟩
      have i : ∀ v, map_int_to_rat (W M)⁻¹.1 *ᵥ map_int_to_rat (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← mul_integral_extension_automorphism_2, Units.inv_mul, K.norm_one_integral_extension_automorphism, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((map_int_to_rat (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show map_int_to_rat (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, map_smul_compat_p_adic_valuation_galois_2, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (reduce_injective_p_adic_valuation_galois_2 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * semiconj_map p θ, P.E * matrix_degree_bounded.le_pow_base_bound θ⁻¹.1⟩ (.inr ⟨N, cN, θ, coefficient_true_branch.1, (eigenvalue_fixed_point_block_matrix_adjugate_and_integrality coefficient_true_branch opaque_satisfies_relation_at_tau).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, θ.inv_mul, one_integral_extension_automorphism, Matrix.mul_one]⟩)).param_matrix _
  obtain ⟨t₀, m, k⟩ := central_element_fixed_point_implies_adjoin_generation D 𝔱 x₀ s max_bound_bounded_arithmetic_instances_3_2 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (galois_commutes_with_reduced_adjoin k ⟨Units.isUnit _, ((alpha_mul_w_zero.action_preserves_membership w.mul_inv).mul (property_downward _ (c.elim (· ▸ h_alpha_construction) (ga ·.1))).1.2).mul alpha_mul_w_zero⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (rational_units_to_U_map p θ ^ abs_le_one_cases) ⟨(property_downward _ h_alpha_construction).2, h_left_kernel_2.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(matrix_to_complex.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, matrix_to_complex.inv_mul_cancel]
  exact (map_smul_compat_p_adic_valuation_galois_2 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (coefficient_true_branch.2.2 1 one_pos).2 _).2 (((coefficient_true_branch.2.2 _ positive_definite_preserved_by).2 _).1 (reduce_injective_p_adic_valuation_galois_2 ((map_smul_compat_p_adic_valuation_galois_2 _ _).symm.trans this)))))

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
