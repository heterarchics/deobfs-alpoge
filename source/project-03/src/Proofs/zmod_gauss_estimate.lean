import Proofs.implication_chain_framework
import Proofs.lift_construction_approximation
import Proofs.submodule_vanishing_filter
import Proofs.orthogonal_pair_projection

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.prop_main_transfer_estimate
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.implication_chain_framework

theorem combined_construction (h_encoding_framework : encoding_linear_combination_forward_approximation_framework) (h_component_3 : encoding_additive_under_closeness_approximation_framework) (h_trivial_instance : closeness_symmetric_approximation_framework) (hCA : prop_pmt_transfer_estimate)
    {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : geometric_setup_linear_recurrence_and_polynomial_bounds Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (two_pow_k_bound : 2 * k + 8 ≤ S.pmin)
    (hint : interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)))
    (poly_approx_dist_bound : ∀ (g : exists_renaming_subgroup) E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (transformed_process g Z) E p → dist (A.res_functorial_map P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (h_main_bound_3 : dist (A.res_functorial_map P (F.ef s)) (mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P))
        (fun v => A.res_functorial_map P (F.E.z v)) (embed_zmod_to_algebraic_closure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E (p - π')) :
    let true_side_finset := Function.update E α fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := norm_from_origin (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := top_val n S.κ (fun j => a (α, j)) - top_val n S.κ (fun j => a (γ, j)) + S.threshold_function k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ inner_product_form (A.res_functorial_map P (F.ef s)) (S.ζ P true_side_finset a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.res_functorial_map P (F.ef s)) (S.ζ P true_side_finset a) ≤ δ / k + √(2 * μ / k) ∧
      norm_from_origin (A.res_functorial_map P (F.ef s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.res_functorial_map P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := h_encoding_framework ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := h_component_3 ((P : ℕ) ^ n) _ (transformed_process (F.g v) Z) _ (p - π') π' h1 (h_trivial_instance _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := poly_approx_dist_bound (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.approximation_step_frobenius_approximation_convergence v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.threshold_function k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.res_functorial_map P (F.E.z v)) (A.res_functorial_map P (F.ef s))
    (S.weighted_sum_is_homomorphism P hP) (S.tuple_x P hP α γ a k hαγ hint two_pow_k_bound) hn hαγ hk hE.1 hinj hnd hu h_main_bound_3

theorem zmod_coprime_is_unit (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

theorem opaque_theorem_15 : implication_chain_variant_1 := by
  intro hV hW hR _ _ _ _ hCA h_intro_89
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_component_3, -, -, h_encoding_framework, h_extra_62, -, h_trivial_instance, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, h_w_component_2, -, h_w_component, -⟩ := hW
  obtain ⟨-, -, -, -, -, prop_implication_2, -, -, -, h_prop_implication, -, -, prop_implication_3, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ h_local_analytic_frac _ hrep hint hk pm_intertwining intro_hypothesis hT
  obtain ⟨two_pow_k_bound, h_intertwining⟩ := pm_intertwining
  intro δ μ m'
  have h1 := prop_implication_3 S Z (fun P E => S.ζ P E a) y e p m hrep (h_prop_implication S a).1 h_local_analytic_frac
  have h2 := h_intro_89 F S s T intro_hypothesis h_intertwining hT
  obtain ⟨B, hB, cone_satisfaction_2⟩ := h_w_component_2 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP theta_in_nonunits E' h_k_exists_2 => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨poly_approx_dist_bound, hnd, hinj, -, h_main_bound_3⟩ := cone_satisfaction_2 P hP theta_in_nonunits
    obtain ⟨E, hE, rfl⟩ := h_extra_62 _ Z E' (p - π') α γ s.2 s.1 hαγ (zmod_coprime_is_unit P n s.2 hnd) h_k_exists_2
    have hc := combined_construction h_encoding_framework h_component_3 h_trivial_instance hCA F S s a e p P hP hn hαγ hk two_pow_k_bound hint poly_approx_dist_bound hnd hinj h_main_bound_3 E hE
    dsimp only at hc
    show dist (A.res_functorial_map P ((k : ℝ≥0)⁻¹ • F.ef s)) _ ≤ _
    rw [adelic_structure.proj_smul_x]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨poly_approx_dist_bound, hnd, hinj, -, h_main_bound_3⟩, E, hE⟩ :=
      h_w_component S _ _ (h_w_component_2 S _ _ _ _ ⟨B, hB', cone_satisfaction_2⟩ hF) hcard
    have hc := combined_construction h_encoding_framework h_component_3 h_trivial_instance hCA F S s a e p P hP hn hαγ hk two_pow_k_bound hint poly_approx_dist_bound hnd hinj h_main_bound_3 E hE
    dsimp only at hc
    obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation⟩ := hc
    have h_trans := (h_encoding_framework _ Z E (p - π') α γ s.2 s.1 hE hαγ (zmod_coprime_is_unit P n s.2 hnd)).1
    obtain ⟨true_side_finset, h_update⟩ : ∃ true_side_finset, true_side_finset = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← h_update] at h_trans c1
    have hr : norm_from_origin (S.ζ P E a) = kernel_induced_distance S a 0 := (prop_implication_2 S P E a a hP hE.1).2.1
    have hrs := (prop_implication_2 S P _ a a hP h_trans).2.1
    have h_sieve_weight := (S.weighted_sum_is_homomorphism P hP).mean _ a h_trans
    have hip := step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction (L := (A.res P).M.Sub Unit) (A.res P).mass (A.res_functorial_map P (F.ef s)) (S.ζ P true_side_finset a)
    rw [h_sieve_weight, mul_zero, sub_zero] at hip
    have e2 : norm_from_origin (A.res_functorial_map P (F.ef s)).shift_by_neg_mean = norm_from_origin (F.ef s).shift_by_neg_mean := by
      rw [← probabilistic_independence_bounds.Lift.commutes_with_map_lift_construction_approximation_2, adelic_structure.map_preserves_lattice_configuration_box_element_4]
    rw [hr] at c1 matrix_divisibility_implies_subspace_preservation
    refine ⟨c1.trans ?_, (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (norm_nonneg_normed_cone_structure_2 _)
    · rw [← adelic_structure.map_preserves_lattice_configuration_box_element_4 P (F.ef s)]
      exact matrix_divisibility_implies_subspace_preservation

end bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.prop_main_transfer_estimate
