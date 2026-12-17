import Proofs.filtration_bound_helpers
import Proofs.free_lattice_comm_instances
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
import Proofs.factorization_bound_construct
import Proofs.conjecture_ratios_lattice
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.H
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
open conjecture_hypothesis_coercions.P (null_space_span_bound_bounded_integral_element)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {γ : gl_int D.n} {l : sq_matrix D.n ℚ} {k : ℕ} {f : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ}
theorem exponent_bound_existence_filtration_bound_helpers (c₀ c₁ c₂ c₃ n m : ℕ) (h : c₀ + c₁ + c₂ + c₃ + n = m) : ∃ a₁ a₂ a₃, a₁ + c₁ + a₃ + 1 ≤ (m + 9) * (m + 9) ∧
    (∀ W, 2 ≤ W → (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ ≤ W ^ a₁) ∧ (∀ W, 2 ≤ W → 2 * (2 * W) ^ c₀ * W ≤ W ^ a₂) ∧
    ∀ W, 2 ≤ W → W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) ≤ W ^ a₃ := by
  have ad : ∀ {W x y i j : ℕ}, 2 ≤ W → x ≤ W ^ i → y ≤ W ^ j → x + y ≤ W ^ (i + j + 1) := fun {W x y i j} w a b => by
    have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
    have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
    have := Nat.mul_le_mul_left (W ^ (i + j)) w
    rw [pow_succ]; omega
  have mu : ∀ {W x y i j : ℕ}, x ≤ W ^ i → y ≤ W ^ j → x * y ≤ W ^ (i + j) := fun a b => (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
  have proj_omega_action : ∀ {W x i c : ℕ}, x ≤ W ^ i → x ^ c ≤ W ^ (i * c) := fun a => (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
  have co : ∀ {W c : ℕ}, 2 ≤ W → c ≤ W ^ c := fun w => (Nat.lt_pow_self w).le
  have o : ∀ W : ℕ, W ≤ W ^ 1 := fun W => (pow_one W).ge
  refine ⟨_, _, _, ?_, fun W w => ad w (proj_omega_action (ad w (o W) (mu (co w) le_rfl))) (mu (mu (mu le_rfl (o W)) le_rfl) le_rfl),
    fun W w => mu (mu (co w) (proj_omega_action (mu (co w) (o W)))) (o W),
    fun W w => ad w le_rfl (ad w (mu le_rfl (ad w (ad w (co w) (mu (co w) (o W))) le_rfl)) (mu (co w) (o W)))⟩
  nlinarith [Nat.mul_le_mul (show c₁ ≤ m by omega) (show c₃ ≤ m by omega)]
theorem main_hypothesis_80_from_filtration_data (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_span : opaque_definition) (inverse_determinant_scalar : linear_independence_bound_exponent_48) (bounded_vanishing_extends : conjecture_vanishing_exponent_56) (shifted_finsupp_construction : hypothesis_e_descent_approximation_framework) : almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.main_hypothesis_80 := fun η eta_pos D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := galois_span D₀ y₀ t₀ C n, inverse_determinant_scalar D₀ C.exists_decomposition.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := bounded_vanishing_extends D₀ y₀ t₀ C n, shifted_finsupp_construction η eta_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, a₂, a₃, p0, p1, p2, two_pow_le_ack_three⟩ := exponent_bound_existence_filtration_bound_helpers c₀ c₁ c₂ c₃ n _ rfl
  have b₀ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.polynomial_closure D₀ y₀ t₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.covering_condition_weight_decomposition_proximity η)))
    (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds ((c₀ + c₁ + c₂ + c₃ + n + 9) * (c₀ + c₁ + c₂ + c₃ + n + 9))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 80) := inferInstance
  refine .intro (a₁ + c₁ + a₃ + 1) (b := ⟨fun R s => Nat.le_trans p0 (b₀.le R s)⟩)
    ⟨(), trivial, fun D ι X t s hn b E Γ Y B k β F L hB h_beta_3 hF => ?_⟩
  clear p0 b₀
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have extended_structure_polynomial_ring_hom_triangulation : 2 ≤ S := by omega
  have q0 : ∀ c ≤ a₁ + c₁ + a₃ + 1, S ^ c ≤ B := fun c v => (Nat.pow_le_pow_right (by omega) v).trans hB
  have bounded_quadratic_form_condition_main_reduction_assembly : S ≤ B := by simpa using q0 1 (by omega)
  have q_bracket_bound := (p1 S extended_structure_polynomial_ring_hom_triangulation).trans (Nat.pow_le_pow_right (by omega) (show a₁ ≤ a₁ + c₁ + a₃ + 1 by omega))
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  haveI := affine_set (divisor_x_is_variable le_H_plus_one_times_pi D)
  obtain ⟨𝓛, l1, o⟩ := h0 D ι X t s hn b E Γ Y B L
  generalize hT : B ^ (a₁ + c₁ + a₃ + 1) = T at hF
  have T1 : B ^ c₁ ≤ T := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have iterated_tower_bounds : B ≤ T := hT ▸ Nat.le_self_pow (by omega) B
  choose m φ m1 double_poly_map using fun i l => show ∃ (m : ℕ) (φ : vec_2 D.n ℝ → Fin m → ℂ), m ≤ β ∧ (morphism_data_spectral_diophantine_framework D B (t i) l → _) from
    (em (morphism_data_spectral_diophantine_framework D B (t i) l)).elim (fun h => (hF.2 i l h).imp fun _ a => a.imp fun _ a => ⟨a.1, fun _ => a.2⟩)
      fun h => ⟨0, 0, by simpa using h_beta_3, fun a => (h a).elim⟩
  let R := fun l => Classical.epsilon fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, map_int_to_rat γ * l * map_int_to_rat γ⁻¹ = l'
  have matrix_conjugate : ∀ (γ δ : gl_int D.n) l, map_int_to_rat γ * (map_int_to_rat δ * l * map_int_to_rat δ⁻¹) * map_int_to_rat γ⁻¹ = map_int_to_rat (γ * δ) * l * map_int_to_rat (γ * δ)⁻¹ := fun γ δ l => by
    simp only [_root_.mul_inv_rev, mul_integral_extension_automorphism_2, mul_assoc]
  have bad_reduction_condition : ∀ l, ∀ δ ∈ Γ, R (map_int_to_rat δ * l * map_int_to_rat δ⁻¹) = R l := fun l δ d => congrArg Classical.epsilon (_root_.funext fun l' => propext (and_congr_right'
    ⟨fun ⟨γ, g, e⟩ => ⟨_, mul_mem g d, matrix_conjugate γ δ l ▸ e⟩, fun ⟨γ, g, e⟩ => ⟨_, mul_mem g (inv_mem d), by rwa [matrix_conjugate, inv_mul_cancel_right]⟩⟩))
  choose! galois_root_adjoin g g1 g2 using fun i l (h : morphism_data_spectral_diophantine_framework D B (t i) l) => show R l ∈ 𝓛 ∧ ∃ γ ∈ Γ, map_int_to_rat γ * l * map_int_to_rat γ⁻¹ = R l from
    Classical.epsilon_spec (p := fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, map_int_to_rat γ * l * map_int_to_rat γ⁻¹ = l') ((o i l h).2.1.elim fun γ a => ⟨_, a.2, γ, a.1, rfl⟩)
  have valuation_bounded_by_prime_power : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → morphism_data_spectral_diophantine_framework D B (t i) (R l) := fun i l h => g2 i l h ▸ (o i l h).2.2 _ (g1 i l h)
  have asymptotic_height_bound : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), multiplicative_action_instance (g i l) y ∈ symplectic_structure D (over_morphism_component_properties (R l)) := fun i l h y x =>
    g2 i l h ▸ level3_conjugation_preserves_set (L.1 (g1 i l h)) x
  let κ := Σ p : Fin 2 × 𝓛, Fin (m p.1 p.2)
  let J := fun i l y => D.twisted_determinant (integer_cast_bound_at_level D (g i l)⁻¹) (multiplicative_action_instance (g i l) y) ^ k
  have galois_sum_bound : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ D.X, J i l y * D.twisted_determinant (integer_cast_bound_at_level D (g i l)) y ^ k = 1 := fun i l h y x => by
    rw [← mul_pow, ← cocycle_multiplicativity cn _ (L.1 (g1 i l h)) x, inv_mul_cancel, show integer_cast_bound_at_level D 1 = 1 from gl_int_to_matrix_R_one, unit_element_one cn x, one_pow]
  let a := fun i l y (q : κ) => if q.1.1 = i ∧ q.1.2 = R l then φ _ _ (multiplicative_action_instance (g i l) y) q.2 * J i l y else 0
  have embed_single_coord : ∀ (x : κ → ℂ) i l h y (p : 𝓛), p = R l → a i l y ⬝ᵥ x = (fun j => x ⟨(i, p), j⟩) ⬝ᵥ φ i p (multiplicative_action_instance (g i l) y) * J i l y :=
    fun x i l (h : morphism_data_spectral_diophantine_framework D B (t i) l) y p e => by
      rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single (i, p) (fun q _ n => Finset.sum_eq_zero fun j _ => by
        simp only [a]; rw [if_neg fun z => n (Prod.ext z.1 (Subtype.ext (z.2.trans e.symm))), zero_mul]) (by simp), dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [a]; rw [if_pos ⟨trivial, e⟩]; ring
  have submatrix_2 : ∀ i l y, morphism_data_spectral_diophantine_framework D B (t i) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D T y → ∃ σ : ℂ, σ ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions (β + β) (σ * F i l y) ∧
      ∀ q, bounded_integral_element_conjecture_hypothesis_coercions (β + β) (σ * a i l y q) := fun i l y h e x => by
    obtain ⟨n, ⟨-, σ, s0, s1⟩, -⟩ := (double_poly_map i _ (valuation_bounded_by_prime_power i l h)).2 _ (asymptotic_height_bound i l h y ⟨x.1.1, e⟩).2 (level3_preserves_B_predicate (L.1 (g1 i l h)) x)
    obtain ⟨-, τ, t0, t1⟩ := ((double_poly_map i l h).2 y e x).2.2 _ (g1 i l h)
    have j := galois_sum_bound i l h y x.1.1
    rw [g2 i l h] at t1
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero s0 t0) n) (right_ne_zero_of_mul_eq_one j), ?_, ?_⟩
    · convert conjecture_hypothesis_coercions.P.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert conjecture_hypothesis_coercions.P.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (multiplicative_action_instance (g i' l) y) * φ i' (R l) (multiplicative_action_instance (g i' l) y) q * j
    · rw [mul_zero]; exact conjecture_hypothesis_coercions.P.integrable_zero_2
  choose σ s0 s1 using fun p : {p : (Fin 2 → sq_matrix D.n ℚ) × vec_2 D.n ℝ // (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (p.1 i)) ∧ contraction_condition_matrix_determinant_diophantine_approximation D (integrality_conditions_main ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, bounded_integral_element_conjecture_hypothesis_coercions (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => submatrix_2 i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((double_poly_map i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert difference_bound_homogeneous_bound_inequalities (conjecture_hypothesis_coercions.P.mul (conjecture_hypothesis_coercions.P.mul (s2 0 q) (s1 1)) (t1 0)) (conjecture_hypothesis_coercions.P.mul (conjecture_hypothesis_coercions.P.mul (s2 1 q) (s1 0)) (t1 1)) using 1
      · ring
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hz := null_space_span_bound_bounded_integral_element _ κ _ _ (Fintype.card κ) (by positivity) s1 ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
  obtain ⟨_, d⟩ := weight_submodule_finite_dimensional L.1 fun j f => h2 D ι X Γ Y k j f s hn b L
  have key := fun shifted_finsupp_construction => basis_existence_with_annihilation (E := unitary_embedding D Γ) (fun _ _ _ _ _ => by simp) weight_product_rule_filtered_ring_approximation (first_coord_increases D t B)
    (of fun p : lifting_condition_integrality_embedding_bounded D t B => a p.1.1 p.1.2.1 p.1.2.2).mulVecLin (k := k) (Q := S ^ c₁) (fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := weight_element_surjection L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L ((Nat.pow_le_pow_left (by omega) _).trans
        ((Nat.le_add_right _ _).trans (q_bracket_bound.trans hB))) a (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2))
    shifted_finsupp_construction fun u hu => by
      obtain ⟨u, u1, rfl⟩ := weight_element_surjection L.1 hu
      choose! x hx using fun (p : Fin 2 × 𝓛) h => (double_poly_map p.1 p.2 h).1.2 u ⟨weight_one_implies_weight_l u1.1 _, fun γ g _ y m => automorphic_function_transformation_law_descent_approximation_framework_3 u1 g m.1⟩
      have e : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), a i l y ⬝ᵥ (fun q => x q.1 q.2) = u y := fun i l h y m => by
        rw [embed_single_coord _ i l h y ⟨_, galois_root_adjoin i l h⟩ rfl, ← hx (i, ⟨_, galois_root_adjoin i l h⟩) (valuation_bounded_by_prime_power i l h) _ (asymptotic_height_bound i l h y m), automorphic_function_transformation_law_descent_approximation_framework_3 u1 (g1 i l h) m.1]
        linear_combination u y * galois_sum_bound i l h y m.1
      exact ⟨_, hz _ fun p => by rw [smul_dotProduct, sub_dotProduct, e _ _ (p.2.1 0) _ ⟨p.2.2.1.1.1, p.2.2.2.1 0⟩,
        e _ _ (p.2.1 1) _ ⟨p.2.2.1.1.1, p.2.2.2.1 1⟩, sub_self, smul_zero], funext fun p => e _ _ p.2.1 _ p.2.2⟩
  refine (key fun x hx => ?_).elim fun bs ⟨w, w_of_EE_identity, v, v1, v2, v3⟩ => ?_
  swap
  · obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := basis_extension_to_span L.1 bs
    obtain ⟨v, bound_g_by_beta_J, rfl⟩ := weight_element_surjection L.1 v1
    refine ⟨_, z, w, v, total_scale, integer_matrix_one, w_of_EE_identity.trans ((Nat.mul_le_mul_right _ (d.trans (Nat.mul_le_mul (by gcongr <;> omega)
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_dim.trans hn)))))).trans
        ((Nat.le_add_left _ _).trans q_bracket_bound)), ⟨bound_g_by_beta_J, by_contra fun z => v2 (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩))⟩,
      fun l y h e x v0 => ?_⟩
    obtain ⟨τ, t0, t1, t2⟩ := submatrix_2 0 l y h e (approximation_level_monotone x iterated_tower_bounds)
    obtain ⟨W, hW⟩ : ∃ W, W = B + ⌊β⌋₊ + 2 := ⟨_, rfl⟩
    have bound_iterated : β ≤ W := by rw [hW]; push_cast; linarith [Nat.lt_floor_add_one β, B.cast_nonneg (α := ℝ)]
    have k_leq_R_bound : Fintype.card κ ≤ W ^ a₂ := le_trans (by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ W fun p _ => by rw [Fintype.card_fin]; exact mod_cast (m1 _ _).trans bound_iterated).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
      gcongr
      exact l1.trans (Nat.pow_le_pow_left (by omega) _)) (p2 W (by omega))
    have card_le_two_pow_T : Fintype.card κ + (Fintype.card κ * (2 + 5 * β + Fintype.card κ) + (β + β)) ≤ (B + β + 2) ^ (a₁ + c₁ + a₃ + 1) := by
      have padic_valuation_prop : (Fintype.card κ : ℝ) ≤ W ^ a₂ := by exact mod_cast k_leq_R_bound
      have block_matrix_assembly : ((W : ℝ) ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W)) ≤ W ^ (a₁ + c₁ + a₃ + 1) := by
        exact mod_cast (two_pow_le_ack_three W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (by rw [← two_mul]; gcongr) (block_matrix_assembly.trans (pow_le_pow_left₀ W.cast_nonneg ?_ _))
      rw [hW]; push_cast; linarith [Nat.floor_le h_beta_3]
    refine ⟨fun z => ((double_poly_map 0 l h).2 y e (approximation_level_monotone x iterated_tower_bounds)).1 (congrFun z none), τ, t0, fun o => conjecture_hypothesis_coercions.P.mono ?_ card_le_two_pow_T⟩
    rcases o with _ | i
    · exact conjecture_hypothesis_coercions.P.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, double_submodule_via_product⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun double_submodule_via_product ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert sum_bounded_by_exp fun q => conjecture_hypothesis_coercions.P.mul (u1.2 q) (t2 q) using 1
    change τ * z y i = _
    rw [(power_p_minus_one_in_closure i ⟨y, x.1.1⟩).trans this]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => by simp only [of_apply]; ring)
  clear key hz s1 submatrix_2 h0 h2 h3 p1 p2 two_pow_le_ack_three q_bracket_bound hF galois_span inverse_determinant_scalar bounded_vanishing_extends shifted_finsupp_construction le_H_plus_one_times_pi matrix_entry_bound_conjTranspose l1 d hT iterated_tower_bounds m1 hB
  refine (h1 D ι X t s hn b E Γ Y B L k (fun i l y => a i l y ⬝ᵥ x) (hS ▸ q0 _ (by omega))
    (fourier_approximation_monotone_in_T ⟨fun i l h y m => ⟨?_, fun δ d => ?_⟩, fun l y u v => ?_⟩ T1)).elim
    fun u ⟨w, v, u1, w_of_EE_identity, ⟨v1, y, one_le_y_x, y2⟩, double_submodule_via_product⟩ => ⟨mk u1, twist_elements_in_domain u1, w, hS ▸ w_of_EE_identity, mk v1, twist_elements_in_domain v1, fun z => y2 (congrArg (evaluation_alg_hom_at_point ⟨y, one_le_y_x⟩) z), funext fun p =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (double_submodule_via_product _ _ p.2.1 _ p.2.2 n))⟩
  · beta_reduce
    rw [funext fun y => embed_single_coord x i l h y ⟨_, galois_root_adjoin i l h⟩ rfl]
    obtain ⟨delta_x_expansion_sum, C, j, delta_eq_difference⟩ := (symplectic_family_condition D).pow_mem (evaluation_map_well_defined cn (integer_cast_bound_at_level D (g i l)⁻¹)) k
    exact conjugation_preserves_function_property c (L.1 (g1 i l h)) ((congrArg (matrix_determinant_diophantine_approximation.cell_lifting_data D · _) (g2 i l h)).mpr (rational_polynomial_class_closed_under_multiplication (dot_product_preserves_property_filtered_ring_approximation (double_poly_map i _ (valuation_bounded_by_prime_power i l h)).1.1 _).1
      ⟨delta_x_expansion_sum, C, j, fun y m => delta_eq_difference y m.1⟩))
  · have h' := (o i l h).2.2 δ d
    have e := (dot_product_preserves_property_filtered_ring_approximation (double_poly_map i _ (valuation_bounded_by_prime_power i l h)).1.1 fun j => x ⟨(i, ⟨_, galois_root_adjoin i l h⟩), j⟩).2 _ (mul_mem (mul_mem (g1 i _ h') d)
      (inv_mem (g1 i l h))) (by
        have := matrix_conjugate (g i (map_int_to_rat δ * l * map_int_to_rat δ⁻¹) * δ * (g i l)⁻¹) (g i l) l
        rw [inv_mul_cancel_right, ← matrix_conjugate _ δ, g2 i _ h', g2 i l h, bad_reduction_condition l δ d] at this
        generalize g i _ * δ * (g i l)⁻¹ = ε at this ⊢
        rw [← congrArg (· * map_int_to_rat ε) this, mul_assoc _ (map_int_to_rat ε⁻¹), (inverse_property ε).2, mul_one]) _ (asymptotic_height_bound i l h y m)
    have delta_x_expansion_sum := cocycle_multiplicativity cn (g i (map_int_to_rat δ * l * map_int_to_rat δ⁻¹) * δ * (g i l)⁻¹) (L.1 (g1 i l h)) m.1
    rw [inv_mul_cancel_right, cocycle_multiplicativity cn _ (L.1 d) m.1] at delta_x_expansion_sum
    have delta_eq_difference := congrArg (· ^ k) delta_x_expansion_sum
    simp only [mul_pow, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel_right] at delta_eq_difference e
    beta_reduce
    rw [embed_single_coord x i l h y ⟨_, galois_root_adjoin i l h⟩ rfl, embed_single_coord x i _ h' _ ⟨_, galois_root_adjoin i l h⟩ (bad_reduction_condition l δ d).symm, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, e]
    have h_main_implication := galois_sum_bound i l h y m.1
    have commutator_prop_imp := galois_sum_bound i _ h' _ (group_action_preserves_subset (gamma_in_level3_implies_L_property (L.1 d)) m.1)
    generalize J i l y = A, J i _ (multiplicative_action_instance δ y) = A', _ ⬝ᵥ φ i _ (multiplicative_action_instance (g i l) y) = G at h_main_implication commutator_prop_imp ⊢
    linear_combination G * (D.twisted_determinant (integer_cast_bound_at_level D δ) y ^ k * A * commutator_prop_imp - A * A' * delta_eq_difference -
      D.twisted_determinant (integer_cast_bound_at_level D (g i (map_int_to_rat δ * l * map_int_to_rat δ⁻¹) * δ * (g i l)⁻¹)) (multiplicative_action_instance (g i l) y) ^ k * A' * h_main_implication)
  · have := (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ ℂ _))).2 (fun _ h => h.1 ⟨(l, y), u, v⟩) hx
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, smul_dotProduct, sub_dotProduct] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (s0 _))
end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.H
