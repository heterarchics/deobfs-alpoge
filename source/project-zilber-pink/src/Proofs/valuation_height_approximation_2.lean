import Proofs.valuation_subring_approx

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting lattice_reindexing_linear_maps integer_matrix_properties shift_le_out rho_structure one_le_two_pow_nat)
open matrix_quadratic_form_bounds.number_theoretic_transfer.I (product_card_bound_analytic_combinatorics)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem polynomial_evaluation_bound_valuation_height_approximation {F : Type} [Field F] {I : extended_configuration_data g r M m} {C X D : ℕ} {ξ : Fin m → F} {t : padic_matrix_convergence g r M} (h : Is I C X ξ t)
    {Q : MvPolynomial (Fin m) ℤ} (sQ : integer_matrix_properties Q X (2 ^ X)) (hD : 2 * (X * X) + 2 * X + 1 + Fintype.card (coefficient_sum_type g r M) ≤ D)
    (b : Bool) : ∃ U, is_valid_cover U ∧ ∀ c ∈ U, ∃ f, integer_matrix_properties f D (2 ^ D) ∧
      ξ (cond b I.u' I.u c) * aeval ξ f = cond t.isLeft 1 (ξ I.z * aeval ξ Q) ^ X := by
  classical
  have x := integer_matrix_properties.X (σ := Fin m)
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨U, h1, fun c hc => ⟨_, ((x (cond b I.χ' I.χ)).mul (product_card_bound_analytic_combinatorics (U.erase c) (cond b I.u' I.u))).mono
      (by have := Finset.card_le_univ (U.erase c); omega) (by simpa using one_le_two_pow_nat D), ?_⟩⟩
    simp only [map_mul, map_prod, MvPolynomial.aeval_X]
    rw [mul_left_comm, Finset.mul_prod_erase U (fun c => ξ (cond b I.u' I.u c)) hc]
    cases b
    exacts [h2.trans (one_pow X).symm, h3.trans (one_pow X).symm]
  · obtain ⟨-, h2, h3, -, h5, -, h7, ⟨U, z_sub_x_ne_zero, h_sub_ne_zero⟩, -⟩ := h
    refine ⟨U, z_sub_x_ne_zero, fun c hc => ?_⟩
    obtain ⟨e1, e2⟩ := h7 c (Finset.disjoint_left.1 h_sub_ne_zero hc)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h3 c)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    have := h3 (none, c₁)
    refine ⟨_, (((((x (I.u c)).pow s).mul (x (I.ρ' c))).mul ((x I.z).pow k)).mul (sQ.pow X)).mono (by omega)
      (by simpa using ((shift_le_out.top_level_sigma_equals_base X).pow (le_refl X)).le (b := D) (by omega)), ?_⟩
    have g_inverse_lipschitz : ξ (cond b I.u' I.u c) = ξ (I.u c) := by cases b; exacts [rfl, h5 c]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, g_inverse_lipschitz, Sum.isLeft_inr, cond_false, mul_pow]
    rw [hs, pow_succ] at e1
    have eventually_property_c_at_top : ξ I.z ^ X = ξ I.z ^ a c * ξ I.z ^ k := by rw [← pow_add, ← hk]
    rw [eventually_property_c_at_top]
    linear_combination ξ (I.ρ' c) * ξ I.z ^ k * aeval ξ Q ^ X * e1 + ξ I.z ^ a c * ξ I.z ^ k * aeval ξ Q ^ X * e2

theorem coefficient_bound_single {L : ℕ} {a : lie_algebra_basis_structure (g + r)} (h : bounded_strip_region L a) (j : Fin r) : |a (.inr (Fin.natAdd g j))| ≤ 4 * L := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : b (.inr (Fin.natAdd g j)) = μ ∨ b (.inr (Fin.natAdd g j)) = 0 := by
    have h := h2 j
    have : fin_enum_to_poly_ring o j = 1 ∨ fin_enum_to_poly_ring o j = 0 := by
      cases o with
      | none => exact .inr rfl
      | some p => exact ite_eq_or_eq _ _ _
    rcases this with e | e <;> rw [e] at h
    exacts [.inl (by exact_mod_cast h.trans (mul_one _)), .inr (by exact_mod_cast h.trans (mul_zero _))]
  rw [h3, abs_mul]
  rcases this with e | e <;> rw [e]
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · simp
theorem sum_of_right_block_entries_bounded {L : ℕ} {a : lie_algebra_basis_structure (g + r)} (h : bounded_strip_region L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => coefficient_bound_single h j
theorem boundedness_scaling {L : ℕ} {a : lie_algebra_basis_structure (g + r)} (h : bounded_strip_region L a) (q : ℕ) : bounded_strip_region (q * L) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => by simp [h2, mul_assoc]⟩, fun j => by simp [h3, mul_left_comm]⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)

theorem shift {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : lie_algebra_basis_structure (g + r) → F} (S : theta_function_transformation_structure h ζ u) (d d' : ℤ)
    {a b : lie_algebra_basis_structure (g + r)} (h1 : ∀ j, a (.inr (Fin.natAdd g j)) = b (.inr (Fin.natAdd g j)))
    (h2 : ∀ i, 2 * h * d' ∣ probability_x a i - probability_x b i) (h3 : ∀ j, d ∣ a (.inl (Fin.natAdd g j)) - b (.inl (Fin.natAdd g j))) :
    ∃ n n', u a = ζ (d * n + 2 * h * d' * n') * u b := by
  choose η hη using h2
  choose k hk using h3
  obtain ⟨n, hn⟩ := low_sum_eq S d k (b + (2 * h) • p_is_unit (d' • η))
  refine ⟨n, 2 * h * d' * reindexed_product_function η + closure_transfer_across_spans (p_is_unit η) b, Eq.trans (congrArg u ?_) (hn.trans ?_)⟩
  · refine funext_sum_elim (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => by simp [low, h1]
    · simpa [probability_x, low, Pi.single_apply, castAdd_ne_natAdd_valuation_height_approximation, mul_assoc, sub_eq_iff_eq_add'] using hη (.inl i)
    · simpa [probability_x, low, mul_assoc, sub_eq_iff_eq_add'] using hη (.inr i)
    · simpa [low, Pi.single_apply, sub_eq_iff_eq_add'] using hk i
  · rw [S.affine_transform, ← mul_assoc, ← S.pure.add_bound_bounded_arithmetic_instances_2, valuation_gauss_sum_transcendence.tensor_product_smul_compat, inclusion_smul, valuation_gauss_sum_transcendence.symplectic_form_smul_left_valuation_gauss_sum_transcendence]
    congr 2; ring

abbrev integral_inverse_pair (g r L : ℕ) := (fin_g_coproduct g → Fin (4 * L)) × (Fin r → Fin (8 * L + 1))
def coefficient_zero_on_inr {L : ℕ} (d : integral_inverse_pair g r L) : lie_algebra_basis_structure (g + r) := up (fun j => (d.2 j : ℕ) - 4 * L) + p_is_unit fun i => ((d.1 i : ℕ) : ℤ)
theorem decomposition_existence_valuation_height_approximation {F : Type} [CommRing F] {L : ℕ} (hL : 0 < L) {ζ : ℤ → F} {u : lie_algebra_basis_structure (g + r) → F} (S : theta_function_transformation_structure (2 * (L : ℤ)) ζ u)
    {a : lie_algebra_basis_structure (g + r)} (h : bounded_strip_region L a) : ∃ (d : integral_inverse_pair g r L) (k : ℤ), bounded_strip_region L (coefficient_zero_on_inr d) ∧ u a = ζ k * u (coefficient_zero_on_inr d) := by
  have h0 : (0 : ℤ) < 4 * L := by omega
  have : ∀ i, ∃ b : Fin (4 * L), 2 * (2 * (L : ℤ)) * 1 ∣ probability_x a i - (b : ℕ) := fun i => by
    have p := Int.emod_nonneg (probability_x a i) h0.ne'
    have q := Int.emod_lt_of_pos (probability_x a i) h0
    refine ⟨⟨(probability_x a i % (4 * L)).toNat, by omega⟩, probability_x a i / (4 * L), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (probability_x a i) (4 * L)
  choose b hb using this
  have : ∀ j, ∃ c : Fin (8 * L + 1), a (.inr (Fin.natAdd g j)) = (c : ℕ) - 4 * L := fun j => by
    have := abs_le.1 (coefficient_bound_single h j)
    exact ⟨⟨(a (.inr (Fin.natAdd g j)) + 4 * L).toNat, by omega⟩, by simp only; omega⟩
  choose c hc using this
  have e : ∀ j, a (.inr (Fin.natAdd g j)) = coefficient_zero_on_inr (b, c) (.inr (Fin.natAdd g j)) := fun j => by simp [coefficient_zero_on_inr, up, hc]
  obtain ⟨n, n', hn⟩ := shift S 1 1 e (fun i => by have := hb i; cases i <;> simpa [coefficient_zero_on_inr, up, probability_x] using this) fun _ => one_dvd _
  exact ⟨(b, c), _, h.imp fun _ h => ⟨h.1, fun j => e j ▸ h.2 j⟩, hn⟩

abbrev cyclic_vector_property_cartan_subalgebra_spectral (g r M l : ℕ) := Fin (8 * M ^ 2) × (fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → Fin (32 * l ^ 2))
open Classical in
def iterated_power_tower_bounded_height_finiteness {l : ℕ} (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (d : cyclic_vector_property_cartan_subalgebra_spectral g r M l) (a : lie_algebra_basis_structure (g + r)) : ℂ := height_bounds_and_theta_series_approximation.epsilon_M M ^ d.1.1 *
  units_map_matrix l c₀ T fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a) i
theorem galois_descent_realization (field_automorphism_transfer_instance : galois_equivariance_statement_height_bounds_and_theta_series_approximation) (witt_trunc_lift : theta_function_existence_statement) {l : ℕ} (lv : Lw g M) (p_adic_prime_nonzero : 0 < l) {c₀ : separating_model_data g M} {T : triplet_structure (g + r)}
    (h : T ∈ extended_siegel_domain g r) (n0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M)
    (hr : ∀ c, σ (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) :
    ∃ d : cyclic_vector_property_cartan_subalgebra_spectral g r M l, ∀ a, σ (units_map_matrix l c₀ T a) = iterated_power_tower_bounded_height_finiteness c₀ T d a := by
  classical
  have M0 := lw_implies_positive_valuation_height_approximation lv
  have power_eight_le_two_pow : 0 < 8 * M ^ 2 := by positivity
  have graph_subalgebra : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, mk, k, hk⟩ := field_automorphism_transfer_instance g r M lv σ c₀ T h T h n0 z hr
  have integer_matrix_one : height_bounds_and_theta_series_approximation.epsilon_M M ^ (8 * M ^ 2) = 1 := by rw [height_bounds_and_theta_series_approximation.epsilon_M]; exact_mod_cast (symplectic_congruence_valuation.primitive_root_exp_one_over_n power_eight_le_two_pow).pow_eq_one
  replace hk := (hk l _ graph_subalgebra dvd_rfl).2
  have row := mk.row (32 * l ^ 2)
  generalize u _ = A at hk row
  have index_three : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  let d : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → Fin (32 * l ^ 2) := fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (index_three _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
  refine ⟨(⟨_, Nat.mod_lt k power_eight_le_two_pow⟩, d), fun a => ?_⟩
  rw [hk, iterated_power_tower_bounded_height_finiteness, ← pow_eq_pow_mod k integer_matrix_one]
  have cg := symplectic_congruence_valuation.matrix_congruence_implies_divisibility (K := 32 * l ^ 2) (A := A) (B := Matrix.of fun i j => ((d (i, j)).1 : ℤ)) (fun i j => by
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (index_three _)]
    exact Int.dvd_self_sub_emod) a
  have e : 2 * (2 * (l : ℤ)) * (8 * l) = (32 * l ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨n, n', hn⟩ := shift (eval_satisfies_valuation_height_approximation witt_trunc_lift p_adic_prime_nonzero c₀ h n0) (32 * l ^ 2 : ℕ) (8 * l) (a := A *ᵥ a)
    (b := fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i)
    (fun j => by rw [if_pos ⟨j, rfl⟩]; change A _ ⬝ᵥ a = _; rw [row, single_dotProduct, one_mul])
    (fun i => by
      rw [e, probability_x, probability_x, Function.comp_apply, Function.comp_apply, if_neg (by cases i <;> simp [castAdd_ne_natAdd_valuation_height_approximation])]; exact cg _)
    fun j => by rw [if_neg (by simp)]; exact cg _
  rw [hn, e, ← mul_add, valuation_gauss_sum_transcendence.zeta_mul_pow (eval_satisfies_valuation_height_approximation witt_trunc_lift p_adic_prime_nonzero c₀ h n0).pure, inverse_left_action p_adic_prime_nonzero, one_mul]

theorem field_extension_bound_via_transfer (witt_trunc_lift : theta_function_existence_statement) (tr : lie_algebra_padic_definitions) (field_automorphism_transfer_instance : galois_equivariance_statement_height_bounds_and_theta_series_approximation) (aut : F.structural_axioms) : field_extension_bound_statement := by
  intro g r M m n lv
  classical
  have M0 := lw_implies_positive_valuation_height_approximation lv
  obtain ⟨E, hE⟩ := main_approximation_bound_existence witt_trunc_lift tr r
  let threshold_bound_height_bound_thue_siegel : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (coefficient_sum_type g r M) + g + X) * E
  let q := Fintype.card (fin_g_coproduct (g + r) × fin_g_coproduct (g + r))
  have right_gap_positive_part_langlands_T_sequence_bounds : rho_structure threshold_bound_height_bound_thue_siegel := ((((((((rho_structure.const 2).mul (rho_structure.identity_is_polynomial_growth.mul rho_structure.identity_is_polynomial_growth)).add ((rho_structure.const 2).mul rho_structure.identity_is_polynomial_growth)).add (rho_structure.const 1)).add
    (rho_structure.const _)).add (rho_structure.const g)).add rho_structure.identity_is_polynomial_growth).mul (rho_structure.const E))
  have bound_iterated := (rho_structure.const 32).mul (rho_structure.identity_is_polynomial_growth.pow 2)
  have k_leq_R_bound := (rho_structure.const (8 * M ^ 2)).mul (bound_iterated.pow q)
  obtain ⟨c, hc⟩ := (((((right_gap_positive_part_langlands_T_sequence_bounds.add (rho_structure.const 1)).add (rho_structure.identity_is_polynomial_growth.mul right_gap_positive_part_langlands_T_sequence_bounds)).add ((((rho_structure.const 2).mul rho_structure.identity_is_polynomial_growth).add (rho_structure.const 3)).mul
    right_gap_positive_part_langlands_T_sequence_bounds)).add rho_structure.identity_is_polynomial_growth).add (rho_structure.identity_is_polynomial_growth.mul (bound_iterated.mul (k_leq_R_bound.mul k_leq_R_bound)))).add ((rho_structure.const (m + 1)).add ((rho_structure.const 2).mul
      ((((rho_structure.const 4).mul rho_structure.identity_is_polynomial_growth).pow (g + g)).mul ((((rho_structure.const 8).mul rho_structure.identity_is_polynomial_growth).add (rho_structure.const 1)).pow r))))
  refine ⟨c, ?_⟩
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨span_of_pair, monomial_to_poly, ⟨Q, sQ, modular_e4⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, shift_two, int_weight_to_lie, exists_derivative_operator⟩, ok⟩
  have c1 := hc X span_of_pair
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have p_adic_prime_nonzero := odd.pos
  obtain ⟨scaling_factor_existence, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have w_is_grade_zero : w ≠ 0 ∧ lattice_reindexing_linear_maps T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨monomial_to_poly.basis.1.ne_zero 0, lattice_reindexing_linear_maps.projection_2 0⟩, ⟨one_ne_zero, lattice_reindexing_linear_maps.one_2.mono zero_le_one le_rfl⟩]
  let U : Bool → lie_algebra_basis_structure (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have block_extract_lower_right : ∀ b, cond b G.T' G.T ∈ extended_siegel_domain g r ∧ theta_series_lie_algebra.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = units_map_matrix l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (exists_derivative_operator c).1, fun a => (sU a).1⟩, ⟨s2, shift_two, fun c => (exists_derivative_operator c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : bounded_strip_region l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (block_extract_lower_right b).1 (block_extract_lower_right b).2.1 _ L T ξ G.j
    _ w N X _ (threshold_bound_height_bound_thue_siegel X) (block_extract_lower_right b).2.2.1 monomial_to_poly.pos monomial_to_poly.le monomial_to_poly.hs w_is_grade_zero.1 w_is_grade_zero.2 (by omega)
    (by simpa only [← modular_e4] using polynomial_evaluation_bound_valuation_height_approximation ty sQ le_rfl b) le_rfl l a _ p_adic_prime_nonzero (sum_of_right_block_entries_bounded ha) ((block_extract_lower_right b).2.2.2 a)
  generalize threshold_bound_height_bound_thue_siegel X = Y at hU c1
  have x_param_var : ∀ k, G.ζ l k ∈ over_element_in_subring T := fun k => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O _ => by
    obtain ⟨O, rfl⟩ := valuation_gauss_sum_transcendence.valuation_subring_comap_exists_valuation_gauss_sum_transcendence G.j O
    exact ValuationSubring.mem_comap.2 (scaling_factor_existence k ▸ even_power_in_valuation_subring p_adic_prime_nonzero k O)
  have int : ∀ b a, bounded_strip_region l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ over_element_in_subring T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (linear_recurrence_and_polynomial_bounds.T_i_in T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (kernel_sub T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | bounded_strip_region l a} ∪ G.U' l '' {a | bounded_strip_region l a})
  have large_bound_formula : ∀ E : IntermediateField (kernel_sub T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, linear_recurrence_and_polynomial_bounds.mem_adjoin_range_T T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have triangular_action_conditions : (N : L) ≠ 0 := Nat.cast_ne_zero.2 monomial_to_poly.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × integral_inverse_pair g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if bounded_strip_region l (coefficient_zero_on_inr p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (coefficient_zero_on_inr p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (kernel_sub T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (kernel_sub T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (kernel_sub T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, scaling_factor_existence, scaling_factor_existence, symplectic_congruence_valuation.exponential_identity_even, symplectic_congruence_valuation.exponential_identity_even, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, bounded_strip_region l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := decomposition_existence_valuation_height_approximation p_adic_prime_nonzero (eval_satisfies_valuation_height_approximation witt_trunc_lift p_adic_prime_nonzero c₀ (block_extract_lower_right b).1 (block_extract_lower_right b).2.1) ha
        rw [← scaling_factor_existence, ← (block_extract_lower_right b).2.2.2, ← (block_extract_lower_right b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero w_is_grade_zero.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero triangular_action_conditions)))
          (pow_ne_zero _ w_is_grade_zero.1)) (mul_assoc w _ _ ▸ large_bound_formula E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ triangular_action_conditions (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (large_bound_formula (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (kernel_sub T) L := monomial_to_poly.basis.isAlgebraic_field
  have fd : FiniteDimensional (kernel_sub T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨x_param_var, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have graph_subalgebra : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨graph_subalgebra.ne'⟩
    have pr := symplectic_congruence_valuation.primitive_root_exp_one_over_n graph_subalgebra
    have large_bound_formula : Countable (kernel_sub T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have supported_by_K_only : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (kernel_sub T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (kernel_sub T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | bounded_strip_region l a} ∪ G.U' l '' {a | bounded_strip_region l a})
    have e : G.K l T ξ = K.restrictScalars (kernel_sub T) := by
      rw [IntermediateField.adjoin_adjoin_left, TransferData.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have adjoin_finite_dim : FiniteDimensional (kernel_sub T) K := fd
    have iterated_shift_composition : FiniteDimensional E K := Module.Finite.right (kernel_sub T) E K
    have rk := symplectic_congruence_valuation.unit_submodule_dim_le (D := Fin (32 * l ^ 2) × cyclic_vector_property_cartan_subalgebra_spectral g r M l × cyclic_vector_property_cartan_subalgebra_spectral g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = iterated_power_tower_bounded_height_finiteness c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = iterated_power_tower_bounded_height_finiteness c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := symplectic_congruence_valuation.automorphism_conjugacy aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := galois_descent_realization field_automorphism_transfer_instance witt_trunc_lift lv p_adic_prime_nonzero s1 n1 (σ := s) (int_weight_to_lie ▸ fx _) fun c => (exists_derivative_operator c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := galois_descent_realization      field_automorphism_transfer_instance witt_trunc_lift lv p_adic_prime_nonzero s2 shift_two (σ := s) (int_weight_to_lie ▸ fx _) fun c => (exists_derivative_operator c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, scaling_factor_existence, symplectic_congruence_valuation.exponential_identity_even, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (kernel_sub T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have bound_iterated : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have k_leq_R_bound : Fintype.card (cyclic_vector_property_cartan_subalgebra_spectral g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound_iterated _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (monomial_to_poly.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul bound_iterated (Nat.mul_le_mul k_leq_R_bound k_leq_R_bound)))
  · intro l' hl'
    obtain ⟨norm_of_matrix_mul_vec, h_norm_matrix_mul⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right p_adic_prime_nonzero
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [scaling_factor_existence, norm_of_matrix_mul_vec, complex_exponential_at_rational, complex_exponential_at_rational]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, boundedness_scaling ha p, G.j.injective (by rw [(sU _).1, (h_norm_matrix_mul _).1, eval_scale_invariant p0])⟩))
    · exact sub _ (.inr ⟨_, boundedness_scaling ha p, G.j.injective (by rw [(sU _).2, (h_norm_matrix_mul _).2, eval_scale_invariant p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (monomial_to_poly.hs i).mono (by omega) ((shift_le_out.top_level_sigma_equals_base X).le (by omega))
    · refine lattice_reindexing_linear_maps.mono (D := 0) (B := 1) ⟨x_param_var 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (one_le_two_pow_nat _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← linear_recurrence_and_polynomial_bounds.val_map_pow φ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds (x_param_var 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, scaling_factor_existence, inverse_left_action p_adic_prime_nonzero, map_one]), linear_recurrence_and_polynomial_bounds.val_phi_one]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((shift_le_out.top_level_sigma_equals_base _).le (by omega))
      · exact lattice_reindexing_linear_maps.integrable_zero_2 (by positivity)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
