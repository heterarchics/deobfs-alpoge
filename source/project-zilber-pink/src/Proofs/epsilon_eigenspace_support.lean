import Proofs.centralizer_eigenspace
import Proofs.lie_adjugation_intertwining_2
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.filtration_structure_filtration_weight_decomposition
open Matrix Set almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : analytic_continuation_data n K} {g g' ω ω' ε : sq_matrix n K} {h s : vec_2 n K} {c d : Fin n → ℤ}
variable (A ε) in
def compatible_embedding_structure : Set (sq_matrix n K) := {x | x ∈ is_homomorphism_on A ∧ (1 - ε) * x = 1 - ε}
variable (K d) in
abbrev state_machine_mono : sq_matrix n K := lift_equiv K fun a => d a ≠ 0
theorem valuation_smul_scaling (t : K) (g : sq_matrix n K) : prime_span_is_prime (state_machine_mono K d) (t • g) = t ^ (Finset.univ.filter fun a => d a ≠ 0).card * prime_span_is_prime (state_machine_mono K d) g := by
  rw [← one_mul g, ← smul_mul_assoc, det_pgpg_one_minus_p_mul indicator_diagonal_idempotent (Or.inl (by rw [mul_smul_comm, mul_one, smul_mul_assoc, indicator_diagonal_idempotent])), one_mul, prime_span_is_prime,
    mul_smul_comm, mul_one, smul_mul_assoc, indicator_diagonal_idempotent, show t • state_machine_mono K d + (1 - state_machine_mono K d) = diagonal fun a => if d a ≠ 0 then t else 1 by
      ext a b; by_cases e : a = b <;> by_cases f : d b = 0 <;> simp [lift_equiv, e, f], det_diagonal, Finset.prod_ite]
  simp
variable (A) in
def bounded_degree_condition_witness_weighted_valuation {t : K} (t0 : t ≠ 0) : AddSubgroup (Fin n → ℤ) where
  carrier := {c | delta_i t c ∈ is_homomorphism_on A}
  zero_mem' := show delta_i t 0 ∈ is_homomorphism_on A from diagonal_torus_zero (n := n) t ▸ one_mem _
  add_mem' := fun {a b} p q => show delta_i t (a + b) ∈ is_homomorphism_on A from diagonal_torus_mul t0 a b ▸ mul_mem p q
  neg_mem' := fun {a} p => by
    obtain ⟨g, q, r⟩ := involutory_matrix_inverse p
    rwa [← left_inv_eq_right_inv (by rw [diagonal_torus_mul t0, neg_add_cancel, diagonal_torus_zero] : delta_i t (-a) * delta_i t a = 1) r] at q
variable (σ : multiplicative_submultiplicative A ε h d)
include σ
theorem multiplicative_submultiplicative.eq : ε * state_machine_mono K d = state_machine_mono K d := Matrix.ext_of_mulVec_single fun b => by
  rw [← mulVec_mulVec, state_machine_mono, lift_equiv, diagonal_mul_single_eq_smul]
  split_ifs with f
  · rw [one_smul, σ.unit_sum_mod_p (single_in_weight_submodule_eigenspace_valuation_conjugation b) f]
  · rw [zero_smul, mulVec_zero]
theorem multiplicative_submultiplicative.theta_linear_map (w : ω ∈ LT_condition_structure A) : state_machine_mono K d * ω = state_machine_mono K d * ω * state_machine_mono K d :=
  indicator_diagonal_left_absorb fun a b p q => σ.toalternating_form_structure.omega_in_unipotent_subgroup w σ.indicator_vec.1 a b (by rwa [not_not.1 q, sub_zero])
theorem multiplicative_submultiplicative.map_to_real_x (w : ω ∈ LT_condition_structure A) : ω * state_machine_mono K d = state_machine_mono K d * ω * state_machine_mono K d :=
  indicator_diagonal_right_absorb fun a b p q => σ.toalternating_form_structure.omega_in_unipotent_subgroup w σ.indicator_vec.1 a b (by rwa [not_not.1 p, zero_sub, mem_singleton_iff, neg_eq_zero])
theorem multiplicative_submultiplicative.base_case_zero_index (k : g ∈ is_homomorphism_on A) (z : ∀ a b, d a = 0 → d b = 0 → (g - 1) a b = 0) : g ∈ compatible_embedding_structure A ε := by
  have e1 : (1 - ε) * (1 - state_machine_mono K d) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.eq, one_mul, sub_self, sub_zero]
  have e2 : (1 - state_machine_mono K d) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, σ.theta_linear_map σ.exists_commute, ← σ.map_to_real_x σ.exists_commute, σ.eq, mul_one, sub_self, sub_zero]
  have g_inverse_lipschitz : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.idem, one_mul, sub_self, sub_zero]
  have eventually_property_c_at_top : (1 - state_machine_mono K d) * (g - 1) * (1 - state_machine_mono K d) = 0 := Matrix.ext fun a b => by
    rw [state_machine_mono, lift_equiv, ← diagonal_one, diagonal_sub, mul_diagonal, diagonal_mul, diagonal_one]
    by_cases p : d a = 0 <;> by_cases q : d b = 0 <;> simp [p, q, z, -Matrix.sub_apply]
  refine ⟨k, sub_eq_zero.1 ?_⟩
  rw [← mul_sub_one, ← g_inverse_lipschitz, mul_assoc, ((unipotent_commutes_with k (sub_mem (one_mem _) σ.exists_commute)).sub_right (.one_right _)).eq]
  calc _ = (1 - ε) * (1 - state_machine_mono K d) * ((g - 1) * ((1 - state_machine_mono K d) * (1 - ε))) := by rw [e1, e2]
    _ = (1 - ε) * ((1 - state_machine_mono K d) * (g - 1) * (1 - state_machine_mono K d)) * (1 - ε) := by simp only [mul_assoc]
    _ = 0 := by rw [eventually_property_c_at_top, mul_zero, zero_mul]
theorem multiplicative_submultiplicative.valuation_nonzero_of_omega_nonzero (w : ω ∈ LT_condition_structure A) (z : ω * state_machine_mono K d ≠ 0) : prime_span_is_prime (state_machine_mono K d) ω ≠ 0 := fun e => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
  have e1 := congrArg (state_machine_mono K d *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, indicator_diagonal_idempotent, mul_one, sub_self, add_zero, mulVec_zero] at e1
  rw [add_mulVec, e1, zero_add, sub_mulVec, one_mulVec, sub_eq_zero] at e
  rw [← σ.map_to_real_x w, ← mulVec_mulVec, ← e] at e1
  exact z (by rw [← σ.eq, ← mul_assoc, σ.pair_action_identity ω w v (by rw [e, mulVec_mulVec, σ.eq]) v0 e1, zero_mul])
theorem multiplicative_submultiplicative.field_formally_smooth_over_char_zero (a : parabolic_automorphism_structure A g) (f : ∀ s, quadratic_form_bound_span A h s → g *ᵥ s = s) (p : c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d) : g ∈ theta_function_properties_trace_identities_and_valuation_bounds K c {0} := by
  obtain ⟨s, k, e⟩ := σ.log2_color_count p
  exact commuting_element_in_eigenspace_zero (by rw [← e, a, f s k])
theorem multiplicative_submultiplicative.eval2_U_j_scaling (ex : matrix_determinant_diophantine_approximation.nilpotent_bch_identities) (a1 : parabolic_automorphism_structure A g) (e : g * g' = 1) (a2 : ∀ ω ∈ LT_condition_structure A, Commute ω g) (f : ∀ s, quadratic_form_bound_span A h s → g *ᵥ s = s) :
    ∃ ω : Fin n → sq_matrix n K, (∀ a, ω a ∈ LT_condition_structure A ∧ prime_span_is_prime (state_machine_mono K d) (ω a) ≠ 0 ∧ (d a = 0 → ω a = 1) ∧ g *ᵥ ε *ᵥ Pi.single a 1 = ω a *ᵥ ε *ᵥ Pi.single a 1) ∧
      ∀ i a b, A (Pi.single i 1) a b ≠ 0 → prime_span_is_prime (state_machine_mono K d) (ω a) = prime_span_is_prime (state_machine_mono K d) (ω i) * prime_span_is_prime (state_machine_mono K d) (ω b) := by
  have l := σ.toalternating_form_structure
  have matrix_map_subtype : ∀ ω ∈ LT_condition_structure A, ∀ y, g *ᵥ ω *ᵥ y = ω *ᵥ g *ᵥ y := fun ω w y => by rw [mulVec_mulVec, ← (a2 ω w).eq, mulVec_mulVec]
  have exp_decay_factor : ∀ y, ε *ᵥ ε *ᵥ y = ε *ᵥ y := fun y => by rw [mulVec_mulVec, σ.idem]
  have : ∀ a, ∃ ω ∈ LT_condition_structure A, prime_span_is_prime (state_machine_mono K d) ω ≠ 0 ∧ (d a = 0 → ω = 1) ∧ ∀ y ∈ p_adic_condition A d (· a), g *ᵥ ε *ᵥ y = ω *ᵥ ε *ᵥ y := fun a => by
    by_cases z : d a = 0
    · refine ⟨1, one_mem _, by rw [det_pgpg_one_minus_p_one indicator_diagonal_idempotent]; exact one_ne_zero, fun _ => rfl, fun y p => ?_⟩
      rw [one_mulVec]
      exact Submodule.span_induction (p := fun v _ => g *ᵥ v = v) (by rintro _ ⟨ω, w, s, k, rfl⟩; rw [matrix_map_subtype ω w, f s k]) (mulVec_zero _)
        (fun _ _ _ _ p q => by rw [mulVec_add, p, q]) (fun _ _ _ p => by rw [mulVec_smul, p])
        (σ.M_of _ (exp_decay_factor y) (by rw [embed_commutes_with_matrix_action σ.exists_commute, σ.integrable_zero_2.2 (z ▸ mem_wt_iff_eigenvalue.1 p d σ.indicator_vec), mulVec_zero]))
    have r := (σ.factorization_exponent_stability_result ex one_ne_zero z).1
    obtain ⟨ω, w, q⟩ := r _ (unipotent_mul_weight_submodule (fun c => σ.field_formally_smooth_over_char_zero a1 f) (single_in_weight_submodule_eigenspace_valuation_conjugation a))
    refine ⟨ω, w, σ.valuation_nonzero_of_omega_nonzero w fun y => ?_, fun y => (z y).elim, fun y p => ?_⟩
    · have := congrArg (fun B => g' *ᵥ B *ᵥ Pi.single a 1) y
      simp only [← mulVec_mulVec, lift_equiv, diagonal_mul_single_eq_smul, if_pos z, one_smul, ← q, zero_mulVec, mulVec_zero] at this
      rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec] at this
      simpa using this
    · obtain ⟨φ, u, v⟩ := r y p
      rw [σ.unit_sum_mod_p p z, v, matrix_map_subtype φ u, q, l.centralizer_elements_commute_under_action u w]
  choose ω w_of_EE_identity w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen using this
  refine ⟨ω, fun a => ⟨w_of_EE_identity a, w_of_WEx_identity a, W_cubed_zero a, W_Ex_zero_if_EE_eigen a _ (single_in_weight_submodule_eigenspace_valuation_conjugation a)⟩, fun i a b z => ?_⟩
  by_cases k : d i = 0 ∧ d b = 0
  · rw [W_cubed_zero i k.1, W_cubed_zero b k.2, W_cubed_zero a (by rw [σ.indicator_vec.1 i a b z, k.1, k.2, add_zero]), det_pgpg_one_minus_p_one indicator_diagonal_idempotent, one_mul]
  have one_le_y_x : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ p_adic_condition A d (· a) := ad_eigenspace_add (single_in_weight_submodule_eigenspace_valuation_conjugation i) (single_in_weight_submodule_eigenspace_valuation_conjugation b) fun c p => (p.1 i a b z).symm
  have y2 : ε *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := (not_and_or.1 k).elim
    (fun k => by rw [mulVec_mulVec, ← l.ad_embed_eq_mapMatrix σ.exists_commute, σ.unit_sum_mod_p (single_in_weight_submodule_eigenspace_valuation_conjugation i) k]) fun k => by rw [← embed_commutes_with_matrix_action σ.exists_commute, σ.unit_sum_mod_p (single_in_weight_submodule_eigenspace_valuation_conjugation b) k]
  have h_zero_set_cover : A (ε *ᵥ Pi.single i 1) *ᵥ ε *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := by
    rw [l.ad_embed_eq_mapMatrix σ.exists_commute, ← mulVec_mulVec, embed_commutes_with_matrix_action σ.exists_commute, y2, y2]
  have def_delta_weighted_term := a1.commutator_x (ε *ᵥ Pi.single i 1) (ε *ᵥ Pi.single b 1)
  rw [W_Ex_zero_if_EE_eigen i _ (single_in_weight_submodule_eigenspace_valuation_conjugation i), W_Ex_zero_if_EE_eigen b _ (single_in_weight_submodule_eigenspace_valuation_conjugation b), l.ad_embed_eq_mapMatrix (w_of_EE_identity i), ← mulVec_mulVec, embed_commutes_with_matrix_action (w_of_EE_identity b), h_zero_set_cover, ← y2, W_Ex_zero_if_EE_eigen a _ one_le_y_x, y2, mulVec_mulVec _ (ω i),
    ← sub_eq_zero, ← sub_mulVec] at def_delta_weighted_term
  have := σ.pair_action_identity _ (sub_mem (w_of_EE_identity a) (mul_mem (w_of_EE_identity i) (w_of_EE_identity b))) _ y2 (fun y => z (by simpa using congrFun y a)) def_delta_weighted_term
  rw [sub_mul, sub_eq_zero] at this
  have q : ∀ ω, prime_span_is_prime (state_machine_mono K d) (ω * ε) = prime_span_is_prime (state_machine_mono K d) ω := fun ω => by rw [prime_span_is_prime, mul_assoc, mul_assoc, σ.eq, prime_span_is_prime, mul_assoc]
  rw [← q, this, q, det_pgpg_one_minus_p_mul indicator_diagonal_idempotent (Or.inl (σ.theta_linear_map (w_of_EE_identity i)))]
theorem multiplicative_submultiplicative.perm_2 (a : parabolic_automorphism_structure A g) (e : g * g' = 1) (z : g *ᵥ h = h) {f : Fin n → Fin n} (p : ∀ a, g a (f a) ≠ 0) (k : quadratic_form_bound_span A h s)
    (q : A s = mk_derivative_from_leibniz K c) : A (g *ᵥ s) = mk_derivative_from_leibniz K (c ∘ f) := by
  have r := a s
  rw [q] at r
  obtain ⟨c', q'⟩ := σ.ad_double_root_element _ ⟨invertible_intertwining_implies_diagonalizable e r, fun b y => by
    have : A h *ᵥ g' *ᵥ b = 0 := by
      rw [← one_mulVec (A h *ᵥ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a.commutator_x, z, mulVec_mulVec b, e, one_mulVec, y, mulVec_zero]
    rw [← one_mulVec b, ← e, ← mulVec_mulVec, ← a.commutator_x, k.2 _ this, mulVec_zero]⟩
  rw [q'] at r ⊢
  refine congrArg _ (funext fun s => ?_)
  have := matrix_eq_entrywise r s (f s)
  rw [mk_derivative_from_leibniz, mk_derivative_from_leibniz, mul_diagonal, diagonal_mul, mul_comm] at this
  exact (Int.cast_injective (mul_right_cancel₀ (p s) this)).symm
end
theorem bounded_matrix_mul_matrix_determinant_bounds {K : Type} [NormedField K] {a b : sq_matrix n K} {c c' : ℝ} (p : abs_val_le_pow c a) (q : abs_val_le_pow c' b) : abs_val_le_pow (n * (c * c')) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  simpa using norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (p i k) (q k j)

variable {p : ℕ} [Fact p.Prime] {A : analytic_continuation_data n ℚ_[p]} {ε : sq_matrix n ℚ_[p]} {h : vec_2 n ℚ_[p]} {d : Fin n → ℤ} (σ : multiplicative_submultiplicative A ε h d) (ex : matrix_determinant_diophantine_approximation.nilpotent_bch_identities)
include σ ex
theorem multiplicative_submultiplicative.tor {ι : Type} {m m' : ι → sq_matrix n ℚ_[p]} (a : ∀ i, parabolic_automorphism_structure A (m i) ∧ m i * m' i = 1 ∧ (∀ ω ∈ LT_condition_structure A, Commute ω (m i)) ∧
    ∀ s, quadratic_form_bound_span A h s → m i *ᵥ s = s) (b : measurable_bounded_measurable_bounded_integrals fun i => (1 - ε) * m i) :
    ∃ c : ι → Fin n → ℤ, (∀ i, delta_i (p : ℚ_[p]) (c i) ∈ compatible_embedding_structure A ε) ∧ measurable_bounded_measurable_bounded_integrals fun i => delta_i (p : ℚ_[p]) (-c i + -c i) * m i := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ∀ a, ∃ η ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, η ∈ bounded_degree_condition_witness_weighted_valuation A p0 ∧ ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b ∧ (∑ b, η b * η b = 0 → c a = 0) :=
    fun a => by
      by_cases z : d a = 0
      · exact ⟨0, zero_mem _, zero_mem _, fun c q => by simp [q.2 a z]⟩
      obtain ⟨η, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := (σ.factorization_exponent_stability_result ex p0 z).2
      exact ⟨η, q_bracket_bound, ev_negation_identity, fun c q => ⟨four_arg_typed_product c q, fun y => by
        have := (Finset.sum_mul_self_eq_zero_iff _ _).1 y a (Finset.mem_univ a); omega⟩⟩
  choose η h1 h2 h3 using this
  obtain ⟨C, hC⟩ := quantize_step _ η h1 (fun c q a => h3 a c q) (Finset.univ.filter fun a => d a ≠ 0).card
  choose ω w_of_EE_identity w_of_WEx_identity using fun i => σ.eval2_U_j_scaling ex (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2
  choose k hk using fun i => hC (fun a => (prime_span_is_prime (state_machine_mono _ d) (ω i a)).valuation) ⟨fun s a b z => by
    simp only [w_of_WEx_identity i s a b z, Padic.valuation_mul (w_of_EE_identity i s).2.1 (w_of_EE_identity i b).2.1], fun a z => by
      simp only [(w_of_EE_identity i a).2.2.1 z, det_pgpg_one_minus_p_one indicator_diagonal_idempotent, Padic.valuation_one]⟩
  have c1 : ∀ i, ∑ a, k i a • η a ∈ cyclic_vector_property_cartan_subalgebra_spectral A d := fun i => sum_mem fun a _ => zsmul_mem (h1 a) _
  have c2 : ∀ i, ∑ a, k i a • η a ∈ bounded_degree_condition_witness_weighted_valuation A p0 := fun i => sum_mem fun a _ => zsmul_mem (h2 a) _
  obtain ⟨c, hc⟩ : ∃ c : ι → Fin n → ℤ, ∀ i, ∑ a, k i a • η a = c i := ⟨_, fun _ => rfl⟩
  simp only [hc] at c1 c2 hk
  refine ⟨c, fun i => σ.base_case_zero_index (c2 i) fun s t y _ => by simp [delta_i, diagonal_apply, one_apply, (c1 i).2 s y], fun s t => ?_⟩
  have e : ∀ i, (delta_i (p : ℚ_[p]) (-c i + -c i) * m i) s t = (p : ℚ_[p]) ^ (-(2 * c i t)) * m i s t := fun i => by
    rw [delta_i, diagonal_mul]
    by_cases y : c i s - c i t = 0
    · rw [Pi.add_apply, Pi.neg_apply, sub_eq_zero.1 y, two_mul, neg_add]
    · rw [σ.field_formally_smooth_over_char_zero (a i).1 (a i).2.2.2 (c1 i) s t y, mul_zero, mul_zero]
  have f := fun i => congrFun (w_of_EE_identity i t).2.2.2 s
  simp only [e]
  by_cases z : d t = 0
  · convert add_mem (constant_function_is_bounded_eigenspace_valuation_conjugation (ε s t)) (b s t) using 2 with i
    have := f i
    rw [(w_of_EE_identity i t).2.2.1 z, one_mulVec, mulVec_mulVec, ← ((a i).2.2.1 ε σ.exists_commute).eq, mulVec_single_one, mulVec_single_one] at this
    rw [(c1 i).2 t z, Pi.add_apply]
    beta_reduce
    rw [sub_mul, one_mul, Matrix.sub_apply, show (ε * m i) s t = ε s t from this]
    simp
  have triangular_action_conditions := Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ t, z⟩ : t ∈ Finset.univ.filter fun a => d a ≠ 0)
  have q : ∀ ω, prime_span_is_prime (state_machine_mono ℚ_[p] d) (ω * state_machine_mono _ d) = prime_span_is_prime (state_machine_mono _ d) ω := fun ω => by rw [prime_span_is_prime, mul_assoc, mul_assoc, indicator_diagonal_idempotent, prime_span_is_prime, mul_assoc]
  convert annihilator_is_zero ((LT_condition_structure A).toSubmodule.map (LinearMap.mulRight ℚ_[p] (state_machine_mono _ d))) (δ := prime_span_is_prime (state_machine_mono _ d)) (Continuous.matrix_det
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const)) triangular_action_conditions valuation_smul_scaling
    (by rintro _ ⟨x, x1, rfl⟩ y; exact (q x).trans_ne (σ.valuation_nonzero_of_omega_nonzero x1 y)) (g := fun i => (p : ℚ_[p]) ^ (-(2 * c i t)) • (ω i t * state_machine_mono _ d))
    (fun i => Submodule.smul_mem _ _ ⟨_, (w_of_EE_identity i t).1, rfl⟩) ⟨p ^ C, fun i => ?_⟩ s t using 2 with i
  · have := f i
    rw [σ.unit_sum_mod_p (single_in_weight_submodule_eigenspace_valuation_conjugation t) z, mulVec_single_one, mulVec_single_one] at this
    beta_reduce
    rw [Matrix.smul_apply, state_machine_mono, lift_equiv, mul_diagonal, if_pos z, mul_one, show m i s t = ω i t s t from this, smul_eq_mul]
  have y := pow_ne_zero (Finset.univ.filter fun a => d a ≠ 0).card (zpow_ne_zero (-(2 * c i t)) p0)
  have := hk i triangular_action_conditions t
  show ‖prime_span_is_prime _ _‖ ≤ _
  rw [valuation_smul_scaling, q, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero y (w_of_EE_identity i t).2.1), Padic.valuation_mul y (w_of_EE_identity i t).2.1, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p]
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by linarith)
theorem multiplicative_submultiplicative.index_type_constructor (fx : bounded_subgroup_conjugation_lie_adjugation_intertwining) (G : Subgroup (sq_matrix n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, parabolic_automorphism_structure A g.1 ∧ ∀ ω ∈ LT_condition_structure A, Commute ω g.1)
    (g2 : ∀ g : (sq_matrix n ℚ_[p])ˣ, g.1 ∈ compatible_embedding_structure A ε → g ∈ G) (eta2_over_eta3_cubed : measurable_bounded_measurable_bounded_integrals fun g : G => (1 - ε) * g.1.1) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, abs_val_le_pow R g.1) → ∃ x ∈ compatible_embedding_structure A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, abs_val_le_pow C (x * g.1 * x') := by
  have l := σ.toalternating_form_structure
  have un : ∀ x ∈ compatible_embedding_structure A ε, ∃ g : G, g.1.1 = x := fun x a => let ⟨y, _, e⟩ := involutory_matrix_inverse a.1
    ⟨⟨⟨x, y, e, mul_eq_one_comm.1 e⟩, g2 _ a⟩, rfl⟩
  obtain ⟨P, u, u', m, v, v', fin, bu, bv, c⟩ := l.tower_one_lower_bound σ.to_onnf_abbrev G (fun g a => (g1 g a).1) fun j z s => by
    have k := (single_column_nilpotent σ.indicator_vec.1 z).smul s
    obtain ⟨g, e⟩ := un _ ⟨exp_nilpotent_in_unipotent_submonoid (single_column_nilpotent σ.indicator_vec.1 z) s, by
      obtain ⟨c, e, -⟩ := exp_le_two_pow k
      have : (1 - ε) * s • A (Pi.single j 1) = 0 := by rw [mul_smul_comm, sub_mul, one_mul, ← l.ad_embed_eq_mapMatrix σ.exists_commute, σ.unit_sum_mod_p (single_in_weight_submodule_eigenspace_valuation_conjugation j) z, sub_self, smul_zero]
      rw [e, mul_add, mul_add, ← mul_assoc, ← mul_assoc, this, mul_one, zero_mul, zero_mul, add_zero, add_zero]⟩
    exact ⟨g.1, g.2, by rw [e, map_smul]⟩
  choose U hU using fun g => un _ (σ.base_case_zero_index (Submonoid.subset_closure (l.approx_log (c g).hu.1 (negative_degree_matrix_nilpotent (c g).hu.2.1))) fun a b y z =>
    (c g).hu.2.1 a b (by simp [y, z]))
  choose V hV using fun g => un _ (σ.base_case_zero_index (Submonoid.subset_closure (l.approx_log (c g).boolean_component_weight.1 (negative_degree_matrix_nilpotent (c g).boolean_component_weight.2.1))) fun a b y z =>
    (c g).boolean_component_weight.2.1 a b (by simp [y, z]))
  have hm : ∀ g : G, parabolic_automorphism_structure A g.1.1 := fun g => (g1 _ g.2).1
  have inv_apply_2 : ∀ g : G, g.1.1 * g⁻¹.1.1 = 1 := fun g => g.1.mul_inv
  have weight_div_mul_left : ∀ a b : G, (a * b).1.1 = a.1.1 * b.1.1 := fun _ _ => rfl
  have paired_weight_bracket_h_e_op_o : ∀ g, ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 *ᵥ h = h := fun g => by
    have e : ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 = m g := by
      rw [weight_div_mul_left, weight_div_mul_left, (c g).eq, hV, ← hU, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (inv_apply_2 _), one_mul, mul_assoc, mul_eq_one_comm.1 (c g).boolean_component_weight.2.2,
        mul_one]
    generalize (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w at e
    have : w.1.1 * A h = A h * w.1.1 := by
      rw [e, σ.to_onnf_abbrev]; ext a b
      rw [mk_derivative_from_leibniz, mul_diagonal, diagonal_mul]
      by_cases z : d a = d b
      · rw [z, mul_comm]
      · rw [(c g).hm a b z, mul_zero, zero_mul]
    exact sub_eq_zero.1 (l.inj (by rw [map_sub, sub_eq_zero]; exact w.1.isUnit.mul_right_cancel ((hm w h).symm.trans this)))
  have : ∀ f : Fin n → Fin n, ∃ r : G, ∀ w : G, w.1.1 *ᵥ h = h → (∀ a, w.1.1 a (f a) ≠ 0) → ∀ s, quadratic_form_bound_span A h s → (r⁻¹ * w).1.1 *ᵥ s = s :=
    fun f => by
      by_cases k : ∃ r : G, r.1.1 *ᵥ h = h ∧ ∀ a, r.1.1 a (f a) ≠ 0
      · obtain ⟨r, r1, r2⟩ := k
        refine ⟨r, fun w a b s k => ?_⟩
        obtain ⟨c, q⟩ := σ.ad_double_root_element s k
        rw [weight_div_mul_left, ← mulVec_mulVec, show w.1.1 *ᵥ s = r.1.1 *ᵥ s from sub_eq_zero.1 (l.inj (by
          rw [map_sub, σ.perm_2 (hm w) (inv_apply_2 w) a b k q, σ.perm_2 (hm r) (inv_apply_2 r) r1 r2 k q, sub_self])), mulVec_mulVec,
          mul_eq_one_comm.1 (inv_apply_2 r), one_mulVec]
      · exact ⟨1, fun w a b => (k ⟨w, a, b⟩).elim⟩
  choose r hr using this
  have : ∀ (w : G) a, ∃ b, w.1.1 a b ≠ 0 := fun w a => by
    by_contra! z
    have := matrix_eq_entrywise (inv_apply_2 w) a a
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ => by rw [z, zero_mul], one_apply_eq] at this
    exact zero_ne_one this
  choose f hf using this
  obtain ⟨w, hw⟩ : ∃ w : G → G, ∀ g, (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w g := ⟨_, fun _ => rfl⟩
  simp only [hw] at paired_weight_bracket_h_e_op_o
  obtain ⟨t, t1, t2⟩ := σ.tor ex (m := fun g => ((r (f (w g)))⁻¹ * w g).1.1) (fun g => ⟨hm _, inv_apply_2 _, (g1 _ (Subtype.mem _)).2,
    hr _ _ (paired_weight_bracket_h_e_op_o g) (hf _)⟩) fun a b => let ⟨C, e⟩ := eta2_over_eta3_cubed a b; ⟨C, fun g => e _⟩
  choose T hT using fun g => un _ (t1 g)
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have bi : ∀ {F : G → G}, measurable_bounded_measurable_bounded_integrals (fun g => (F g).1.1) → measurable_bounded_measurable_bounded_integrals fun g => (F g)⁻¹.1.1 := fun b => l.unit_inverse_preserves_property (fun _ => hm _) (fun _ => inv_apply_2 _) b
  obtain ⟨a, b, mul_e2_eq_self, sign_form, e⟩ : ∃ a b : G → G, measurable_bounded_measurable_bounded_integrals (fun g => (a g).1.1) ∧ measurable_bounded_measurable_bounded_integrals (fun g => (b g).1.1) ∧ ∀ g, g = a g * T g ^ 2 * b g := by
    refine ⟨fun g => (P g).1⁻¹ * U g * r (f (w g)), fun g => (T g)⁻¹ * (T g)⁻¹ * ((r (f (w g)))⁻¹ * w g) * (V g)⁻¹ * (P g).2⁻¹,
      ((bi (.fin (fin.image fun q => q.1.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)).mul (funext hU ▸ bu)).mul
        (.fin (finite_range fun f => (r f).1.1) fun g => ⟨_, rfl⟩), measurable_bounded_measurable_bounded_integrals.mul (measurable_bounded_measurable_bounded_integrals.mul ?_ (bi (funext hV ▸ bv)))
        (bi (.fin (fin.image fun q => q.2.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)), fun g => ?_⟩
    · convert t2 using 2 with g
      rw [← diagonal_torus_mul p0, left_inv_eq_right_inv (by rw [hT, diagonal_torus_mul p0, neg_add_cancel, diagonal_torus_zero] : delta_i _ (-t g) * (T g).1.1 = 1) (inv_apply_2 _)]
      rfl
    · beta_reduce
      generalize r (f (w g)) = R
      rw [← hw]; group
  obtain ⟨C1, q_bracket_bound⟩ := matrix_family_bounded_iff_uniform_bound.1 mul_e2_eq_self
  obtain ⟨main_rank_bound, pm_identity⟩ := matrix_family_bounded_iff_uniform_bound.1 (bi mul_e2_eq_self)
  obtain ⟨ring_hom_commutes, ev_negation_identity⟩ := matrix_family_bounded_iff_uniform_bound.1 sign_form
  obtain ⟨m_def_11, four_arg_typed_product⟩ := matrix_family_bounded_iff_uniform_bound.1 (bi sign_form)
  obtain ⟨C, hC⟩ := fx _ n G (max (max C1 main_rank_bound) (max ring_hom_commutes m_def_11)) fun g k => ⟨_, (a ⟨g, k⟩).2, _, (T ⟨g, k⟩).2, _, (b ⟨g, k⟩).2,
    hT _ ▸ isDiag_diagonal _, congrArg Subtype.val (e ⟨g, k⟩), fun i j => le_max_of_le_left (le_max_of_le_left (q_bracket_bound _ i j)),
    fun i j => le_max_of_le_left (le_max_of_le_right (pm_identity _ i j)), fun i j => le_max_of_le_right (le_max_of_le_left (ev_negation_identity _ i j)),
    fun i j => le_max_of_le_right (le_max_of_le_right (four_arg_typed_product _ i j))⟩
  refine ⟨n * (n * (n * (m_def_11 * main_rank_bound) * C) * (n * (C1 * ring_hom_commutes))), fun Δ k R => ?_⟩
  obtain ⟨z, integer_matrix_one, total_scale⟩ := hC Δ k R
  obtain ⟨y, rfl⟩ : ∃ y : G, z = y⁻¹.1 := ⟨⟨z, integer_matrix_one⟩⁻¹, rfl⟩
  obtain ⟨x, x1, c0_prime_bound⟩ := (hm (b y)⁻¹).filter_mul_step (inv_apply_2 _) (mul_mem (t1 y).1 (t1 y).1)
  have e1 : ((b y)⁻¹ * (T y * T y) * b y).1.1 = x := by rw [weight_div_mul_left, weight_div_mul_left, weight_div_mul_left, hT, c0_prime_bound, mul_assoc, mul_eq_one_comm.1 (inv_apply_2 _), mul_one]
  refine ⟨_, ⟨e1 ▸ x1, ?_⟩, _, inv_apply_2 ((b y)⁻¹ * (T y * T y) * b y), fun g q => ?_⟩
  · have cm := fun g : G => ((g1 _ g.2).2 _ (sub_mem (one_mem _) σ.exists_commute)).eq
    rw [weight_div_mul_left, weight_div_mul_left, weight_div_mul_left, hT, ← mul_assoc, ← mul_assoc, cm, mul_assoc _ (1 - ε), ← mul_assoc (1 - ε), (t1 y).2, (t1 y).2, mul_assoc, cm,
      ← mul_assoc, mul_eq_one_comm.1 (inv_apply_2 _), one_mul]
  · convert bounded_matrix_mul_matrix_determinant_bounds (bounded_matrix_mul_matrix_determinant_bounds (bounded_matrix_mul_matrix_determinant_bounds (four_arg_typed_product y) (pm_identity y)) (total_scale g q)) (bounded_matrix_mul_matrix_determinant_bounds (q_bracket_bound y) (ev_negation_identity y)) using 1
    have : ∀ a T b x : G, b⁻¹ * (T * T) * b * x * (b⁻¹ * (T * T) * b)⁻¹ =
        b⁻¹ * a⁻¹ * ((a * T ^ 2 * b)⁻¹⁻¹ * x * (a * T ^ 2 * b)⁻¹) * (a * b) := fun a T b x => by
      simp only [pow_two, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have := this (a y) (T y) (b y) ⟨g, k q⟩
    rw [← e y] at this
    exact congrArg (fun g : G => g.1.1) this

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.filtration_structure_filtration_weight_decomposition
