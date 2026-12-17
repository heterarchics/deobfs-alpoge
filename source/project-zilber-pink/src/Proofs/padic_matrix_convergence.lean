import Proofs.dual_span_matrix_descent
import Proofs.algebraic_integer_discriminant

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module Filter Topology almost_complex_lattice_automorphic.transfer_structure_congruence
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open E (vector_field_and_frame_conditions rep_pair_admissibility approx_pair_polynomial_approximation_bounds_2 theta_linear_map)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : structure_alt_jac n}
abbrev zeta_eval_triple (l : ℕ) [Fact l.Prime] (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[l] := A.map Int.cast
def padic_matrix_convergence (x : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (a : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[l]) : Prop := Tendsto (fun j => zeta_eval_triple l (x j)) atTop (𝓝 a)
theorem one_le_pow_2 (j : ℕ) : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
theorem padic_matrix_mul_map (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (B : algebraic_structure_data_centralizer_adjoin_approximation n r ℤ) : zeta_eval_triple l (A * B) = zeta_eval_triple l A * zeta_eval_triple l B := Matrix.map_mul (f := Int.castRingHom ℚ_[l])
theorem padic_matrix_one_map : zeta_eval_triple l (1 : sq_matrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem integral_matrix_cast_to_l_adic (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : map_int_poly_to_rat ℚ_[l] (A.map (Int.cast : ℤ → ℚ)) = zeta_eval_triple l A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem l_adic_matrix_entry_norm_le_one (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (i j) : ‖zeta_eval_triple l A i j‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
theorem equiv_mod_l_pow_iff_entrywise_bound {j : ℕ} {A B : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} : congruent_mod_n (l ^ j) A B ↔ ∀ p q, ‖(zeta_eval_triple l A - zeta_eval_triple l B) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  forall₂_congr fun p q => by
    rw [show (zeta_eval_triple l A - zeta_eval_triple l B) p q = ((A - B) p q : ℤ) from (Int.cast_sub _ _).symm, Nat.cast_pow]
    refine ⟨fun ⟨c, e⟩ => ?_, dvd_map⟩
    rw [e, Int.cast_mul, norm_mul, Int.cast_pow, norm_pow, Int.cast_natCast]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
variable {x x' : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} {a b : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[l]}
theorem matrix_eq_entrywise {f : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[l]} (h : Tendsto f atTop (𝓝 a)) (p q) : Tendsto (fun j => f j p q) atTop (𝓝 (a p q)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) q
theorem tendsto_matrix_product {K : Type} [NormedField K] {f : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n K} {g : ℕ → algebraic_structure_data_centralizer_adjoin_approximation n r K} {a : algebraic_structure_data_centralizer_adjoin_approximation m n K} {b : algebraic_structure_data_centralizer_adjoin_approximation n r K} (h : Tendsto f atTop (𝓝 a))
    (h' : Tendsto g atTop (𝓝 b)) : Tendsto (fun j => f j * g j) atTop (𝓝 (a * b)) :=
  tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => by
    simp only [Matrix.mul_apply]
    exact tendsto_finset_sum _ fun i _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h' i) q)
theorem tendsto_matrix_vector_product {K : Type} [NormedField K] {f : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n K} {a : algebraic_structure_data_centralizer_adjoin_approximation m n K} (h : Tendsto f atTop (𝓝 a)) (v : vec_2 n K) :
    Tendsto (fun j => f j *ᵥ v) atTop (𝓝 (a *ᵥ v)) :=
  tendsto_pi_nhds.2 fun p => by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul_const _
theorem padic_matrix_convergence.const (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : padic_matrix_convergence (fun _ => A) (zeta_eval_triple l A) := tendsto_const_nhds
theorem padic_matrix_convergence.mul {y : ℕ → algebraic_structure_data_centralizer_adjoin_approximation n r ℤ} {c : algebraic_structure_data_centralizer_adjoin_approximation n r ℚ_[l]} (h : padic_matrix_convergence x a) (h' : padic_matrix_convergence y c) : padic_matrix_convergence (fun j => x j * y j) (a * c) :=
  (tendsto_matrix_product h h').congr fun _ => (padic_matrix_mul_map _ _).symm
theorem padic_matrix_convergence.eq (h : padic_matrix_convergence x a) (h' : padic_matrix_convergence x' b) (c : ∀ j, congruent_mod_n (l ^ j) (x j) (x' j)) : a = b := sub_eq_zero.1 (Matrix.ext fun p q =>
  norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (matrix_eq_entrywise (h.sub h') p q).norm scaling_factor_existence fun j => equiv_mod_l_pow_iff_entrywise_bound.1 (c j) p q))
theorem padic_matrix_convergence.Z_satisfies_relation (h : padic_matrix_convergence x a) {A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} {j : ℕ} (c : ∀ i ≥ j, congruent_mod_n (l ^ j) (x i) A) (p q) :
    ‖(a - zeta_eval_triple l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  le_of_tendsto (matrix_eq_entrywise (h.sub_const _) p q).norm (eventually_atTop.2 ⟨j, fun i u => equiv_mod_l_pow_iff_entrywise_bound.1 (c i u) p q⟩)
theorem padic_matrix_convergence.extract_witness_from_existential_bounded_field_degree_framework (h : padic_matrix_convergence x a) (p q) : ‖a p q‖ ≤ 1 := le_of_tendsto' (matrix_eq_entrywise h p q).norm fun _ => l_adic_matrix_entry_norm_le_one _ p q
theorem cauchy_sequence_exists_limit (c : ∀ j, congruent_mod_n (l ^ j) (x j) (x (j + 1))) : ∃ a : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[l], padic_matrix_convergence x a := by
  choose a e using fun p q => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (height_one_real (l := l))
    (f := fun j => zeta_eval_triple l (x j) p q) fun j => by rw [dist_eq_norm, one_mul]; exact equiv_mod_l_pow_iff_entrywise_bound.1 (c j) p q)
  exact ⟨Matrix.of a, tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 (e p)⟩
theorem cauchy_tail_congruence (c : ∀ j, congruent_mod_n (l ^ j) (x j) (x (j + 1))) (j : ℕ) : ∀ i ≥ j, congruent_mod_n (l ^ j) (x i) (x j) := fun i u => by
  induction i, u using Nat.le_induction with
  | base => exact congruent_mod_N_refl
  | succ i u ih => exact relation_M_transitive (relation_M_symmetric (approx_cong_of_dvd (pow_dvd_pow l u) (c i))) ih
theorem ad_equivariance {K : Type} [NormedField K] : Continuous (ad L K) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem padic_matrix_convergence.ad_mul_vec_swap_right {x : ℕ → sq_matrix n ℤ} {g : sq_matrix n ℚ_[l]} (h : padic_matrix_convergence x g)
    (c : ∀ j a, congruent_mod_n (l ^ j) (x j * ad L ℤ a) (ad L ℤ (x j *ᵥ a) * x j)) : parabolic_automorphism_structure L g := fun y => by
  have e : ∀ i, g * ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l] (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l] (g *ᵥ Pi.single i 1) * g := fun i => by
    have s : Int.castRingHom ℚ_[l] ∘ Pi.single i 1 = Pi.single i 1 :=
      funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]
    have := (h.mul (.const _)).eq (padic_matrix_convergence.mul (a := ad L ℚ_[l] (g *ᵥ Pi.single i 1)) (((ad_equivariance.tendsto _).comp (tendsto_matrix_vector_product h _)).congr fun j =>
      ((map_ad_map (Int.castRingHom ℚ_[l]) (x j *ᵥ Pi.single i 1)).trans (by rw [ring_hom_map_matVec_mul, s]; rfl)).symm) h) fun j => c j (Pi.single i 1)
    rwa [show zeta_eval_triple l (ad L ℤ (Pi.single i 1)) = _ from map_ad_map (Int.castRingHom ℚ_[l]) (Pi.single i 1), s] at this
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem submodule_is_closed {K : Type} [NormedField K] (V : Submodule K (vec_2 n K)) : IsClosed (V : Set (vec_2 n K)) := by
  rw [show (V : Set (vec_2 n K)) = ⋂ φ ∈ V.dualAnnihilator, φ ⁻¹' {0} from Set.ext fun v => by
    rw [Set.mem_iInter₂]; exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v).symm]
  exact isClosed_biInter fun φ _ => isClosed_singleton.preimage φ.continuous_on_pi
theorem tendsto_smul_diff_implies_action_in_submodule {K : Type} [NormedField K] {V : Submodule K (vec_2 n K)} {t : ℕ → K} {g : ℕ → sq_matrix n K} {A : sq_matrix n K}
    (h : Tendsto (fun j => t j • (g j - 1)) atTop (𝓝 A)) {v : vec_2 n K} (k : ∀ j, g j *ᵥ v - v ∈ V) : A *ᵥ v ∈ V :=
  (submodule_is_closed V).mem_of_tendsto (tendsto_matrix_vector_product h v) (.of_forall fun j => by
    rw [smul_mulVec, sub_mulVec, one_mulVec]; exact V.smul_mem _ (k j))

section
variable {g s s' : sq_matrix n ℚ_[l]} {a v : vec_2 n ℚ_[l]} {V : is_symplectic_form n ℚ_[l]}
theorem topological_generator_in_closure (h : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) (k : ∀ v ∈ V, g *ᵥ v ∈ V) : a ∈ top_divides_y0 L V := predicate_iff.2 fun v u => h.elim fun _ h => tendsto_smul_diff_implies_action_in_submodule h.2 fun j =>
  sub_mem (transitive_via (S := {g}) (fun _ e => e ▸ k) (pow_mem (Algebra.self_mem_adjoin_singleton _ g) _) v u) u
theorem ad_annihilates_fixed_vector (h : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) (k : g *ᵥ v = v) : ad L ℚ_[l] a *ᵥ v = 0 :=
  h.elim fun _ h => tendsto_smul_diff_implies_action_in_submodule (V := ⊥) h.2 fun j => sub_eq_zero.2 (fixed_vector_pow_mulVec k _)
theorem conjugation_preserves_dense_generation (h : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) (p : parabolic_automorphism_structure L s) (i : s * s' = 1) : auxiliary_structure_hypotheses_transcendence_flatness_framework L (s * g * s') (s *ᵥ a) := h.imp fun m h => ⟨h.1, by
  rw [p.ad_linear_expansion i]
  refine (tendsto_matrix_product (tendsto_matrix_product tendsto_const_nhds h.2) tendsto_const_nhds).congr fun j => ?_
  rw [conjugate_power_identity_adic_approximation_submonoids i (mul_eq_one_comm.1 i), mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, i]⟩
theorem sub_measure_pow_scaling {k : ℕ} (z : 0 < k) (h : auxiliary_structure_hypotheses_transcendence_flatness_framework L (g ^ k) a) : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a :=
  h.elim fun m h => ⟨k * m, Nat.mul_pos z h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
theorem unit_sub_map_rank_formula {L₁ : structure_alt_jac m} {J} (p : J ∈ special_mu_set L₁) {φ : algebraic_structure_data_centralizer_adjoin_approximation n m ℚ_[l]} {ψ : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[l]} (i : ψ * φ = 1) {g₁ : sq_matrix m ℚ_[l]} (q : parabolic_automorphism_structure L₁ g₁) (e : g * φ = φ * g₁)
    (h : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) : ∃ a₁, auxiliary_structure_hypotheses_transcendence_flatness_framework L₁ g₁ a₁ ∧ ad L ℚ_[l] a * φ = φ * ad L₁ ℚ_[l] a₁ := by
  obtain ⟨k, z, h⟩ := h
  have e1 : ∀ (t : ℚ_[l]) j, t • (g ^ j - 1) * φ = φ * t • (g₁ ^ j - 1) := fun t j => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    congr 2
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1 := (tendsto_matrix_product h (tendsto_const_nhds (x := φ))).congr fun j => e1 _ _
  have h2 := (tendsto_matrix_product (tendsto_const_nhds (x := ψ)) h1).congr fun j => (Matrix.mul_assoc _ _ _).symm.trans (by rw [i, Matrix.one_mul])
  obtain ⟨a₁, e2⟩ := E.mod_three_cancellation_stabilizer.shift_deriv p _ _ _ (fun j => ⟨pow_ne_zero j p_adic_prime_nonzero, by
    rw [smul_inv_smul₀ (pow_ne_zero j p_adic_prime_nonzero), add_sub_cancel]; exact is_eigenvector_pow q _⟩) l_pow_tendsto_zero h2
  rw [e2] at h2
  exact ⟨a₁, ⟨k, z, h2⟩, tendsto_nhds_unique h1 (tendsto_matrix_product tendsto_const_nhds h2)⟩
theorem mem_via_pairing (p : parabolic_automorphism_structure L g) (i : s * g = 1) (b : abs_val_le_pow 1 g) (b' : abs_val_le_pow 1 s) : unitary_condition L g :=
  ⟨⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), p⟩, b, by rwa [inv_eq_left_inv i]⟩
theorem norm_bound_implies_convergence {j : ℕ} (h : ∀ p q, ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 2)) : approx_pair_polynomial_approximation_bounds_2 (l : ℝ)⁻¹ g 1 := fun p q =>
  (h p q).trans_lt ((pow_lt_self_of_lt_one₀ height_zero_real height_one_real (by omega)).trans_eq Padic.norm_p)
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k k' : vector_field_and_frame_conditions} {y y' : vec_2 D.n ℝ} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ} {g g' : sq_matrix D.n ℚ_[l]}
theorem coherent_sequence_yields_group_element (h : C.is_Galois_equivariant_pair σ y y' u) : ∃ g : sq_matrix D.n ℚ_[l], structure_good_function u g :=
  cauchy_sequence_exists_limit fun j => (C.wf _ _ _ _ h).2.2.2.1 _ _ (one_le_pow_2 _) (pow_dvd_pow l j.le_succ)
theorem approximation_bound_from_coherent_sequence (h : C.is_Galois_equivariant_pair σ y y' u) (t : structure_good_function u g) {j N : ℕ} (z : 0 < N) (d : l ^ j ∣ N) {A} (c : congruent_mod_n N (u N) A) (p q) :
    ‖(g - zeta_eval_triple l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  have w := (C.wf _ _ _ _ h).2.2.2.1
  padic_matrix_convergence.Z_satisfies_relation t (fun i e => relation_M_transitive (relation_M_symmetric (w _ _ (one_le_pow_2 i) (pow_dvd_pow l e))) (relation_M_transitive (w _ _ z d) (approx_cong_of_dvd d c))) p q
theorem power_preserves_coherent_sequence (h : C.is_Galois_equivariant_pair σ y y u) (i : ℕ) : C.is_Galois_equivariant_pair (σ ^ (i + 1)) y y fun N => u N ^ (i + 1) := by
  induction i with
  | zero => simpa using h
  | succ i ih => simp only [pow_succ _ (i + 1)]; exact C.mul _ _ _ _ _ _ _ h ih
variable (l C k y) in
def good_p_adic_elements : Set (sq_matrix D.n ℚ_[l]) := {g | ∃ u, rep_pair_admissibility C k y u ∧ structure_good_function u g}
theorem identity_in_approximation_subgroup (h : y ∈ D.X) : 1 ∈ good_p_adic_elements l C k y := ⟨fun _ => 1, ⟨_, fun _ _ => rfl, (C.one y h y _).2 ⟨1, one_mem _,
  ((congrArg (· *ᵥ y) gl_int_to_matrix_R_one).trans (one_mulVec y)).symm, fun _ _ => congruent_mod_N_refl⟩⟩, padic_matrix_one_map (l := l) ▸ padic_matrix_convergence.const 1⟩
theorem approximation_subgroup_closed_under_mul (h : g ∈ good_p_adic_elements l C k y) (h' : g' ∈ good_p_adic_elements l C k y) : g * g' ∈ good_p_adic_elements l C k y := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', ⟨σ', a', b'⟩, c'⟩ := h'
  exact ⟨_, ⟨_, fun z w => (congrArg σ (a' z w)).trans (a z w), C.mul _ _ _ _ _ _ _ b' b⟩, padic_matrix_convergence.mul c c'⟩
theorem approximation_subgroup_has_inverses (h : g ∈ good_p_adic_elements l C k y) : ∃ g' ∈ good_p_adic_elements l C k y, g' * g = 1 := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', b', e⟩ := C.inv _ _ _ _ b
  obtain ⟨g', c'⟩ := coherent_sequence_yields_group_element (l := l) b'
  exact ⟨g', ⟨u', ⟨_, fun z w => σ.symm_apply_eq.2 (a z w).symm, b'⟩, c'⟩,
    ((padic_matrix_convergence.mul c' c).eq (.const 1) fun j => e _ (one_le_pow_2 j)).trans padic_matrix_one_map⟩
theorem approximation_subgroup_elements_dense (h : g ∈ good_p_adic_elements l C k y) : parabolic_automorphism_structure D.L g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  padic_matrix_convergence.ad_mul_vec_swap_right c fun j a => ((C.wf _ _ _ _ b).2.2.2.2 _ (one_le_pow_2 j) a).1
theorem g_is_admissible (h : g ∈ good_p_adic_elements l C k y) : unitary_condition D.L g :=
  let ⟨_, ⟨_, _, c'⟩, i⟩ := approximation_subgroup_has_inverses h
  mem_via_pairing (approximation_subgroup_elements_dense h) i (padic_matrix_convergence.extract_witness_from_existential_bounded_field_degree_framework h.choose_spec.2) (padic_matrix_convergence.extract_witness_from_existential_bounded_field_degree_framework c')
theorem canonical_sequence_polynomial_bound (e : k ≤ k') (h : g ∈ good_p_adic_elements l C k' y) : g ∈ good_p_adic_elements l C k y :=
  let ⟨u, ⟨σ, a, b⟩, c⟩ := h
  ⟨u, ⟨σ, fun z w => a z (e w), b⟩, c⟩
theorem power_in_larger_set (f : FiniteDimensional ℚ k') (h : g ∈ good_p_adic_elements l C k y) : ∃ m, 0 < m ∧ g ^ m ∈ good_p_adic_elements l C k' y := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  obtain ⟨i, j, d, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := by
    obtain ⟨i, j, d, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (σ ^ i).toRingHom.toRatAlgHom.comp k'.val
    have e' : ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := fun z w => DFunLike.congr_fun e ⟨z, w⟩
    exact d.lt_or_gt.elim (fun d => ⟨i, j, d, e'⟩) fun d => ⟨j, i, d, fun z w => (e' z w).symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
  refine ⟨m + 1, m.succ_pos, _, ⟨_, fun z w => (σ ^ i).injective ?_, power_preserves_coherent_sequence b m⟩, ?_⟩
  · rw [e z w, add_assoc, pow_add σ i]; rfl
  · clear d e
    induction m with
    | zero => simpa using c
    | succ m ih => simp only [pow_succ _ (m + 1)]; exact padic_matrix_convergence.mul ih c
theorem integral_eigenvector_exists {ω : sq_matrix D.n ℚ} (h : ω ∈ W.commutant_of_lie_element D) : ∃ (d : ℕ) (z : sq_matrix D.n ℤ), 0 < d ∧ transfer_structure_congruence.map_int_to_rat z = (d : ℚ) • ω ∧
    ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := by
  obtain ⟨d, z, -, p, e, -⟩ := exists_common_denominator_for_two_matrices ω ω
  refine ⟨d, z, p, e, fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  simp only [Matrix.map_mul, map_ad_map]
  rw [show z.map (Int.castRingHom ℚ) = _ from e, smul_mul_assoc, mul_smul_comm, h]
theorem commutation_implies_admissibility {x : ℕ → sq_matrix D.n ℤ} (c : padic_matrix_convergence x g) (h : ∀ z : sq_matrix D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ j, congruent_mod_n (l ^ j) (x j * z) (z * x j)) : linear_constraints D g := fun ω w => by
  obtain ⟨d, z, p, e, q⟩ := integral_eigenvector_exists w
  have := (c.mul (.const z)).eq ((padic_matrix_convergence.const z).mul c) (h z q)
  rw [← integral_matrix_cast_to_l_adic, show z.map _ = _ from e, show map_int_poly_to_rat ℚ_[l] _ = _ from map_q_matrix_smul _ ω, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (by simpa using p.ne') this
theorem implies_e7_padic_matrix_and_dense_action_2 (poly_size_bound : central_element_commutation_transfer_structure_congruence) (h : g ∈ good_p_adic_elements l C k y) : linear_constraints D g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  commutation_implies_admissibility c fun z q j => poly_size_bound D C _ _ _ _ b z q _ (one_le_pow_2 j)
theorem padic_matrix_convergence.on (h : padic_matrix_convergence x a) (h' : padic_matrix_convergence x' b) {U : nat_le_mul_class n} (c : ∀ A, cast_vec_int_to_rat A ∈ U → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ (x j *ᵥ A - x' j *ᵥ A) i)
    {t : vec_2 n ℚ} (m : t ∈ U) : a *ᵥ option_elim_nat t = b *ᵥ option_elim_nat t := by
  obtain ⟨d, A, -, p, e1, -⟩ := exists_common_denominator_for_two_vectors t t
  have e2 : (fun i => (A i : ℚ_[l])) = (d : ℚ_[l]) • option_elim_nat t := funext fun i => by
    simpa [cast_vec_int_to_rat, option_elim_nat] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun e1 i)
  have := (h.mul (.const (replicateCol (Fin 1) A))).eq (h'.mul (.const (replicateCol (Fin 1) A))) fun j i _ =>
    c A (e1 ▸ U.smul_mem _ m) j i
  have g_inverse_lipschitz : (a *ᵥ fun i => (A i : ℚ_[l])) = b *ᵥ fun i => (A i : ℚ_[l]) := funext fun i => congrFun₂ this i 0
  rw [e2, mulVec_smul, mulVec_smul] at g_inverse_lipschitz
  exact smul_right_injective _ (by simpa using p.ne') g_inverse_lipschitz
theorem g_fixes_on_U (t1 : ring_homomorphism_properties) (h : g ∈ good_p_adic_elements l C k y) {U : nat_le_mul_class D.n} (e : ∀ t ∈ U, spectral_sl2_analytic D y t) {t : vec_2 D.n ℚ} (m : t ∈ U) :
    g *ᵥ option_elim_nat t = option_elim_nat t := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  have := padic_matrix_convergence.on c (.const 1) (fun A q j i => by rw [one_mulVec]; exact t1 D C σ y u b A (e _ q) _ i (one_le_pow_2 j)) m
  rwa [padic_matrix_one_map, one_mulVec] at this
theorem le_V {V : is_symplectic_form D.n ℚ_[l]} (h : ∀ ω ∈ W.commutant_of_lie_element D, ∀ g ∈ good_p_adic_elements l C k y, ∀ a, auxiliary_structure_hypotheses_transcendence_flatness_framework D.L g a → theta_linear_map ω *ᵥ a ∈ V) : p_adic_span_submodule l C k y ≤ V :=
  Submodule.span_le.2 fun _ ⟨ω, w, u, g, a, p, q, s, e⟩ => e ▸ h ω w g ⟨u, p, q⟩ a s
theorem action_in {ω a} (w : ω ∈ W.commutant_of_lie_element D) (h : g ∈ good_p_adic_elements l C k y) (s : auxiliary_structure_hypotheses_transcendence_flatness_framework D.L g a) : theta_linear_map ω *ᵥ a ∈ p_adic_span_submodule l C k y :=
  let ⟨u, p, q⟩ := h
  Submodule.subset_span ⟨ω, w, u, g, a, p, q, s, rfl⟩
theorem lie_mem' {a} (h : g ∈ good_p_adic_elements l C k y) (s : auxiliary_structure_hypotheses_transcendence_flatness_framework D.L g a) : a ∈ p_adic_span_submodule l C k y := by
  have := action_in (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (one_mem (compose_single D.L ℚ))) h s
  rwa [show theta_linear_map 1 = 1 from matrix_map_rat_cast_one, one_mulVec] at this
theorem stable_under_e7_padic_matrix_and_dense_action {ω} (w : ω ∈ W.commutant_of_lie_element D) : ∀ a ∈ p_adic_span_submodule l C k y, theta_linear_map ω *ᵥ a ∈ p_adic_span_submodule l C k y :=
  le_V (V := (p_adic_span_submodule l C k y).comap (theta_linear_map ω).mulVecLin) fun ω' w' g h a s => by
    have := action_in (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (mul_mem (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w) (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w'))) h s
    rwa [show theta_linear_map _ = _ from matrix_map_rat_cast_mul _ _, ← mulVec_mulVec] at this
theorem stable_under_g (poly_size_bound : central_element_commutation_transfer_structure_congruence) (h : g ∈ good_p_adic_elements l C k y) : ∀ a ∈ p_adic_span_submodule l C k y, g *ᵥ a ∈ p_adic_span_submodule l C k y :=
  le_V (V := (p_adic_span_submodule l C k y).comap g.mulVecLin) fun ω w g₁ h₁ a s => by
    obtain ⟨g', m, i⟩ := approximation_subgroup_has_inverses h
    have := action_in w (approximation_subgroup_closed_under_mul (approximation_subgroup_closed_under_mul h h₁) m) (conjugation_preserves_dense_generation s (approximation_subgroup_elements_dense h) (mul_eq_one_comm.1 i))
    rwa [mulVec_mulVec, ← implies_e7_padic_matrix_and_dense_action_2 poly_size_bound h ω w, ← mulVec_mulVec] at this
theorem le_double_bracket (poly_size_bound : central_element_commutation_transfer_structure_congruence) : p_adic_span_submodule l C k y ≤ top_divides_y0 D.L (p_adic_span_submodule l C k y) := le_V fun ω w g h a s => predicate_iff.2 fun b m => by
  rw [show ad D.L _ (theta_linear_map ω *ᵥ a) *ᵥ b = _ from central_element_adjoint_shift (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w)) a b]
  exact predicate_iff.1 (topological_generator_in_closure s (stable_under_g poly_size_bound h)) _ (stable_under_e7_padic_matrix_and_dense_action w b m)
theorem monotone_in_k_e7_padic_matrix_and_dense_action_3 (theta_log_map : p_adic_log_spectrum_bound) (f : FiniteDimensional ℚ k') : p_adic_span_submodule l C k y ≤ p_adic_span_submodule l C k' y := le_V fun ω w g h a s => by
  obtain ⟨m, z, h'⟩ := power_in_larger_set f h
  obtain ⟨a', s'⟩ := (theta_log_map _ D.L l _ ⟨_, D.mem⟩ (g_is_admissible h')).1
  obtain ⟨q, -, rfl⟩ := ((theta_log_map _ D.L l _ ⟨_, D.mem⟩ (g_is_admissible h)).2 a' (sub_measure_pow_scaling z s')).2.1 a s
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (action_in w h' s')
theorem norm_bound_by_l_power_j {j : ℕ} (h : ∀ u, rep_pair_admissibility C k y u → ∃ N, 0 < N ∧ l ^ j ∣ N ∧ congruent_mod_n N (u N) 1) (m : g ∈ good_p_adic_elements l C k y) (p q) :
    ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := m
  obtain ⟨N, z, d, e⟩ := h u ⟨σ, a, b⟩
  exact padic_matrix_one_map (l := l) ▸ approximation_bound_from_coherent_sequence b c z d e p q

omit [Fact l.Prime]
theorem condition_k_monotone_in_k (h : C.monotone_predicate_le k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.monotone_predicate_le k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem abs_le_mul_height_one {η η' : ℝ} (h : C.bounded_growth_embeddings k y η) (e : η ≤ η') : C.bounded_growth_embeddings k y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem condition_k_implies_exists_eta (h : C.monotone_predicate_le k y) : ∃ η, C.bounded_growth_embeddings k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  choose m c z e using fun i => E.algebraic_integer_discriminant_bounds.algebraic_integer_scaling (x := C.θ 3 y i / C.θ 3 y j)
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have M0 : ((∏ i, m i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => z i)
  refine ⟨‖((∏ i, m i : ℤ) : ℂ)‖ + ∑ i, c i, by positivity, (∏ i, m i : ℤ) / C.θ 3 y j, div_ne_zero M0 a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨mul_mem (intCast_mem k _) (h.2.2.2 i j), ?_, fun σ => ?_⟩
  · obtain ⟨d, e1⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [e1, mul_comm (m i), Int.cast_mul, mul_assoc]
    exact (isIntegral_algebraMap (x := d)).mul (e i).1
  · have e1 := (e i).2 σ
    rw [map_mul, norm_mul, map_intCast] at e1 ⊢
    rw [Real.exp_add]
    refine mul_le_mul ((le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)) (((le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      e1).trans (Real.exp_le_exp.2 (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
      (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (z i)
theorem group_action_preserves_subset {M : ℕ} {γ : gl_int D.n} (m : γ ∈ D.tag_of M) (h : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X :=
  (((field_property_instance D M).1 γ).1 m).1.2.le ⟨y, h, rfl⟩
theorem map_preserves_both_conditions {γ : gl_int D.n} (m : γ ∈ D.tag_of 3) (h : C.monotone_predicate_le k y) {η} (h' : C.bounded_growth_embeddings k y η) :
    C.monotone_predicate_le k (multiplicative_action_instance γ y) ∧ C.bounded_growth_embeddings k (multiplicative_action_instance γ y) η := by
  obtain ⟨s, z, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h.1 _ (group_action_preserves_subset m h.1)).2 ⟨γ, m, rfl⟩
  obtain ⟨p, t, z', q⟩ := h'
  refine ⟨⟨group_action_preserves_subset m h.1, h.2.1, h.2.2.1, fun i j => ?_⟩, p, t / s, div_ne_zero z' z, fun i => ?_⟩
  · rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ z]
    exact h.2.2.2 i j
  · rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ z]
    exact q i
end almost_complex_lattice_automorphic.E7
