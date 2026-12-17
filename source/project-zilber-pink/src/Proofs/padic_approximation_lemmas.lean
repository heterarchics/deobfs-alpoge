import Proofs.ring_hom_polynomial_eval

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.M
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open MvPolynomial (eval X aeval)
variable {p n : ℕ} [hp : Fact p.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {S : p_adic_field_data p → (fixed_weight_structure → sq_matrix D.n ℤ_[p]) → sq_matrix D.n ℂ} {u : p_adic_field_data p}
  {ρ ρ' : fixed_weight_structure → sq_matrix D.n ℤ_[p]} {y : vec_2 D.n ℝ} {θ θ' : vec_2 D.n ℂ} {b : Finset ℂ}

lemma times_matrix_equals_i_times (a b : sq_matrix n ℤ_[p]) : pos_sqrt_matrix (a * b) = pos_sqrt_matrix a * pos_sqrt_matrix b := Matrix.map_mul (f := PadicInt.Coe.ringHom)
omit hp in
lemma contractive_algebra_hom_continuous {K ι : Type} [Field K] [Fintype ι] (ν : AbsoluteValue K ℝ) (P : MvPolynomial ι K) (z : ι → K) {η : ℝ} (h : 0 < η) :
    ∃ ε > 0, ∀ z', (∀ i, ν (z' i - z i) < ε) → ν (eval z' P - eval z P) < η := by
  letI := ν.toNormedField
  obtain ⟨ε, e, k⟩ := Metric.continuous_iff.1 P.continuous_eval z η h
  exact ⟨ε, e, fun z' a => (dist_eq_norm _ _).symm.trans_lt (k z' ((dist_pi_lt_iff e).2 fun i => (dist_eq_norm _ _).trans_lt (a i)))⟩
lemma g_le_b {σ : fixed_weight_structure} (h : σ ∈ u.G b) : σ ∈ u.G ∅ := ⟨h.1, h.2.1, by simp⟩
lemma extension_p_adic_approximation_lemmas (r : u.structure_lt_m ∅ ρ) (a : u.vanishing_ideal_cone_geometry b) : u.structure_lt_m b ρ := ⟨a, r.2.1, fun σ s τ t => r.2.2.1 σ (g_le_b s) τ (g_le_b t),
  fun ε e => (r.2.2.2 ε e).imp fun _ h => ⟨h.1, fun σ s => h.2 σ (g_le_b s)⟩⟩
lemma rho_fixed_point_on_finite_set (r : u.structure_lt_m ∅ ρ) (j : ℕ) : ∃ b, u.vanishing_ideal_cone_geometry b ∧ ∀ σ ∈ u.G ∅, (∀ a ∈ b, σ a = a) → gamma_existence_2 j (ρ σ) = 1 :=
  (r.2.2.2 _ (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-j : ℤ))).imp fun _ h => ⟨h.1, fun σ s f =>
    (truncation_iff_norm_bound.2 fun k k' => (h.2 σ s f k k').le).trans (map_one _)⟩
omit hp in
lemma conjugation_map_apply {g : sq_matrix D.n ℂ} (i : IsUnit g) (a : parabolic_automorphism_structure D.L g) (e : g * ad D.L ℂ θ = ad D.L ℂ θ' * g) : θ' = g *ᵥ θ :=
  ad_L_injective_char_zero D.mem (i.mul_right_cancel (e.symm.trans (a θ)))
lemma shift_deriv (s : is_axiomatic_p_adic_lfun S) (r : u.structure_lt_m ∅ ρ) (a : ∀ σ ∈ u.G ∅, parabolic_automorphism_structure D.L (ρ σ)) : ∃ θ, S u ρ = ad D.L ℂ θ := by
  have eval_fst_map : ∀ {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (A : sq_matrix D.n R) i k l, ev j ((mvPolynomialX _ _ _ * ad D.L _ (Pi.single i 1) -
      ad D.L _ (mvPolynomialX _ _ _ *ᵥ Pi.single i 1) * mvPolynomialX _ _ _ : sq_matrix D.n _) k l) A =
      (A * ad D.L R (Pi.single i 1) - ad D.L R (A *ᵥ Pi.single i 1) * A) k l := fun j A i k l => by
    change (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix _ k l = _
    have : (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix (mvPolynomialX _ _ _) = A :=
      Matrix.ext fun k l => MvPolynomial.eval₂Hom_X' j (fun i : Fin D.n × Fin D.n => A i.1 i.2) (k, l)
    rw [map_sub, map_mul, map_mul, map_ad_map, map_ad_map, ring_hom_map_matVec_mul, pi_single_one_degree_bound, this]
  have matrix_right_inverse : ∀ i, ad D.L ℂ (S u ρ *ᵥ Pi.single i 1) = S u ρ * ad D.L ℂ (Pi.single i 1) - ad D.L ℂ (Pi.single i 1) * S u ρ := fun i =>
    (sub_eq_zero.1 (Matrix.ext fun k l => by
      have t := s.loc u ∅ ρ _ r (fun σ m => (eval_fst_map _ _ i k l).trans (congrFun (congrFun (sub_eq_zero.2
        (ad_intertwining_map PadicInt.Coe.ringHom (a σ m) _)) k) l)) 2
      generalize S u ρ = Θ at t ⊢
      have e : ∀ A B E : sq_matrix D.n (Polynomial ℂ), ∀ x : Polynomial ℂ, (1 + x • A) * E - (E + x • B) * (1 + x • A) =
          x • (A * E - E * A - B) - x ^ 2 • (B * A) := fun A B E x => by
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      rw [eval_fst_map, show ∑ i ∈ Finset.range 2, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C) =
        1 + (Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix Θ by simp [Finset.sum_range_succ], add_mulVec, one_mulVec, smul_mulVec, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds,
        e, ← pi_single_one_degree_bound Polynomial.C, ← ring_hom_map_matVec_mul, ← map_ad_map, ← map_ad_map, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at t
      exact (Polynomial.coeff_C_zero.symm.trans (Polynomial.coeff_X_mul _ 0).symm).trans
        (Polynomial.X_pow_dvd_iff.1 ((dvd_sub_left (dvd_mul_right _ _)).1 t) 1 one_lt_two))).symm
  refine derivation_is_inner_simultaneous_diagonalization_lie D.mem fun x => ?_
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, matrix_right_inverse, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
omit hp in
lemma mk_derivative_from_leibniz {A : sq_matrix n ℤ} {α : sq_matrix n ℚ} {q : ℚ} (q0 : q ≠ 0) (h : map_int_to_rat A = q • α) : A.det = 0 ↔ α.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), Int.cast_det, show A.map _ = q • α from h, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ q0)]
lemma fixed_point_transfer (fn : homomorphism_compatibility) {σ : fixed_weight_structure} {α : sq_matrix D.n ℚ} {A : sq_matrix D.n ℤ} {q : ℚ} (hA : map_int_to_rat A = q • α) (i : D.Hom D α) {a a' : sq_matrix D.n ℤ_[p]}
    (m : structure_special_element_closure_congruence C σ y y a) (m' : structure_special_element_closure_congruence C σ (map_to_real_x α *ᵥ y) (map_to_real_x α *ᵥ y) a') :
    ∃ β B, map_int_to_rat B = q • β ∧ D.Hom D β ∧ map_to_real_x α *ᵥ y = map_to_real_x β *ᵥ y ∧ a' * over_implies A = over_implies B * a := by
  obtain ⟨w, k, r⟩ := mk_iff.1 m
  obtain ⟨w', k', r'⟩ := mk_iff.1 m'
  obtain ⟨v, k₁, o⟩ := C.inv _ _ _ _ k
  obtain ⟨β, j, ⟨d, A₀, B₀, d0, h1, h2, l⟩, e⟩ := fn D D C C σ α y y _ w w' i k k'
  have c : approx_sequence w := (C.wf _ _ _ _ k).2.2.2.1
  have c' : approx_sequence w' := (C.wf _ _ _ _ k').2.2.2.1
  have e1 := adjoint_map_commutes l
  rw [approx_to_adic_matrix_mul w' fun _ => A₀, approx_to_adic_matrix_mul (fun _ => B₀) w, of_real_implies_complex, of_real_implies_complex, map_int_to_rat, map_int_to_rat, h1, h2, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
    lift_factorization_existence d0] at e1
  have e2 : ad_mul_vec_swap_right (fun N => w' N * A) = mod_p_map (q • β) * ad_mul_vec_swap_right w := by
    rw [approx_to_adic_matrix_mul w' fun _ => A, of_real_implies_complex, hA, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, e1]
  obtain ⟨B, hB⟩ := integral_lift_via_coprime_denominator ((c'.mul (.const A)).mul (C.wf _ _ _ _ k₁).2.2.2.1) (β := q • β) (by
    rw [approx_to_adic_matrix_mul (fun N => w' N * A) v, e2, mul_assoc, ← approx_to_adic_matrix_mul, adjoint_map_commutes (v := fun _ => 1) fun N p => commutativity_of_invertible_product (o N p), one_in_subgroup, mul_one])
  rw [hB, ← of_real_implies_complex, ← approx_to_adic_matrix_mul] at e2
  exact ⟨β, B, hB.symm, j, e, truncation_injective fun j => by
    rw [map_mul, map_mul, r, r', proj_int_eq_lift, proj_int_eq_lift, ← map_mul, ← map_mul]
    exact congruent_mod_N_iff_map_zmod.1 ((zmod_matrix_equiv_iff (c'.mul (.const A)) ((approx_sequence.const B).mul c)).2 e2 _ linear_map_lift)⟩
lemma val_transform_under_rational_map (fn : homomorphism_compatibility) (s : is_axiomatic_p_adic_lfun S) {q : ℕ} {α : sq_matrix D.n ℚ} (h : matrix_degree_bounded.multiplier_structure D D q α) (v : Val C S u y θ) (v' : Val C S u (matrix_degree_bounded.transpose_2 α y) θ') :
    θ' = α.map (Rat.castHom ℂ) *ᵥ θ := by
  classical
  obtain ⟨q0, i, α', -, -, e, d⟩ := h
  obtain ⟨⟨m, -⟩, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  have q_bracket_bound : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  obtain ⟨A, hA⟩ : ∃ A : sq_matrix D.n ℤ, map_int_to_rat A = (q : ℚ) • α := ⟨fun i j => (q * α i j).num, Matrix.ext fun i j =>
    Rat.coe_int_num_of_den_eq_one (d i j).1⟩
  have a0 := (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨K, hK⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sequence_selector_def (D := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 m)
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ β B, map_int_to_rat B = (q : ℚ) • β → D.Hom D β → β.det ≠ 0 → ∀ i j, |(B i j : ℝ)| ≤ q * (K * (1 + ‖map_to_real_x β *ᵥ y‖)) :=
    fun β B h j z k l => by
    have : (B k l : ℝ) = q * map_to_real_x β k l := by simpa [map_to_real_x] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun h k) l)
    rw [this, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hK (map_to_real_x β) ⟨(((Rat.castHom ℝ).map_det β).symm.trans_ne ((map_ne_zero _).2 z)).isUnit,
      (hom_equivariance_of_ad j :)⟩ k l).1 q.cast_nonneg
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q * (K * (1 + ‖map_to_real_x α *ᵥ y‖)) + q * (K * (1 + ‖map_to_real_x α *ᵥ y‖))) (Nat.one_lt_cast.2 hp.out.one_lt)
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := rho_fixed_point_on_finite_set r N
  obtain ⟨b', card_le_two_pow_T, block_matrix_assembly⟩ := rho_fixed_point_on_finite_set r' N
  have al : u.vanishing_ideal_cone_geometry (b ∪ b') := fun a h => (Finset.mem_union.1 h).elim (bound_iterated a) (card_le_two_pow_T a)
  have c := s.galois_image_membership u _ ρ ρ' (pos_sqrt_matrix (over_implies A)) (extension_p_adic_approximation_lemmas r al) (extension_p_adic_approximation_lemmas r' al) fun σ g => by
    obtain ⟨β, B, h, j, e1, e2⟩ := fixed_point_transfer fn hA i (k σ (g_le_b g)) (k' σ (g_le_b g))
    have z : β.det ≠ 0 := fun z => a0 ((mk_derivative_from_leibniz q_bracket_bound hA).1 (by
      have := congrArg det e2
      rwa [det_mul, det_mul, over_implies, ← RingHom.map_det, ← RingHom.map_det, (mk_derivative_from_leibniz q_bracket_bound h).2 z, map_zero, zero_mul,
        ((isUnit_iff_isUnit_det _).1 (twist_scalar_is_lie_element (k' σ (g_le_b g))).1).mul_right_eq_zero, eq_intCast, Int.cast_eq_zero] at this))
    have := congrArg (gamma_existence_2 N) e2
    rw [map_mul, map_mul, k_leq_R_bound σ (g_le_b g) fun a h => g.2.2 a (Finset.mem_union_left _ h),
      block_matrix_assembly σ (g_le_b g) fun a h => g.2.2 a (Finset.mem_union_right _ h), one_mul, mul_one, proj_int_eq_lift, proj_int_eq_lift] at this
    obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun k l => Int.eq_zero_of_abs_lt_dvd (congruent_mod_N_iff_map_zmod.2 this k l) (by
      have := ((abs_sub _ _).trans (add_le_add (extract_witness_from_existential_bounded_field_degree_framework _ _ hA i a0 k l) (e1 ▸ extract_witness_from_existential_bounded_field_degree_framework _ _ h j z k l :))).trans_lt hN
      exact_mod_cast this))
    rw [← times_matrix_equals_i_times, ← times_matrix_equals_i_times, e2]
  rw [t, t', show (pos_sqrt_matrix (over_implies A)).map u.j = (q : ℂ) • α.map (Rat.castHom ℂ) from Matrix.ext fun k l =>
    (map_intCast (u.j.comp PadicInt.Coe.ringHom) _).trans (by
      simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun hA k) l)), smul_mul_assoc, mul_smul_comm] at c
  exact conjugation_map_apply (((isUnit_iff_isUnit_det α).2 a0.isUnit).map (Rat.castHom ℂ).mapMatrix) (ad_intertwining_map _ i.1)
    (smul_right_injective _ (Nat.cast_ne_zero.2 q0.ne') c)
lemma val_transform_under_ring_homomorphism (s : is_axiomatic_p_adic_lfun S) {u' : p_adic_field_data p} {τ : fixed_weight_structure} {y' : vec_2 D.n ℝ} {a : sq_matrix D.n ℤ_[p]} (i : matroid_isomorphism u u' τ) (m : structure_special_element_closure_congruence C τ y y' a)
    (v : Val C S u y θ) (v' : Val C S u' y' θ') : θ' = (pos_sqrt_matrix a).map u'.j *ᵥ (τ.toRingHom ∘ θ) := by
  obtain ⟨-, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  obtain ⟨b, m', e⟩ := inverse_twist_relation m
  have e' : ∀ c, a * (b * c) = c := fun c => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have r1 : u'.structure_lt_m ∅ fun σ => b * (ρ' σ * a) := ⟨r'.1, by simp only [r'.2.1, one_mul, e], fun σ g σ' g' => by
    simp only [r'.2.2.1 σ g σ' g', mul_assoc, e'], fun ε p => (truncation_separates_points p).elim fun j q => (rho_fixed_point_on_finite_set r' j).imp fun c h => ⟨h.1, fun σ g f =>
      q _ _ (by rw [map_mul, map_mul, h.2 σ g f, one_mul, ← map_mul, e])⟩⟩
  have c := s.galois_image_membership u' ∅ _ ρ' (pos_sqrt_matrix a) r1 r' fun σ _ => by rw [← times_matrix_equals_i_times, ← times_matrix_equals_i_times, e']
  rw [s.nat u u' τ.toRingHom ∅ ∅ ρ _ i.1 (fun a => (i.2 a).2) r r1 fun σ g σ' g' h => quotient_unique
    ((show τ⁻¹ * (σ' * τ) = σ from RingEquiv.ext fun z => τ.symm_apply_eq.2 (h ⟨z, trivial⟩ ⟨_, trivial⟩ rfl)) ▸
      quotient_composition (quotient_composition m (k' σ' g')) m' :) (k σ g), t, t', show (ad D.L ℂ θ).map τ.toRingHom = _ from map_ad_map τ.toRingHom θ] at c
  exact conjugation_map_apply ((twist_scalar_is_lie_element m).1.map (u'.j.comp PadicInt.Coe.ringHom).mapMatrix) (ad_intertwining_map (u'.j.comp PadicInt.Coe.ringHom) (twist_scalar_is_lie_element m).2) c

omit hp in
theorem cp_implies_lifting_property : main_implication_p_adic_galois_framework := fun fn _ rep inr continuity_axiom_from_height_axiom D C p _ S s => by
  have ex : ∀ (u : p_adic_field_data p) y, rational_point_def C u.K y → ∃ θ, Val C S u y θ := fun u y h => by
    obtain ⟨ρ, k, r⟩ := (rep D C p).2.2 _ y h
    have r' : u.structure_lt_m ∅ ρ := ⟨by simp [p_adic_field_data.vanishing_ideal_cone_geometry], r.1, fun σ g τ g' => r.2.1 σ g.2.1 τ g'.2.1, fun ε e =>
      (r.2.2 ε e).imp fun b h => ⟨h.1, fun σ g => h.2 σ g.2.1⟩⟩
    exact (shift_deriv s r' fun σ g => (twist_scalar_is_lie_element (k σ g.2.1)).2).imp fun θ e => ⟨h, ρ, fun σ g => k σ g.2.1, r', e⟩
  refine ⟨fun u y h => existsUnique_of_exists_of_unique (ex u y h) fun θ θ' ⟨_, ρ, k, r, t⟩ ⟨_, ρ', k', r', t'⟩ => ad_L_injective_char_zero D.mem ?_,
    fun Q i => ⟨fun u u' τ y y' θ θ' a j m n v v' => ?_, fun u j α y θ θ' h n v v' => ?_, fun u y θ c η ⟨m, ρ, k, r, t⟩ n eta_pos => ?_⟩⟩
  · simpa [t, t'] using s.galois_image_membership u ∅ ρ ρ' 1 r r' fun σ g => by rw [quotient_unique (k σ g) (k' σ g), one_mul, mul_one]
  · rw [val_transform_under_ring_homomorphism s j m v v', n Q i, ← aeval_eigenvalue_map]; rfl
  · rw [val_transform_under_rational_map fn s h v v', n Q i]
  obtain ⟨π, hπ⟩ := (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (ad_L_injective_char_zero D.mem))
  obtain ⟨P, hP⟩ : ∃ P : hermitian_complex_structure D.n ℂ, ∀ θ, eval (fun i => ad D.L ℂ θ i.1 i.2) P = aeval θ Q :=
    ⟨aeval (fun l => ∑ i, X i * .C (π (single i.1 i.2 1) l)) Q, fun θ => (aeval_eigenvalue_map _ _ _).trans (congrArg (aeval · Q) (funext fun l => by
      refine Eq.trans ?_ (congrFun ((congrArg π (matrix_eq_sum_single _).symm).trans (LinearMap.congr_fun hπ θ)) l)
      simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fintype.sum_prod_type, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrFun ((π.map_smul _ _).symm.trans
        (congrArg π ((smul_single _ _ _ _).trans (congrArg _ (mul_one _))))) l))⟩
  obtain ⟨ε, e0, he⟩ := contractive_algebra_hom_continuous u.v.ν P (fun i => ad D.L ℂ θ i.1 i.2) eta_pos
  obtain ⟨η', e1, h1⟩ := s.contractive_algebra_hom_continuous u ∅ ρ r ε e0
  obtain ⟨ε', e2, h2⟩ := continuity_axiom_from_height_axiom D C p u.v y c η' m.1 n e1
  refine ⟨ε', e2, fun y' θ' v h => ?_⟩
  obtain ⟨γ, g, h3⟩ := h2 y' v.1.1 h
  obtain ⟨θ₁, v₁⟩ := ex u (multiplicative_action_instance γ y') ⟨scaled_sum_in_lattice g v.1.1, v.1.2.1, fun i j => (normalize_proportional (theta_proportional_under_action (card_le_two_pow_T C) g v.1.1) j i).symm ▸ v.1.2.2 i j⟩
  have q := val_transform_under_rational_map (α := matrix_degree_bounded.map_int_to_rat γ.1) fn s ⟨one_pos, (group_element_gives_hom g).2.2, _, (group_element_gives_hom (inv_mem g)).2.2, (gl_int_to_matrix_R_inv γ).2, (gl_int_to_matrix_R_inv γ).1, fun i j =>
    ⟨by simp, by simp [int_vec_to_rat]⟩⟩ v ((of_scalar_gamma γ y').symm ▸ v₁ :)
  obtain ⟨-, ρ₁, k₁, r₁, t₁⟩ := v₁
  rw [← (inr D C p).1 γ g Q i _ (Rat.castHom ℂ) θ', ← q, ← hP, ← hP]
  exact he _ fun i => by simpa only [t, t₁, Matrix.sub_apply] using h1 ρ₁ r₁ (fun σ g => h3 σ _ _ g.1 (k σ g) (k₁ σ g)) i.1 i.2

end almost_complex_lattice_automorphic.p_adic_galois_framework.M
