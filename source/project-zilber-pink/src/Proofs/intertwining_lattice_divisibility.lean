import Proofs.twisted_lie_algebra_projection
import Proofs.weight_decomposition_proximity_2
import Proofs.integral_eigenvalue_spectrum

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pairing_with_nu_definition
open Matrix
open L (ad_antisymmetric_simultaneous_diagonalization_lie M_nonsingular matrix_bilinear_form_injective one_over_E_positive)
open LT (rational_to_complex_matrix_embedding sigma_symm_inverse ad_rational_lift ad_product_commutes_with_embedding tensor_product_smul_compat sigma_preserves_nonzero_lie_subalgebra_classification)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation rational_centralizer_maps_to_R centralizer_bilinear_form_symmetry val_adjugate)
open lie_adjugation_intertwining (closure_transfer_across_spans paired_relation_structure circuit_element is_integer_matrix_integer_matrix_properties)
open lie_adjugation_intertwining.R (idempotent_projection_properties bounded_sum_inductive commutator_x fixed_subfield_def eigenvalue_equiv_extended_module from_simple_lie_algebra_realization adjoint_characterization span_le_of_mem U_subset_extended_module extended_closed_under_scalar span_le_iff map_le_map_mulVecLin bracket_span_closure set_Q_membership rational_matrix_complexification_compat col_mulVec_multiplicative rational_matrix_fixed_by_sigma span_closed_under_sigma property_from_galois_invariance)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {S : Submodule ℂ (vec_2 n ℂ)} {e : sq_matrix n ℂ} {e' : sq_matrix n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
theorem finSuccEquiv_degree_bounded (h : idempotent_projection_properties L S e) (s : bounded_sum_inductive L S) : theta_function_properties_trace_identities_and_valuation_bounds L e := by
  refine ⟨h.id, adjoint_characterization.2 h.property_B_monotone_in_R, fun a u => ext_iff_mulVec.2 fun x => ?_, by_contra fun z => ?_,
    fun V l i => or_iff_not_imp_left.2 fun d => le_antisymm l ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (h.special_perm_commutes_with_product s (s.sub a (u ▸ h.le a)) x).symm
  · obtain ⟨x, x1, c0_prime_bound⟩ := h.ex
    refine c0_prime_bound (h.bracket_orthogonal_fixed_implies_zero s x1 fun b u => ?_)
    rw [commutator_x, ← u, ← x1, mulVec_mulVec x, not_not.1 (not_exists.1 z b), zero_mulVec]
  · obtain ⟨x, m, x0⟩ := (Submodule.ne_bot_iff _).1 d
    obtain ⟨y, rfl⟩ := l m
    rintro _ ⟨b, rfl⟩
    exact h.min V (fun a u b v w => by rw [h.multiplicative_action_instance s (s.sub a u) w]; exact i a b v) _ m (h.exp_decay_factor y) x0 b
theorem perm_cond_apply (p : ψ * e = ψ) {a b : vec_2 n ℂ} (h : e *ᵥ a = e *ᵥ b) : ψ *ᵥ a = ψ *ᵥ b := by
  rw [← p, ← mulVec_mulVec, ← mulVec_mulVec, h]
theorem inj (p : analytic_path_structure L L' e e' ψ) (a : vec_2 n ℂ) (h : ψ *ᵥ a = 0) : e *ᵥ a = 0 := by
  obtain ⟨⟨i, -, c, -, m⟩, ⟨-, -, -, ⟨x, d⟩, -⟩, p, r, k⟩ := p
  refine (m (_ ⊓ LinearMap.ker ψ.mulVecLin) inf_le_left ?_).elim (fun z => z.le ⟨⟨a, rfl⟩, show ψ *ᵥ e *ᵥ a = 0 by
    rw [mulVec_mulVec, p, h]⟩) fun z => (d (ext_iff_mulVec.2 fun y => ?_)).elim
  · rintro b _ ⟨⟨y, rfl⟩, u⟩
    refine ⟨⟨ad L ℂ (e *ᵥ b) *ᵥ y, show e *ᵥ ad L ℂ (e *ᵥ b) *ᵥ y = ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y from ?_⟩,
      show ψ *ᵥ ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y = 0 from ?_⟩
    · rw [mulVec_mulVec, mulVec_mulVec, c _ (by rw [mulVec_mulVec, i])]
    · rw [mulVec_mulVec, k, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ y = 0 from u, mulVec_zero]
  · obtain ⟨b, q⟩ := r.ge ⟨y, rfl⟩
    rw [← mulVec_mulVec, ← show ψ *ᵥ b = e' *ᵥ y from q, ← p, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ b = 0 from (z.ge ⟨b, rfl⟩).2,
      mulVec_zero, zero_mulVec]
theorem identity_intertwining (h : theta_function_properties_trace_identities_and_valuation_bounds L e) : analytic_path_structure L L e e e := ⟨h, h, h.1, rfl, fun a => (h.2.2.1 _ (by rw [mulVec_mulVec, h.1])).symm⟩
theorem rational_inner_product_embedding (a b : vec_2 n ℚ) : fixed_subfield_def L (rational_to_complex_matrix_embedding n a) (rational_to_complex_matrix_embedding n b) = ((a ⬝ᵥ transpose_relation L ℚ *ᵥ b : ℚ) : ℂ) := by
  simp [transpose_relation, mulVec, dotProduct, rational_to_complex_matrix_embedding]
theorem single_embedding_preserved (j : Fin n) : rational_to_complex_matrix_embedding n (cast_vec_int_to_rat (Pi.single j 1)) = Pi.single j 1 := funext fun k => by
  show ((((Pi.single j 1 : vec_2 n ℤ) k : ℤ) : ℚ) : ℂ) = _
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp
end
theorem divisibility_from_intertwining_data {n : ℕ} {L : structure_alt_jac n} {D : data_bundle_almost_complex_lattice_automorphic} {W : nat_le_mul_class D.n} {e : sq_matrix n ℂ} {e' : sq_matrix D.n ℂ} {ψ : Matrix (Fin D.n) (Fin n) ℂ} {N q q' c : ℕ}
    (p : analytic_path_structure L D.L e e' ψ) (f : idempotent_projection_properties D.L (cons_bit W) e') (s : bounded_sum_inductive D.L (cons_bit W)) (d : D.valuation_divisibility_property_bounded_integer_matrix_constructions W N) (k : ∀ a b, (q : ℂ) * (ψ *ᵥ a) ⬝ᵥ transpose_relation D.L ℂ *ᵥ ψ *ᵥ b =
      q' * (ad L ℂ (e *ᵥ a) * ad L ℂ (e *ᵥ b) * e).trace) (v : q * (transpose_relation D.L ℤ).det.natAbs ∣ c) : is_integer_matrix_shimura_heights_and_zariski_topology (c * N ^ 2) e' := by
  choose π h_valuation_lt_one h_pi_prop using d.2
  have h1 : ∀ a, e' *ᵥ rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat (π a)) = (N : ℂ) • e' *ᵥ rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat a) := fun a => by
    rw [eq_comm, ← mulVec_smul, ← sub_eq_zero, ← mulVec_sub, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub,
      ← Nat.cast_smul_eq_nsmul ℚ]
    refine s.Q_to_B fun b => (f.property_B_monotone_in_R _ _).trans ((toBilin'_apply' _ _ _).symm.trans ((span_le_iff (S := LinearMap.ker (toBilin' (transpose_relation D.L ℂ) _))).2
      (fun x m => (toBilin'_apply' _ _ _).trans ((rational_inner_product_embedding _ _).trans ?_)) (f.le b)))
    rw [h_pi_prop a x m, Rat.cast_zero]
  have h2 : ∀ a, cast_vec_int_to_rat a ∈ W → ∃ a₀, ψ *ᵥ a₀ = e' *ᵥ rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat a) ∧
      ψ * ad L ℂ (e *ᵥ a₀) = (ad D.L ℤ a).map (algebraMap ℤ ℂ) * ψ := fun a m => by
    obtain ⟨a₀, w⟩ := p.2.2.2.1.ge ⟨rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat a), rfl⟩
    refine ⟨a₀, w, (p.2.2.2.2 a₀).trans (ext_iff_mulVec.2 fun x => ?_)⟩
    obtain ⟨y, u⟩ := p.2.2.2.1.le ⟨x, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ψ *ᵥ a₀ = e' *ᵥ rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat a) from w, ← show e' *ᵥ y = ψ *ᵥ x from u]
    refine (f.multiplicative_action_instance s (s.sub _ (set_Q_membership m)) (f.exp_decay_factor y)).symm.trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ?_))
    simp [ad, Matrix.sum_apply, rational_to_complex_matrix_embedding, cast_vec_int_to_rat, -zsmul_eq_mul]
  have h3 : ∀ a b, IsIntegral ℤ (((q * N ^ 2 : ℕ) : ℂ) * fixed_subfield_def D.L (rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat a)) (e' *ᵥ rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat b))) := fun a b => by
    obtain ⟨a₀, a1, a2⟩ := h2 _ (h_valuation_lt_one a)
    obtain ⟨b₀, bound_iterated, k_leq_R_bound⟩ := h2 _ (h_valuation_lt_one b)
    have := (int_seq_to_bounded_denom q').mul (trace_identity_mod_N (cauchy_seq_rat_is_int (X := ad L ℂ (e *ᵥ a₀) * ad L ℂ (e *ᵥ b₀) * e)
      (map_algebra_map_commutes (ad D.L ℤ (π a) * ad D.L ℤ (π b))) (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.mul_assoc _ ψ, k_leq_R_bound, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, p.2.2.1]) fun x z => by rw [← mulVec_mulVec, inj p x z, mulVec_zero]))
    rw [Int.cast_natCast, ← k, a1, bound_iterated, h1, h1, mulVec_smul, smul_dotProduct, dotProduct_smul,
      show _ ⬝ᵥ _ = _ from f.property_B_monotone_in_R _ (e' *ᵥ rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat b)), f.exp_decay_factor] at this
    convert this using 1
    simp only [smul_eq_mul]
    push_cast
    ring
  intro i j
  obtain ⟨m, hm⟩ : (q : ℤ) * (transpose_relation D.L ℤ).det ∣ c := Int.natAbs_dvd_natAbs.1 (by rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast])
  have ceil_t_pow : (transpose_relation D.L ℤ).map (Int.cast : ℤ → ℂ) = transpose_relation D.L ℂ := Matrix.ext fun i j => by simp [transpose_relation]
  have := integer_matrix_times_integral_vector (transpose_relation D.L ℤ).adjugate (x := (transpose_relation D.L ℤ).map (Int.cast : ℤ → ℂ) *ᵥ (((q * N ^ 2 : ℕ) : ℂ) • e' *ᵥ Pi.single j 1))
    (fun t => by
      have := h3 (Pi.single t 1) (Pi.single j 1)
      rwa [single_embedding_preserved, single_embedding_preserved, fixed_subfield_def, single_one_dotProduct, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← ceil_t_pow] at this) i
  rw [← val_adjugate] at this
  convert (int_seq_to_bounded_denom m).mul this using 1
  have hc : (c : ℂ) = q * ((transpose_relation D.L ℤ).det : ℤ) * m := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm
  show ((c * N ^ 2 : ℕ) : ℂ) * e' i j = (m : ℂ) * (((transpose_relation D.L ℤ).det : ℤ) * (((q * N ^ 2 : ℕ) : ℂ) * (e' *ᵥ Pi.single j 1) i))
  rw [mulVec_single_one, col_apply, Nat.cast_mul, Nat.cast_mul, hc]
  ring
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {U' : nat_le_mul_class D'.n} {β : lie_adjugation_intertwining.compatible_embedding_structure D D'} {e : sq_matrix D.n ℂ} {e' : sq_matrix D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
theorem surj_onto_image {g : sq_matrix D.n ℂ} (h : ∀ ω ∈ compose_single D.L ℚ, ∃ z : ℂ, g * map_ofReal_formula ω = z • g) : ∀ b ∈ cons_bit (closure_transfer_across_spans D U), ∃ a ∈ cons_bit U, g *ᵥ a = g *ᵥ b :=
  map_le_map_mulVecLin (V := (cons_bit U).map g.mulVecLin) ((span_le_of_mem (V := ((((cons_bit U).map g.mulVecLin).comap g.mulVecLin).restrictScalars
    ℚ).comap (rational_to_complex_matrix_embedding D.n))).2 fun ω u a v => (h ω u).elim fun z w => ⟨z • rational_to_complex_matrix_embedding D.n a, Submodule.smul_mem _ _ (set_Q_membership v),
      show g *ᵥ _ = g *ᵥ _ by rw [← rational_matrix_complexification_compat, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩)
theorem exp_action_on_X {ω : sq_matrix D.n ℚ} (u : ω ∈ compose_single D.L ℚ) {z : ℂ} (m : z ∈ spectrum ℂ (map_ofReal_formula ω)) : star z = z := by
  have c : ω.map (Rat.cast : ℚ → ℝ) ∈ compose_single D.L ℝ := rational_centralizer_maps_to_R u
  refine rational_matrix_eigenvalue_real (one_over_E_positive D.mem.2) ?_ m
  generalize ω.map (Rat.cast : ℚ → ℝ) = r at c
  have k : rᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * r := matrix_bilinear_form_injective fun a b => by
    rw [← mulVec_mulVec, dotProduct_mulVec a rᵀ, vecMul_transpose, centralizer_bilinear_form_symmetry c, mulVec_mulVec]
  rw [mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, ((Commute.one_right r).add_right
    (((show Commute r (ad D.L ℝ D.y₀) from mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c _).pow_right 2).smul_right (2 : ℝ))).eq, mul_assoc]
variable (t : paired_relation_structure ψ U U' β e e')
include t
theorem beta_maps_lattice_into_lattice : ∀ a ∈ cons_bit U, map_ofReal_formula β *ᵥ a ∈ cons_bit U' := map_le_map_mulVecLin fun a u => rational_matrix_complexification_compat β a ▸ set_Q_membership (t.iso.1.le ⟨a, u, rfl⟩)
theorem beta_surjective_on_lattices : ∀ b ∈ cons_bit U', ∃ a ∈ cons_bit U, map_ofReal_formula β *ᵥ a = b := (span_le_iff (S := (cons_bit U).map (map_ofReal_formula β).mulVecLin)).2 fun b v => by
  obtain ⟨a, u, rfl⟩ := t.iso.1.ge v
  exact ⟨rational_to_complex_matrix_embedding D.n a, set_Q_membership u, rational_matrix_complexification_compat β a⟩
theorem ad_compatibility_with_beta : ∀ b ∈ cons_bit U, ∀ a ∈ cons_bit U, map_ofReal_formula β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (map_ofReal_formula β *ᵥ b) *ᵥ map_ofReal_formula β *ᵥ a := by
  have k : ∀ b, (∀ a ∈ U, map_ofReal_formula β *ᵥ ad D.L ℂ b *ᵥ rational_to_complex_matrix_embedding D.n a = ad D'.L ℂ (map_ofReal_formula β *ᵥ b) *ᵥ map_ofReal_formula β *ᵥ rational_to_complex_matrix_embedding D.n a) →
      ∀ a ∈ cons_bit U, map_ofReal_formula β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (map_ofReal_formula β *ᵥ b) *ᵥ map_ofReal_formula β *ᵥ a := fun b =>
    (span_le_iff (S := ((map_ofReal_formula β).mulVecLin ∘ₗ (ad D.L ℂ b).mulVecLin).eqLocus ((ad D'.L ℂ (map_ofReal_formula β *ᵥ b)).mulVecLin ∘ₗ (map_ofReal_formula β).mulVecLin))).2
  refine fun b v => k b fun a u => ?_
  rw [ad_antisymmetric_simultaneous_diagonalization_lie b, mulVec_neg, k _ (fun b v => by rw [← ad_product_commutes_with_embedding, rational_matrix_complexification_compat, rational_matrix_complexification_compat, rational_matrix_complexification_compat, ← ad_product_commutes_with_embedding, (t.iso.2 a u).2 b v]) b v, ← ad_antisymmetric_simultaneous_diagonalization_lie]
theorem injective_map_reflects (hU : D.Sub U) (s : bounded_sum_inductive D.L (cons_bit (closure_transfer_across_spans D U))) (s' : bounded_sum_inductive D'.L (cons_bit (closure_transfer_across_spans D' U'))) : analytic_path_structure D.L D'.L e e' ψ := by
  have f := eigenvalue_equiv_extended_module.1 t.fac.1
  have f' := eigenvalue_equiv_extended_module.1 t.fac.2
  have l : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {a}, a ∈ cons_bit U → a ∈ cons_bit (closure_transfer_across_spans D U) := fun m => span_le_iff.2 (fun a u => set_Q_membership (U_subset_extended_module u)) m
  refine ⟨finSuccEquiv_degree_bounded f s, finSuccEquiv_degree_bounded f' s', t.psi.1, le_antisymm ?_ ?_, fun a => ext_iff_mulVec.2 fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, m, k⟩ := f.surj_onto_image s x
    exact ⟨map_ofReal_formula β *ᵥ a, (t.psi.2 a m).symm.trans (perm_cond_apply t.psi.1 k)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, m, k⟩ := f'.surj_onto_image s' x
    obtain ⟨a, u, rfl⟩ := beta_surjective_on_lattices t b m
    exact ⟨a, (t.psi.2 a u).trans k⟩
  · obtain ⟨a₀, m, k⟩ := f.surj_onto_image s a
    obtain ⟨x₀, m', k'⟩ := f.surj_onto_image s x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← perm_cond_apply t.psi.1 k, ← perm_cond_apply t.psi.1 k', t.psi.2 _ m, t.psi.2 _ m',
      perm_cond_apply t.psi.1 (b := commutator_x D.L a₀ x₀) ((f.hom s (s.sub _ (f.le a)) x).trans (by rw [f.hom s (s.sub _ (l m)), f.exp_decay_factor, k, k'])),
      t.psi.2 _ (bracket_span_closure hU _ m _ m'), commutator_x, ad_compatibility_with_beta t _ m _ m']
    exact f'.hom s' (s'.sub _ (l (beta_maps_lattice_into_lattice t _ m))) _
theorem p_adic_main_theorem (hU : D.Sub U) (s : bounded_sum_inductive D.L (cons_bit (closure_transfer_across_spans D U))) (s' : bounded_sum_inductive D'.L (cons_bit (closure_transfer_across_spans D' U'))) (σ : ℂ ≃+* ℂ) (a : e.map σ = e) {T : Set (sq_matrix D'.n ℚ)}
    (hT : Submodule.span ℚ T = Subalgebra.toSubmodule (compose_single D'.L ℚ)) (o : ∀ ω ∈ T, ∀ z ∈ spectrum ℂ (map_ofReal_formula ω), σ z = z) : ψ.map σ = ψ := by
  have f := eigenvalue_equiv_extended_module.1 t.fac.1
  have f' := eigenvalue_equiv_extended_module.1 t.fac.2
  have g' := f'.map σ fun τ _ => span_closed_under_sigma τ
  have t' : paired_relation_structure (ψ.map σ) U U' β e (e'.map σ) := ⟨⟨t.fac.1, eigenvalue_equiv_extended_module.2 g'⟩, t.iso, by rw [← a, ← Matrix.map_mul, t.psi.1],
    property_from_galois_invariance σ fun a m => by rw [← rational_matrix_fixed_by_sigma σ, ← col_mulVec_multiplicative, ← col_mulVec_multiplicative, ← col_mulVec_multiplicative, t.psi.2 a (sigma_symm_inverse σ.symm a ▸ span_closed_under_sigma σ.symm m)]⟩
  have q : e'.map σ = e' := by_contra fun d => by
    obtain ⟨x, x1, c0_prime_bound⟩ := f'.ex
    have one_le_I_one := g'.multidim_character_sum s' f' d
    have n0_times_c0_cubed_bound : e'.map σ *ᵥ x = 0 := by rw [← x1, mulVec_mulVec, one_le_I_one, zero_mulVec]
    refine (surj_onto_image (U := U') (g := e' + e'.map σ) (fun ω u => ?_) x (x1 ▸ f'.le x)).elim fun b ⟨m, k⟩ => ?_
    swap
    · obtain ⟨b, u, rfl⟩ := beta_surjective_on_lattices t b m
      have k' := congrArg (e'.map σ *ᵥ ·) k
      simp only [add_mulVec, mulVec_add, x1, n0_times_c0_cubed_bound, g'.exp_decay_factor, mulVec_mulVec _ (e'.map σ) e', one_le_I_one, zero_mulVec, mulVec_zero, zero_add] at k'
      have z := perm_cond_apply t.psi.1 ((inj (injective_map_reflects t' hU s s') b ((t'.psi.2 b u).trans k')).trans (mulVec_zero e).symm)
      rw [add_mulVec, add_mulVec, k', n0_times_c0_cubed_bound, x1, ← t.psi.2 b u, z, mulVec_zero, add_zero, add_zero] at k
      exact c0_prime_bound k.symm
    · replace u : ω ∈ Submodule.span ℚ T := hT.ge u
      induction u using Submodule.span_induction with
      | mem ω u =>
        have c : ω ∈ compose_single D'.L ℚ := hT.le (Submodule.subset_span u)
        obtain ⟨z, integer_matrix_one, total_scale⟩ := f'.exists_commute s' (ω := map_ofReal_formula ω) (rational_centralizer_maps_to_R c) (extended_closed_under_scalar c)
        have power_p_minus_one_in_closure := o ω u z (eigenvalue_iff_charpoly_root.2 ⟨x, c0_prime_bound, by rw [← x1, mulVec_mulVec, integer_matrix_one, smul_mulVec]⟩)
        refine ⟨z, ?_⟩
        rw [add_mul, smul_add, total_scale, ← rational_matrix_fixed_by_sigma σ, ← Matrix.map_mul, total_scale]
        exact congrArg _ (Matrix.ext fun i j => (map_mul σ _ _).trans (congrArg (· * _) power_p_minus_one_in_closure))
      | zero => exact ⟨0, by rw [zero_smul, show map_ofReal_formula (0 : sq_matrix D'.n ℚ) = 0 from Matrix.ext fun _ _ => Rat.cast_zero, mul_zero]⟩
      | add a b _ _ p q =>
        obtain ⟨z, p⟩ := p
        obtain ⟨w, q⟩ := q
        exact ⟨z + w, by rw [show map_ofReal_formula (a + b) = map_ofReal_formula a + map_ofReal_formula b from Matrix.ext fun _ _ => Rat.cast_add _ _, mul_add, p, q, add_smul]⟩
      | smul c a _ p =>
        obtain ⟨z, p⟩ := p
        exact ⟨c * z, by rw [show map_ofReal_formula (c • a) = (c : ℂ) • map_ofReal_formula a from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, p, smul_smul]⟩
  refine ext_iff_mulVec.2 fun b => ?_
  obtain ⟨a, m, k⟩ := f.surj_onto_image s b
  rw [← perm_cond_apply t.psi.1 k, ← perm_cond_apply t'.psi.1 k, t.psi.2 a m, t'.psi.2 a m, q]
omit t
theorem min_gap_nnreal (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) (field_descent_valuation_3 : F.field_descent_valuation) : extension_step_statement := fun D D' => by
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule (compose_single D'.L ℚ))
  obtain ⟨F₀, f1, f2, l_fixes_vector_c⟩ := pair_action_identity (⋃ ω ∈ T, spectrum ℂ (map_ofReal_formula ω)) (T.finite_toSet.biUnion fun ω _ => finite_spectrum _) fun z m => by
    obtain ⟨ω, u, m⟩ := Set.mem_iUnion₂.1 m
    refine ⟨eval_eq_aeval_int (map_algebra_map_commutes ω) m, exp_action_on_X (hT.le (Submodule.subset_span u)) m, fun σ => Set.mem_iUnion₂.2 ⟨ω, u, ?_⟩⟩
    obtain ⟨x, d, e⟩ := eigenvalue_iff_charpoly_root.1 m
    exact eigenvalue_iff_charpoly_root.2 ⟨σ ∘ x, sigma_preserves_nonzero_lie_subalgebra_classification σ d, by rw [← rational_matrix_fixed_by_sigma σ, ← col_mulVec_multiplicative, e, tensor_product_smul_compat]⟩
  have mk_derivative_from_leibniz : ∀ D : data_bundle_almost_complex_lattice_automorphic, 0 < (transpose_relation D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => M_nonsingular (R := ℚ) D.mem (by
    rw [show transpose_relation D.L ℚ = (transpose_relation D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [transpose_relation], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((transpose_relation D.L ℤ).det.natAbs * (transpose_relation D'.L ℤ).det.natAbs), F₀, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := from_simple_lie_algebra_realization field_descent_valuation_3 h
  have s' := from_simple_lie_algebra_realization field_descent_valuation_3 h'
  have p := injective_map_reflects t h.1.2.1 s s'
  refine ⟨p, fun σ a b => p_adic_main_theorem t h.1.2.1 s s' σ b hT fun ω u z m => a z (l_fixes_vector_c (Set.mem_iUnion₂.2 ⟨ω, u, m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (mk_derivative_from_leibniz D) (mk_derivative_from_leibniz D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, q_bracket_bound, -, -, k⟩, -⟩ := mod_p_ring_hom _ _ _ _ ℂ T R e e e (M_nonsingular D.mem) (M_nonsingular D.mem) (identity_intertwining p.1) sl
    exact divisibility_from_intertwining_data (identity_intertwining p.1) (eigenvalue_equiv_extended_module.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 q_bracket_bound) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, q_bracket_bound, -, -, k⟩, -⟩ := mod_p_ring_hom _ _ _ _ ℂ T R e e' ψ (M_nonsingular D.mem) (M_nonsingular D'.mem) p sl
    exact divisibility_from_intertwining_data p (eigenvalue_equiv_extended_module.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 q_bracket_bound) (dvd_mul_left _ _))
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pairing_with_nu_definition
