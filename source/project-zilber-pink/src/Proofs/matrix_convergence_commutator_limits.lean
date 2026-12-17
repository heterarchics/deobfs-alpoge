import Proofs.complexification_maps
import Proofs.galois_orbit_membership_2
import Proofs.int_rat_matrix_embedding
import Proofs.congruence_subgroup_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.TransferData
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties W Ab Filter Topology PadicInt
open p_adic_galois_framework.M hiding map_ad_map ring_hom_map_matVec_mul
open matrix_quadratic_form_bounds (matrix_over omega_is_good cast_to_complex)
open p_adic_galois_framework (fixed_weight_structure structure_special_element_closure_congruence pos_sqrt_matrix)
open E (vector_field_and_frame_conditions)
open transfer_structure_congruence.def_family_of_subgroups (threshold_count coord_map_ring_hom)

variable {n g l : ℕ} [hl : Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev cyclic_vector_property_cartan_subalgebra_spectral (G X : Matrix ι ι ℚ_[l]) : Prop := Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (G ^ l ^ k - 1)) atTop (𝓝 X)
theorem p_adic_prime_nonzero (k : ℕ) : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
theorem height_zero_real : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem scaled_tendsto_implies_tendsto_one {f : ℕ → Matrix ι ι ℚ_[l]} {X} (h : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (f k - 1)) atTop (𝓝 X)) :
    Tendsto f atTop (𝓝 1) := by
  simpa only [smul_inv_smul₀ (p_adic_prime_nonzero _), sub_add_cancel, zero_smul, zero_add] using
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l])) Padic.norm_p_lt_one).smul h).add_const 1
theorem submodule_closed_under_A {G X : sq_matrix n ℚ_[l]} {b Λ : Matrix ι ι ℚ_[l]} (p : cyclic_vector_property_cartan_subalgebra_spectral G X) (q : cyclic_vector_property_cartan_subalgebra_spectral b Λ) (r : vec_2 n ℚ_[l] →ₗ[ℚ_[l]] Matrix ι ι ℚ_[l])
    {W : theta_function_properties_trace_identities_and_valuation_bounds n ℚ_[l]} (k : ∀ x ∈ W, G *ᵥ x ∈ W ∧ b * r x = r (G *ᵥ x) * b) : ∀ x ∈ W, Λ * r x - r x * Λ = r (X *ᵥ x) := fun x m => by
  have e : ∀ j, G ^ j *ᵥ x ∈ W ∧ b ^ j * r x = r (G ^ j *ᵥ x) * b ^ j := fun j => by
    induction j with
    | zero => simpa using m
    | succ j h =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec]
      exact ⟨(k _ h.1).1, by rw [mul_assoc, h.2, ← mul_assoc, (k _ h.1).2, mul_assoc]⟩
  refine (tendsto_nhds_unique ((q.mul_const _).sub (q.const_mul _)) (((((r ∘ₗ (mulVecBilin ℚ_[l] ℚ_[l]).flip x
    ).continuous_of_finiteDimensional.tendsto X).comp p).mul (scaled_tendsto_implies_tendsto_one q)).congr fun j => ?_)).trans (mul_one _)
  change r (_ *ᵥ x) * _ = _
  rw [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul,
    ← (e _).2]
  congr 1; noncomm_ring

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : matrix_quadratic_form_bounds.triplet_structure g} {σ : fixed_weight_structure} {a : sq_matrix D.n ℤ_[l]}
  {b : matrix_over g ℤ_[l]} {k : vector_field_and_frame_conditions} (P : transcendental_witness l)
theorem commutator_map_identity {G : sq_matrix D.n ℚ_[l]} {b Λ : matrix_over g ℚ_[l]} {x} (p : cyclic_vector_property_cartan_subalgebra_spectral G (ad D.L _ x)) (q : cyclic_vector_property_cartan_subalgebra_spectral b Λ) (k : ∀ z ∈ cons_bit U, G.map P.j *ᵥ z ∈ cons_bit U ∧
    b.map P.j * block_embed ρ ℂ z = block_embed ρ ℂ (G.map P.j *ᵥ z) * b.map P.j) :
    ∀ z ∈ cons_bit U, Λ.map P.j * block_embed ρ ℂ z - block_embed ρ ℂ z * Λ.map P.j = block_embed ρ ℂ (ad D.L ℂ (P.j ∘ x) *ᵥ z) :=
  commutator_relation_preserved_under_field_map P.j fun z m => submodule_closed_under_A p q (block_embed ρ _) (W := polynomial_nat_bounded_by_power P.j (cons_bit U)) (fun z m => ⟨comap_mem_of_eq (ring_hom_map_matVec_mul _ _ _) (k _ m).1,
    Matrix.map_injective P.j.injective (by
      simp only [Matrix.map_mul, block_embed_map_commutes, ring_hom_map_matVec_mul]; exact (k _ m).2)⟩) _ (comap_mem_of_eq (complex_embedding_of_rational_vector _ z) (complexification_of_lie_element m))
theorem sequence_property {u : ℕ → sq_matrix D.n ℤ} (r : ∀ j, gamma_existence_2 j a = matrix_int_to_zmod _ (u (l ^ j))) : structure_good_function u (pos_sqrt_matrix a) :=
  fun j => (norm_bound_iff_zmod_eq (b := over_implies _)).2 ((r j).trans (proj_int_eq_lift _).symm)
theorem q_bracket_bound : pos_sqrt_matrix (1 : sq_matrix n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
theorem rank_monotone_in_submodule (theta_log_map : p_adic_log_spectrum_bound) (m : structure_special_element_closure_congruence C σ y y a) (s : σ ∈ bounded_chart_structure k) (o : gamma_existence_2 2 a = gamma_existence_2 2 1) : ∃ x, cyclic_vector_property_cartan_subalgebra_spectral (pos_sqrt_matrix a) (ad D.L _ x) ∧
    pos_sqrt_matrix a ∈ Algebra.adjoin ℚ_[l] {ad D.L _ x} ∧ P.j ∘ x ∈ h_nonzero C k y P := by
  obtain ⟨A, h⟩ := (theta_log_map l _ P.j).1 (pos_sqrt_matrix a) (q_bracket_bound (n := D.n) (l := l) ▸ norm_bound_iff_zmod_eq.2 o)
  obtain ⟨h1, -, h2⟩ := (theta_log_map l _ P.j).2.1 _ _ h
  obtain ⟨x, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie D.mem fun x => (submodule_closed_under_A h2 h2 (ad_linear_map_simultaneous_diagonalization_lie D.L _) (W := ⊤)
    (fun x _ => ⟨trivial, ad_intertwining_map Coe.ringHom (twist_scalar_is_lie_element m).2 x⟩) x trivial).symm
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  exact ⟨x, h2, h1 ▸ Algebra.self_mem_adjoin_singleton _ _, Submodule.subset_span ⟨w, _, x, ⟨σ, s, m⟩, sequence_property r, h, rfl⟩⟩
variable (l) in
theorem deep (fin : expressible_by_small_shifted_circuit.exists_torsion_bound) (i : C.monotone_predicate_le k y) : ∃ E : vector_field_and_frame_conditions, FiniteDimensional ℚ E ∧ ∀ σ ∈ bounded_chart_structure E, ∀ a : sq_matrix D.n ℤ_[l], structure_special_element_closure_congruence C σ y y a →
    gamma_existence_2 2 a = gamma_existence_2 2 1 := (fin D C k y i _ linear_map_lift).2.imp fun _ h => ⟨h.1, fun σ s _ m => m.elim fun w q =>
      (lift_matches_truncation m q.1 linear_map_lift dvd_rfl (h.2 σ w s q.1)).trans ((map_one _).trans (map_one _).symm)⟩
theorem module_finite_bound (theta_log_map : p_adic_log_spectrum_bound) : lie_adjugation_intertwining.p_adic_span_submodule l C k y ≤ polynomial_nat_bounded_by_power P.j (Submodule.span ℂ
    {b | ∃ ω ∈ almost_complex_lattice_automorphic.W.commutant_of_lie_element D, ∃ a ∈ h_nonzero C k y P, b = ω.map (Rat.castHom ℂ) *ᵥ a}) := Submodule.span_le.2 (by
  rintro _ ⟨ω, o, u, G, x, ⟨σ, s, m⟩, t, ⟨N, triangular_action_conditions, h⟩, rfl⟩
  refine Submodule.subset_span ⟨ω, o, _, ?_, (ring_hom_map_matVec_mul _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast P.j _))⟩
  obtain ⟨a, r⟩ := compatible_family_gives_truncation (p := l) m
  obtain rfl : G = pos_sqrt_matrix a := tendsto_nhds_unique t (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (sequence_property r k i j)) height_zero_real))
  have nat_poly_bound_growth_bound_predicates : ∀ M, structure_special_element_closure_congruence C (σ ^ (M + 1)) y y (a ^ (M + 1)) := fun M => by
    induction M with
    | zero => rw [zero_add, pow_one, pow_one]; exact mk_iff.2 ⟨u, m, r⟩
    | succ M h => rw [pow_succ σ, pow_succ a]; exact quotient_composition (mk_iff.2 ⟨u, m, r⟩) h
  have h_perturbation : ∀ M, pos_sqrt_matrix (a ^ M) = pos_sqrt_matrix a ^ M := map_pow (Coe.ringHom (p := l)).mapMatrix a
  obtain ⟨j, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1
    (tendsto_pi_nhds.1 (scaled_tendsto_implies_tendsto_one h) i) i')).eventually_le_const (inv_pos.2 (pow_pos (Nat.cast_pos.2 hl.out.pos) 2))).exists
  obtain ⟨M, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos triangular_action_conditions (linear_map_lift (p := l) (j := j)))
  obtain ⟨z, integer_matrix_one, -, total_scale⟩ := rank_monotone_in_submodule P theta_log_map (nat_poly_bound_growth_bound_predicates M) (pow_mem (show σ ∈ bounded_chart_structure k from s) _) (norm_bound_iff_zmod_eq.1 (by rwa [h_perturbation, q_bracket_bound, ← derivation_mul_valuation_bound_valuation_quadratic_form_bounds]))
  obtain rfl : z = (l : ℚ_[l]) ^ j • x := ad_L_injective_char_zero D.mem ((tendsto_nhds_unique integer_matrix_one (((h.comp (tendsto_add_atTop_nat j)).const_smul
    ((l : ℚ_[l]) ^ j)).congr fun i => by
      rw [Function.comp, h_perturbation, ← derivation_mul_valuation_bound_valuation_quadratic_form_bounds, ← pow_mul, smul_smul, pow_add, pow_add, _root_.mul_inv_rev, mul_inv_cancel_left₀ (p_adic_prime_nonzero j),
        mul_comm (l ^ i), mul_assoc])).trans (ad_smul_linear_bilinear_symplectic_bounds _ _).symm)
  exact ((polynomial_nat_bounded_by_power P.j _).smul_mem_iff (x := x) (p_adic_prime_nonzero j)).1 (comap_mem_of_eq rfl total_scale))
open MvPolynomial in
theorem height_of_finite_family_nonneg {S : zeta_measure_structure} (theta_log_map : p_adic_log_spectrum_bound) (pl : arith_frob_at_existence) (fin : expressible_by_small_shifted_circuit.exists_torsion_bound) (ht : uniform_diophantine_structural_data.unipotent_approximation_property S) (i : (S.C D).monotone_predicate_le k y) :
    ∀ W ≤ cons_bit (D.shift_deriv (D.minimal_sub_object y)), (∀ a ∈ h_nonzero (S.C D) k y P, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : fixed_weight_structure, ∃ s : List (sq_matrix D.n ℂ),
      (∀ A ∈ s, ∃ Z ∈ cons_bit (D.minimal_sub_object y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((s.prod * adjoin_matrix D.L (unit_conjugate y) * s.prod⁻¹) *ᵥ w) ∈ W := fun W le st t => by
  obtain ⟨E, lift_to_zmod_p_pow, dp⟩ := deep l fin i
  have := i.2.1
  obtain ⟨v, boolean_component_weight⟩ := (pl l).2 P t.symm
  obtain ⟨s, Z, G, integer_matrix_one, rfl, total_scale⟩ := ht D y (k ⊔ E) ⟨i.1, inferInstance, le_sup_left (a := k) i.2.2.1,
    fun a b => le_sup_left (a := k) (i.2.2.2 a b)⟩ l v
  refine ⟨_, List.forall_mem_ofFn_iff.2 fun j => ⟨Z j, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => maps_into.2) (integer_matrix_one j).1,
    (integer_matrix_one j).2, rfl⟩, fun w m => ?_⟩
  generalize (List.ofFn fun i => D.e2 (Z i)).prod = G at *
  obtain ⟨f, e⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := D.shift_deriv (D.minimal_sub_object y)))
  let A := LinearMap.toMatrix' ((D.shift_deriv (D.minimal_sub_object y)).subtype ∘ₗ f)
  have A1 : ∀ x, A *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  have A2 : A.map (Rat.castHom ℂ) *ᵥ w = w := span_le_iff (W := LinearMap.eqLocus (mulVecLin _) .id) (fun x p => by
    change A.map _ *ᵥ _ = unit_conjugate _
    rw [cast_hom_composition]
    exact (ring_hom_map_matVec_mul (Rat.castHom ℂ) A x).symm.trans (congrArg _ ((A1 x).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, p⟩)))))
      (witt_trunc_lift t.symm w ▸ ring_equiv_preserves_span_integer_matrix_properties t.symm (le m))
  have k : ∀ z : ℂ, z ≠ 0 → (G * (1 + (z - 1) • D.filter_add_step y + (z⁻¹ - 1) • D.pm y) * G⁻¹) *ᵥ w ∈ polynomial_nat_bounded_by_power (t : ℂ →+* ℂ) W := fun z z0 =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ p => by
      have ev : ∀ M : sq_matrix D.n ℂ, φ (M *ᵥ w) = ∑ q : Fin D.n × Fin D.n, φ (Pi.single q.1 1) * w q.2 * M q.1 q.2 := fun M => by
        rw [pi_eq_sum_univ' (M *ᵥ w), map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have eval2_vanishing_specialized : ∀ M : sq_matrix D.n ℂ, eval (fun q => (M * A.map (Rat.castHom ℂ)) q.1 q.2)
          (∑ q : Fin D.n × Fin D.n, MvPolynomial.C (φ (Pi.single q.1 1) * w q.2) * X q) = φ (M *ᵥ w) := fun M => by
        simp only [map_sum, eval_mul, eval_C, eval_X]
        rw [← ev, ← mulVec_mulVec, A2]
      refine (eval2_vanishing_specialized _).symm.trans (total_scale A _ (fun x => A1 x ▸ (f x).2) (fun σ u s mu => ?_) z z0)
      obtain ⟨a, r⟩ := compatible_family_gives_truncation (p := l) mu
      have admissible_from_relation := mk_iff.2 ⟨u, mu, r⟩
      obtain ⟨x, -, x1, c0_prime_bound⟩ := rank_monotone_in_submodule P theta_log_map admissible_from_relation (k := k) (fun c p => s c (le_sup_left (a := k) p)) (dp σ (fun c p => s c (le_sup_right (a := k) p)) a admissible_from_relation)
      have o : φ (((pos_sqrt_matrix a).map P.j).map t.symm *ᵥ w) = 0 := (Submodule.mem_dualAnnihilator φ).1 p _ (comap_mem_of_eq
        ((ring_hom_map_matVec_mul _ _ _).trans (congrArg (· *ᵥ (t ∘ w)) (Matrix.ext fun _ _ => t.apply_symm_apply _))) (lift_matrix_invariance (s := {ad D.L ℂ (P.j ∘ x)})
          (fun _ e => e ▸ st _ c0_prime_bound) (adjoin_map_mem_subalgebra P.j (fun _ e => e ▸ Algebra.subset_adjoin (map_ad_map _ x)) x1) _ m))
      refine squeeze_zero (fun _ => v.ν.nonneg _) (fun j => ?_) (mul_zero (∑ q : Fin D.n × Fin D.n, v.ν (φ (Pi.single q.1 1) * w q.2)) ▸
        (height_zero_real (l := l)).const_mul _)
      rw [show (fun q : Fin D.n × Fin D.n => ((frobenius_lift_framework.map_int_to_rat (u (l ^ j)) * A) q.1 q.2 : ℂ)) = fun q => ((u (l ^ j)).map (Int.cast : ℤ → ℂ) *
        A.map (Rat.castHom ℂ)) q.1 q.2 from funext fun q => by simp [mul_apply, frobenius_lift_framework.map_int_to_rat], eval2_vanishing_specialized, ← v.ν.map_neg, ← zero_sub, ← o, ← map_sub,
        ← sub_mulVec, ev, Finset.sum_mul]
      refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun q _ => (map_mul v.ν _ _).trans_le (mul_le_mul_of_nonneg_left
        (.trans (le_of_eq ?_) (sequence_property r j q.1 q.2)) (v.ν.nonneg _)))
      rw [← boolean_component_weight, map_sub, map_sub, map_intCast, map_intCast]; rfl
  refine Set.mem_of_eq_of_mem (congrArg (t ∘ ·) ?_) ((polynomial_nat_bounded_by_power (t : ℂ →+* ℂ) W).smul_mem (2 / 3) (sub_mem (k 2⁻¹ (by simp)) (k 2 (by simp))))
  rw [← sub_mulVec, ← smul_mulVec, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, via_exponential, pm_via_exponential, p_minus, p_plus]
  congr 3
  module

omit hl in
theorem eval2_U_j_scaling {c : matrix_over g ℂ} (h : ∀ A : matrix_over g ℚ, matrix_quadratic_form_bounds.anti_commutes_with_J A → Commute ((Rat.castHom ℂ).mapMatrix A) c) : ∃ r : ℂ, c = r • 1 := by
  have k : ∀ S : matrix_over g ℚ, Sᵀ = S → Commute ((Rat.castHom ℂ).mapMatrix S) c := fun S e => by
    have := ((h (S * J _ ℚ) (by rw [matrix_quadratic_form_bounds.anti_commutes_with_J, transpose_mul, e, J_transpose]; noncomm_ring)).mul_left (h _ transfer_structure_congruence.def_family_of_subgroups.J_antisymmetry)).neg_left
    rwa [← map_mul, ← map_neg, mul_assoc, J_squared, mul_neg, neg_neg, mul_one] at this
  obtain ⟨r, e⟩ := mem_range_scalar_of_commute_single (M := c) fun i j d => by
    have := (k _ (transpose_single i i 1)).mul_left (k (single i j 1 + single j i 1) (by
      rw [transpose_add, transpose_single, transpose_single, add_comm]))
    rwa [← map_mul, mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ d, add_zero, mul_one, RingHom.mapMatrix_apply,
      map_single, map_one] at this
  exact ⟨r, by rw [← e, smul_one_eq_diagonal, scalar_apply]⟩
variable {π : matrix_quadratic_form_bounds.triplet_structure g → vec_2 D.n ℝ} (s : transfer_structure_congruence.is_valid_representation_pair D ρ π)
include s
open transfer_structure_congruence transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 in
theorem existence_of_integral_element_satisfying_intertwining (hk : tensor_extension_with_matrix_compatibility) (embed_to_r_vector : transfer_structure_congruence.integer_matrix_properties) (sk : field_automorphism_transfer) (z : σ (C.ζ 3) = C.ζ 3) {v} (m : matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v) (c : matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1)
    (hb : ∀ j, t_is_divisible_by_p j b = matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 _ (v (l ^ j))) : ∃ a : sq_matrix D.n ℤ_[l], structure_special_element_closure_congruence C σ (π τ) (π τ) a ∧
      ∀ x, b.map (eval2_hom_from_subring P) * block_embed ρ ℂ x = block_embed ρ ℂ (a.map (eval2_hom_from_subring P) *ᵥ x) * b.map (eval2_hom_from_subring P) := by
  obtain ⟨T, t1, t2⟩ := sk g D ρ π s
  obtain ⟨w, complement_wrt_subalgebra_sup, hw⟩ := t2 σ τ τ v m c
  obtain ⟨y', u, mu, triple_product_of_t_minus_one_is_zero⟩ := (C.ex 3 σ three_pos dvd_rfl z).1 _ (T.wf _ _ _ _ complement_wrt_subalgebra_sup).1
  have o : ∀ x : vec_2 D.n ℝ, map_to_real_x (1 : sq_matrix D.n ℚ) *ᵥ x = x := fun x => by rw [coe_matrix_one, one_mulVec]
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := hk D D (transfer_from_class C) T σ 1 _ y' (π τ) u w (embed_to_r_vector g D ρ π s T t1 D C) ⟨by simp, rfl, fun x => by simp,
    fun x p => Set.mem_of_eq_of_mem (o x) p⟩ mu (by rwa [o])
  obtain ⟨u', p, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) _ _ _ _ mu).1
  obtain ⟨w', q, -⟩ := (zero_ring_subsingleton D T _ _ _ _ complement_wrt_subalgebra_sup).1
  have wronskian_growth_bound : approx_sequence u := fun N N' a b => (p.galois_equivariant_pair_implies_approx_sequence N N' a b).1
  have matrix_to_complex : approx_sequence w := fun N N' a b => (q.galois_equivariant_pair_implies_approx_sequence N N' a b).1
  have valuation_prime_not_dvd : ad_mul_vec_swap_right u * ad_mul_vec_swap_right u' = 1 := (approx_to_adic_matrix_mul _ _).symm.trans ((adjoint_map_commutes fun N a => (p.inv N a).2).trans one_in_subgroup)
  have semiconj_submodule : ad_mul_vec_swap_right w * ad_mul_vec_swap_right w' = 1 := (approx_to_adic_matrix_mul _ _).symm.trans ((adjoint_map_commutes fun N a => (q.inv N a).2).trans one_in_subgroup)
  rw [equiv_iff_rational_matrix_eq wronskian_growth_bound matrix_to_complex, transfer_structure_congruence.rat_matrix_det_one, mul_one] at k_leq_R_bound
  obtain ⟨β', i, i'⟩ := full_rank_square_matrix_invertible bound_iterated.1 bound_iterated.2.1
  obtain ⟨B, rfl⟩ := integral_lift_via_coprime_denominator (β := β) (matrix_to_complex.mul fun N N' a b => (p.galois_equivariant_pair_implies_approx_sequence N N' a b).2) (by rw [approx_to_adic_matrix_mul, k_leq_R_bound, mul_assoc, valuation_prime_not_dvd, mul_one])
  obtain ⟨B', rfl⟩ := integral_lift_via_coprime_denominator (β := β') (wronskian_growth_bound.mul fun N N' a b => (q.galois_equivariant_pair_implies_approx_sequence N N' a b).2) (by
    rw [approx_to_adic_matrix_mul, ← mul_one (transfer_structure_congruence.mod_p_map β'), ← semiconj_submodule, k_leq_R_bound, ← mul_assoc, ← mul_assoc, ← transfer_structure_congruence.rat_matrix_det_mul, i', transfer_structure_congruence.rat_matrix_det_one, one_mul])
  have gg : B * B' = 1 := norm_injective ((mul_integral_extension_automorphism_2 _ _).trans (i.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have cg := (zmod_matrix_equiv_iff ((approx_sequence.const B).mul wronskian_growth_bound) matrix_to_complex).2 (by rw [approx_to_adic_matrix_mul, of_real_implies_complex, k_leq_R_bound])
  have ac : multiplicative_action_instance ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ = (map_to_real_x (map_int_to_rat B)).mulVec := funext fun x => congrArg (· *ᵥ x)
    (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have mk := ((zero_ring_subsingleton D (transfer_from_class C) _ _ _ _ mu).2.2.1 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ (((field_property_instance D 3).1 _).2 ⟨⟨fun x => norm_injective (by
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, ad_compatibility_int_rational, ad_compatibility_int_rational, embedding_mul_vec]; exact bound_iterated.2.2.1 _), ac ▸ (special_perm_commutes_with_product D D _ bound_iterated).1⟩, relation_M_transitive (relation_M_symmetric
      (by simpa only [mul_one] using relation_M_multiplicative B triple_product_of_t_minus_one_is_zero))
      (relation_M_transitive (cg 3 three_pos) (T.wf _ _ _ _ complement_wrt_subalgebra_sup).2.2.1)⟩)).1
  rw [ac, ← card_le_two_pow_T] at mk
  obtain ⟨a, r⟩ := compatible_family_gives_truncation (p := l) (C := C) mk
  refine ⟨a, mk_iff.2 ⟨_, mk, r⟩, fun x => ?_⟩
  obtain ⟨E, e1, e2⟩ := energy_vector (U := ⊤) (ρ := ρ) (m := 1) fun a _ => ((s.2.2.1 _).1 ⟨a, rfl⟩).imp fun _ e => by rw [e, Nat.cast_one, one_smul]
  simp only [Nat.cast_one, one_smul] at e1 e2
  have top_level_sigma_equals_base : ∀ x : vec_2 D.n ℂ, x ∈ cons_bit ⊤ := fun x => lie_algebra_galois_descent.2 fun _ => trivial
  rw [← e2 _ (top_level_sigma_equals_base _), ← e2 _ (top_level_sigma_equals_base _)]
  refine (submodule_leq_iff_on_integer_tuples (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (eval2_hom_from_subring P)) ∘ₗ threshold_count ℂ E) (LinearMap.mulRight ℂ (b.map (eval2_hom_from_subring P)) ∘ₗ
    threshold_count ℂ E ∘ₗ (a.map (eval2_hom_from_subring P)).mulVecLin))).2 (fun x _ => ?_) (top_level_sigma_equals_base x)
  have e : b * threshold_count _ E (bounded_integrality_implies_subring _ x) = threshold_count _ E (a *ᵥ bounded_integrality_implies_subring _ x) * b := matrix_ring_hom_injective fun j => by
    have := matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.1 (hw _ (linear_map_lift (p := l) (j := j)) x _ _ (e1 _ trivial) (e1 _ trivial))
    have r₀ : ∀ x, t_is_divisible_by_p j (threshold_count _ E x) = threshold_count _ E (toZModPow (p := l) j ∘ x) := fun x => coord_map_ring_hom _ x
    have r' : ∀ x, matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 (l ^ j) (threshold_count _ E x) = threshold_count _ E (bounded_integrality_implies_subring _ x) := fun x => coord_map_ring_hom _ x
    simp only [map_mul, r₀, r', hb, lift_commutes_with_ring_homomorphism] at this ⊢
    rwa [Ab.truncated_composition_in_kernel ((r j).trans (congruent_mod_N_iff_map_zmod.1 (cg _ linear_map_lift)))]
  change b.map (eval2_hom_from_subring P) * threshold_count ℂ E _ = threshold_count ℂ E (_ *ᵥ _) * b.map (eval2_hom_from_subring P)
  rw [complex_map_mulVec_compat, ← lift_commutes_with_ring_homomorphism (eval2_hom_from_subring P), ← coord_map_ring_hom, ← coord_map_ring_hom, ← Matrix.map_mul, ← Matrix.map_mul, e]
omit hl in
theorem membership_in_galois_stable_subalgebra (f_i_nonzero : ∀ c : ℂ, (∀ σ : fixed_weight_structure, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (h : τ ∈ matrix_quadratic_form_bounds.symm_implies g) {N : Submodule ℂ (matrix_over g ℂ)}
    (n1 : 1 ∈ N) (shift_two : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) (degree_triple : ∀ t : fixed_weight_structure, ∀ a ∈ N, a.map t ∈ N) (square_cubic_bound : (cast_to_complex τ).map ofReal ∈ N)
    {Λ : matrix_over g ℂ} {x} (m : x ∈ cons_bit (D.minimal_sub_object (π τ))) (e : ∀ z ∈ cons_bit ⊤, Λ * block_embed ρ ℂ z - block_embed ρ ℂ z * Λ = block_embed ρ ℂ (ad D.L ℂ x *ᵥ z)) : Λ ∈ N := by
  have top_level_sigma_equals_base : ∀ x : vec_2 D.n ℂ, x ∈ cons_bit ⊤ := fun x => lie_algebra_galois_descent.2 fun _ => trivial
  have hom := fun x z => rational_commutator_identity_extends_to_complex (U := ⊤) (fun x _ z _ => s.2.2.2.1 x z) x (top_level_sigma_equals_base x) z (top_level_sigma_equals_base z)
  obtain ⟨r, p⟩ := eval2_U_j_scaling (c := Λ - block_embed ρ ℂ x) fun A p => by
    obtain ⟨z, rfl⟩ := (s.2.1 A).1 p
    rw [RingHom.mapMatrix_apply, show (ρ z).map (Rat.castHom ℂ) = _ from (representation_to_matrix_rational ρ ℂ z).symm]
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -((e _ (top_level_sigma_equals_base fun i => z i)).trans (hom _ _))
  rw [eq_add_of_sub_eq p]
  refine add_mem (N.smul_mem r n1) (span_le_iff (W := N.comap (block_embed ρ ℂ)) (fun z p => cast_hom_composition z ▸ (sInf_le ⟨fun a p b q => ?_, maps_into.1
    (hensel_lemma_style f_i_nonzero (W := N.comap (block_embed ρ ℂ)) (fun t w p =>
      Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (block_embed_map_commutes (t : ℂ →+* ℂ) ρ w).symm (degree_triple t _ p))) (fun q p => cast_hom_composition q ▸ complexification_of_lie_element p) ?_)⟩ :
        D.minimal_sub_object (π τ) ≤ polynomial_nat_bounded_by_power (Rat.castHom ℂ) (N.comap (block_embed ρ ℂ))) p) m)
  · exact comap_mem_of_eq (ad_L_mul_map_ring_hom _ a b) (Submodule.mem_comap.2 (hom _ _ ▸ shift_two _ p _ q))
  · refine (N.smul_mem_iff (two_ne_zero (α := ℂ))).1 (Set.mem_of_eq_of_mem ?_ square_cubic_bound)
    rw [representation_to_matrix_complex, s.2.2.2.2.2 τ h]
    exact Matrix.ext fun _ _ => (ofReal_mul 2 _).symm

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.TransferData
