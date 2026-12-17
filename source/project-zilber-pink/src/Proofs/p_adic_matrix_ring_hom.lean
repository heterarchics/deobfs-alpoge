import Proofs.lie_subalgebra_rho_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Ab
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties PadicInt almost_complex_lattice_automorphic.p_adic_galois_framework.M
open matrix_quadratic_form_bounds (matrix_over toR omega_is_good cast_to_complex fin_g_coproduct)
open E (vector_field_and_frame_conditions)
open p_adic_galois_framework (fixed_weight_structure structure_special_element_closure_congruence pos_sqrt_matrix)
open transfer_structure_congruence.def_family_of_subgroups (threshold_count coord_map_ring_hom rank_equals_kR)
variable {n g l : ℕ} [hl : Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {y : vec_2 D.n ℝ} {U V : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : matrix_quadratic_form_bounds.triplet_structure g}
  {σ σ' : fixed_weight_structure} {a : sq_matrix D.n ℤ_[l]} {b b' : matrix_over g ℤ_[l]} {k k' : vector_field_and_frame_conditions} (P : transcendental_witness l)

def t_is_divisible_by_p (j : ℕ) : matrix_over g ℤ_[l] →+* matrix_over g (ZMod (l ^ j)) := (toZModPow j).mapMatrix
lemma matrix_ring_hom_injective (h : ∀ j, t_is_divisible_by_p j b = t_is_divisible_by_p j b') : b = b' := Matrix.ext fun k k' => ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma diff_divisible_by_l_pow_j {j : ℕ} (h : t_is_divisible_by_p j b = t_is_divisible_by_p j b') : ∃ c, b - b' = (l : ℤ_[l]) ^ j • c := by
  choose c e using fun i i' => Ideal.mem_span_singleton.1 ((ker_toZModPow j).le
    ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun (congrFun h i) i')) : toZModPow j (b i i' - b' i i') = 0))
  exact ⟨of c, Matrix.ext e⟩
def Ab_condition_def (σ : fixed_weight_structure) (τ : matrix_quadratic_form_bounds.triplet_structure g) (b : matrix_over g ℤ_[l]) : Prop :=
  ∃ v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ ∀ j, t_is_divisible_by_p j b = matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 _ (v (l ^ j))
lemma exists_b_matching_v {v} (m : matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v) : ∃ b : matrix_over g ℤ_[l], ∀ j, t_is_divisible_by_p j b = matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 _ (v (l ^ j)) := by
  have h : ∀ k k' i, (l : ℤ) ^ i ∣ v (l ^ (i + 1)) k k' - v (l ^ i) k k' := fun k k' i => dvd_sub_comm.1 (by
    exact_mod_cast m.galois_equivariant_pair_implies_approx_sequence _ _ linear_map_lift (pow_dvd_pow l i.le_succ) k k')
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ l (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ l (h k k') j⟩
section
variable (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom)
include l1 choice_q_H_pi_bound
lemma int_matrix_diff_converges (h : Ab_condition_def σ τ b) {v} (m : matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v) (c : matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1) (j : ℕ) : t_is_divisible_by_p j b = matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 _ (v (l ^ j)) :=
  h.elim fun _ h => (h.2.2 j).trans (evaluation_agreement_at_large_n l1 choice_q_H_pi_bound m h.1 c h.2.1 linear_map_lift)
lemma hom (i : C.monotone_predicate_le k y) (le : k ≤ k') (h : ∀ σ ∈ bounded_chart_structure k', ∃ v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1) :
    ∃ (a : bounded_chart_structure k' →* sq_matrix D.n ℤ_[l]) (b : bounded_chart_structure k' →* matrix_over g ℤ_[l]), ∀ σ, structure_special_element_closure_congruence C σ.1 y y (a σ) ∧ Ab_condition_def σ.1 τ (b σ) := by
  choose a ha using fun σ : bounded_chart_structure k' => subfield_fixed_twist_existence (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => σ.2 z (le m)
  choose v v1 v2 using fun σ : bounded_chart_structure k' => h σ σ.2
  choose b hb using fun σ => exists_b_matching_v (l := l) (v1 σ)
  have o := (matrix_quadratic_form_bounds.torus_fourier_theta_series.automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 choice_q_H_pi_bound g).2 1 τ (v1 1).src (.inl (matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.2 rfl))
  rw [(choice_q_H_pi_bound g).1, show omega_is_good (1 : matrix_quadratic_form_bounds.multiplicative_submultiplicative g).1 = 1 from Matrix.map_one _ rfl rfl, ((choice_q_H_pi_bound g).2.2.1 τ).1] at o
  exact ⟨⟨⟨a, quotient_unique (ha 1) (by simpa [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] using mk_one (C := C) (p := l) i.1 (one_mem _))⟩, fun σ σ' =>
    quotient_unique (ha _) (quotient_composition (ha σ') (ha σ))⟩, ⟨⟨b, matrix_ring_hom_injective fun j => (int_matrix_diff_converges l1 choice_q_H_pi_bound ⟨_, v1 1, v2 1, hb 1⟩ o (matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.2 rfl) j).trans
      ((map_one _).trans (map_one _).symm)⟩, fun σ σ' => matrix_ring_hom_injective fun j => (int_matrix_diff_converges l1 choice_q_H_pi_bound ⟨_, v1 _, v2 _, hb _⟩
        ((matrix_quadratic_form_bounds.torus_fourier_theta_series.automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 choice_q_H_pi_bound g).1 _ _ _ _ _ _ _ (v1 σ') (v1 σ)) (matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.2 (by
          rw [map_mul, matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.1 (v2 σ), matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.1 (v2 σ'), ← map_mul, mul_one])) j).trans (by
            simp only [map_mul, hb])⟩, fun σ => ⟨ha σ, _, v1 σ, v2 σ, hb σ⟩⟩
end
def eval2_hom_from_subring : ℤ_[l] →+* ℂ := P.j.comp Coe.ringHom
lemma p_adic_to_complex_in_O (a : ℤ_[l]) : eval2_hom_from_subring P a ∈ P.O := (P.int a).2 a.2
lemma bilinear_rank (z : ℂ) : ∃ j, (l : ℂ) ^ j * z ∈ P.O := by
  have m : ∀ j, (l : ℂ) ^ j ∈ P.O := fun j => pow_mem (natCast_mem _ l) j
  let V := P.O.ofLE ⟨⟨⟨⟨{z | ∃ j, (l : ℂ) ^ j * z ∈ P.O}, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem p q⟩⟩, 0, by simp⟩, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
      convert add_mem (mul_mem (m j) p) (mul_mem (m i) q) using 1; ring⟩, 0, by simp⟩, fun ⟨i, p⟩ => ⟨i, by
        rw [mul_neg]; exact neg_mem p⟩⟩ fun z h => ⟨0, by rwa [pow_zero, one_mul]⟩
  have f : ∀ x : P.j.fieldRange, x.1 ∈ V := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hl.out.one_lt)
    refine ⟨j, ?_⟩
    rw [← map_natCast P.j, ← map_pow, ← map_mul, P.int, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ h.le (by positivity)
  exact (IsIntegrallyClosed.isIntegral_iff.1 ((P.alg z).isIntegral.map_of_comp_eq (T := V) (P.j.fieldRange.subtype.codRestrict V f)
    (RingHom.id ℂ) rfl)).elim fun b e => (show b.1 = z from e) ▸ b.2
omit hl in
lemma zmod_eq_iff_div {N : ℕ} {x z : vec_2 n ℤ} : (∀ i, (N : ℤ) ∣ (x - z) i) ↔ bounded_integrality_implies_subring (ZMod N) x = bounded_integrality_implies_subring (ZMod N) z := transfer_structure_congruence.modular_matrix_reduction.modular_vector_equiv_iff
omit hl in
lemma zmod_map_mulVec (R : Type) [CommRing R] (A : sq_matrix n ℤ) (x : vec_2 n ℤ) : bounded_integrality_implies_subring R (A *ᵥ x) = A.map (Int.castRingHom R) *ᵥ bounded_integrality_implies_subring R x := ring_hom_map_matVec_mul _ A x
lemma truncated_composition_in_kernel {j : ℕ} {w : sq_matrix D.n ℤ} (h : gamma_existence_2 j a = matrix_int_to_zmod _ w) (x : vec_2 D.n ℤ) : toZModPow j ∘ (a *ᵥ bounded_integrality_implies_subring ℤ_[l] x) = bounded_integrality_implies_subring _ (w *ᵥ x) := by
  rw [ring_hom_map_matVec_mul, lift_commutes_with_ring_homomorphism, zmod_map_mulVec]
  exact congrArg (· *ᵥ _) h
lemma toZModPow_injective {x z : vec_2 n ℤ_[l]} (h : ∀ j, toZModPow j ∘ x = toZModPow j ∘ z) : x = z :=
  funext fun i => ext_of_toZModPow.1 fun j => congrFun (h j) i
lemma complex_map_mulVec_compat (a : sq_matrix n ℤ_[l]) (x : vec_2 n ℤ) : a.map (eval2_hom_from_subring P) *ᵥ bounded_integrality_implies_subring ℂ x = eval2_hom_from_subring P ∘ (a *ᵥ bounded_integrality_implies_subring _ x) := by rw [ring_hom_map_matVec_mul, lift_commutes_with_ring_homomorphism]; rfl
lemma valuation_comap_le (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (t : D.stewart_theorem_identity U y) (m : structure_special_element_closure_congruence C σ y y a) : cons_bit U ≤ (cons_bit U).comap (a.map (eval2_hom_from_subring P)).mulVecLin := by
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := theta_image_set U
  refine submodule_leq_iff_on_integer_tuples.2 fun x hx => ?_
  have e : over_implies Q *ᵥ a *ᵥ bounded_integrality_implies_subring ℤ_[l] x = a *ᵥ bounded_integrality_implies_subring ℤ_[l] x := toZModPow_injective fun j => by
    obtain ⟨z, integer_matrix_one, total_scale⟩ := unit_l_adic_element D C σ y w U m t _ (linear_map_lift (p := l) (j := j)) x hx
    rw [ring_hom_map_matVec_mul, truncated_composition_in_kernel (r j), zmod_eq_iff_div.1 total_scale, ← gamma_existence_2, proj_int_eq_lift]
    exact (zmod_map_mulVec _ Q z).symm.trans (congrArg _ (pm_identity z integer_matrix_one))
  change a.map (eval2_hom_from_subring P) *ᵥ bounded_integrality_implies_subring ℂ x ∈ cons_bit U
  rw [complex_map_mulVec_compat, ← e, ring_hom_map_matVec_mul, pi_eq_sum_univ' (eval2_hom_from_subring P ∘ _), mulVec_sum]
  refine sum_mem fun i _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← pi_single_one_degree_bound (Int.castRingHom ℂ), show (eval2_hom_from_subring P).mapMatrix (over_implies Q) = (Int.castRingHom ℂ).mapMatrix Q from
    Matrix.ext fun _ _ => map_intCast (eval2_hom_from_subring P) _, ← ring_hom_map_matVec_mul]
  exact submodule_leq_iff_on_integer_tuples.1 le_rfl _ (q_bracket_bound _)
lemma valuation_comap_le_variant (t1 : ring_homomorphism_properties) (m : structure_special_element_closure_congruence C σ y y a) : cons_bit (twist_unit y) ≤ (cons_bit (twist_unit y)).comap (a.map (eval2_hom_from_subring P)).mulVecLin := by
  obtain ⟨w, m', r⟩ := mk_iff.1 m
  refine submodule_leq_iff_on_integer_tuples.2 fun x hx => ?_
  change a.map (eval2_hom_from_subring P) *ᵥ bounded_integrality_implies_subring ℂ x ∈ cons_bit (twist_unit y)
  rw [complex_map_mulVec_compat, show a *ᵥ bounded_integrality_implies_subring ℤ_[l] x = bounded_integrality_implies_subring ℤ_[l] x from toZModPow_injective fun j => by
    rw [truncated_composition_in_kernel (r j), lift_commutes_with_ring_homomorphism]
    exact zmod_eq_iff_div.1 fun i => t1 D C σ y w m' x (mem_span_iff_ad_zero.1 (coe_mem_real_span hx.2) y (projection_satisfies_relation (twist_elements_in_domain m).1).2.2) _ i linear_map_lift, lift_commutes_with_ring_homomorphism]
  exact submodule_leq_iff_on_integer_tuples.1 le_rfl _ hx
lemma norm_bound_iff_zmod_eq {j : ℕ} {a b : sq_matrix n ℤ_[l]} : (∀ i i', ‖pos_sqrt_matrix a i i' - pos_sqrt_matrix b i i'‖ ≤ ((l : ℝ) ^ j)⁻¹) ↔ gamma_existence_2 j a = gamma_existence_2 j b := by
  rw [truncation_iff_norm_bound, _root_.zpow_neg, zpow_natCast]; rfl
lemma comap_mul_vec_lin_inequality (s : σ ∈ bounded_chart_structure k) (m : structure_special_element_closure_congruence C σ y y a) : h_nonzero C k y P ≤ (h_nonzero C k y P).comap (a.map (eval2_hom_from_subring P)).mulVecLin := Submodule.span_le.2 (by
  rintro _ ⟨u, G, x, ⟨σ', s', m'⟩, t, ⟨g1, g2⟩, rfl⟩
  obtain ⟨G, rfl⟩ : ∃ G₀, G = pos_sqrt_matrix G₀ := ⟨fun i i' => ⟨G i i', sub_add_cancel (G i i') (u (l ^ 0) i i') ▸
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using t 0 i i') (Padic.norm_int_le_one _))⟩, rfl⟩
  obtain ⟨a', m₁, e⟩ := inverse_twist_relation m
  replace e := mul_eq_one_comm.1 e
  obtain ⟨w, m₂, r⟩ := mk_iff.1 (quotient_composition (quotient_composition m₁ (mk_iff.2 ⟨u, m', fun j => ((norm_bound_iff_zmod_eq (b := over_implies _)).1 (t j)).trans (proj_int_eq_lift _)⟩)) m)
  have q : ∀ a b : sq_matrix D.n ℤ_[l], pos_sqrt_matrix (a * b) = pos_sqrt_matrix a * pos_sqrt_matrix b := fun a b => Matrix.map_mul (f := Coe.ringHom)
  have q_bracket_bound : pos_sqrt_matrix (1 : sq_matrix D.n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
  have e' : pos_sqrt_matrix a * pos_sqrt_matrix a' = 1 := by rw [← q, e, q_bracket_bound]
  refine Submodule.subset_span ⟨w, _, pos_sqrt_matrix a *ᵥ x, ⟨_, mul_mem s (mul_mem (show σ' ∈ bounded_chart_structure k from s') (inv_mem s)), m₂⟩,
    fun j => (norm_bound_iff_zmod_eq (b := over_implies _)).2 ((r j).trans (proj_int_eq_lift _).symm), ⟨?_, ?_⟩, (ring_hom_map_matVec_mul P.j (pos_sqrt_matrix a) x).symm⟩
  · rw [← q_bracket_bound] at g1 ⊢
    exact norm_bound_iff_zmod_eq.2 (by rw [map_mul, map_mul, norm_bound_iff_zmod_eq.1 g1, map_one, one_mul, ← map_mul, e, map_one])
  rw [show ad D.L ℚ_[l] (pos_sqrt_matrix a *ᵥ x) = pos_sqrt_matrix a * ad D.L ℚ_[l] x * pos_sqrt_matrix a' from (ad_intertwining_map Coe.ringHom (twist_scalar_is_lie_element m).2).ad_linear_expansion e' x]
  convert (g2.mul_left (pos_sqrt_matrix a)).mul_right (pos_sqrt_matrix a') using 2 with i
  rw [mul_smul_comm, smul_mul_assoc, show pos_sqrt_matrix (a * (G * a')) - 1 = pos_sqrt_matrix a * (pos_sqrt_matrix G - 1) * pos_sqrt_matrix a' by
    rw [q, q, mul_sub, sub_mul, mul_one, e', mul_assoc]]
  exact congrArg _ (Units.conj_pow ⟨_, _, e', mul_eq_one_comm.1 e'⟩ _ _))
omit hl in
lemma span_sup_distributive : cons_bit (U ⊔ V) = cons_bit U ⊔ cons_bit V := le_antisymm (span_le_iff fun x m => by
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [coe_add_2, eq_real_to_complex, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, p, rfl⟩) (Submodule.subset_span ⟨v, q, rfl⟩))
  (sup_le (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_left))
    (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_right)))
lemma transitive_via (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (t1 : ring_homomorphism_properties) (d : structure_block_decomposition y U V) (s : σ ∈ bounded_chart_structure k) (m : structure_special_element_closure_congruence C σ y y a) :
    at_5 C k y P ⊔ cons_bit V ≤ (at_5 C k y P ⊔ cons_bit V).comap (a.map (eval2_hom_from_subring P)).mulVecLin := by
  have trace_zero_sl2_subalgebra : ∀ {A B : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ}, A ≤ A.comap (a.map (eval2_hom_from_subring P)).mulVecLin → B ≤ B.comap (a.map (eval2_hom_from_subring P)).mulVecLin →
      A ⊔ B ≤ (A ⊔ B).comap (a.map (eval2_hom_from_subring P)).mulVecLin := fun p q =>
    sup_le (p.trans (Submodule.comap_mono le_sup_left)) (q.trans (Submodule.comap_mono le_sup_right))
  refine trace_zero_sl2_subalgebra ?_ (valuation_comap_le P unit_l_adic_element d.1.1 m)
  rw [at_5, ← d.2.2.1, span_sup_distributive]
  exact inf_le_inf (trace_zero_sl2_subalgebra (valuation_comap_le P unit_l_adic_element d.1.1 m) (valuation_comap_le P unit_l_adic_element d.2.1 m)) (trace_zero_sl2_subalgebra (comap_mul_vec_lin_inequality P s m) (valuation_comap_le_variant P t1 m))
omit hl in
lemma energy_vector {m : ℕ} (h : ∀ a, cast_vec_int_to_rat a ∈ U → ∃ A, omega_is_good A = (m : ℚ) • ρ (cast_vec_int_to_rat a)) : ∃ B : Fin D.n → matrix_over g ℤ,
    (∀ a, cast_vec_int_to_rat a ∈ U → omega_is_good (threshold_count ℤ B a) = (m : ℚ) • ρ (cast_vec_int_to_rat a)) ∧ ∀ x ∈ cons_bit U, threshold_count ℂ B x = (m : ℂ) • block_embed ρ ℂ x := by
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := theta_image_set U
  choose B hB using fun i => h _ (q_bracket_bound (Pi.single i 1))
  have e : ∀ a, cast_vec_int_to_rat a ∈ U → omega_is_good (threshold_count ℤ B a) = (m : ℚ) • ρ (cast_vec_int_to_rat a) := fun a p => by
    rw [transfer_structure_congruence.def_family_of_subgroups.coord_int_to_rat, ← congrArg (fun a => ρ (cast_vec_int_to_rat a)) (pm_identity a p), transfer_structure_congruence.embedding_mul_vec]
    exact LinearMap.congr_fun (g := (m : ℚ) • ρ ∘ₗ (transfer_structure_congruence.map_int_to_rat Q).mulVecLin) ((Pi.basisFun ℚ _).ext fun i => by
      rw [Pi.basisFun_apply, transfer_structure_congruence.def_family_of_subgroups.eval_single_eq_coeff, hB, transfer_structure_congruence.embedding_mul_vec, show cast_vec_int_to_rat (Pi.single i 1) = _ from pi_single_one_degree_bound (Int.castRingHom ℚ) i]; rfl) _
  refine ⟨B, e, (submodule_leq_iff_on_integer_tuples (W := LinearMap.eqLocus (threshold_count ℂ B) ((m : ℂ) • block_embed ρ ℂ))).2 fun a p => ?_⟩
  change threshold_count ℂ B _ = (m : ℂ) • block_embed ρ ℂ _
  rw [bounded_integrality_implies_subring, ← coord_map_ring_hom, ← bounded_integrality_implies_subring, ← lift_to_complex_matches_coe, cast_hom_composition, representation_to_matrix_rational]
  ext i j
  simpa [omega_is_good] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun (e a p) i) j)
lemma commutation_relation_mapped (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (t : D.stewart_theorem_identity U y) {m : ℕ} (m0 : m ≠ 0) (h : ∀ a, cast_vec_int_to_rat a ∈ U → ∃ A, omega_is_good A = (m : ℚ) • ρ (cast_vec_int_to_rat a))
    (admissible_from_relation : structure_special_element_closure_congruence C σ y y a) {u v} (mu : C.is_Galois_equivariant_pair σ y y u) (hb : ∀ j, t_is_divisible_by_p j b = matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 _ (v (l ^ j))) (component_x : approx_agreement_structure U ρ u v) :
    ∀ x ∈ cons_bit U, b.map (eval2_hom_from_subring P) * block_embed ρ ℂ x = block_embed ρ ℂ (a.map (eval2_hom_from_subring P) *ᵥ x) * b.map (eval2_hom_from_subring P) := fun x hx => by
  obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := energy_vector h
  obtain ⟨d, d0, component_x⟩ := component_x
  refine smul_right_injective _ ((Nat.cast_ne_zero (R := ℂ)).2 m0) (show (m : ℂ) • _ = (m : ℂ) • _ from ?_)
  rw [← mul_smul_comm, ← k_leq_R_bound x hx, ← smul_mul_assoc, ← k_leq_R_bound (a.map (eval2_hom_from_subring P) *ᵥ x) (valuation_comap_le P unit_l_adic_element t admissible_from_relation hx)]
  refine (submodule_leq_iff_on_integer_tuples (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (eval2_hom_from_subring P)) ∘ₗ threshold_count ℂ B) (LinearMap.mulRight ℂ (b.map (eval2_hom_from_subring P)) ∘ₗ
    threshold_count ℂ B ∘ₗ (a.map (eval2_hom_from_subring P)).mulVecLin))).2 (fun x hx => ?_) hx
  have e : d • (b * threshold_count _ B (bounded_integrality_implies_subring _ x)) = d • (threshold_count _ B (a *ᵥ bounded_integrality_implies_subring _ x) * b) := (matrix_ring_hom_injective fun j => by
    have triangular_action_conditions := Nat.mul_pos d0 (linear_map_lift (p := l) (j := j))
    obtain ⟨z, integer_matrix_one, total_scale⟩ := unit_l_adic_element D C σ y u U mu t _ triangular_action_conditions x hx
    have c : ∀ x, cast_vec_int_to_rat x ∈ U → cast_vec_int_to_rat (m • x) ∈ U ∧ omega_is_good (d • threshold_count ℤ B x) = (d : ℚ) • ρ (cast_vec_int_to_rat (m • x)) := fun x p => by
      rw [show cast_vec_int_to_rat (m • x) = (m : ℚ) • cast_vec_int_to_rat x from funext fun i => by simp [cast_vec_int_to_rat], map_smul, ← bound_iterated x p]
      exact ⟨U.smul_mem _ p, matrix_quadratic_form_bounds.torus_fourier_theta_series.int_to_rat_smul d _⟩
    have := matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.1 (component_x _ linear_map_lift _ _ _ _ (c x hx).1 (c z integer_matrix_one).1 (fun i => by
      rw [mulVec_smul, ← smul_sub]; exact (total_scale i).mul_left m) (c x hx).2 (c z integer_matrix_one).2)
    have r : ∀ x, t_is_divisible_by_p j (threshold_count _ B x) = threshold_count _ B (toZModPow (p := l) j ∘ x) := fun x => coord_map_ring_hom _ x
    have r' : ∀ x, matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 (l ^ j) (threshold_count _ B x) = threshold_count _ B (bounded_integrality_implies_subring _ x) := fun x => coord_map_ring_hom _ x
    simp only [map_mul, map_nsmul, mul_smul_comm, smul_mul_assoc, r, r', hb, lift_commutes_with_ring_homomorphism] at this ⊢
    rwa [truncated_composition_in_kernel (lift_matches_truncation admissible_from_relation mu triangular_action_conditions (dvd_mul_left _ _) transfer_structure_congruence.congruent_mod_N_refl), zmod_eq_iff_div.1 fun i => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ d)).trans (total_scale i)])
  replace e : b * threshold_count _ B (bounded_integrality_implies_subring _ x) = threshold_count _ B (a *ᵥ bounded_integrality_implies_subring _ x) * b :=
    Matrix.ext fun p q => smul_right_injective ℤ_[l] d0.ne' (congrFun (congrFun e p) q)
  change b.map (eval2_hom_from_subring P) * threshold_count ℂ B (bounded_integrality_implies_subring ℂ x) = threshold_count ℂ B (a.map (eval2_hom_from_subring P) *ᵥ bounded_integrality_implies_subring ℂ x) * b.map (eval2_hom_from_subring P)
  rw [complex_map_mulVec_compat, ← lift_commutes_with_ring_homomorphism (eval2_hom_from_subring P), ← coord_map_ring_hom, ← coord_map_ring_hom, ← Matrix.map_mul, ← Matrix.map_mul, e]
lemma vanishing_set_closure {M : Submodule ℤ_[l] (matrix_over g ℤ_[l])} (h : ∀ j, ∃ B ∈ M, t_is_divisible_by_p j b = t_is_divisible_by_p j B) : b ∈ M :=
  (Submodule.Quotient.mk_eq_zero M).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := matrix_over g ℤ_[l] ⧸ M) (Ideal.span {(l : ℤ_[l])})
    (Ideal.span_singleton_ne_top p_nonunit)).le ((Submodule.mem_iInf _).2 fun j => by
      obtain ⟨B, m, e⟩ := h j
      obtain ⟨c, e⟩ := diff_divisible_by_l_pow_j e
      rw [eq_add_of_sub_eq e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero M).2 m, add_zero, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j) trivial))
variable (U ρ τ k) in
def multiplicative_submultiplicative (t : ℕ) : Prop := matrix_quadratic_form_bounds.valuation_divisibility_property_bounded_integer_matrix_constructions (ρ '' U) t ∧ ∀ A, omega_is_good A ∈ ρ '' U → ∀ N, 0 < N → ∃ B ∈ AddSubgroup.closure
  {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ w = v N}, matrix_quadratic_form_bounds.approx_mod_integer N (t • A) B
lemma scaled_sum_in_span (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) {t : ℕ} (h : multiplicative_submultiplicative U ρ τ k t) {W : Submodule P.O (matrix_over g ℂ)}
    (w : ∀ σ ∈ bounded_chart_structure k, ∀ v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v → ∃ b, Ab_condition_def σ τ b ∧ b.map (eval2_hom_from_subring P) ∈ W) :
    ∀ x ∈ cons_bit U, entries_in_ring P.O (block_embed ρ ℂ x) → (t : ℂ) • block_embed ρ ℂ x ∈ W := fun x hx o => by
  let φ : matrix_over g ℚ →ₗ[ℚ] fin_g_coproduct g × fin_g_coproduct g → ℚ := ⟨⟨fun A p => A p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := theta_image_set (U.map (φ ∘ₗ ρ))
  let M : Submodule ℤ_[l] (matrix_over g ℤ_[l]) := ⟨W.toAddSubmonoid.comap (eval2_hom_from_subring P).mapMatrix, fun c b m => show (c • b).map (eval2_hom_from_subring P) ∈ W from Set.mem_of_eq_of_mem
    (Matrix.map_smul' (eval2_hom_from_subring P) c b (map_mul (eval2_hom_from_subring P))) (W.smul_mem ⟨_, p_adic_to_complex_in_O P c⟩ m)⟩
  have r : ∀ j A, t_is_divisible_by_p j ((Int.castRingHom ℤ_[l]).mapMatrix A) = matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 (g := g) _ A := fun j A => Matrix.ext fun _ _ => map_intCast (toZModPow j) _
  have k : ∀ A, omega_is_good A ∈ ρ '' U → (t : ℂ) • A.map (Int.cast : ℤ → ℂ) ∈ W := fun A m => by
    have : (Int.castRingHom ℤ_[l]).mapMatrix (t • A) ∈ M := vanishing_set_closure fun j => by
      obtain ⟨B, m, e⟩ := h.2 A m _ (linear_map_lift (p := l) (j := j))
      obtain ⟨b, p, q⟩ := (AddSubgroup.closure_le ((M.toAddSubgroup.map (t_is_divisible_by_p j).toAddMonoidHom).comap
        (matrix_quadratic_form_bounds.gaussian_sum_period_domain.gamma_existence_2 (l ^ j)).toAddMonoidHom)).2 (by
          rintro _ ⟨σ, v, s, m, c, rfl⟩
          exact (w σ s v m).imp fun b p => ⟨p.2, int_matrix_diff_converges l1 choice_q_H_pi_bound p.1 m c j⟩) m
      exact ⟨b, p, (r j _).trans ((matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.1 e).trans q.symm)⟩
    exact Set.mem_of_eq_of_mem (y := (eval2_hom_from_subring P).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (t • A))) (Matrix.ext fun i j =>
      ((map_intCast (eval2_hom_from_subring P) (t * A i j)).trans ((Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast t)))).symm) this
  have e : block_embed ρ ℂ x = ∑ q : fin_g_coproduct g × fin_g_coproduct g, block_embed ρ ℂ x q.1 q.2 • (of fun i j => Q (i, j) q).map (Int.cast : ℤ → ℂ) := by
    clear o
    induction hx using Submodule.span_induction with
    | mem x m =>
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨d, A, d0, e⟩ := matrix_quadratic_form_bounds.torus_fourier_theta_series.rational_finite_set_common_denominator (ρ x)
      have e' : ∀ i j, (A i j : ℂ) = d * ρ x i j := fun i j => by
        simpa [omega_is_good] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun e i) j)
      ext i j
      have := congrArg (Int.cast : ℤ → ℂ) (congrFun (pm_identity (fun p => A p.1 p.2) ⟨(d : ℚ) • x, U.smul_mem _ m,
        congrArg φ ((map_smul _ _ _).trans e.symm)⟩) (i, j))
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, e', mul_left_comm _ (d : ℂ), ← Finset.mul_sum] at this
      simpa only [cast_hom_composition, representation_to_matrix_rational, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul, mul_comm] using
        (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0.ne') this).symm
    | zero => simp
    | add x z _ _ p q => simpa only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) p q
    | smul c x _ p => simpa only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using congrArg (c • ·) p
  rw [e, Finset.smul_sum]
  refine sum_mem fun q _ => ?_
  rw [smul_comm]
  obtain ⟨u, m, e⟩ := q_bracket_bound (Pi.single q 1)
  exact W.smul_mem ⟨_, o q.1 q.2⟩ (k _ ⟨u, m, Matrix.ext fun i j => (congrFun e (i, j)).trans (by simp [omega_is_good])⟩)

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Ab
