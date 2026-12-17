import Proofs.antisymmetric_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix automorphic_forms_lie_algebra.B Module
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR approx_mod_integer)
variable {n n' : ℕ}
theorem inj_on_iff_rank_le_image (f : vec_2 n ℚ →ₗ[ℚ] vec_2 n' ℚ) (U : nat_le_mul_class n) : Set.InjOn f U ↔ finrank ℚ U ≤ finrank ℚ (U.map f) := by
  have := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at this
  rw [Set.injOn_iff_injective]
  change Function.Injective (f.domRestrict U) ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega
theorem rat_coe_mulVec_commute (α : Matrix (Fin n') (Fin n) ℚ) (x : vec_2 n ℚ) : int_to_rat_coe (α *ᵥ x) = map_to_real_x α *ᵥ int_to_rat_coe x :=
  funext ((Rat.castHom ℝ).map_mulVec α x)
theorem scaled_matrix_int_vec_identity {A : Matrix (Fin n') (Fin n) ℤ} {α : Matrix (Fin n') (Fin n) ℚ} {d : ℚ} (e : A.map (Int.cast : ℤ → ℚ) = d • α)
    (a : vec_2 n ℤ) : cast_vec_int_to_rat (A *ᵥ a) = d • α *ᵥ cast_vec_int_to_rat a :=
  (funext ((Int.castRingHom ℚ).map_mulVec A a)).trans ((congrArg (· *ᵥ cast_vec_int_to_rat a) e).trans (smul_mulVec _ _ _))
theorem linear_map_agree_on_spanning {V : Type} [AddCommGroup V] [Module ℝ V] {U : nat_le_mul_class n} {f f' : vec_2 n ℝ →ₗ[ℝ] V} (h : ∀ x ∈ U, f (int_to_rat_coe x) = f' (int_to_rat_coe x))
    {z} (m : z ∈ real_span_lie U) : f z = f' z := LinearMap.eqOn_span' (Set.forall_mem_image.2 h) m

theorem semitriviality_mod_p : main_theorem_hypotheses_transfer_structure_congruence := by
  rintro m0 k span_of_algebra_map_image to_onnf_abbrev sp submatrix_2 embed_to_r_vector S D g U ρ σ y y' u τ τ' v ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, r, etale_lifting_2, invariant_poly_extension⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  obtain ⟨T, t, ex⟩ := submatrix_2 g E _ π s
  obtain ⟨w, complement_wrt_subalgebra_sup, a⟩ := ex σ τ τ' v m' c
  obtain ⟨l, hl⟩ := (threshold_count ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, threshold_count ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.coord_surjective_onto_special (fin24_to_fin4_integer_table x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ real_span_lie U, threshold_count ℝ b (map_to_real_x α *ᵥ z) = r z := fun z => linear_map_agree_on_spanning (f := threshold_count ℝ b ∘ₗ (map_to_real_x α).mulVecLin) fun x p => by
    rw [etale_lifting_2, ← e x p, coord_rat_to_real, rat_coe_mulVec_commute]; rfl
  obtain ⟨U', β, ⟨q_bracket_bound, -, pm_identity⟩, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, -⟩ := to_onnf_abbrev D E (transfer_from_class (S.C D)) T σ U α y y' u _ _ w (embed_to_r_vector g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.coord_injective (by rw [h.commutator_x, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (fin24_to_fin4_integer_table x p).2 x' p']),
      h.coord_injective (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : int_to_rat_coe x ∈ real_span_lie U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← invariant_poly_extension _ o, h.commutator_x, rat_coe_mulVec_commute, e' _ o, h.cast_to_complex τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m complement_wrt_subalgebra_sup
  obtain ⟨u', wf, -⟩ := (m0 D (transfer_from_class (S.C D)) σ y y' u m).1
  obtain ⟨w', wf', -⟩ := (m0 E T σ _ _ w complement_wrt_subalgebra_sup).1
  have i : Set.InjOn β.mulVecLin U' := (inj_on_iff_rank_le_image _ _).2 (four_arg_typed_product.trans_le (((inj_on_iff_rank_le_image α.mulVecLin U).1 fun x p x' p' z =>
    minimum_exponential_sum_implies_zero_derivative p p' ((e x p).symm.trans ((congrArg _ z).trans (e x' p')))).trans
      (k E w w' wf' _ _ (((span_of_algebra_map_image D E u u' w w' α wf wf').2 U U' β field_extension_rational_function_closure ev_negation_identity).1 ((k D u u' wf U U' ev_negation_identity).2.2.2.2 four_arg_typed_product.le).1).1).1))
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := field_extension_rational_function_closure
  refine ⟨U', threshold_count ℚ b ∘ₗ β.mulVecLin, ⟨q_bracket_bound, m'.tgt, fun x p x' p' z => i p p' (h.coord_injective z), fun x p => ⟨h.coord_is_special _, fun x' p' =>
    (congrArg (threshold_count ℚ b) ((pm_identity x p).1 x' p')).trans (h.commutator_x _ _)⟩, threshold_count ℝ b ∘ₗ (map_to_real_x β).mulVecLin,
    fun x => (congrArg (threshold_count ℝ b) (rat_coe_mulVec_commute β x).symm).trans (coord_rat_to_real _).symm, fun x p => ?_⟩, ev_negation_identity, d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · change _ * threshold_count ℝ b (map_to_real_x β *ᵥ x) - threshold_count ℝ b (map_to_real_x β *ᵥ x) * _ = (2 : ℝ) • threshold_count ℝ b (map_to_real_x β *ᵥ _)
    rw [h.cast_to_complex τ' m'.tgt, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← h.commutator_x]
    exact congrArg (fun y => (2 : ℝ) • threshold_count ℝ b y) (linear_map_agree_on_spanning (f := (ad E.L ℝ (π τ')).mulVecLin ∘ₗ (map_to_real_x β).mulVecLin)
      (f' := (map_to_real_x β).mulVecLin ∘ₗ (ad D.L ℝ y').mulVecLin)
      (fun x p => (congrArg (ad E.L ℝ (π τ') *ᵥ ·) (rat_coe_mulVec_commute β x).symm).trans (pm_identity x p).2) p)
  · refine matrix_quadratic_form_bounds.poly_q.mod_equiv_trans (a N o (A₀ *ᵥ x) A _ (by rw [hA, scaled_matrix_int_vec_identity eA, map_smul, e _ p]) (coord_int_to_rat _))
      (matrix_quadratic_form_bounds.poly_q.matrix_congruence_mul_transitivity ?_ (matrix_quadratic_form_bounds.poly_q.mod_equiv_refl _ _))
    obtain rfl : B = threshold_count ℤ b (B₀ *ᵥ x') := intEmbed_injective (by rw [hB, coord_int_to_rat, scaled_matrix_int_vec_identity eB, map_smul]; rfl)
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.galois_equivariant_pair_implies_approx_sequence N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, rank_equals_kR, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
