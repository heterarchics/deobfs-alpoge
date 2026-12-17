import Proofs.valuation_ring_lift
import Proofs.automorphic_forms_approximation
import Proofs.integer_matrix_embedding
import Proofs.lie_algebra_intertwining
import Proofs.exp_submodule_coordinates
import Proofs.ad_kernel_subalgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.nilpotent_commutator_results
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds almost_complex_lattice_automorphic.Top.special_element_embedding Submodule
open matrix_degree_bounded (good_submodule_condition growth_param_conditions)

theorem equivariant_cancellation (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (c2 : F.main_rank_bound) (sp : transfer_structure_congruence.step_2_commutator_property) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) : lattice_element_comparison_property := fun D d α Λ h l a b => by
  obtain ⟨U, c, u1, double_submodule_via_product⟩ := (sp D).1
  have := (ch D).2.2.1.completeSpace_coe
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  obtain ⟨⟨γ, g⟩, y, m⟩ := nonempty_interior_of_iUnion_of_closed (f := fun γ : Λ => {x : D.X | map_to_real_x (α - int_vec_to_rat γ.1) *ᵥ x.1 = 0})
    (fun γ => isClosed_eq (continuous_const.matrix_mulVec continuous_subtype_val) continuous_const)
    (Set.eq_univ_of_forall fun x => let ⟨γ, g, e⟩ := b x x.2; Set.mem_iUnion.2 ⟨⟨γ, g⟩, show map_to_real_x (α - int_vec_to_rat γ) *ᵥ x.1 = 0 by
      rw [show map_to_real_x (α - int_vec_to_rat γ) = map_to_real_x α - map_to_real_x (int_vec_to_rat γ) from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mulVec, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]
      exact sub_eq_zero.2 e⟩)
  obtain ⟨_, s, ⟨O, o, rfl⟩, m⟩ := mem_interior.1 m
  have property_N := (((lv D 3).1 γ).1 (l g)).1
  have k : ∀ x ∈ D.X, x ∈ O → x ∈ real_span_lie ((⊥ : nat_le_mul_class D.n).comap (α - int_vec_to_rat γ).mulVecLin) := fun x p q =>
    span_rational_comap_iff.2 ((show map_to_real_x (α - int_vec_to_rat γ) *ᵥ x = 0 from s (a := ⟨x, p⟩) q) ▸ zero_mem _)
  have i : ∀ x, x ∈ (⊥ : nat_le_mul_class D.n).comap (α - int_vec_to_rat γ).mulVecLin ↔ α *ᵥ x = int_vec_to_rat γ *ᵥ x := fun x => by simp [sub_eq_zero]
  have n := strong_implies_weak_condition ⟨y.2, fun x p x' q => (i _).2 (by
    rw [parabolic_automorphism_structure.commutator_x h.2.1.1, parabolic_automorphism_structure.commutator_x ((lv D 3).2 γ property_N).2.2.1, (i x).1 p, (i x').1 q]), k y y.2 m⟩
  obtain ⟨t, one_le_y_x, -⟩ := double_submodule_via_product y y.2
  obtain ⟨_, rfl, w⟩ := (galois_gl_finite_fiber_3 D U y t.1).2.2 O {_} o m (Set.finite_singleton _) (fun _ e => ⟨_, _, n, e⟩) fun x p =>
    ⟨_, rfl, p.2.1, sub_mem (k x p.2.1 p.1) (k y y.2 m)⟩
  have e : D.shifted_set U y = D.X := Set.sep_eq_self_iff_mem_true.2 fun x p => sub_mem (double_submodule_via_product x p).2.1 one_le_y_x
  exact ⟨γ, g, ext_iff_mulVec.2 fun x => (i x).1 (sup_le (((field_descent_valuation_3 D U y).2 t).2.2 _ _ n w) (fun z p => (i z).2
    ((a z ((u1 z).1 p)).trans ((c2 D U y γ (l g) t (e.symm ▸ property_N.2)).2 z p).symm)) (c.sup_eq_top.ge trivial))⟩

theorem multiplicative_map_preserves_nilpotent {n : ℕ} {X H : sq_matrix n ℚ} (h : X * H - H * X = X) : IsNilpotent X := by_contra fun z =>
  Module.Finite.not_linearIndependent_of_infinite _ (End.eigenvectors_linearIndependent'
    (LinearMap.mulRight ℚ H - LinearMap.mulLeft ℚ H) (fun k : ℕ => (k : ℚ)) Nat.cast_injective (X ^ ·) fun k =>
      ⟨End.mem_eigenspace_iff.2 (show X ^ k * H - H * X ^ k = _ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← smul_mul_assoc, ← ih]
          linear_combination (norm := noncomm_ring) X ^ k * h), fun e => z ⟨k, e⟩⟩)
theorem ad_nilpotent_has_preimage (D : data_bundle_almost_complex_lattice_automorphic) {x} (h : IsNilpotent (ad D.L ℚ x)) : ∃ y, ad D.L ℚ x *ᵥ y = x := by_contra fun z => by
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad D.L ℚ x).mulVecLin) z inferInstance
  have d := M_nonsingular (R := ℚ) D.mem
  obtain ⟨w, e⟩ : ∃ w, ∀ y, w ⬝ᵥ transpose_relation D.L ℚ *ᵥ y = f y := ⟨(fun i => f (Pi.single i 1)) ᵥ* (transpose_relation D.L ℚ)⁻¹, fun y => by
    rw [← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, f.pi_apply_eq_sum_univ y]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (y i * f ·) (funext fun j => by
      simp [Pi.single_apply, eq_comm]))⟩
  have c : ad D.L ℚ x *ᵥ w = 0 := eq_zero_of_mulVec_eq_zero d (funext fun i => by
    have := ad_skew_orthogonality (L := D.L) x w (Pi.single i 1)
    rwa [e, show f (ad D.L ℚ x *ᵥ Pi.single i 1) = 0 from f2.le ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩, neg_zero, dot_product_symmetry,
      single_one_dotProduct] at this)
  have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) x w
  rw [c, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at this
  exact f1 (by rw [← e, ad_trace_bilinear_form, (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_left this.symm h)).eq_zero])

theorem product_property_transfer (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (sp : transfer_structure_congruence.step_2_commutator_property) : universal_U_decomposition := fun D c 𝔱 U b r => by
  have t := r.1
  have entrywise_differentiability_quadratic_form_factorization := ((field_descent_valuation_3 D U c).2 t).2.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := existence_of_integer_embedding le_H_plus_one_times_pi sp t.1 entrywise_differentiability_quadratic_form_factorization
  have iq := LinearMap.ker_eq_bot.1 (mulvec_injective_trivial_kernel inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := ad_int_to_ring_transfer_special_element_embedding hom ℝ
  have hq := ad_int_to_ring_transfer_special_element_embedding hom ℚ
  have S_maps_basis_into_U := submodule_eq_image_of_mul_vec la
  have int_weight_to_lie := algebra_map_int_to_real φ
  rw [← int_weight_to_lie] at z hr
  refine ⟨D₁, 𝔱.comap (φ.map Int.cast).mulVecLin, φ, c - φ.map Int.cast *ᵥ D₁.y₀, ?_⟩
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → derivations_valuations_frobenius.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.morphism_data_spectral_diophantine_framework D₁ D α (c - map_to_real_x α *ᵥ D₁.y₀) ∧
      D.shifted_set U c = (map_to_real_x α *ᵥ · + (c - map_to_real_x α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := k _ rfl
    ⟨⟨matrix_right_inverse, b, r⟩, ⟨int_weight_to_lie ▸ matrix_left_inverse, inj, la⟩, ⟨(add_sub_cancel _ _).symm, int_weight_to_lie ▸ unit_shift_lemma⟩, pair_four_eq_neg_2⟩
  intro α eα
  simp only [← eα] at iq hq hr S_maps_basis_into_U z
  clear eα int_weight_to_lie la hom inj φ
  have commutator_x : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ map_to_real_x α *ᵥ v = map_to_real_x α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have uniform_exponent_for_power_equality_in_number_fields : ∀ x, x ∈ real_span_lie U ↔ ∃ z, map_to_real_x α *ᵥ z = x := fun x => by
    rw [S_maps_basis_into_U, span_map_eq_map_span]; exact exists_congr fun z => and_iff_right mem_real_span_top
  have nat_literal_bound : respects_quadratic_scaling D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨top_contains_X x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => commutator_x x x', by rw [← coe_matrix_vecMul_commute, e]⟩⟩
    refine (map_injective_of_injective iq ((S_maps_basis_into_U.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, commutator_x x x'⟩
    · obtain ⟨v, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields w).1 c.1
      rw [← neg_mem_iff, ← ad_y_squared_neg_one t.1.1 c.2, e, e, span_map_eq_map_span]
      exact ⟨_, b ⟨mem_real_span_top, _, rfl⟩, rfl⟩
  have matrix_entry_bound_conjTranspose : D.exists_commute 𝔱 = 𝔱 := Submodule.ext fun a => mem_iff_ad_zero.trans
    ((forall₂_congr fun x _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]).trans (b.2.1 a).symm)
  have trans_basis_subset : ∀ y ∈ real_span_lie 𝔱, ∀ a ∈ real_span_lie U, y - a ∈ real_span_lie (D.exists_commute U) → a ∈ real_span_lie 𝔱 := fun y p a q o => matrix_entry_bound_conjTranspose ▸ mem_span_iff_ad_zero.2 fun s w => by
    have n := ad_real_span_pair_closure (L := D.L) (W := real_span_lie U) (fun x a x' b => coe_mem_real_span (r.2.1 x a x' b)) s w
    refine trivial_intersection_implies_zero sp t.1 entrywise_differentiability_quadratic_form_factorization (n a q) (mem_span_iff_ad_zero.2 fun u m => ?_)
    have := twisted_discriminant (L := D.L) s u (y - a)
    rwa [mem_span_iff_ad_zero.1 o u m, mem_span_iff_ad_zero.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, mem_span_iff_ad_zero.1 (matrix_entry_bound_conjTranspose.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have one_le_y_x := trans_basis_subset c b.1.2.2 _ ((uniform_exponent_for_power_equality_in_number_fields _).2 ⟨_, rfl⟩) (mem_span_iff_ad_zero.2 fun u m => by
    obtain ⟨v, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields u).1 m
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, S_maps_basis_into_U, Submodule.map_top]
  have fr := fun V : nat_le_mul_class D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : good_submodule_condition D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨nat_literal_bound.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← S_maps_basis_into_U, r.2.2.1],
    fun x _ n => (ad_nilpotent_has_preimage D₁ n).elim fun y q => iq ((r.2.2.2 _ (S_maps_basis_into_U.ge ⟨x, trivial, rfl⟩) (multiplicative_map_preserves_nilpotent (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← ad_antisymmetry_lie_algebra_adjoint_properties, ← commutator_x, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, map_to_real_x α *ᵥ x + (c - map_to_real_x α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (agreement_and_evaluation_property_holds_valuation_bound_substitution _ _ _ _ _ _ nat_literal_bound x ⟨p, mem_real_span_top⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from commutator_x x x' ▸ b.1.2.1 _ p _ q, span_rational_comap_iff.2 one_le_y_x⟩, fun a => ⟨fun p x q =>
    iq ((commutator_x a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 mem_real_span_top)⟩, r1⟩, ⟨hq, ⟨z, Top.U.bot_iff.2 fun φ ψ =>
        have := toR_mem_span_toR.1 (sub_mem b.1.2.2 one_le_y_x); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (uniform_exponent_for_power_equality_in_number_fields _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, double_submodule_via_product⟩ := orthogonal_complement_projection U (fun w => bounded_lattice_approximation.lie_module_property t.1) s
    have o : s - u ∈ D.exists_commute U := mem_iff_ad_zero.2 fun x m => bounded_lattice_approximation.lie_module_property t.1 (by
      rw [mulVec_sub, ad_antisymmetric_simultaneous_diagonalization_lie]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [ad_skew_orthogonality, double_submodule_via_product _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, coe_mem_real_span_iff.1 (trans_basis_subset _ (coe_mem_real_span w) _ (coe_mem_real_span u1)
      ((congrArg (· ∈ real_span_lie (D.exists_commute U)) (funext fun _ => Rat.cast_sub _ _)).mp (coe_mem_real_span o)))⟩
    have := mem_iff_ad_zero.1 o _ (S_maps_basis_into_U.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← commutator_x, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show int_to_rat_coe 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (is_isogeny_relation_lifting D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields Y).1 a
    refine ⟨_, exp_ad_preserves_set Y x0, ?_⟩
    have := ex_base_change (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := map_to_real_x α) (A' := ad D.L ℝ (map_to_real_x α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie (map_to_real_x α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.nilpotent_commutator_results
